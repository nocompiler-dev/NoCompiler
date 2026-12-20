#!/usr/bin/env python3
"""Build an opt-in 3WAY subpixel variant from the pinned source.

Reuse the configured compiler and exact remaining calib3d object files.
The original source tree, build objects and library are read-only.
"""
import argparse
import hashlib
import pathlib
import shlex
import subprocess

OLD = """                d = d*DISP_SCALE + ((horPassCostVolume[x+d-1] - horPassCostVolume[x+d+1])*DISP_SCALE + denom2)/(denom2*2);"""
NEW = """                // Experimental: keep the original correction's sign/zero
                // classification, and quantize nonzero correction to +/-4.
                // The exact C++ division is retained if center is not a minimum.
                const int leftCost = horPassCostVolume[x+d-1];
                const int centerCost = horPassCostVolume[x+d];
                const int rightCost = horPassCostVolume[x+d+1];
                const int numerator = (leftCost-rightCost)*DISP_SCALE + denom2;
                const int divisor = denom2*2;
                int correction;
                if (approximateSubpixel && leftCost >= centerCost && rightCost >= centerCost)
                    correction = numerator >= divisor ? 4 : (numerator <= -divisor ? -4 : 0);
                else
                    correction = numerator/divisor;
                d = d*DISP_SCALE + correction;"""
# Explicit per-matcher opt-in, checked once; other parameters and modes
# continue to use the original interpolation.

def main():
    p=argparse.ArgumentParser()
    p.add_argument("build", type=pathlib.Path)
    p.add_argument("source", type=pathlib.Path)
    p.add_argument("dest", type=pathlib.Path)
    args=p.parse_args()
    build=args.build.resolve()
    dest=args.dest.resolve()
    dest.mkdir(parents=True,exist_ok=True)
    original=(args.source/"modules/calib3d/src/stereosgbm.cpp").resolve()
    text=original.read_text()
    if text.count(OLD)!=1:
        raise SystemExit("incorrect OpenCV source revision or already modified")
    source=dest/"stereosgbm.cpp"
    text=text.replace('#include "precomp.hpp"', '#include "precomp.hpp"\n#include <cstdlib>')
    text=text.replace("    int uniquenessRatio, disp12MaxDiff;", "    int uniquenessRatio, disp12MaxDiff;\n    bool approximateSubpixel;")
    marker="    Da = (int)alignSize(D, VTraits<v_int16>::vlanes());"
    # Limit the edit to the 3WAY constructor.
    start=text.index("SGBM3WayMainLoop::SGBM3WayMainLoop(")
    pos=text.index(marker,start)
    text=text[:pos]+text[pos:].replace(marker,marker+"""
    const char* opt = std::getenv("NC_STEREO_SUBPIXEL_BUCKET");
    approximateSubpixel = opt && opt[0]=='1' && opt[1]=='\\0' &&
        minD==0 && (D==64 || D==128 || D==256) && params.speckleWindowSize<=0;
""",1)
    source.write_text(text.replace(OLD,NEW))
    obj=dest/"stereosgbm.o"
    lib=dest/"libopencv_calib3d.so.412"
    commands=subprocess.check_output(["ninja","-t","commands","opencv_calib3d"],cwd=build,text=True).splitlines()
    compile_line=next(line for line in commands if "stereosgbm.cpp.o" in line and " -c " in line)
    cc=shlex.split(compile_line)
    old_obj=cc[cc.index("-o")+1]
    cc[cc.index("-o")+1]=str(obj)
    cc[cc.index("-MF")+1]=str(dest/"stereosgbm.d")
    cc[cc.index("-MT")+1]=str(obj)
    cc[cc.index("-c")+1]=str(source)
    cc.append("-I"+str(original.parent))
    subprocess.run(cc,cwd=build,check=True)
    link_line=next(line for line in commands if " -shared " in line and old_obj in line and line.startswith(": &&"))
    ld=shlex.split(link_line.removeprefix(": && ").removesuffix(" && :"))
    ld[ld.index(old_obj)]=str(obj)
    ld[ld.index("-o")+1]=str(lib)
    subprocess.run(ld,cwd=build,check=True)
    print("original source sha256",hashlib.sha256(original.read_bytes()).hexdigest())
    print("candidate sha256",hashlib.sha256(lib.read_bytes()).hexdigest())

if __name__=="__main__":
    main()
