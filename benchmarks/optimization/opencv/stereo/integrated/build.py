#!/usr/bin/env python3
"""Build the opt-in experimental 3WAY matcher without modifying upstream sources."""
import argparse
import hashlib
import pathlib
import shlex
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'approx'))
from build_subpixel import OLD, NEW


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'unexpected pinned source around {old[:80]}')
    return text.replace(old, new)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('build', type=pathlib.Path)
    parser.add_argument('source', type=pathlib.Path)
    parser.add_argument('dest', type=pathlib.Path)
    layout = parser.add_mutually_exclusive_group()
    layout.add_argument('--padded', action='store_true', help='experimental branch-free padded byte paths')
    layout.add_argument('--audit-reference', action='store_true', help='untimed independent exact path and margin audit')
    parser.add_argument('--fused-unary', action='store_true', help='emit final byte unary costs during raw rolling cost update (padded layout)')
    parser.add_argument('--fused-unconditional', action='store_true', help='emit during all rolling updates, overwriting the first-row partial byte costs')
    parser.add_argument('--narrow-coverage', action='store_true', help='audit exact normalized-state byte eligibility (reference audit only)')
    args = parser.parse_args()
    if args.fused_unary and not args.padded: parser.error('--fused-unary requires --padded')
    if args.fused_unconditional and not args.fused_unary: parser.error('--fused-unconditional requires --fused-unary')
    if args.narrow_coverage and not args.audit_reference: parser.error('--narrow-coverage requires --audit-reference')
    build = args.build.resolve()
    dest = args.dest.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    original = args.source.resolve() / 'modules/calib3d/src/stereosgbm.cpp'
    text = original.read_text()
    text = replace_once(text, OLD, NEW)
    text = replace_once(text, '#include "precomp.hpp"', '#include "precomp.hpp"\n#include <cstdlib>\n#include <cstdio>\n#if defined(__aarch64__)\n#include <arm_neon.h>\n#endif')
    start = text.index('struct SGBM3WayMainLoop :')
    before, tail = text[:start], text[start:]
    tail = replace_once(tail, '    int uniquenessRatio, disp12MaxDiff;', '''    int uniquenessRatio, disp12MaxDiff;
    bool approximateSubpixel;
    bool approximateAggregation;
    bool auditAggregation;
#if defined(__aarch64__)
    void implByte(const Range& range) const;
#endif''')
    tail = replace_once(tail, '    uniquenessRatio = params.uniquenessRatio >= 0 ? params.uniquenessRatio : 10;', '''    const char* opt = std::getenv("NC_STEREO_SUBPIXEL_BUCKET");
    approximateSubpixel = opt && opt[0]=='1' && opt[1]=='\\0' &&
        minD==0 && (D==64 || D==128 || D==256) && params.speckleWindowSize<=0;
    const char* agg = std::getenv("NC_STEREO_AGG8");
#if defined(__aarch64__)
    approximateAggregation = agg && agg[0]=='1' && agg[1]=='\\0' &&
        minD==0 && (D==64 || D==128 || D==256) && Da==D &&
        img1->type()==CV_8UC1 && img2->type()==CV_8UC1 &&
        P1==200 && P2==800 && params.SADWindowSize==5 && ftzero==31 &&
        width1>SW2 && height>SH2 && params.speckleWindowSize<=0;
#else
    approximateAggregation = false;
    (void)agg;
#endif
    auditAggregation = std::getenv("NC_STEREO_AGG8_AUDIT") != nullptr;
    if (auditAggregation && !approximateAggregation)
        std::fprintf(stderr,"agg8-disabled\\n");
    uniquenessRatio = params.uniquenessRatio >= 0 ? params.uniquenessRatio : 10;''')
    tail = replace_once(tail, '    if (D == Da) impl<true>(range);', '''#if defined(__aarch64__)
    if (approximateAggregation) { implByte(range); return; }
#endif
    if (D == Da) impl<true>(range);''')
    impl_start = tail.index('template<bool x_nlanes>\nvoid SGBM3WayMainLoop::impl(')
    impl_end = tail.index('template <uchar nstripes>', impl_start)
    clone = tail[impl_start:impl_end]
    clone = replace_once(clone, 'template<bool x_nlanes>\nvoid SGBM3WayMainLoop::impl(', 'void SGBM3WayMainLoop::implByte(')
    clone = replace_once(clone, '    // start real processing:', '''    ByteAggregation bytes(width1,D);
    unsigned long long audited=0, certified=0, badRange=0;
    unsigned long long marginCertified=0;
    // start real processing:''')
    clone = replace_once(clone, '''        prev_min=0;
        for (int x=Da;x<(1+width1)*Da;x+=Da)
            accumulateCostsLeftTop<x_nlanes>(mem, x, prev_min);''', '''        uchar byteMin=0;
        for (int x=Da;x<(1+width1)*Da;x+=Da)
            byteMin=bytes.forward(mem.curCostVolumeLine-Da+x,x/Da,byteMin);''')
    clone = replace_once(clone, '''        mem.clearRightPassBuf();
        prev_min=0;''', '''        bytes.beginRight();
        byteMin=0;''')
    clone = replace_once(clone, '            accumulateCostsRight<x_nlanes>(mem, x, prev_min, best_d, min_cost);', '''            byteMin=bytes.backward(horPassCostVolume+x,x/Da,byteMin,best_d,min_cost);
            if (auditAggregation) {
                // Certificate for the pre-uniqueness integer winner only.
                // Exact path in [C,C+800], each quantized path in [16*q,16*q+800].
                // Thus scaled error <=815 per path and <=2445 for three paths.
                const CostType* raw=mem.curCostVolumeLine-Da+x;
                bool unarySafe=true, marginSafe=true;
                for (int j=0;j<D;++j) {
                    if (raw[j]<800 || raw[j]>3925) ++badRange;
                    if (j==best_d) continue;
                    if (int(raw[best_d])+800>=raw[j]) unarySafe=false;
                    if (int(min_cost)+4890>=horPassCostVolume[x+j]) marginSafe=false;
                }
                ++audited;
                certified+=unarySafe || marginSafe;
                marginCertified+=marginSafe;
            }''')
    clone = clone.replace('        CostType prev_min, min_cost;', '        CostType min_cost;')
    final_close = clone.rindex('}')
    clone = clone[:final_close]+'''    if (auditAggregation)
        std::fprintf(stderr,"agg8-audit,%d,%llu,%llu,%llu,%llu\\n", range.start,
                     audited,certified,marginCertified,badRange);
'''+clone[final_close:]
    header = (HERE/'aggregation8.hpp').read_text()
    if args.audit_reference:
        # Use the same original path routine as the reference for each pixel,
        # before the byte sum overwrites the horizontal buffer. This is an
        # audit-only build, deliberately excluded from performance measurements.
        clone = replace_once(clone, '    unsigned long long marginCertified=0;', '''    unsigned long long marginCertified=0, spanCertified=0, wrongCert=0;
    unsigned long long winnerChanged=0, errorViolations=0;
    unsigned maxError=0;
    std::vector<unsigned> leftPrior(width1+1), topPrior(width1+1), topSpread(width1+1);
    std::vector<CostType> exactSum(D);''')
        clone = replace_once(clone, '''        uchar byteMin=0;
        for (int x=Da;x<(1+width1)*Da;x+=Da)
            byteMin=bytes.forward(mem.curCostVolumeLine-Da+x,x/Da,byteMin);''', '''        uchar byteMin=0;
        CostType exactLeftMin=0;
        unsigned leftSpread=0;
        for (int px=1;px<=width1;++px) {
            int x=px*Da;
            const CostType* raw=mem.curCostVolumeLine-Da+x;
            byteMin=bytes.forward(raw,px,byteMin);
            if (auditAggregation) {
                leftPrior[px]=leftSpread;
                topPrior[px]=topSpread[px];
                unsigned lo=15,hi=0;
                for (int j=0;j<D;++j) {unsigned residual=unsigned(raw[j]-800)&15;lo=std::min(lo,residual);hi=std::max(hi,residual);}
                leftSpread=std::min(1630u,leftSpread+8+hi-lo);
                topSpread[px]=std::min(1630u,topSpread[px]+8+hi-lo);
                accumulateCostsLeftTop<true>(mem,x,exactLeftMin);
            }
        }''')
        clone = replace_once(clone, '''        bytes.beginRight();
        byteMin=0;''', '''        bytes.beginRight();
        byteMin=0;
        CostType exactRightMin=0;
        unsigned rightSpread=0;
        if (auditAggregation) mem.clearRightPassBuf();''')
        clone = replace_once(clone, '            byteMin=bytes.backward(horPassCostVolume+x,x/Da,byteMin,best_d,min_cost);', '''            short exactBest=0;
            CostType exactMin=0;
            if (auditAggregation) {
                accumulateCostsRight<true>(mem,x,exactRightMin,exactBest,exactMin);
                std::copy_n(horPassCostVolume+x,D,exactSum.data());
            }
            byteMin=bytes.backward(horPassCostVolume+x,x/Da,byteMin,best_d,min_cost);''')
        clone = replace_once(clone, '                bool unarySafe=true, marginSafe=true;', '''                bool unarySafe=true, marginSafe=true, spanSafe=true;
                unsigned lo=15,hi=0;
                int span=leftPrior[x/Da]+topPrior[x/Da]+rightSpread+24;
                int correctedBest=int(min_cost)+3*(unsigned(raw[best_d]-800)&15);''')
        clone = replace_once(clone, '                    if (j==best_d) continue;', '''                    unsigned residual=unsigned(raw[j]-800)&15;
                    lo=std::min(lo,residual);hi=std::max(hi,residual);
                    unsigned error=std::abs(int(exactSum[j])-int(horPassCostVolume[x+j]));
                    maxError=std::max(maxError,error);
                    errorViolations+=error>2445;
                    if (j==best_d) continue;
                    if (correctedBest+span >= int(horPassCostVolume[x+j]+3*residual)) spanSafe=false;''')
        clone = replace_once(clone, '                certified+=unarySafe || marginSafe;\n                marginCertified+=marginSafe;', '''                bool safe=unarySafe || marginSafe || spanSafe;
                certified+=safe;
                marginCertified+=marginSafe;
                spanCertified+=spanSafe;
                wrongCert+=safe && exactBest!=best_d;
                winnerChanged+=exactBest!=best_d;
                rightSpread=std::min(1630u,rightSpread+8+hi-lo);''')
        clone = replace_once(clone, '''        std::fprintf(stderr,"agg8-audit,%d,%llu,%llu,%llu,%llu\\n", range.start,
                     audited,certified,marginCertified,badRange);''', '''        std::fprintf(stderr,"agg8-reference-audit,%d,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%u\\n", range.start,
                     audited,certified,marginCertified,spanCertified,badRange,wrongCert,winnerChanged,errorViolations,maxError);''')
    if args.padded:
        # The original SIMD uniqueness threshold is narrowed to signed short;
        # both scaled and unscaled forms must fit before using scale invariance.
        guard = 'width1>SW2 && height>SH2 && params.speckleWindowSize<=0;'
        tail = replace_once(tail, guard, 'width1>SW2 && height>SH2 && params.speckleWindowSize<=0 && params.uniquenessRatio<=64;')
        # The guard is earlier than the cloned impl, so locate the insertion again.
        impl_end = tail.index('template <uchar nstripes>', impl_start)
        # Each stored path has a 16-byte 255 sentinel, so both passes can
        # always load the next block (including the final lookahead).
        header = replace_once(header, '    int count;\n', '')
        header = replace_once(header, 'BytePath(const uchar* p, int d, uchar m)', 'BytePath(const uchar* p, uchar m)')
        header = replace_once(header, 'input(p), count(d)', 'input(p)')
        header = replace_once(header, 'offset+16 < count ? vld1q_u8(input+offset+16) : vdupq_n_u8(255)', 'vld1q_u8(input+offset+16)')
        header = replace_once(header, '    int d;\n', '    int d, stride;\n')
        header = replace_once(header, 'left((width+1)*disparities)', 'left((width+1)*(disparities+16))')
        header = replace_once(header, 'right(disparities), topMin(width+1), d(disparities) {}', '''right(disparities+16), topMin(width+1), d(disparities), stride(disparities+16) {
        for (int x=0;x<=width;++x) {
            std::fill_n(left.data()+x*stride+d,16,255);
            std::fill_n(top.data()+x*stride+d,16,255);
        }
        std::fill_n(right.data()+d,16,255);
    }''')
        header = header.replace('left.data()+x*d','left.data()+x*stride').replace('top.data()+x*d','top.data()+x*stride')
        header = replace_once(header, 'BytePath lp(l-d,d,leftMin), tp(t,d,topMin[x]);', 'BytePath lp(l-stride,leftMin), tp(t,topMin[x]);')
        header = replace_once(header, 'std::fill(right.begin(),right.end(),0)', 'std::fill_n(right.data(),d,0)')
        header = replace_once(header, 'BytePath rp(right.data(),d,rightMin);', 'BytePath rp(right.data(),rightMin);')
        clone = replace_once(clone, 'for (int x=Da;x<(1+width1)*Da;x+=Da)\n            byteMin=bytes.forward(mem.curCostVolumeLine-Da+x,x/Da,byteMin);', '''for (int px=1;px<=width1;++px)
            byteMin=bytes.forward(mem.curCostVolumeLine+(px-1)*Da,px,byteMin);''')
        clone = replace_once(clone, 'for (int x=width1*Da;x>=Da;x-=Da)\n        {', '''for (int px=width1;px>=1;--px)
        {
            int x=px*Da;''')
        clone = clone.replace('x/Da','px')
        # Positive common scaling cancels in uniqueness, collision comparisons
        # and quadratic interpolation. Keep sums unscaled in the optimized
        # layout and multiply only in the optional cost-domain audit.
        header = replace_once(header, '            auto a = vreinterpretq_s16_u16(vshlq_n_u16(low,4));', '            auto a = vreinterpretq_s16_u16(low);')
        header = replace_once(header, '            auto b = vreinterpretq_s16_u16(vshlq_n_u16(high,4));', '            auto b = vreinterpretq_s16_u16(high);')
        header = replace_once(header, '            // Keep original cost scale for uniqueness and pseudo-LRC collision tests.', '            // Common positive scale cancels in downstream comparisons and interpolation.')
        clone = replace_once(clone, 'int(min_cost)+4890>=horPassCostVolume[x+j]', '16*int(min_cost)+4890>=16*int(horPassCostVolume[x+j])')
    extra = ''
    if args.fused_unary:
        # Keep the rolling 16-bit vertical sums, which must be exact for the
        # next image row. Emit the final byte cost while that vector is live.
        # This removes the separate raw cost read/conversion in the forward pass.
        signature = 'void SGBM3WayMainLoop::getRawMatchingCost(const BufferSGBM3Way &mem, int y, int src_start_idx) const'
        raw_start = tail.index(signature)
        raw_end = tail.index('// performing SGM cost accumulation', raw_start)
        raw = tail[raw_start:raw_end]
        raw = replace_once(raw, signature, 'void SGBM3WayMainLoop::getRawMatchingCostByte(const BufferSGBM3Way &mem, int y, int src_start_idx, uchar* quantized) const')
        raw = replace_once(raw, '    for(int k = dy1; k <= dy2; k++ )\n    {', '''    for(int k = dy1; k <= dy2; k++ )
    {
        const bool emit = k==dy2;
        auto storeCost = [&](int offset, v_int16 value) {
            v_store_aligned(C+offset,value);
            if (emit) {
                auto unbiased=vsubq_s16(value.val,vdupq_n_s16(800));
                vst1_u8(quantized+offset,vqmovun_s16(vshrq_n_s16(unbiased,4)));
            }
        };''')
        if args.fused_unconditional:
            # The forward pass starts only after the complete rolling update.
            # On each stripe's first row, intermediate byte values are simply
            # overwritten; every subsequent row has one contribution.
            raw = replace_once(raw, '        const bool emit = k==dy2;\n', '')
            raw = replace_once(raw, '''            if (emit) {
                auto unbiased=vsubq_s16(value.val,vdupq_n_s16(800));
                vst1_u8(quantized+offset,vqmovun_s16(vshrq_n_s16(unbiased,4)));
            }''', '''            auto unbiased=vsubq_s16(value.val,vdupq_n_s16(800));
            vst1_u8(quantized+offset,vqmovun_s16(vshrq_n_s16(unbiased,4)));''')
        # Exactly the six writes of the current cost volume in the pinned
        # vector branches. Horizontal sums and BT pixel costs remain untouched.
        for old,offset,count in [('C + d','d',2),('C+x+d','x+d',1),('C + x + d','x+d',1),('C + x','x',2)]:
            marker='v_store_aligned('+old+','
            if raw.count(marker)!=count: raise ValueError('unexpected raw store: '+marker)
            raw=raw.replace(marker,'storeCost('+offset+',')
        extra=raw+'\n'
        tail=replace_once(tail,'    void implByte(const Range& range) const;','    void implByte(const Range& range) const;\n    void getRawMatchingCostByte(const BufferSGBM3Way &mem, int y, int src_start_idx, uchar* quantized) const;')
        impl_end=tail.index('template <uchar nstripes>',impl_start)
        clone=replace_once(clone,'getRawMatchingCost(mem, y, src_start_idx);','getRawMatchingCostByte(mem, y, src_start_idx, bytes.unary.data());')
        clone=replace_once(clone,'bytes.forward(mem.curCostVolumeLine+(px-1)*Da,px,byteMin)','bytes.forward(px,byteMin)')
        header=replace_once(header,'uchar forward(const CostType* raw, int x, uchar leftMin)','uchar forward(int x, uchar leftMin)')
        header=replace_once(header,'        auto bias = vdupq_n_s16(800);\n','')
        begin=header.index('            // Fuse conversion with forward aggregation;')
        end=header.index('            vst1q_u8(l+i,lp.step(i,c));',begin)
        header=header[:begin]+'            auto c=vld1q_u8(q+i);\n'+header[end:]
    if args.narrow_coverage:
        clone=replace_once(clone,'    unsigned maxError=0;','''    unsigned maxError=0;
    unsigned long long narrowLeft=0,narrowTop=0,narrowRight=0;''')
        clone=replace_once(clone,'                accumulateCostsLeftTop<true>(mem,x,exactLeftMin);','''                accumulateCostsLeftTop<true>(mem,x,exactLeftMin);
                const CostType* l=mem.horPassCostVolume+x;
                const CostType* t=mem.vertPassCostVolume+x;
                narrowLeft+=*std::max_element(l,l+D)-exactLeftMin<=255;
                narrowTop+=*std::max_element(t,t+D)-mem.vertPassMin[x/Da]<=255;''')
        clone=replace_once(clone,'                accumulateCostsRight<true>(mem,x,exactRightMin,exactBest,exactMin);','''                accumulateCostsRight<true>(mem,x,exactRightMin,exactBest,exactMin);
                narrowRight+=*std::max_element(mem.rightPassBuf,mem.rightPassBuf+D)-exactRightMin<=255;''')
        close=clone.rindex('}')
        clone=clone[:close]+'''    if (auditAggregation)
        std::fprintf(stderr,"narrow-coverage,%d,%llu,%llu,%llu,%llu\\n",range.start,audited,narrowLeft,narrowTop,narrowRight);
'''+clone[close:]
    tail = tail[:impl_end]+'#if defined(__aarch64__)\n'+header+'\n'+extra+clone+'#endif\n\n'+tail[impl_end:]
    source = dest/'stereosgbm.cpp'
    source.write_text(before+tail)
    obj = dest/'stereosgbm.o'
    lib = dest/'libopencv_calib3d.so.412'
    commands = subprocess.check_output(['ninja','-t','commands','opencv_calib3d'],cwd=build,text=True).splitlines()
    cc = shlex.split(next(line for line in commands if 'stereosgbm.cpp.o' in line and ' -c ' in line))
    old_obj = cc[cc.index('-o')+1]
    for flag, value in [('-o',obj),('-MF',dest/'stereosgbm.d'),('-MT',obj),('-c',source)]:
        cc[cc.index(flag)+1]=str(value)
    cc.append('-I'+str(original.parent))
    subprocess.run(cc,cwd=build,check=True)
    link = next(line for line in commands if ' -shared ' in line and old_obj in line and line.startswith(': &&'))
    ld = shlex.split(link.removeprefix(': && ').removesuffix(' && :'))
    ld[ld.index(old_obj)]=str(obj)
    ld[ld.index('-o')+1]=str(lib)
    subprocess.run(ld,cwd=build,check=True)
    print('source SHA256',hashlib.sha256(original.read_bytes()).hexdigest())
    print('candidate SHA256',hashlib.sha256(lib.read_bytes()).hexdigest())

if __name__=='__main__':
    main()
