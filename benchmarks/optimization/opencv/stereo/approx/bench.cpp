#include "common.hpp"

struct Error {
    std::vector<double> differences;
    size_t nonfinite=0, changedNonfinite=0;
    double maxRelative=0, sum=0;
    void add(float ref, float val) {
        if (!std::isfinite(ref) || !std::isfinite(val)) {
            ++nonfinite;
            if (!(std::isnan(ref)&&std::isnan(val)) && ref!=val) ++changedNonfinite;
            return;
        }
        double delta=std::abs(double(ref)-double(val));
        differences.push_back(delta);
        sum+=delta;
        if (ref!=0) maxRelative=std::max(maxRelative,delta/std::abs(double(ref)));
    }
    void print() {
        std::sort(differences.begin(),differences.end());
        double p99=differences.empty()?0:differences[static_cast<size_t>(.99*(differences.size()-1))];
        double max=differences.empty()?0:differences.back();
        std::printf(",%.9g,%.9g,%.9g,%.9g,%zu,%zu",differences.empty()?0:sum/differences.size(),
                    p99,max,maxRelative,nonfinite,changedNonfinite);
    }
};

int main(int argc,char** argv) {
    if (!reportCalib3d()) return 2;
    if (argc!=8 && argc!=10) {
        std::fprintf(stderr,"usage: bench width height D threads reps seed shift|slant|raw [left.raw right.raw]\n");
        return 2;
    }
    int width=std::atoi(argv[1]),height=std::atoi(argv[2]), D=std::atoi(argv[3]);
    int threads=std::atoi(argv[4]), reps=std::atoi(argv[5]);
    unsigned seed=std::strtoul(argv[6],nullptr,10);
    std::string scene=argv[7];
    if(width<=D || height<1 || width>2592 || height>1944 || D<16 || D>256 || D%16 || reps<1) return 2;
    cv::setNumThreads(threads);
    cv::Mat left(height,width,CV_8UC1),right(left.size(),left.type());
    if(scene=="raw" && argc==10) { left=readRaw(argv[8],width,height); right=readRaw(argv[9],width,height); }
    else if (scene=="shift" || scene=="slant") makePair(left,right,D,seed,scene);
    else return 2;
    auto matcher=cv::StereoSGBM::create(0,D,5,200,800,1,31,10,0,0,cv::StereoSGBM::MODE_SGBM_3WAY);
    cv::Mat disp,fd,cvCloud,exactCloud,approxCloud,blockCloud,firstDisp,firstCloud;
    bool proofBlock=std::getenv("STEREO_PROOF_BLOCK")!=nullptr;
    cv::Mat Q=(cv::Mat_<double>(4,4)<<1,0,0,-width/2.,0,1,0,-height/2.,0,0,0,1000,0,0,10,0);
    for (int i=-1;i<reps;++i) {
        auto a=Clock::now(); matcher->compute(left,right,disp); auto b=Clock::now();
        disp.convertTo(fd,CV_32F,1./16);
        cv::reprojectImageTo3D(fd,cvCloud,Q,true); auto c=Clock::now();
        size_t exactFallback=projectCanonical(disp,exactCloud,false); auto e=Clock::now();
        size_t approxFallback=projectCanonical(disp,approxCloud,true); auto f=Clock::now();
        size_t blockFallback=proofBlock ? projectCanonical(disp,blockCloud,2) : approxFallback;
        auto g=Clock::now();
        auto check=checkProjection(disp,cvCloud,exactCloud,approxCloud,proofBlock?&blockCloud:nullptr);
        if (!reportProjectionCheck(check,i,exactFallback,approxFallback,blockFallback)) return 4;
        // A comparison dump represents every frame only if the input/output
        // is actually repeatable. Check reference bytes outside timing.
        if (i==-1) {firstDisp=disp.clone();firstCloud=cvCloud.clone();}
        else {
            for (int y=0;y<disp.rows;++y) {
                if (std::memcmp(firstDisp.ptr(y),disp.ptr(y),disp.cols*disp.elemSize()) ||
                    std::memcmp(firstCloud.ptr(y),cvCloud.ptr(y),cvCloud.cols*cvCloud.elemSize())) {
                    std::fprintf(stderr,"reference output differs from warmup on frame %d\n",i);
                    return 5;
                }
            }
        }
        if (i>=0) {
            std::printf("%s,%d,%d,%d,%d,%d,%u,%d,%.3f,%.3f,%.3f,%.3f,%zu,%.3f\n",
                scene.c_str(),width,height,D,threads,reps,seed,i,ms(a,b),ms(b,c),ms(c,e),ms(e,f),approxFallback,proofBlock?ms(f,g):0.0);
            std::fflush(stdout);
        }
    }
    // Summary distribution for the final measured frame. Every warmup/measured
    // frame was individually checked after its timing endpoints.
    Error xyz,z,exactCheck;
    if(proofBlock) {
        size_t mismatches=0;
        for (int y=0;y<height;++y) for(int x=0;x<width;++x) for(int k=0;k<3;++k) {
            float a=approxCloud.at<cv::Vec3f>(y,x)[k], b=blockCloud.at<cv::Vec3f>(y,x)[k];
            if(a!=b && !(std::isnan(a)&&std::isnan(b))) ++mismatches;
        }
        std::printf("block-mismatches,%zu\n",mismatches);
        if(mismatches) return 5;
    }
    size_t invalid=0;
    double minD;cv::minMaxLoc(disp,&minD,nullptr);
    for (int y=0;y<height;++y) for(int x=0;x<width;++x) {
        auto a=cvCloud.at<cv::Vec3f>(y,x),b=approxCloud.at<cv::Vec3f>(y,x),c=exactCloud.at<cv::Vec3f>(y,x);
        if(disp.at<short>(y,x)==minD) ++invalid;
        for(int k=0;k<3;++k) { xyz.add(a[k],b[k]); exactCheck.add(a[k],c[k]); }
        z.add(a[2],b[2]);
    }
    // Metrics printed on stdout after timing rows to simplify CSV collection.
    std::printf("error,%s,%d,%d,%d,%zu",scene.c_str(),width,height,D,invalid);
    xyz.print(); z.print(); exactCheck.print(); std::printf("\n");
    if (const char* prefix=std::getenv("STEREO_APPROX_DUMP")) {
        for(auto item : {std::make_pair("disp",disp),std::make_pair("xyz",cvCloud)}) {
            std::ofstream stream(std::string(prefix)+"."+item.first,std::ios::binary);
            for(int row=0;row<item.second.rows;++row)
                stream.write(reinterpret_cast<const char*>(item.second.ptr(row)),item.second.cols*item.second.elemSize());
            if (!stream) return 3;
        }
    }
    return xyz.changedNonfinite || exactCheck.changedNonfinite ? 4 : 0;
}
