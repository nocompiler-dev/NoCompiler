#include "../approx/common.hpp"
#include <cstdint>

// FNV-1a over the actual output bytes, outside elapsed phases.
static uint64_t digest(const cv::Mat& m) {
    uint64_t hash=14695981039346656037ULL;
    for (int row=0;row<m.rows;++row) {
        const uchar* p=m.ptr(row);
        for (size_t i=0;i<m.cols*m.elemSize();++i) hash=(hash^p[i])*1099511628211ULL;
    }
    return hash;
}

int main(int argc,char** argv) {
    if (!reportCalib3d()) return 2;
    if (argc!=9 && argc!=11) {
        std::fprintf(stderr,"usage: pipeline W H D THREADS SEED shift|slant|raw sgbm|bm cv|f64|f32 [left.raw right.raw]\n");
        return 2;
    }
    int w=std::atoi(argv[1]),h=std::atoi(argv[2]),d=std::atoi(argv[3]);
    int threads=std::atoi(argv[4]);
    unsigned seed=std::strtoul(argv[5],nullptr,10);
    std::string scene=argv[6],algorithm=argv[7],projection=argv[8];
    if(w<=d || h<1 || w>2592 || h>1944 || (d!=64 && d!=128 && d!=256) || threads<1) return 2;
    cv::setNumThreads(threads);
    cv::Mat left(h,w,CV_8UC1),right(h,w,CV_8UC1);
    if(scene=="raw" && argc==11) {left=readRaw(argv[9],w,h);right=readRaw(argv[10],w,h);}
    else if(scene=="shift" || scene=="slant") makePair(left,right,d,seed,scene);
    else return 2;
    cv::Ptr<cv::StereoMatcher> matcher;
    if(algorithm=="sgbm") matcher=cv::StereoSGBM::create(0,d,5,200,800,1,31,10,0,0,cv::StereoSGBM::MODE_SGBM_3WAY);
    else if(algorithm=="bm") matcher=cv::StereoBM::create(d,9);
    else return 2;
    if(projection!="cv" && projection!="f64" && projection!="f32") return 2;
    cv::Mat disp,fd,cloud,reference,exactCloud;
    cv::Mat Q=(cv::Mat_<double>(4,4)<<1,0,0,-w/2.,0,1,0,-h/2.,0,0,0,1000,0,0,10,0);
    int warmups=1;
    if(const char* env=std::getenv("NC_STEREO_WARMUPS")) warmups=std::atoi(env);
    for(int i=-warmups;i<=0;++i) {
        auto start=Clock::now(); matcher->compute(left,right,disp); auto match=Clock::now();
        size_t fallback=0;
        if(projection=="f32" || projection=="f64") fallback=projectCanonical(disp,cloud,projection=="f32"?1:0);
        else {disp.convertTo(fd,CV_32F,1./16);cv::reprojectImageTo3D(fd,cloud,Q,true);}
        auto finish=Clock::now();
        // Evaluate all projection correctness frames after timing, including warmup.
        if (projection!="cv") {
            disp.convertTo(fd,CV_32F,1./16);
            cv::reprojectImageTo3D(fd,reference,Q,true);
            size_t exactFallback=fallback;
            if (projection=="f64") exactCloud=cloud;
            else exactFallback=projectCanonical(disp,exactCloud,0);
            auto check=checkProjection(disp,reference,exactCloud,cloud);
            if (!reportProjectionCheck(check,i,exactFallback,fallback,fallback)) return 4;
        }
        if(i==0) {
            std::printf("%.3f,%.3f,%.3f,%zu,%016llx,%016llx\n",ms(start,match),ms(match,finish),ms(start,finish),fallback,
                        static_cast<unsigned long long>(digest(disp)),static_cast<unsigned long long>(digest(cloud)));
        }
    }
    if(const char* prefix=std::getenv("STEREO_APPROX_DUMP")) {
        for(auto item : {std::make_pair("disp",disp),std::make_pair("xyz",cloud)}) {
            std::ofstream stream(std::string(prefix)+"."+item.first,std::ios::binary);
            for(int row=0;row<item.second.rows;++row)
                stream.write(reinterpret_cast<const char*>(item.second.ptr(row)),item.second.cols*item.second.elemSize());
            if(!stream) return 3;
        }
    }
}
