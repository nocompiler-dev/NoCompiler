#include <opencv2/calib3d.hpp>
#include <opencv2/core.hpp>
#include <opencv2/imgproc.hpp>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <csignal>
#include <sys/time.h>
#include <ucontext.h>
#include <dlfcn.h>
#include <map>
#include "loaded_calib3d.hpp"

using Clock = std::chrono::steady_clock;
static double ms(Clock::time_point a, Clock::time_point b) {
    return std::chrono::duration<double, std::milli>(b-a).count();
}
static uint64_t hash(const cv::Mat& m) {
    uint64_t h = 14695981039346656037ULL;
    for (int r=0; r<m.rows; ++r)
        for (size_t i=0; i<m.cols*m.elemSize(); ++i)
            h = (h ^ m.ptr<unsigned char>(r)[i])*1099511628211ULL;
    return h;
}
static volatile sig_atomic_t sampleCount = 0;
static uintptr_t samples[100000];
static void samplePC(int, siginfo_t*, void* context) {
    auto* uc = static_cast<ucontext_t*>(context);
#if defined(__x86_64__)
    uintptr_t pc = uc->uc_mcontext.gregs[REG_RIP];
#elif defined(__aarch64__)
    uintptr_t pc = uc->uc_mcontext.pc;
#else
    uintptr_t pc = 0;
#endif
    if (sampleCount < 100000) samples[sampleCount++] = pc;
}
static void sampleTimer(bool on) {
    itimerval timer{};
    if (on) timer.it_interval.tv_usec = timer.it_value.tv_usec = 1000;
    if (setitimer(ITIMER_PROF,&timer,nullptr)) std::abort();
}
static void printSamples() {
    std::map<uintptr_t,int> histogram;
    for (int i=0;i<sampleCount;++i) ++histogram[samples[i]];
    for (auto item : histogram) {
        Dl_info info{};
        if (dladdr(reinterpret_cast<void*>(item.first),&info))
            std::fprintf(stderr,"%s,%llx,%d\n",info.dli_fname,
                (unsigned long long)(item.first-reinterpret_cast<uintptr_t>(info.dli_fbase)),item.second);
    }
}

int main(int argc, char** argv) {
    if (!reportCalib3d()) return 2;
    if (argc != 10) {
        std::fprintf(stderr,"usage: bench width height D mode threads reps channels seed output-prefix\n");
        return 2;
    }
    int w=std::atoi(argv[1]), h=std::atoi(argv[2]), d=std::atoi(argv[3]);
    int mode=std::atoi(argv[4]), threads=std::atoi(argv[5]), reps=std::atoi(argv[6]);
    int cn=std::atoi(argv[7]); unsigned seed=std::strtoul(argv[8],nullptr,10);
    if (w<=d || h<=0 || d<=0 || d%16 || mode<0 || mode>4 ||
        threads<=0 || reps<=0 || (cn!=1 && cn!=3) || (mode==4 && cn!=1))
        return 2;
    cv::setNumThreads(threads);
    bool profiling = std::getenv("STEREO_PROFILE") != nullptr;
    if (profiling) {
        if (threads != 1) return 2;
        struct sigaction sa{};
        sa.sa_sigaction = samplePC;
        sa.sa_flags = SA_SIGINFO;
        sigemptyset(&sa.sa_mask);
        if (sigaction(SIGPROF,&sa,nullptr)) return 3;
    }
    int pad = std::getenv("STEREO_PAD") ? 13 : 0;
    cv::Mat leftStorage(h,w+pad,CV_MAKETYPE(CV_8U,cn));
    cv::Mat rightStorage(leftStorage.size(),leftStorage.type());
    cv::Mat left=leftStorage.colRange(0,w), right=rightStorage.colRange(0,w);
    cv::RNG rng(seed);
    rng.fill(left,cv::RNG::UNIFORM,0,256);
    rng.fill(right,cv::RNG::UNIFORM,0,256);
    // Textured rectified pair with a known horizontal displacement and occluded border.
    int shift=d/3;
    left.colRange(shift,w).copyTo(right.colRange(0,w-shift));
    std::string scene = std::getenv("STEREO_SCENE") ? std::getenv("STEREO_SCENE") : "shift";
    if (scene=="constant") {
        left.setTo(cv::Scalar::all(0));
        right.setTo(cv::Scalar::all(255));
    } else if (scene=="noise") {
        rng.fill(right,cv::RNG::UNIFORM,0,256);
    } else if (scene=="stripes") {
        for(int x=0;x<w;++x) {
            left.col(x).setTo(cv::Scalar::all((x%4<2)?255:0));
            right.col(x).setTo(cv::Scalar::all((x%4<2)?0:255));
        }
    } else if (scene!="shift") return 2;
    cv::Ptr<cv::StereoMatcher> matcher;
    if (mode==4) {
        const char* blockEnv = std::getenv("STEREO_BM_BLOCK");
        const char* capEnv = std::getenv("STEREO_BM_CAP");
        int block = blockEnv ? std::atoi(blockEnv) : 9;
        auto bm = cv::StereoBM::create(d,block);
        if (capEnv) bm->setPreFilterCap(std::atoi(capEnv));
        matcher = bm;
    } else matcher=cv::StereoSGBM::create(0,d,5,8*cn*25,32*cn*25,1,31,10,0,0,mode);
    cv::Mat disp, floatDisp, cloud;
    cv::Mat Q=(cv::Mat_<double>(4,4)<<1,0,0,-w/2.,0,1,0,-h/2.,0,0,0,1000,0,0,10,0);
    for(int i=-1;i<reps;++i) {
        auto a=Clock::now();
        if (profiling && i>=0) sampleTimer(true);
        matcher->compute(left,right,disp);
        if (profiling && i>=0) sampleTimer(false);
        auto b=Clock::now();
        disp.convertTo(floatDisp,CV_32F,1./16);
        cv::reprojectImageTo3D(floatDisp,cloud,Q,true);
        auto c=Clock::now();
        if(i>=0) {
            std::printf("%d,%d,%d,%d,%d,%d,%u,%d,%.3f,%.3f,%.3f,%016llx,%016llx\n",
                        w,h,d,mode,threads,cn,seed,i,ms(a,b),ms(b,c),ms(a,c),
                        (unsigned long long)hash(disp),(unsigned long long)hash(cloud));
            std::fflush(stdout);
        }
    }
    if (profiling) printSamples();
    if(std::string(argv[9])!="-") {
        for(auto item : {std::make_pair("disp",disp),std::make_pair("xyz",cloud)}) {
            std::ofstream out(std::string(argv[9])+"."+item.first,std::ios::binary);
            for(int r=0;r<item.second.rows;++r)
                out.write(reinterpret_cast<const char*>(item.second.ptr(r)),item.second.cols*item.second.elemSize());
            if(!out) return 3;
        }
    }
}
