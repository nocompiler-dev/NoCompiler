// Small adversarial/parameter differential cases. Output hashes omit timing.
#include "../approx/common.hpp"
#include <cstdint>

static uint64_t digest(const cv::Mat& m) {
    uint64_t hash=14695981039346656037ULL;
    for(int y=0;y<m.rows;++y) for(size_t i=0;i<m.cols*m.elemSize();++i)
        hash=(hash^m.ptr(y)[i])*1099511628211ULL;
    return hash;
}
struct Case {
    const char* name;
    int d,block,p1,p2,cap,speckle,mode,channels,minD;
    const char* scene;
    int uniqueness=10;
};
int main() {
    if (!reportCalib3d()) return 2;
    const Case cases[] = {
        {"white_black",64,5,200,800,31,0,2,1,0,"extreme"},
        {"checkerboard",128,5,200,800,31,0,2,1,0,"checker"},
        {"random",256,5,200,800,31,0,2,1,0,"random"},
        {"wrong_p1",64,5,192,800,31,0,2,1,0,"random"},
        {"wrong_p2",64,5,200,808,31,0,2,1,0,"random"},
        {"wrong_block",64,7,200,800,31,0,2,1,0,"random"},
        {"wrong_cap",64,5,200,800,63,0,2,1,0,"random"},
        {"speckle",64,5,200,800,31,20,2,1,0,"random"},
        {"sgbm",64,5,200,800,31,0,0,1,0,"random"},
        {"hh4",64,5,200,800,31,0,3,1,0,"random"},
        {"color",64,5,200,800,31,0,2,3,0,"random"},
        {"min_disparity",64,5,200,800,31,0,2,1,-8,"random"},
        {"other_D",80,5,200,800,31,0,2,1,0,"random"},
        {"high_uniqueness",64,5,200,800,31,0,2,1,0,"random",65},
    };
    cv::setNumThreads(4);
    for(const Case& c: cases) {
        cv::Mat l(91,321,CV_8UC(c.channels)),r(l.size(),l.type());
        cv::RNG rng(123);rng.fill(l,cv::RNG::UNIFORM,0,256);rng.fill(r,cv::RNG::UNIFORM,0,256);
        if(std::string(c.scene)=="extreme") {l.setTo(cv::Scalar::all(255));r.setTo(cv::Scalar::all(0));}
        if(std::string(c.scene)=="checker") {
            for(int x=0;x<l.cols;++x) {l.col(x).setTo(cv::Scalar::all(x%2?255:0));r.col(x).setTo(cv::Scalar::all(x%3?0:255));}
        }
        auto matcher=cv::StereoSGBM::create(c.minD,c.d,c.block,c.p1,c.p2,1,c.cap,c.uniqueness,c.speckle,1,c.mode);
        cv::Mat disparity;matcher->compute(l,r,disparity);
        std::printf("%s,%016llx\n",c.name,static_cast<unsigned long long>(digest(disparity)));
        std::fflush(stdout);
    }
}
