#include <opencv2/calib3d.hpp>
#include <opencv2/core.hpp>
#include <opencv2/imgproc.hpp>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <string>
#include <vector>

extern "C" void project_row64(const float*, const float*, float, float, float*, int);
extern "C" void project_row32(const float*, const float*, float, float, float*, int);
extern "C" void project4_approx(const float*, const float*,float*);
extern "C" float coordinate32(float,float);

using Clock = std::chrono::steady_clock;
static double ms(Clock::time_point a, Clock::time_point b) {
    return std::chrono::duration<double, std::milli>(b-a).count();
}

static cv::Mat readRaw(const char* path, int width, int height) {
    cv::Mat image(height,width,CV_8UC1);
    std::ifstream input(path,std::ios::binary);
    input.read(reinterpret_cast<char*>(image.data),image.total());
    if (!input || input.peek()!=EOF) throw std::runtime_error("wrong raw image size");
    return image;
}

static void makePair(cv::Mat& l, cv::Mat& r, int d, unsigned seed, const std::string& scene) {
    cv::RNG rng(seed);
    rng.fill(l,cv::RNG::UNIFORM,0,256);
    rng.fill(r,cv::RNG::UNIFORM,0,256);
    for (int y=0; y<l.rows; ++y) {
        int shift=scene=="slant" ? 1+(d-2)*y/l.rows : d/3;
        l.row(y).colRange(shift,l.cols).copyTo(r.row(y).colRange(0,l.cols-shift));
    }
}

// For the canonical benchmark Q only: numerator = (x-cx,y-cy,1000),
// denominator = 10*d. d is CV_16S /16, so 0.625*d16 is exact in f32.
static size_t projectCanonical(const cv::Mat& disp, cv::Mat& cloud, int mode) {
    CV_Assert(disp.type()==CV_16S && disp.cols<=2592 && disp.rows<=1944);
    cloud.create(disp.size(),CV_32FC3);
    std::vector<float> x(disp.cols), w(disp.cols);
    for (int i=0;i<disp.cols;++i) x[i]=i-disp.cols/2.f;
    double minimum;
    cv::minMaxLoc(disp,&minimum,nullptr);
    size_t fallback=0;
    for (int row=0; row<disp.rows;++row) {
        const short* d=disp.ptr<short>(row);
        float* out=cloud.ptr<float>(row);
        float y=row-disp.rows/2.f;
        // Supply only contract-admitted denominators to the vector kernel.
        for (int i=0;i<disp.cols;++i)
            w[i]=(d[i]>=16 && d[i]<=4096 && d[i]!=minimum) ? d[i]*0.625f : 10.f;
        if (mode==2) {
            // The actual four-lane ELF function independently checked by
            // NoCompiler. Three calls evaluate all XYZ coordinates.
            const float y4[4]={y,y,y,y},z4[4]={1000,1000,1000,1000};
            float ox[4],oy[4],oz[4];
            int i=0;
            for(;i+4<=disp.cols;i+=4) {
                project4_approx(x.data()+i,w.data()+i,ox);
                project4_approx(y4,w.data()+i,oy);
                project4_approx(z4,w.data()+i,oz);
                for(int j=0;j<4;++j) {
                    out[3*(i+j)]=ox[j];out[3*(i+j)+1]=oy[j];out[3*(i+j)+2]=oz[j];
                }
            }
            for(;i<disp.cols;++i) {
                out[3*i]=coordinate32(x[i],w[i]);
                out[3*i+1]=coordinate32(y,w[i]);
                out[3*i+2]=coordinate32(1000,w[i]);
            }
        } else {
            auto kernel=mode==1 ? project_row32 : project_row64;
            kernel(x.data(),w.data(),y,1000.f,out,disp.cols);
        }
        for (int i=0;i<disp.cols;++i) {
            if (d[i]>=16 && d[i]<=4096 && d[i]!=minimum) continue;
            ++fallback;
            // Preserve original OpenCV formula including the missing-value Z
            // convention and NaN/Inf results for a zero denominator.
            double r=1.0/(static_cast<double>(d[i])*0.625);
            out[i*3]=static_cast<float>(x[i]*r);
            out[i*3+1]=static_cast<float>(y*r);
            out[i*3+2]=d[i]==minimum ? 10000.f : static_cast<float>(1000.*r);
        }
    }
    return fallback;
}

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
    cv::Mat disp,fd,cvCloud,exactCloud,approxCloud,blockCloud;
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
        if (exactFallback!=approxFallback || blockFallback!=approxFallback) return 3;
        if (i>=0) {
            std::printf("%s,%d,%d,%d,%d,%d,%u,%d,%.3f,%.3f,%.3f,%.3f,%zu,%.3f\n",
                scene.c_str(),width,height,D,threads,reps,seed,i,ms(a,b),ms(b,c),ms(c,e),ms(e,f),approxFallback,proofBlock?ms(f,g):0.0);
            std::fflush(stdout);
        }
    }
    // Full-frame error metrics, only final measured disparity. Per-component
    // errors for OpenCV vs optimized; fallback mask is common to both variants.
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
