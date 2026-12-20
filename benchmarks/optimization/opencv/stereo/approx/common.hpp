#pragma once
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
#include "../loaded_calib3d.hpp"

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


// Per-frame checks run after the measured phases. The exact fallback and
// OpenCV missing-value convention are checked separately from the admitted
// FP32 tolerance. NaN payloads are not part of the numerical contract.
struct ProjectionCheck {
    size_t finiteErrors=0, exactErrors=0, invalidErrors=0, nonfiniteErrors=0, fallbackErrors=0, blockErrors=0;
    size_t expectedFallback=0;
    double maxFiniteError=0;
    bool ok() const {
        return !(finiteErrors || exactErrors || invalidErrors || nonfiniteErrors || fallbackErrors || blockErrors);
    }
};

static bool equalCoordinate(float a, float b) {
    return (a==b && (a!=0.f || std::signbit(a)==std::signbit(b))) || (std::isnan(a) && std::isnan(b));
}

static ProjectionCheck checkProjection(const cv::Mat& disp, const cv::Mat& reference,
        const cv::Mat& exact, const cv::Mat& approx, const cv::Mat* block=nullptr) {
    CV_Assert(disp.type()==CV_16S && reference.type()==CV_32FC3 && exact.type()==CV_32FC3 && approx.type()==CV_32FC3);
    CV_Assert(reference.size()==disp.size() && exact.size()==disp.size() && approx.size()==disp.size());
    if (block) CV_Assert(block->type()==CV_32FC3 && block->size()==disp.size());
    ProjectionCheck result;
    double minimum;
    cv::minMaxLoc(disp,&minimum,nullptr);
    for (int y=0;y<disp.rows;++y) {
        const short* d=disp.ptr<short>(y);
        const auto* ref=reference.ptr<cv::Vec3f>(y);
        const auto* wide=exact.ptr<cv::Vec3f>(y);
        const auto* fast=approx.ptr<cv::Vec3f>(y);
        const auto* checked=block ? block->ptr<cv::Vec3f>(y) : nullptr;
        for (int x=0;x<disp.cols;++x) {
            const bool missing=d[x]==minimum;
            const bool admitted=d[x]>=16 && d[x]<=4096 && !missing;
            result.expectedFallback+=!admitted;
            // A valid point may have Z=10000 only in a different Q contract;
            // this canonical fixed-point Q has no nonmissing point at that Z.
            if ((ref[x][2]==10000.f)!=missing || (wide[x][2]==10000.f)!=missing ||
                (fast[x][2]==10000.f)!=missing || (checked && (checked[x][2]==10000.f)!=missing))
                ++result.invalidErrors;
            for (int k=0;k<3;++k) {
                const float a=ref[x][k], b=wide[x][k], c=fast[x][k];
                if (!equalCoordinate(a,b)) ++result.exactErrors;
                if (!std::isfinite(a) || !std::isfinite(c)) {
                    if (!equalCoordinate(a,c) || (admitted && (!std::isfinite(a) || !std::isfinite(c))))
                        ++result.nonfiniteErrors;
                } else {
                    const double delta=std::abs(double(a)-double(c));
                    result.maxFiniteError=std::max(result.maxFiniteError,delta);
                    if (admitted && delta>0.0001) ++result.finiteErrors;
                }
                if (!admitted && !equalCoordinate(a,c)) ++result.fallbackErrors;
                if (checked && !equalCoordinate(c,checked[x][k])) ++result.blockErrors;
            }
        }
    }
    return result;
}

static bool reportProjectionCheck(const ProjectionCheck& result, int frame,
        size_t exactFallback, size_t approxFallback, size_t blockFallback) {
    const bool counts=exactFallback==result.expectedFallback && approxFallback==result.expectedFallback && blockFallback==result.expectedFallback;
    std::fprintf(stderr,
        "projection-check,frame=%d,admitted-errors=%zu,exact-errors=%zu,invalid-errors=%zu,nonfinite-errors=%zu,fallback-errors=%zu,block-errors=%zu,expected-fallback=%zu,count-match=%d,max-finite-error=%.9g\n",
        frame,result.finiteErrors,result.exactErrors,result.invalidErrors,result.nonfiniteErrors,
        result.fallbackErrors,result.blockErrors,result.expectedFallback,int(counts),result.maxFiniteError);
    return counts && result.ok();
}
