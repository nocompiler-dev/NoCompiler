#include "common.hpp"

// Direct negative controls for the same streaming validator used by every
// measured correctness frame, including invalid, nonfinite and exact fallback.
int main() {
    cv::Mat disp=(cv::Mat_<short>(1,5)<<-16,0,16,160,4097);
    cv::Mat Q=(cv::Mat_<double>(4,4)<<1,0,0,-2.5,0,1,0,-0.5,0,0,0,1000,0,0,10,0);
    cv::Mat fd,ref,exact,fast;
    disp.convertTo(fd,CV_32F,1./16);
    cv::reprojectImageTo3D(fd,ref,Q,true);
    size_t ec=projectCanonical(disp,exact,0),fc=projectCanonical(disp,fast,1);
    auto good=checkProjection(disp,ref,exact,fast);
    if(!reportProjectionCheck(good,0,ec,fc,fc)) return 1;
    auto bad=fast.clone();bad.at<cv::Vec3f>(0,3)[2]+=0.001f;
    if(!checkProjection(disp,ref,exact,bad).finiteErrors) return 2;
    bad=exact.clone();bad.at<cv::Vec3f>(0,3)[2]+=0.001f;
    if(!checkProjection(disp,ref,bad,fast).exactErrors) return 3;
    bad=fast.clone();bad.at<cv::Vec3f>(0,0)[2]=0;
    if(!checkProjection(disp,ref,exact,bad).invalidErrors) return 4;
    bad=fast.clone();bad.at<cv::Vec3f>(0,1)[2]=0;
    if(!checkProjection(disp,ref,exact,bad).nonfiniteErrors) return 5;
    bad=fast.clone();bad.at<cv::Vec3f>(0,4)[0]+=0.001f;
    if(!checkProjection(disp,ref,exact,bad).fallbackErrors) return 6;
    bad=fast.clone();bad.at<cv::Vec3f>(0,3)[0]+=0.001f;
    if(!checkProjection(disp,ref,exact,fast,&bad).blockErrors) return 7;
    if(reportProjectionCheck(good,1,ec,fc+1,fc)) return 8;
    std::puts("projection negative controls passed (finite, exact, invalid, nonfinite, fallback, block, count)");
}
