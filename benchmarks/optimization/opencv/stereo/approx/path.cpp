// A standalone normalized one-path SGM recurrence. This is a controlled
// approximation experiment, not OpenCV's complete matcher or cost volume.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <chrono>
#include <vector>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif

constexpr unsigned p1=200, p2=800, scale=8, costMax=1023;

template<class T, unsigned P1, unsigned P2>
static T scalarStep(const T* prev,const T* cost,T* out,int d,T minimum) {
    T nextMin=static_cast<T>(-1);
    for(int i=0;i<d;++i) {
        unsigned v=std::min({unsigned(prev[i]),unsigned(prev[i-1])+P1,
                             unsigned(prev[i+1])+P1,unsigned(minimum)+P2});
        T value=static_cast<T>(unsigned(cost[i])+v-minimum);
        out[i]=value;
        nextMin=std::min(nextMin,value);
    }
    return nextMin;
}
extern "C" __attribute__((noinline)) uint16_t path16(const uint16_t* __restrict prev,
        const uint16_t* __restrict cost,uint16_t* __restrict out,int d,uint16_t minimum) {
#if defined(__aarch64__)
    uint16x8_t mn=vdupq_n_u16(minimum), penalty=vdupq_n_u16(p1);
    uint16x8_t cap=vdupq_n_u16(minimum+p2), nextMin=vdupq_n_u16(65535);
    for(int i=0;i<d;i+=8) {
        auto best=vminq_u16(vld1q_u16(prev+i),cap);
        best=vminq_u16(best,vqaddq_u16(vld1q_u16(prev+i-1),penalty));
        best=vminq_u16(best,vqaddq_u16(vld1q_u16(prev+i+1),penalty));
        auto value=vaddq_u16(vld1q_u16(cost+i),vsubq_u16(best,mn));
        vst1q_u16(out+i,value);
        nextMin=vminq_u16(nextMin,value);
    }
    return vminvq_u16(nextMin);
#else
    return scalarStep<uint16_t,p1,p2>(prev,cost,out,d,minimum);
#endif
}
extern "C" __attribute__((noinline)) uint8_t path8(const uint8_t* __restrict prev,
        const uint8_t* __restrict cost,uint8_t* __restrict out,int d,uint8_t minimum) {
#if defined(__aarch64__)
    uint8x16_t mn=vdupq_n_u8(minimum), penalty=vdupq_n_u8(p1/scale);
    uint8x16_t cap=vqaddq_u8(mn,vdupq_n_u8(p2/scale)), nextMin=vdupq_n_u8(255);
    for(int i=0;i<d;i+=16) {
        auto best=vminq_u8(vld1q_u8(prev+i),cap);
        best=vminq_u8(best,vqaddq_u8(vld1q_u8(prev+i-1),penalty));
        best=vminq_u8(best,vqaddq_u8(vld1q_u8(prev+i+1),penalty));
        auto value=vaddq_u8(vld1q_u8(cost+i),vsubq_u8(best,mn));
        vst1q_u8(out+i,value);
        nextMin=vminq_u8(nextMin,value);
    }
    return vminvq_u8(nextMin);
#else
    return scalarStep<uint8_t,p1/scale,p2/scale>(prev,cost,out,d,minimum);
#endif
}
static_assert(costMax+p2<65535);
static_assert(costMax/scale+p2/scale<255);

using Clock=std::chrono::steady_clock;
template<class T,class Kernel>
static double scan(const std::vector<T>& costs,std::vector<T>& output,int width,int d,Kernel step) {
    std::vector<T> a(d+2,0),b(d+2,0);
    a.front()=b.front()=a.back()=b.back()=static_cast<T>(-1);
    T minimum=0;
    auto start=Clock::now();
    for(int x=0;x<width;++x) {
        minimum=step(a.data()+1,costs.data()+x*d,b.data()+1,d,minimum);
        // Store all costs for a separate winner audit, not included in matcher claims.
        std::copy_n(b.data()+1,d,output.data()+x*d);
        a.swap(b);
    }
    return std::chrono::duration<double,std::milli>(Clock::now()-start).count();
}
int main(int argc,char** argv) {
    if(argc!=4) { std::fprintf(stderr,"usage: path width height D\n");return 2; }
    int w=std::atoi(argv[1]), h=std::atoi(argv[2]), d=std::atoi(argv[3]);
    if(w<=d || h<1 || d<16 || d>256 || d%16) return 2;
    int width=w-d;
    std::vector<uint8_t> left(w),right(w);
    std::vector<uint16_t> c16(width*d),o16(width*d);
    std::vector<uint8_t> c8(width*d),o8(width*d);
    std::ofstream mask;
    std::vector<uint8_t> certificateMask(width);
    if (const char* path=std::getenv("PATH_CERT_MASK")) {
        mask.open(path,std::ios::binary);
        if (!mask) return 2;
    }
    uint32_t rng=123;
    auto randomByte=[&]() {rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return uint8_t(rng);};
    double t16=0,t8=0,quant=0;
    uint64_t pixels=0,changed=0,certified=0,wrongCert=0,ambiguous=0;
    uint64_t spanCertified=0,unaryCertified=0;
    std::vector<uint64_t> disparityHistogram(d,0);
    uint64_t absDisp=0,maxDisp=0,maxCost=0,violations=0;
    for(int y=0;y<h;++y) {
        for(int x=0;x<w;++x) {left[x]=randomByte();right[x]=randomByte();}
        int shift=1+(d-2)*y/h;
        std::copy_n(left.data()+shift,w-shift,right.data());
        for(int x=0;x<width;++x) for(int j=0;j<d;++j)
            c16[x*d+j]=4*std::abs(int(left[x+d])-int(right[x+d-j]));
        auto q0=Clock::now();
        for(size_t i=0;i<c16.size();++i) c8[i]=c16[i]/scale;
        quant+=std::chrono::duration<double,std::milli>(Clock::now()-q0).count();
        // Alternate timing order per row to reduce warm-cache bias.
        if(y%2) { t8+=scan(c8,o8,width,d,path8);t16+=scan(c16,o16,width,d,path16); }
        else { t16+=scan(c16,o16,width,d,path16);t8+=scan(c8,o8,width,d,path8); }
        unsigned span=0;
        for(int x=0;x<width;++x) {
            auto a=o16.data()+x*d;auto b=o8.data()+x*d;auto c=c16.data()+x*d;
            int ia=std::min_element(a,a+d)-a,ib=std::min_element(b,b+d)-b;
            unsigned diff=std::abs(ia-ib);absDisp+=diff;maxDisp=std::max(maxDisp,uint64_t(diff));
            changed+=ia!=ib;++pixels;
            ++disparityHistogram[diff];
            bool unarySafe=true, spanSafe=true;
            unsigned minResidual=scale-1, maxResidual=0;
            int correctedBest=scale*int(b[ib])+int(c[ib]%scale);
            for(int j=0;j<d;++j) {
                unsigned err=std::abs(int(a[j])-int(scale)*int(b[j]));
                maxCost=std::max(maxCost,uint64_t(err));violations+=err>p2+scale-1;
                // Certification from exact normalized range C <= L <= C+P2:
                // the chosen raw cost upper bound must be below every other's lower.
                if(j!=ib && unsigned(c[ib])+p2>=c[j]) unarySafe=false;
                unsigned residual=c[j]%scale;
                minResidual=std::min(minResidual,residual);
                maxResidual=std::max(maxResidual,residual);
                if(j!=ib && correctedBest+int(span)>=int(scale)*int(b[j])+int(residual))
                    spanSafe=false;
            }
            bool safe=unarySafe || spanSafe;
            unaryCertified+=unarySafe;spanCertified+=spanSafe;
            certified+=safe;wrongCert+=safe && ia!=ib;ambiguous+=!safe;
            certificateMask[x]=safe ? 255 : 0;
            span=std::min(span+maxResidual-minResidual,2*(p2+scale-1));
        }
        if (mask.is_open()) mask.write(reinterpret_cast<const char*>(certificateMask.data()),width);
    }
    if (mask.is_open() && !mask) return 2;
    uint64_t cumulative=0;size_t p99=0;
    for(;p99<disparityHistogram.size();++p99) {
        cumulative+=disparityHistogram[p99];
        if(cumulative*100>=pixels*99) break;
    }
    std::printf("%d,%d,%d,%.3f,%.3f,%.3f,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu,%zu\n",
                w,h,d,t16,t8,quant,(unsigned long long)pixels,(unsigned long long)changed,
                (unsigned long long)absDisp,(unsigned long long)maxDisp,(unsigned long long)maxCost,
                (unsigned long long)violations,(unsigned long long)certified,
                (unsigned long long)wrongCert,(unsigned long long)ambiguous,
                (unsigned long long)unaryCertified,(unsigned long long)spanCertified,p99);
    return violations || wrongCert ? 1 : 0;
}
