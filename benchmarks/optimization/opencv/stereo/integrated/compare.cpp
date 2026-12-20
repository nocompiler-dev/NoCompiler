// Native offline comparison of little-endian disparity/XYZ dumps.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

template<class T> static std::vector<T> read(const std::string& path,size_t count) {
    std::vector<T> data(count);
    std::ifstream stream(path,std::ios::binary);
    stream.read(reinterpret_cast<char*>(data.data()),count*sizeof(T));
    if(!stream || stream.peek()!=EOF) throw std::runtime_error("bad dump size: "+path);
    return data;
}

struct Stats {
    std::vector<double> values;
    double sum=0,maximum=0;
    void add(double value) {values.push_back(value);sum+=value;maximum=std::max(maximum,value);}
    void print() {
        if(values.empty()) {std::printf(",0,nan,nan,nan");return;}
        size_t index=(99*values.size()+99)/100-1;
        std::nth_element(values.begin(),values.begin()+index,values.end());
        std::printf(",%zu,%.10g,%.10g,%.10g",values.size(),sum/values.size(),values[index],maximum);
    }
};
static int classification(float value) {
    if(std::isnan(value)) return 1;
    if(std::isinf(value)) return value>0 ? 2 : 3;
    return 0;
}

int main(int argc,char** argv) {
    if(argc!=7) {std::fprintf(stderr,"usage: compare baseline_prefix candidate_prefix W H D shift|slant|raw\n");return 2;}
    std::string baseline=argv[1],candidate=argv[2],scene=argv[6];
    int w=std::atoi(argv[3]),h=std::atoi(argv[4]),d=std::atoi(argv[5]);
    size_t n=size_t(w)*h;
    auto da=read<int16_t>(baseline+".disp",n),db=read<int16_t>(candidate+".disp",n);
    auto xa=read<float>(baseline+".xyz",3*n),xb=read<float>(candidate+".xyz",3*n);
    size_t validA=0,validB=0,invalidMismatch=0,changed=0,nonfiniteMismatch=0,interior=0,gtValidA=0,gtValidB=0,badA=0,badB=0;
    size_t invalidated=0,newlyValid=0,bad1Disparity=0;
    Stats disparity, xyz, z, allFinite, truthA, truthB, depth1, depth10, depth50;
    for(size_t i=0;i<n;++i) {
        bool va=da[i]!=-16,vb=db[i]!=-16;
        validA+=va;validB+=vb;invalidMismatch+=va!=vb;changed+=da[i]!=db[i];
        invalidated+=va&&!vb;newlyValid+=!va&&vb;
        if(va && vb) {
            double delta=std::abs(int(da[i])-int(db[i]))/16.0;
            disparity.add(delta);bad1Disparity+=delta>1;
        }
        for(int k=0;k<3;++k) {
            float a=xa[3*i+k],b=xb[3*i+k];
            int ca=classification(a),cb=classification(b);
            nonfiniteMismatch+=ca!=cb;
            if(ca==0 && cb==0) {
                double delta=std::abs(double(a)-double(b));
                allFinite.add(delta);
                if(va && vb) {
                    xyz.add(delta);
                    if(k==2) {
                        z.add(delta);
                        int minimum=std::min(da[i],db[i]);
                        if(minimum>=16) depth1.add(delta);
                        if(minimum>=160) depth10.add(delta);
                        if(minimum>=800) depth50.add(delta);
                    }
                }
            }
        }
        int x=i%w,y=i/w;
        if(scene!="raw" && x>=d+4 && x<w-4 && y>=4 && y<h-4) {
            double expected=scene=="slant" ? 1+(d-2)*y/h : d/3;
            ++interior;
            if(va) {++gtValidA;double e=std::abs(da[i]/16.0-expected);truthA.add(e);badA+=e>1;}
            if(vb) {++gtValidB;double e=std::abs(db[i]/16.0-expected);truthB.add(e);badB+=e>1;}
        }
    }
    std::printf("%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu",n,validA,validB,invalidMismatch,changed,nonfiniteMismatch,interior,gtValidA,gtValidB,badA,badB);
    std::printf(",%zu,%zu,%zu",invalidated,newlyValid,bad1Disparity);
    disparity.print();xyz.print();z.print();allFinite.print();truthA.print();truthB.print();
    depth1.print();depth10.print();depth50.print();std::puts("");
}
