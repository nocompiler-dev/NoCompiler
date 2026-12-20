// Included only in the experimental AArch64 OpenCV translation unit.
// Byte-state recurrence for 3WAY: q=floor((C-P2)/16), P1'=13, P2'=50.
// For grayscale cap=31, block=5: raw unary <=25*(62+63)=3125,
// q<=195 and normalized state <=245. Saturating neighbor/cap addition
// preserves the minimum because the unshifted previous lane is <=245.
struct BytePath {
    uint8x16_t previous = vdupq_n_u8(255);
    uint8x16_t current;
    uint8x16_t minimum, cap, nextMinimum = vdupq_n_u8(255);
    const uchar* input;
    int count;

    BytePath(const uchar* p, int d, uchar m)
        : current(vld1q_u8(p)), minimum(vdupq_n_u8(m)),
          cap(vqaddq_u8(minimum, vdupq_n_u8(50))), input(p), count(d) {}

    uint8x16_t step(int offset, uint8x16_t unary) {
        auto next = offset+16 < count ? vld1q_u8(input+offset+16) : vdupq_n_u8(255);
        auto neighbors = vminq_u8(vextq_u8(previous,current,15), vextq_u8(current,next,1));
        auto best = vminq_u8(vminq_u8(current,cap), vqaddq_u8(neighbors,vdupq_n_u8(13)));
        auto result = vaddq_u8(unary,vsubq_u8(best,minimum));
        nextMinimum = vminq_u8(nextMinimum,result);
        previous = current;
        current = next;
        return result;
    }
    uchar minCost() const { return vminvq_u8(nextMinimum); }
};

struct ByteAggregation {
    // Extra left pixel is the zero initial path for every scanline.
    std::vector<uchar> left, top, unary, right, topMin;
    int d;
    explicit ByteAggregation(int width, int disparities)
        : left((width+1)*disparities), top(left.size()), unary(width*disparities),
          right(disparities), topMin(width+1), d(disparities) {}

    uchar forward(const CostType* raw, int x, uchar leftMin) {
        uchar* l = left.data()+x*d;
        uchar* t = top.data()+x*d;
        uchar* q = unary.data()+(x-1)*d;
        BytePath lp(l-d,d,leftMin), tp(t,d,topMin[x]);
        auto bias = vdupq_n_s16(800);
        for (int i=0; i<d; i+=16) {
            // Fuse conversion with forward aggregation; retain bytes for right scan.
            auto a = vshrq_n_s16(vsubq_s16(vld1q_s16(raw+i),bias),4);
            auto b = vshrq_n_s16(vsubq_s16(vld1q_s16(raw+i+8),bias),4);
            auto c = vcombine_u8(vqmovun_s16(a),vqmovun_s16(b));
            vst1q_u8(q+i,c);
            vst1q_u8(l+i,lp.step(i,c));
            vst1q_u8(t+i,tp.step(i,c));
        }
        topMin[x] = tp.minCost();
        return lp.minCost();
    }

    void beginRight() { std::fill(right.begin(),right.end(),0); }

    uchar backward(CostType* sum, int x, uchar rightMin, short& best, CostType& minCost) {
        const uchar* l = left.data()+x*d;
        const uchar* t = top.data()+x*d;
        const uchar* q = unary.data()+(x-1)*d;
        BytePath rp(right.data(),d,rightMin);
        auto mins = vdupq_n_s16(SHRT_MAX);
        auto positions = vdupq_n_s16(0);
        for (int i=0; i<d; i+=16) {
            auto r = rp.step(i,vld1q_u8(q+i));
            vst1q_u8(right.data()+i,r);
            auto lt = vld1q_u8(l+i), tt = vld1q_u8(t+i);
            auto low = vaddw_u8(vaddl_u8(vget_low_u8(lt),vget_low_u8(tt)),vget_low_u8(r));
            auto high = vaddw_u8(vaddl_u8(vget_high_u8(lt),vget_high_u8(tt)),vget_high_u8(r));
            // Keep original cost scale for uniqueness and pseudo-LRC collision tests.
            auto a = vreinterpretq_s16_u16(vshlq_n_u16(low,4));
            auto b = vreinterpretq_s16_u16(vshlq_n_u16(high,4));
            vst1q_s16(sum+i,a); vst1q_s16(sum+i+8,b);
            // Same lane-local last-tie and cross-lane first-min rule as OpenCV.
            mins = vminq_s16(mins,a);
            positions = vbslq_s16(vceqq_s16(mins,a),vdupq_n_s16(i),positions);
            mins = vminq_s16(mins,b);
            positions = vbslq_s16(vceqq_s16(mins,b),vdupq_n_s16(i+8),positions);
        }
        min_pos(v_int16(mins),v_int16(positions),minCost,best);
        return rp.minCost();
    }
};
