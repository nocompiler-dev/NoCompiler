// Opt-in canonical-Q projection kernels. The input contract is finite binary32,
// denominator in [10,2560], numerator in [-1296,1296], separate input/output arrays.
#include <cstddef>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif

extern "C" __attribute__((noinline)) float coordinate64(float n, float w) {
    return static_cast<float>(static_cast<double>(n) * (1.0 / static_cast<double>(w)));
}
extern "C" __attribute__((noinline)) float coordinate32(float n, float w) {
    return n * (1.0f / w);
}

// Four independent lanes. GCC/Clang auto-vectorize the fixed-size block.
// The same primitive is used by the full-frame projection benchmark.
extern "C" __attribute__((noinline)) void project4_exact(
        const float* __restrict n, const float* __restrict w, float* __restrict out) {
    for (int i = 0; i < 4; ++i)
        out[i] = static_cast<float>(static_cast<double>(n[i]) * (1.0 / static_cast<double>(w[i])));
}
extern "C" __attribute__((noinline)) void project4_approx(
        const float* __restrict n, const float* __restrict w, float* __restrict out) {
#if defined(__aarch64__)
    float32x4_t one;
    asm("fmov %s0, #1.0\n\tdup %0.4s, %0.s[0]" : "=w"(one));
    vst1q_f32(out, vmulq_f32(vld1q_f32(n), vdivq_f32(one,vld1q_f32(w))));
#else
    for (int i = 0; i < 4; ++i) out[i] = n[i] * (1.0f / w[i]);
#endif
}

// Structure-of-arrays inputs and interleaved XYZ output. W is precomputed
// from the exact fixed-point disparity; each numerator is exactly binary32.
extern "C" __attribute__((noinline)) void project_row64(
        const float* __restrict x, const float* __restrict w, float y, float z,
        float* __restrict xyz, int count) {
    for (int i = 0; i < count; ++i) {
        double r = 1.0 / static_cast<double>(w[i]);
        xyz[3*i] = static_cast<float>(x[i] * r);
        xyz[3*i+1] = static_cast<float>(y * r);
        xyz[3*i+2] = static_cast<float>(z * r);
    }
}
extern "C" __attribute__((noinline)) void project_row32(
        const float* __restrict x, const float* __restrict w, float y, float z,
        float* __restrict xyz, int count) {
    for (int i = 0; i < count; ++i) {
        float r = 1.0f / w[i];
        xyz[3*i] = x[i] * r;
        xyz[3*i+1] = y * r;
        xyz[3*i+2] = z * r;
    }
}

// Direct-division binary32 comparison used to isolate reciprocal sharing.
extern "C" __attribute__((noinline)) float coordinate_div32(float n, float w) {
    return n / w;
}
extern "C" __attribute__((noinline)) void project4_div32(
        const float* __restrict n, const float* __restrict w, float* __restrict out) {
    for (int i=0; i<4; ++i) out[i]=n[i]/w[i];
}
