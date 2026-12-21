// Reuse the benchmark's exact caller without changing the measured source.
#define main stereo_benchmark_main
#include "bench.cpp"
#undef main
#include <cstdint>
#include <cstring>

static uint32_t bits(float value) {
    uint32_t result;
    std::memcpy(&result, &value, sizeof(result));
    return result;
}

int main() {
#if defined(__aarch64__)
    uint64_t fpcr;
    asm volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr != 0) {
        std::fprintf(stderr, "unexpected FPCR: %016llx\n", static_cast<unsigned long long>(fpcr));
        return 2;
    }
#endif
    size_t mismatches = 0, samples = 0;
    for (int width : {1, 2, 3, 4, 5, 17, 256, 257, 2592}) {
        for (int height : {1, 2, 3, 257}) {
            cv::Mat disparity(height, width, CV_16S), converted, reference, fast;
            cv::Mat Q = (cv::Mat_<double>(4, 4) <<
                1, 0, 0, -width/2., 0, 1, 0, -height/2.,
                0, 0, 0, 1000, 0, 0, 10, 0);
            for (int scene = 0; scene < 6; ++scene) {
                for (int y = 0; y < height; ++y) {
                    for (int x = 0; x < width; ++x) {
                        int i = y*width+x;
                        // The large case enumerates every signed short. Other
                        // cases exercise all-invalid, zero and positive minima.
                        int value;
                        switch (scene) {
                        case 0: value = i%65536-32768; break;
                        case 1: value = i%4098-1; break;
                        case 2: value = -16; break;
                        case 3: value = 0; break;
                        case 4: value = i%4097; break;
                        default: value = 16+i%4081; break;
                        }
                        disparity.at<short>(y, x) = static_cast<short>(value);
                    }
                }
                disparity.convertTo(converted, CV_32F, 1./16);
                cv::reprojectImageTo3D(converted, reference, Q, true);
                projectCanonical(disparity, fast, 0);
                for (int y = 0; y < height; ++y) {
                    for (int x = 0; x < width; ++x) {
                        for (int c = 0; c < 3; ++c) {
                            uint32_t a = bits(reference.ptr<float>(y)[x*3+c]);
                            uint32_t b = bits(fast.ptr<float>(y)[x*3+c]);
                            ++samples;
                            if (a == b) continue;
                            if (mismatches < 20) {
                                std::printf("mismatch %dx%d scene=%d pixel=%d,%d d=%d c=%d ref=%08x fast=%08x\n",
                                    width, height, scene, x, y, disparity.at<short>(y,x), c, a, b);
                            }
                            ++mismatches;
                        }
                    }
                }
            }
        }
    }
#if defined(__aarch64__)
    asm volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr != 0) {
        std::fprintf(stderr, "FPCR changed during projection\n");
        return 2;
    }
#endif
    std::printf("%zu/%zu mismatches\n", mismatches, samples);
    return mismatches != 0;
}
