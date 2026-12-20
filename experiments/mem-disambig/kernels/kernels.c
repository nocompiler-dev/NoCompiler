/* Kernels for the verified memory-disambiguation experiment (docs/typed/mem-disambig.md):
 * each one reads some buffers and writes another, so its loads and stores lie in
 * different verified regions. `_start` runs each once on fixed data. */
typedef unsigned long u64;
typedef int i32;
typedef unsigned char u8;

__attribute__((noinline)) void copy_words(u64 *dst, const u64 *src, u64 n) {
  for (u64 i = 0; i < n; i++)
    dst[i] = src[i];
}

/* y[i] = sum_k h[k] * x[i + k], for i < n (x has n + taps words). */
__attribute__((noinline,
    annotate("nocompiler.borrow x 4*n+4*taps ro"),
    annotate("nocompiler.align x 4"))) void fir(i32 *y, const i32 *x, const i32 *h,
                                                             u64 n, u64 taps) {
  for (u64 i = 0; i < n; i++) {
    const i32 *xi = x + i;
    i32 acc = 0;
    for (u64 k = 0; k < taps; k++)
      acc += h[k] * xi[k];
    y[i] = acc;
  }
}

/* c = a * b, N x N row-major, with b given transposed (bt[j][k] = b[k][j]). */
#define N 16
__attribute__((noinline, annotate("nocompiler.borrow c 1024 rw"), annotate("nocompiler.align c 4"),
               annotate("nocompiler.borrow a 1024 ro"), annotate("nocompiler.align a 4"),
               annotate("nocompiler.borrow bt 1024 ro"), annotate("nocompiler.align bt 4"))) void matmul(i32 c[N * N], const i32 a[N * N], const i32 bt[N * N]) {
  for (u64 i = 0; i < N; i++)
    for (u64 j = 0; j < N; j++) {
      i32 acc = 0;
      for (u64 k = 0; k < N; k++)
        acc += a[i * N + k] * bt[j * N + k];
      c[i * N + j] = acc;
    }
}

/* out[i] = (in[i] + in[i + 1] + in[i + 2]) / 3, for i < n (in has n + 2 bytes). */
__attribute__((noinline)) void blur3(u8 *out, const u8 *in, u64 n) {
  for (u64 i = 0; i < n; i++)
    out[i] = (u8)((in[i] + in[i + 1] + in[i + 2]) / 3);
}

/* a running sum written back next to the input: a store, then loads of the other buffer. */
__attribute__((noinline)) void prefix(u64 *out, const u64 *in, u64 n) {
  u64 s = 0;
  for (u64 i = 0; i < n; i++) {
    s += in[i];
    out[i] = s;
  }
}
