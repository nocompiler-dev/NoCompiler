/* The benchmark driver for the CVA6 testbench (docs/typed/mem-disambig.md): runs each
 * verified kernel of kernels/kernels.c (linked from the object `nocompiler compile`
 * checked) on buffers whose page offsets collide (BUF_SKEW = 0) or not (BUF_SKEW != 0),
 * and writes the cycles of the second (warm) run of each to `result`. */
typedef unsigned long u64;
typedef int i32;
typedef unsigned char u8;

void copy_words(u64 *dst, const u64 *src, u64 n);
void fir(i32 *y, const i32 *x, const i32 *h, u64 n, u64 taps);
void matmul(i32 *c, const i32 *a, const i32 *bt);
void blur3(u8 *out, const u8 *in, u64 n);
void prefix(u64 *out, const u64 *in, u64 n);

/* outside the cached region: the testbench prints each store (cva6/tb/vmd_tb.sv) */
#define result (*(volatile u64 *)0xC0000008UL)

#ifndef BUF_SKEW
#define BUF_SKEW 0
#endif
/* Buffers 64 KiB apart (the same page offset), the outputs moved by BUF_SKEW bytes. */
#define IN0 ((void *)0x80100000UL)
#define IN1 ((void *)0x80110000UL)
#define OUT ((void *)(0x80120000UL + BUF_SKEW))

static inline u64 cycles(void) {
  u64 c;
  __asm__ volatile("rdcycle %0" : "=r"(c));
  return c;
}

static void fill(void *p, u64 n, u64 seed) {
  u8 *b = p;
  for (u64 i = 0; i < n; i++) {
    seed = seed * 6364136223846793005UL + 1442695040888963407UL;
    b[i] = (u8)(seed >> 56);
  }
}

#define RUN(call)                     \
  do {                                \
    call;                             \
    u64 t0 = cycles();                \
    call;                             \
    result = cycles() - t0;           \
  } while (0)

int main(void) {
  fill(IN0, 8192, 1);
  fill(IN1, 8192, 2);
  RUN(copy_words(OUT, IN0, 512));
  RUN(fir(OUT, IN0, IN1, 256, 16));
  RUN(matmul(OUT, IN0, IN1));
  RUN(blur3(OUT, IN0, 2048));
  RUN(prefix(OUT, IN0, 512));
  /* a checksum of the last output, so a wrong load shows */
  u64 s = 0;
  for (u64 i = 0; i < 512; i++) s = s * 31 + ((u64 *)OUT)[i];
  result = s;
  return 0;
}
