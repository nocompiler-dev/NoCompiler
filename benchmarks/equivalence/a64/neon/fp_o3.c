/* Plain reductions compiled -O3 (strict: -ffp-contract=off) against -O3 -ffast-math: the main
   loops unroll differently (strict sum: 2 per iteration, fast: 4 in two .2d accumulators), each
   followed by a remainder loop (`--approx --fp-trip`). */
void dot3(double *o, const double *x, const double *y, long n) {
  double s = 0;
  for (long i = 0; i < n; i++) s += x[i] * y[i];
  *o = s;
}

void sum3(double *o, const double *x, long n) {
  double s = 0;
  for (long i = 0; i < n; i++) s += x[i];
  *o = s;
}
