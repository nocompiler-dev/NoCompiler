// Differential test: the original lean_utf8_n_strlen (orig_utf8_n_strlen.s, from libleanshared.so)
// against the candidate on every short byte string of the interesting byte classes and on random
// buffers. Run under qemu-aarch64; prints the number of cases and mismatches.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
size_t orig_utf8_n_strlen(const char *s, size_t n);
size_t lean_utf8_n_strlen(const char *s, size_t n);
int main(void) {
    unsigned char buf[64];
    long cases = 0, bad = 0;
    // every 1- and 2-byte string, with n from 0 to 2 (bytes past n are 0 and 0xfc)
    for (int a = 0; a < 256; a++)
        for (int b = 0; b < 256; b++)
            for (int n = 0; n <= 2; n++)
                for (int pad = 0; pad < 2; pad++) {
                    buf[0] = a; buf[1] = b;
                    for (int i = 2; i < 16; i++) buf[i] = pad ? 0xfc : 0;
                    cases++;
                    if (orig_utf8_n_strlen((char *)buf, n) != lean_utf8_n_strlen((char *)buf, n)) bad++;
                }
    srand(1);
    for (int t = 0; t < 2000000; t++) {
        for (int i = 0; i < 64; i++) buf[i] = rand();
        size_t n = rand() % 48;
        cases++;
        if (orig_utf8_n_strlen((char *)buf, n) != lean_utf8_n_strlen((char *)buf, n)) bad++;
    }
    printf("%ld cases, %ld mismatches\n", cases, bad);
    return bad != 0;
}
