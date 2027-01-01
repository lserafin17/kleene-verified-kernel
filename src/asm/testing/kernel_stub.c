// SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/* Stands for user mode, for measuring the kernel's stack: `user` writes arbitrary numbers into the 18 words of `frame`, with system calls that are likely to do something, and answers
   with one of the three reasons.  The functions of the kernel have the numbers 1 to 48, `user`, `putc`, `getc` and `rest` 66 to 69.  The runner looks at rsp only while the kernel's own code runs. */
#include <stdint.h>
extern int left;
static uint64_t seed = 88172645463325252ULL;
void set_seed(uint64_t s) { seed = s * 0x9e3779b97f4a7c15ULL + 1; }
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }
static uint64_t word(void) {
  switch (rnd() % 8) {
    case 0: return rnd();
    case 1: return rnd() % 20;
    case 2: return rnd() % 4;
    case 3: return 0x400000 + rnd() % 20 * 4096;
    case 4: return 0x400000 + rnd() % 65536;
    case 5: return rnd() % 512 * 8;
    case 6: return rnd() % 6 * 0x200000 + rnd() % 3 * 4096;
    default: return 0x10000000 + rnd() % 8 * 4096;
  }
}
uint64_t f69(uint64_t *k, uint64_t c) {
  uint64_t *f = k + 131141;
  if (left-- <= 0) return 2;                       /* only errors now, so that every process ends */
  for (int i = 0; i < 18; i++) f[i] = word();
  f[0] = rnd() % 10;                               /* rax: the number of the service */
  if (rnd() % 4) f[16] = 0x400000 + rnd() % 65536;  /* the address where the program goes on */
  return rnd() % 16 ? (rnd() % 4 ? 0 : 1) : 2;
}
int left = 0;
void f70(uint64_t c) { }
uint64_t f71(void) { return rnd() % 257; }
void f72(void) { }
