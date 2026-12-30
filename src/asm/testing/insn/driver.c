// SPDX-License-Identifier: LicenseRef-INRIA-CompCert
// Runs each instruction of tests.s in random states, and prints the state before and after. See Insn.lean.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <setjmp.h>
#include <stdint.h>
typedef uint64_t u64; typedef __uint128_t u128; typedef __int128_t i128;
struct test { u64 body, nxt, tgt; int64_t kind, base, index, scale, disp, sym; };
extern struct test table[]; extern u64 ntests;
u64 in_regs[16], in_flags, out_regs[16], out_flags, took, body;
unsigned char f900[64] __attribute__((aligned(64)));       // the symbol of the printed instructions
extern void run_one(void);
static sigjmp_buf jb;
static void onfpe(int s) { siglongjmp(jb, 1); }
static u64 x = 88172645463325252ull;
static u64 rnd(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x * 2685821657736338717ull; }
static const u64 special[] = {0, 1, 2, ~0ull, 1ull << 31, (1ull << 31) - 1, 0xffffffffull, 1ull << 32, 1ull << 63, (1ull << 63) - 1, 0xffffffff80000000ull, 0x80000000ffffffffull, 0xffffull, 0x80, 0x7f, 0x8000};
static u64 val(void) { switch (rnd() % 5) { case 0: return special[rnd() % 16]; case 1: return rnd() % 300; case 2: return -(rnd() % 300); case 3: return rnd() >> (rnd() % 64); default: return rnd(); } }
static void show(u64 *r, u64 f) {
  for (int j = 0; j < 16; j++) printf(" %lx", r[j]);
  printf(" %lx ", f);
  for (int j = 0; j < 64; j++) printf("%02x", f900[j]);
}
int main(int argc, char **argv) {
  int m = atoi(argv[1]); x += atoi(argv[2]) * 1000003ull;
  static char alt[65536];
  stack_t ss = {.ss_sp = alt, .ss_size = sizeof alt}; sigaltstack(&ss, 0);
  struct sigaction sa = {.sa_handler = onfpe, .sa_flags = SA_ONSTACK | SA_NODEFER}; sigaction(SIGFPE, &sa, 0);
  printf("buf %lx\n", (u64)f900);
  for (u64 k = 0; k < ntests; k++) for (int j = 0; j < m; j++) {
    struct test *t = &table[k];
    for (int i = 0; i < 16; i++) in_regs[i] = val();
    if (rnd() % 4 == 0) in_regs[rnd() % 16] = in_regs[rnd() % 16];        // equal numbers now and then
    for (int i = 0; i < 64; i++) f900[i] = rnd();
    in_regs[7] = (u64)f900 + 16 + rnd() % 33;
    in_flags = 0x202 | (rnd() & 0x8c5);
    if (t->kind == 2) { in_regs[7] = (u64)f900 + rnd() % 57; memcpy((void *)in_regs[7], &t->tgt, 8); }
    if (t->kind == 3 || t->kind == 5) {
      u64 at = (u64)f900 + rnd() % 57, d = t->disp + (t->sym ? (u64)f900 : 0);
      if (t->kind == 5 && t->base == 7) in_regs[7] = (u64)f900 + 16 + 8 * (rnd() % 4);
      else if (t->base >= 0) in_regs[t->base] = at - d - (t->index >= 0 ? in_regs[t->index] * t->scale : 0);
      else if (t->index >= 0) in_regs[t->index] = rnd() % ((57 - t->disp - 1) / t->scale + 1);
    }
    if (t->kind == 4 && rnd() % 5) {                                      // a quotient that fits, most of the time
      int w = t->index; u64 mask = w == 64 ? ~0ull : 0xffffffffull;
      if (t->base != 0 && t->base != 3) {
        if (t->scale) in_regs[3] = (rnd() % 3) ? ((w == 64 ? (int64_t)in_regs[0] < 0 : (int32_t)in_regs[0] < 0) ? ~0ull : 0) : (int64_t)((in_regs[t->base] & mask) >> 2) * (rnd() % 2 ? 1 : -1);
        else in_regs[3] = (rnd() % 3) ? 0 : ((in_regs[t->base] & mask) ? rnd() % (in_regs[t->base] & mask) : 0);
      }
    }
    printf("%lu %lx %lx", k, t->nxt, t->tgt);
    show(in_regs, in_flags);
    body = t->body; took = 9;
    int fault = 0;
    if (sigsetjmp(jb, 1) == 0) run_one(); else { fault = 1; memcpy(out_regs, in_regs, sizeof in_regs); out_flags = in_flags; }
    printf(" %d %ld", fault, took);
    show(out_regs, out_flags);
    printf("\n");
  }
}
