// SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/* Runs the functions of tests18.rs, translated to C or assembly, on the lines of inputs18.txt; the same output as tests18.rs.
   Included behind the prototypes that compare_io.sh generates; `NAME_` is the symbol of function NAME. */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <setjmp.h>
static __int128 tape[8192]; static int nt, at; static char lg[1 << 18]; static int ln;
static jmp_buf jb;
void PANIC_(void) { longjmp(jb, 1); }
static __int128 ev(const char *n, int k, const __int128 *a, int answer) {
  __int128 r = 0;
  if (answer) { if (at == nt) longjmp(jb, 2); r = tape[at++]; }
  ln += sprintf(lg + ln, " %s(", n);
  for (int i = 0; i < k; i++) ln += sprintf(lg + ln, a[i] < 0 ? "%s%lld" : "%s%llu", i ? "," : "", (long long)a[i]);
  ln += sprintf(lg + ln, r < 0 ? ")=%lld" : ")=%llu", (long long)r);
  return r;
}
#define A(...) (__int128[]){__VA_ARGS__}
/* The answers leave garbage in the upper bits of the register, as the calling convention permits: the caller has to extend them. */
uint64_t dev_read_(void) { return (uint32_t)ev("dev_read", 0, 0, 1) | 0xdeadbeef00000000; }
void dev_write_(uint32_t x) { ev("dev_write", 1, A(x), 0); }
uint64_t con_get_(void) { return (uint32_t)ev("con_get", 0, 0, 1) | 0xdeadbeef00000000; }
/* Small arguments must arrive extended to 32 bits; the types here are wider, so that a missing extension shows. */
void con_put_(uint32_t x) { ev("con_put", 1, A(x), 0); }
uint64_t a8_(int32_t x) { return (uint8_t)ev("a8", 1, A(x), 1) | 0xdeadbeefdeadbe00; }
uint64_t b8_(uint32_t x) { return (uint8_t)ev("b8", 1, A(x), 1) | 0xdeadbeefdeadbe00; }
uint64_t a16_(int32_t x) { return (uint16_t)ev("a16", 1, A(x), 1) | 0xdeadbeefdead0000; }
uint64_t b16_(uint32_t x) { return (uint16_t)ev("b16", 1, A(x), 1) | 0xdeadbeefdead0000; }
int64_t a64_(int64_t x) { return ev("a64", 1, A(x), 1); }
uint64_t b64_(uint64_t x) { return ev("b64", 1, A(x), 1); }
void flag_(uint32_t b, uint32_t n) { ev("flag", 2, A(b, n), 0); }
uint64_t two_(int32_t x, uint64_t y, uint32_t z) { return (uint32_t)ev("two", 3, A(x, y, z), 1) | 0xdeadbeef00000000; }
uint64_t msg_recv_(void) { return (uint32_t)ev("msg_recv", 0, 0, 1) | 0xdeadbeef00000000; }
uint64_t msg_send_(uint32_t to, uint32_t w) { return (uint32_t)ev("msg_send", 2, A(to, w), 1) | 0xdeadbeef00000000; }
uint64_t proc_start_(uint32_t p) { return (uint32_t)ev("proc_start", 1, A(p), 1) | 0xdeadbeef00000000; }
uint64_t msg_take_(void) { return (uint32_t)ev("msg_take", 0, 0, 1) | 0xdeadbeef00000000; }
uint64_t msg_from_(void) { return (uint32_t)ev("msg_from", 0, 0, 1) | 0xdeadbeef00000000; }
uint64_t knock_(uint32_t to) { return (uint32_t)ev("knock", 1, A(to), 1) | 0xdeadbeef00000000; }
uint64_t knocks_(void) { return (uint32_t)ev("knocks", 0, 0, 1) | 0xdeadbeef00000000; }
uint64_t msg_only_(uint32_t c) { return (uint32_t)ev("msg_only", 1, A(c), 1) | 0xdeadbeef00000000; }
uint64_t msg_wait_(uint32_t n) { return (uint32_t)ev("msg_wait", 1, A(n), 1) | 0xdeadbeef00000000; }
void proc_exit_(void) { ev("proc_exit", 0, 0, 0); longjmp(jb, 2); }
int main(void) {
  static char l[1 << 17];
  while (fgets(l, sizeof l, stdin)) {
    char f[16]; unsigned long long a; sscanf(l, "%15s %llu", f, &a);
    nt = at = ln = 0; lg[0] = 0;
    for (char *t = strtok(strchr(l, '/') + 1, " \n"); t; t = strtok(0, " \n")) tape[nt++] = *t == '-' ? (__int128)strtoll(t, 0, 10) : (__int128)strtoull(t, 0, 10);
    int j = setjmp(jb);
    if (j) printf("%s%s\n", j == 1 ? "panic" : "stop", lg);
    else if (!strcmp(f, "echo")) printf("%d%s\n", (int)echo_(), lg);
    else if (!strcmp(f, "filter")) { int r = filter_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "tty")) { static uint8_t b[80]; int r = tty_(b); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "keeper")) { int r = keeper_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "writer")) { int r = writer_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "starter")) { int r = starter_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "guard")) { int r = guard_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "member")) { int r = member_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "store")) { static uint16_t b[256]; memset(b, 0, sizeof b); int r = store_(b); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "scribe")) { int r = scribe_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "porter")) { int r = porter_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "desk")) { int r = desk_(); printf("%d%s\n", r, lg); }
    else if (!strcmp(f, "types")) { uint64_t r = types_(a); printf("%llu%s\n", (unsigned long long)r, lg); }
    else if (!strcmp(f, "down")) { uint32_t r = down_(a); printf("%u%s\n", r, lg); }
    else { uint64_t r = wait_(a); printf("%llu%s\n", (unsigned long long)r, lg); }
  }
}
