// SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/* Runs `begin` in single steps and measures how deep its stack gets: the largest distance between rsp before the call and rsp while an instruction of the program's own code runs.
   With calls of external functions (kernel_stub.c) their own stack isn't counted, but the return address is pushed by the kernel's `call`, and the next rsp counted is that after the return.
   stack_step SEED CALLS: prints the depth, the largest depth at a call of an external function (return address included), the number of instructions and the exit code. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>
extern int begin(void); extern char code_low[], code_high[];
extern int left __attribute__((weak)); extern void set_seed(uint64_t) __attribute__((weak));
int go(void);
/* a stack with nothing on it but the return address, as the theorem has it: the bytes in use count from rsp before the call */
__asm__(".text\n.globl go\ngo:\tpushq %rbx\n\tpushq %rbp\n\tpushq %r12\n\tpushq %r13\n\tpushq %r14\n\tpushq %r15\n\tsubq $8, %rsp\n.globl call_it\ncall_it:\tcall begin\n.globl after\nafter:\taddq $8, %rsp\n\tpopq %r15\n\tpopq %r14\n\tpopq %r13\n\tpopq %r12\n\tpopq %rbp\n\tpopq %rbx\n\tret\n");
extern char call_it[], after[];
int main(int n, char **v) {
  if (&left) left = n > 2 ? atoi(v[2]) : 0;
  if (set_seed) set_seed(n > 1 ? atoi(v[1]) : 1);
  pid_t p = fork();
  if (!p) { ptrace(PTRACE_TRACEME, 0, 0, 0); raise(5); _exit(go()); }
  int s; struct user_regs_struct r; uint64_t top = 0; long deep = 0, ext = 0, steps = 0; int in = 0;
  waitpid(p, &s, 0);
  for (;;) {
    if (ptrace(PTRACE_SINGLESTEP, p, 0, 0) || waitpid(p, &s, 0) < 0) return 2;
    if (WIFEXITED(s)) break;
    if (WSTOPSIG(s) != SIGTRAP) { printf("signal %d\n", WSTOPSIG(s)); return 3; }
    ptrace(PTRACE_GETREGS, p, 0, &r);
    if (!top) { if (r.rip == (uint64_t)call_it) top = r.rsp; continue; }
    if (r.rip == (uint64_t)after) { ptrace(PTRACE_CONT, p, 0, 0); waitpid(p, &s, 0); break; }
    int own = r.rip >= (uint64_t)code_low && r.rip < (uint64_t)code_high;
    if (own) { steps++; if ((long)(top - r.rsp) > deep) deep = top - r.rsp; }
    else if (in && (long)(top - r.rsp) > ext) ext = top - r.rsp;
    in = own;
  }
  printf("%ld %ld %ld %d\n", deep, ext, steps, WEXITSTATUS(s));
  return 0;
}
