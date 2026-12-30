#!/bin/bash
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# The kernel of Trap.lean (`trap`, `boot`, `console` and `hear`, with everything they call), translated to C, and compiled to assembly with CompCert's optimizations off and on,
# against compiled Rust: test set 10.  Run from this directory after `lake build KernelAsm AsmPrint` in asm/ (a few minutes).  Needs rustc, gcc and python3.
set -e
T=../../testing
(cd $T && python3 gen_inputs10.py) && cp $T/inputs10.txt .
F="-C debug-assertions=off -C overflow-checks=on -O"
rustc $F -A warnings -o r10 $T/tests10.rs && ./r10 < inputs10.txt > rust10.out
cat > shim.c <<'C'
#include <setjmp.h>
#include <stdint.h>
#ifdef ASM
jmp_buf jb;
void f1001(void) { longjmp(jb, 1); }
#else
extern jmp_buf jb;
#endif
uint64_t f38(void *, uint64_t), f41(void *, uint64_t), f42(void *, uint64_t); void f43(void *, uint64_t);   // `trap`, `boot`, `console` and `hear`: functions 37 and 40 to 42 of the module
int guarded(int b, void *k, uint64_t x, uint64_t *r) { if (setjmp(jb)) return 1; if (b == 3) { f43(k, x); *r = 0; } else *r = b == 2 ? f42(k, x) : b ? f41(k, x) : f38(k, x); return 0; }
C
python3 - $T/tests10.rs <<'P'
import sys
s = open(sys.argv[1]).read()
for a, b in (("*cr3 = boot(k, n(i + 1))", "*cr3 = ext(1, k, n(i + 1))"), ("*cr3 = trap(k, n(i + 1))", "*cr3 = ext(0, k, n(i + 1))"),
             ("let c = console(k, n(i + 1))", "let c = ext(2, k, n(i + 1))"), ("hear(k, *answer)", "ext(3, k, *answer)")):
    assert s.count(a) == 1; s = s.replace(a, b)
open("h10.rs", "w").write(s + '''
extern "C" { fn guarded(b: i32, k: *mut Kernel, x: usize, r: *mut usize) -> i32; }
fn ext(b: i32, k: &mut Kernel, x: usize) -> usize { let mut r = 0; if unsafe { guarded(b, k, x, &mut r) } != 0 { panic!() } r }
''')
P
test() {   # name, object files
  n=$1; shift
  ar rcs lib$n.a "$@"; rustc $F -A warnings -o x$n h10.rs -L . -l static=$n
  ./x$n < inputs10.txt > $n.out; cmp $n.out rust10.out && echo "kernel, $n: same ($(wc -l < $n.out) inputs, $(grep -c 'panic$' $n.out) panics)"
}
echo 'import CPrint
import KernelMain
def main : IO Unit := IO.print (MIR.Cl.Print.file MIR.Cl.TrapC.progT)' > P10.lean
(cd .. && lake env lean --run testing/P10.lean) > c10.c
gcc -fwrapv -O2 -w -c c10.c; gcc -O1 -c -o shim.o shim.c; test c10 c10.o shim.o
gcc -O1 -DASM -c -o shima.o shim.c
for opt in false true; do
  echo "import AsmPrint
import KernelAsm
def main : IO Unit := MIR.Cl.AsmPrint.run $opt MIR.Cl.TrapC.progT" > A10.lean
  (cd .. && lake env lean --run testing/A10.lean) > s10$opt.s
  gcc -c s10$opt.s; test asm$opt s10$opt.o shima.o
done
