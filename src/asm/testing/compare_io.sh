#!/bin/bash
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# Test set 18, functions that call external ones: compares Core MIR (compiled interpreter), C, and assembly with optimizations off and on
# with compiled Rust: results, and all external calls with arguments and answers.  Then runs `echo`, `filter` and `tty`, exactly
# the programs of IOAsm.lean, on random bytes.  Run from this directory after `lake build AsmPrint IOAsm` in asm/.  Needs rustc and gcc.
set -e
T=../../testing
python3 $T/gen_inputs18.py                             # writes inputs18.txt
rustc -C debug-assertions=off -C overflow-checks=on -O -o r18 $T/tests18.rs 2>/dev/null
./r18 < inputs18.txt > rust18.out
sed '/^fn main/,$d; s/"C-unwind"/"C"/' $T/tests18.rs > t18.rs
rustc --crate-type=lib -C panic=abort -C debug-assertions=off -C overflow-checks=on -C opt-level=0 --emit=mir -o t18.mir t18.rs 2>/dev/null
PRINT="import IOSim\nimport AsmPrint\nopen MIR MIR.Calls\n"
{ echo 'namespace T18'; python3 ../../mir2lean.py --structs=t18.rs --module=prog --types t18.mir; python3 ../../externs.py t18.rs; printf 'end T18\nopen T18\n'; } > prog18.txt
# Core MIR
{ printf "$PRINT"; cat prog18.txt; cat <<'L'
def showEv (e : Ev) : String := s!" {e.1}({",".intercalate (e.2.1.map toString)})={e.2.2}"
def line (l : String) : String :=
  match l.splitOn "/" with
  | [p, t] => match (p.splitOn " ").filter (· ≠ "") with
    | [f, a] =>
      let vs := if f ∈ ["echo", "filter", "keeper", "writer", "starter", "guard", "member", "scribe", "porter", "desk"] then [] else if f = "tty" ∨ f = "store" then [Val.ptr 0] else [Val.int a.toInt!]
      let (c, w) := Calls.exec prog (if f = "writer" ∨ f = "member" ∨ f = "scribe" then 4000 else 100000) (((t.trimAscii.toString.splitOn " ").filter (· ≠ "")).map String.toInt!) (Calls.enter prog f (some 0) (arr 0 (if f = "store" then 256 else 80) (fun _ => 0) hempty) (argL vs) []) []
      (match c with | .done _ s => (match s 0 with | .int n => toString n | _ => "?") | .panic => "panic" | .ub => "ub" | .run .. => "stop") ++ String.join ((match w.findIdx? fun e : Ev => e.1 = "proc_exit" with | some i => w.take (i + 1) | none => w).map showEv)   -- after `proc_exit` there is nothing
    | _ => "?"
  | _ => "?"
partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l ≠ "" then IO.println (line l); loop h
def main : IO Unit := do loop (← IO.getStdin)
L
} > Core18.lean
(cd .. && lake env lean --run testing/Core18.lean < testing/inputs18.txt) > core18.out
cmp core18.out rust18.out && echo "Core MIR, set 18: same ($(wc -l < core18.out) inputs)"
# names of the functions, C and assembly
{ printf "$PRINT"; cat prog18.txt; cat <<'L'
open MIR.Cl CompCert4Lean in
def main (a : List String) : IO Unit := do
  let some fs := compileX Print.panicS progT exts | throw (IO.userError "not translated")
  match a with
  | ["names"] =>
    IO.println "#include <stdint.h>\n#define PANIC_ f1001"
    for ((n, _), i) in progT.zipIdx do IO.println s!"#define {n}_ f{Print.num (fid i)}"
    for (e, i) in exts.zipIdx do IO.println s!"#define {e.name}_ f{Print.num (fid (progT.length + i))}"
    for (f, i) in fs.zipIdx do IO.println (Print.head i f ++ ";")
  | ["c"] =>
    IO.println "#include <stdint.h>\nvoid f1001(void);"
    for (e, i) in exts.zipIdx do IO.println s!"{Print.ty (cT e.ret)} f{Print.num (fid (progT.length + i))}({if e.params.isEmpty then "void" else ", ".intercalate (e.params.map fun T => Print.ty (cT T))});"
    for (f, i) in fs.zipIdx do IO.println (Print.head i f ++ ";")
    for (f, i) in fs.zipIdx do IO.println (Print.fn i f)
  | [o] =>
    match AsmPrint.compileAsm (o == "true") (AsmPrint.withPanic (progX fs exts 0)) with
    | .Error e => throw (IO.userError ("refused: " ++ String.join (e.map AsmPrint.msg)))
    | .OK p => match AsmPrint.program p with | .ok s => IO.print s | .error e => throw (IO.userError e)
  | _ => throw (IO.userError "?")
L
} > P18.lean
P() { (cd .. && lake env lean --run testing/P18.lean $1); }
P names > h18.c; echo '#include "io_harness.c"' >> h18.c
P c > c18.c
gcc -fwrapv -O2 -w -o m18 h18.c c18.c && ./m18 < inputs18.txt > c18.out
cmp c18.out rust18.out && echo "C, set 18: same"
for o in false true; do
  P $o > s18$o.s; gcc -O1 -w -o x18$o h18.c s18$o.s; ./x18$o < inputs18.txt > asm18$o.out
  cmp asm18$o.out rust18.out && echo "assembly, set 18, optimized $o: same"
done
# the two programs of IOAsm.lean, with the outside as standard input and output
cat > Q.lean <<'L'
import AsmPrint
import TtyClight
import EchoClight
open MIR.Cl CompCert4Lean in
def main (a : List String) : IO Unit := do
  let some fs := compileX halt MIR.Cl.Echo.progT MIR.Cl.Echo.exts | throw (IO.userError "not translated")
  let some gs := compileX halt MIR.Cl.Tty.progT MIR.Cl.Tty.exts | throw (IO.userError "not translated")
  match AsmPrint.compileAsm (a[0]! == "true") (if a[1]! == "tty" then progSX gs MIR.Cl.Tty.exts 1 MIR.Cl.Tty.entry MIR.Cl.Tty.Buf else progX fs MIR.Cl.Echo.exts a[1]!.toNat!) with
  | .Error e => throw (IO.userError ("refused: " ++ String.join (e.map AsmPrint.msg)))
  | .OK p => match AsmPrint.program p with | .ok s => IO.print s | .error e => throw (IO.userError e)
L
for o in false true; do
  (cd .. && lake env lean --run testing/Q.lean $o 0) > e.s; (cd .. && lake env lean --run testing/Q.lean $o 2) > f.s
  (cd .. && lake env lean --run testing/Q.lean $o tty) > t.s
  # f1 is `echo`, f3 `filter`, f4 to f7 the declared functions; `echo` never ends by itself, so the harness stops it with the input
  cat > io.c <<'L'
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int f1(void), f3(void);
uint32_t f4(void) { int c = getchar(); if (c == EOF) { fflush(stdout); exit(7); } return c == '0' ? 0 : c; }
void f5(uint32_t x) { putchar(x); }
int32_t f6(void) { return getchar(); }
void f7(uint8_t c) { putchar(c); }
int main(void) { return MAIN(); }
L
  gcc -w -DMAIN=f1 -o echo1 io.c e.s; gcc -w -DMAIN=f3 -o filter1 io.c f.s
  head -c 100000 /dev/urandom > bytes; set +e
  ./echo1 < bytes > o1; a=$?; ./filter1 < bytes > o2; b=$?; set -e
  LC_ALL=C tr -d '0\000' < bytes | cmp - o1; LC_ALL=C tr a-z A-Z < bytes | cmp - o2
  echo "echo and filter as programs, optimized $o: 100000 random bytes as they should be, exit codes $a (7 expected) and $b (0 expected)"
  # in the line editor f1 is `flush`, f2 `tty`, f3 and f4 the declared functions, and the start function has the highest number
  s=$(sed -n 's/^\t.globl \(f[0-9]*\)$/\1/p' t.s | sort -V | tail -1)
  cat > tio.c <<L
#include <stdio.h>
#include <stdint.h>
int $s(void);
int32_t f3(void) { return getchar(); }
void f4(uint8_t c) { putchar(c); }
int main(void) { return $s(); }
L
  gcc -w -o tty1 tio.c t.s
  python3 - <<'PY'
import random, subprocess
random.seed(1); bad = 0
def cook(l):                               # the specification in Tty.lean
    line, out = [], []
    for c in l:
        if c == 10: out += line + [10]; line = []
        elif c == 8: line = line[:-1]
        elif len(line) < 80: line.append(c)
    return bytes(out)
for k in range(300):
    n = random.choice([10, 1000, 20000]); q = random.choice([.001, .01, .1])
    b = bytes(10 if random.random() < q else 8 if random.random() < .1 else random.randrange(256) for _ in range(n))
    r = subprocess.run('./tty1', input=b, capture_output=True)
    if r.returncode or r.stdout != cook(b): bad += 1
print(f'  the line editor as a program: {300 - bad} of 300 random inputs as specified')
PY
done
