#!/bin/bash
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# Compiles the functions of ../../testing/tests*.rs to assembly and compares them with compiled Rust.
# Run from this directory after `lake build` in asm/.  Needs rustc, gcc and python3.
# `SETS="6 8" bash compare_asm.sh` compares only those sets.
# `bash compare_asm.sh opt` optimizes the modules first (OptClight.lean, OptAsm.lean).
set -e
(cd ../../clight/testing && bash compare.sh $1)
P() { [ "$O" = opt ] && echo "(MIR.Cl.optC $2 $1)" || echo "$1"; }   # the module to compile
O=$1
C=../../clight/testing
for j in ${SETS:-1 2 3 4 5 6 8 16}; do i=$j; [ $j = 1 ] && i=
  python3 - $C/m$i.c > h$i.c <<'PY'
# keeps the prototypes and the harness, removes the C bodies of the translated functions
import sys, re
s = open(sys.argv[1]).read()
ends = [m.end() for m in re.finditer(r'^#define \w+_ f\d+\n', s, re.M)]
print(s[:ends[-1]] + s[s.index('#define TWO'):])
PY
  for opt in false true; do
    { echo "import AsmPrint"; echo "import OptClight"; sed '/^import/d;/^def main/,$d' $C/P$i.lean
      echo "def main : IO Unit := MIR.Cl.AsmPrint.run $opt $(P progT MIR.Cl.Print.panicS)"; } > A$i.lean
    (cd .. && lake env lean --run testing/A$i.lean) > s$i$opt.s
    gcc -O1 -w -o x$i$opt h$i.c s$i$opt.s
    ./x$i$opt < $C/inputs$i.txt > asm$i$opt.out
    cmp asm$i$opt.out $C/rust$i.out && echo "assembly, set $i $O, optimized $opt: same ($(wc -l < asm$i$opt.out) inputs)"
  done
done
