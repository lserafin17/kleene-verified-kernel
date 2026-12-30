#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Translates the functions of ../../testing/tests*.rs to C and compares them with compiled Rust.
# Run from this directory after `lake build` in clight/.  Needs rustc and gcc.
# `SETS="6 8" bash compare.sh` does only those sets.
# `bash compare.sh opt` optimizes the modules first (OptClight.lean).
set -e
M=progT; [ "$1" = opt ] && M="(MIR.Cl.optC MIR.Cl.Print.panicS progT)"
for j in ${SETS:-1 2 3 4 5 6 8 16}; do i=$j; [ $j = 1 ] && i=
  sed '/^fn main/,$d' ../../testing/tests$i.rs > t$i.rs
  rustc --crate-type=lib -C panic=abort -C debug-assertions=off -C overflow-checks=on -C opt-level=0 --emit=mir -o t$i.mir t$i.rs 2>/dev/null
  { echo "import CPrint"; echo "import OptClight"; echo "open MIR MIR.Calls"
    python3 ../../mir2lean.py --structs=t$i.rs --module=prog --types $([ "$i" = 8 ] && echo --boot=kmain; [ "$i" = 16 ] && echo --boot=kstart) t$i.mir
    echo "def main : IO Unit := IO.print (MIR.Cl.Print.file $M)"; } > P$i.lean
  (cd .. && lake env lean --run testing/P$i.lean) > c$i.c
done
for i in "" 2 3 4 5 6 8 16; do [ -e c$i.c ] || : > c$i.c; done
python3 make_main.py
F="-C debug-assertions=off -C overflow-checks=on -O"
for j in ${SETS:-1 2 3 4 5 6 8 16}; do i=$j; [ $j = 1 ] && i=
  python3 ../../testing/gen_inputs$i.py
  rustc $F -o r$i ../../testing/tests$i.rs 2>/dev/null
  # -fwrapv: in Clight, as in CompCert C, signed arithmetic wraps
  gcc -fwrapv -O2 -w -o m$i m$i.c
  ./r$i < inputs$i.txt > rust$i.out; ./m$i < inputs$i.txt > c$i.out
  cmp rust$i.out c$i.out && echo "set $i ${1:-}: same"
done
