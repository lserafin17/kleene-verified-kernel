#!/bin/bash
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# Compares Machine.lean with this computer's processor (x86-64), for the instructions of Lower.lean, as AsmPrint.lean writes them.
# After `lake build Lower` in asm/:  bash run.sh [instructions] [states for each] [seed]
set -e
cd "$(dirname "$0")"
n=${1:-2000}; m=${2:-40}; seed=${3:-1}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
{ echo "import CompCert4Lean.X86.Asm"; echo "namespace Printer"
  echo "open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posToNat intOfZ Z)"; echo "open CompCert4Lean.Lib CompCert4Lean.X86.Asm CompCert4Lean.Common"; echo "open CompCert4Lean"
  sed -n '/^def r64/,/^def fn /p' ../../AsmPrint.lean | sed '$d'; echo "end Printer"; } > "$t/Printer.lean"
cp Insn.lean driver.c glue.s "$t"
[ -n "$LEAN_PATH" ] || export LEAN_PATH=$(cd ../.. && lake env printenv LEAN_PATH)
export LEAN_PATH=$LEAN_PATH:$t
cd "$t"
lean -o Printer.olean Printer.lean; lean -o Insn.olean Insn.lean
lean --run Insn.lean gen $seed $n > tests.s
gcc -O1 -no-pie -o driver driver.c glue.s tests.s
./driver $m $seed > cases.txt
if [ -n "$KEEP" ]; then cp cases.txt tests.s "$KEEP"; fi
lean --run Insn.lean check $seed $n < cases.txt
