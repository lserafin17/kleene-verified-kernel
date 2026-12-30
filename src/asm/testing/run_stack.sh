#!/bin/bash
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# measures how much stack the programs of KernelStack.lean really use, and compares with the bounds of the theorems (from asm/testing/, after `lake build AsmPrint KernelStack` in asm/)
# bash run_stack.sh [RUNS] [CALLS]: the kernel with RUNS different histories of CALLS calls of `user`
set -e
D=$(mktemp -d); T=$PWD; (cd ..; lake env printenv LEAN_PATH > $D/path)
(cd $D; LEAN_PATH=$(cat path) lean --run $T/StackMain.lean > bounds; cat bounds)
cd $D
while read p N; do
  { echo '.text'; echo '.globl code_low'; echo 'code_low:'; cat $p.s; echo '.text'; echo '.globl code_high'; echo 'code_high:'; } > $p.all.s
  # nothing but the two instructions that make and remove a frame has rsp as its destination
  ! grep -E ', %(rsp|esp|sp|spl)$|(push|pop|leave|enter|xchg)' $p.s | grep -vE '^\s(subq|addq) \$[0-9]+, %rsp$' || { echo "$p: rsp changes in another way"; exit 1; }
  stub=; [[ $p = kernel* ]] && stub=$T/kernel_stub.c
  gcc -O1 -w -no-pie -include signal.h -o $p $p.all.s $T/stack_step.c $stub
  k=1; [[ $p = kernel* ]] && k=${1:-20}
  deep=0; ext=0; sum=0
  for ((i = 1; i <= k; i++)); do
    r=$(./$p $i ${2:-300}); set -- $1 $2; read d e s x <<< "$r"
    [[ "$d" =~ ^[0-9]+$ ]] || { echo "$p, run $i: $r"; exit 1; }
    if ((d > deep)); then deep=$d; fi; if ((e > ext)); then ext=$e; fi; sum=$((sum + s))
    if [[ $p = kernel* ]]; then [ $x = 0 ]; else [ $x = 36 ]; fi
  done
  echo "$p: $k runs, $sum instructions, deepest $deep of $N bytes, at external calls $ext"
  ((deep <= N)) || { echo "MORE THAN PROVED"; exit 1; }
done < bounds
rm -r $D
