#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# builds the kernel for QEMU as `kernel.elf`; run from testing/boot, after programs.py
set -e
sed '/^fn main/,$d; s|^//.*||' ../tests10.rs > verified.rs
[ -n "$KEEP" ] && [ -f stub.s ] || (cd ../.. && lake env lean --run testing/Stub.lean) > stub.s
sh idt.sh stub.s
rustc --edition 2021 --crate-type=staticlib -C panic=abort -C opt-level=2 -C overflow-checks=on -C debug-assertions=off -C relocation-model=static -C code-model=kernel \
  -C no-redzone=yes -C target-feature=-sse,-sse2 -A warnings -o kernel.a kernel.rs
ld -n -z max-page-size=4096 --no-warn-rwx-segments --gc-sections -u start32 -u divisor -T link.ld -o kernel.elf kernel.a
