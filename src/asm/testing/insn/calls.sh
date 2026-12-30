#!/bin/bash
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# Runs the example of LowerFrames.lean on this computer's processor (x86-64).  After `lake build LowerFrames` in asm/:  bash calls.sh
set -e
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
[ -n "$LEAN_PATH" ] || export LEAN_PATH=$(cd ../.. && lake env printenv LEAN_PATH)
lean --run Calls.lean > "$t/calls.s"
if grep -n '?' "$t/calls.s"; then exit 1; fi
cat > "$t/m.c" <<'C'
#include <stdio.h>
#include <string.h>
extern int run(void *top);
static _Alignas(16) unsigned char s[4096];
int main(void) {
  memset(s, 0xa5, sizeof s);
  int r = run(s + 2048), below = 0, above = 0;
  for (int i = 0; i < 2048 - 64 - 16; i++) below += s[i] != 0xa5;
  for (int i = 2048; i < 4096; i++) above += s[i] != 0xa5;
  printf("result %d (7 expected), %d bytes changed below the zone, %d above\n", r, below, above);
  return !(r == 7 && !below && !above);
}
C
gcc -O1 -no-pie -o "$t/m" "$t/m.c" "$t/calls.s"
"$t/m"
if [ -n "$KEEP" ]; then cp "$t/calls.s" "$KEEP"; fi
