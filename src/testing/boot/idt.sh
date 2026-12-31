#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# idt.sh FILE.s: writes idt.ld, the interrupt table for link.ld, from the lines `.quad PLACE, LEVEL` behind `idt_table:` in FILE.s.  And idle.ld, the eight entries of the other table, which lead to `port_29`.  Only the linker can take an address apart
set -e
awk '/^idt_table:/ { t = 1; next } t && $1 == ".quad" { a = "ABSOLUTE(" substr($2, 1, length($2) - 1) ")"
  printf "QUAD((%s & 0xffff) | 0x80000 | %s << 32 | ((%s >> 16) & 0xffff) << 48) QUAD((%s >> 32) & 0xffffffff)\n", a, $3 == 3 ? "0xee00" : "0x8e00", a, a; n++ }
  END { exit n != 256 }' "$1" > idt.ld
awk 'BEGIN { a = "ABSOLUTE(port_29)"; for (i = 0; i < 8; i++) printf "QUAD((%s & 0xffff) | 0x80000 | 0x8e00 << 32 | ((%s >> 16) & 0xffff) << 48) QUAD((%s >> 32) & 0xffffffff)\n", a, a, a }' > idle.ld
