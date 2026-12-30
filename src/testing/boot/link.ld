/* SPDX-License-Identifier: Apache-2.0 */
ENTRY(start32)
V = 0xffffffff80000000;
PHDRS { a PT_LOAD FLAGS(7); k PT_LOAD FLAGS(6); n PT_NOTE FLAGS(4); }
SECTIONS {
  . = V + 0x100000;
  .boot : AT(ADDR(.boot) - V) { *(.boot) } :a
  .note : AT(ADDR(.note) - V) { KEEP(*(.note.Xen)) } :a :n
  .text : AT(ADDR(.text) - V) { *(.text .text.*) } :a
  .rodata : AT(ADDR(.rodata) - V) { *(.rodata .rodata.*) } :a
  .data : AT(ADDR(.data) - V) { *(.data .data.*) *(.got .got.*) } :a
  .bss : AT(ADDR(.bss) - V) { *(.bss .bss.* COMMON) } :a
  /* the kernel's own page tables: frames 4092 (top), 4093 (level 2), 4094 (level 3), see `KTab` in Paging.lean */
  ASSERT(. <= V + 0xffc000, "the kernel is too large")
  . = V + 0xffc000;
  .ptab : AT(ADDR(.ptab) - V) { *(.ptab) } :a
  /* the frames must be at 16 MB, and the bitmap's four words are in front of them */
  . = V + 0x1000000 - 32;
  .kernel : AT(ADDR(.kernel) - V) { *(.kernel) } :k
  /DISCARD/ : { *(.eh_frame*) *(.comment) *(.gcc_except_table*) *(.note.gnu*) }
}
