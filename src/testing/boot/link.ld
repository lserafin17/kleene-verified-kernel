/* SPDX-License-Identifier: Apache-2.0 */
ENTRY(start32)
V = 0xffffffff80000000;
PHDRS { a PT_LOAD FLAGS(5); d PT_LOAD FLAGS(6); k PT_LOAD FLAGS(6); n PT_NOTE FLAGS(4); }
SECTIONS {
  . = V + 0x100000;
  .boot : AT(ADDR(.boot) - V) { *(.boot) } :a
  .note : AT(ADDR(.note) - V) { KEEP(*(.note.Xen)) } :a :n
  .text : AT(ADDR(.text) - V) { *(.text .text.*) } :a
  .rodata : AT(ADDR(.rodata) - V) { *(.rodata .rodata.*) } :a
  /* the page tables let the kernel execute only what is in the first two megabytes, and write only to what is behind them (`kmay` in Paging.lean) */
  ASSERT(. <= V + 0x200000, "the kernel's code is too large")
  . = V + 0x200000;
  .data : AT(ADDR(.data) - V) { *(.data .data.*) *(.got .got.*) } :d
  /* the processor's tables, as `Book.data` in StartUp.lean says.  idt.ld is made by idt.sh, from the table that UserStub.lean or Stub.lean prints */
  .tables : AT(ADDR(.tables) - V) {
    . = ALIGN(16);
    gdt = .; QUAD(0) QUAD(0x00af9b000000ffff) QUAD(0x00cf93000000ffff) QUAD(0x00cff3000000ffff) QUAD(0x00affb000000ffff)
    QUAD(103 | (ABSOLUTE(tss) & 0xffffff) << 16 | 0x89 << 40 | ((ABSOLUTE(tss) >> 24) & 255) << 56) QUAD((ABSOLUTE(tss) >> 32) & 0xffffffff)
    tss = .; LONG(0) QUAD(ABSOLUTE(stack_top)) . = tss + 102; SHORT(104)
    gdtr = .; SHORT(55) QUAD(ABSOLUTE(gdt))
    idtr = .; SHORT(4095) QUAD(ABSOLUTE(IDT))
    . = ALIGN(16);
    IDT = .; INCLUDE idt.ld
  } :d
  .bss : AT(ADDR(.bss) - V) { *(.bss .bss.* COMMON) } :d
  /* the kernel's own page tables: frames 4092 (top), 4093 (level 2), 4094 (level 3), see `KTab` in Paging.lean */
  ASSERT(. <= V + 0xffc000, "the kernel is too large")
  . = V + 0xffc000;
  .ptab : AT(ADDR(.ptab) - V) { *(.ptab) } :d
  /* the frames must be at 16 MB, and the bitmap's four words are in front of them */
  . = V + 0x1000000 - 32;
  .kernel : AT(ADDR(.kernel) - V) { *(.kernel) } :k
  /DISCARD/ : { *(.eh_frame*) *(.comment) *(.gcc_except_table*) *(.note.gnu*) }
}
