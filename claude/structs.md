# Structures; a kernel structure with a page table

Status: results marked **[Lean]** are checked in `src/` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). This extends every layer, from Core MIR to assembly.

## What was added to the language

- **Structures behind a pointer or reference.** Fields can be integers, bools, pointers, arrays of these, and other structures. There is one new expression, `field p k`: the address of the field that starts at cell `k`. Loads and stores are the old ones, so adequacy and the frame theorem hold without change. `&mut s.f` is covered.
- **Newtypes**, structures with a single scalar field such as `struct Pte(u64)`. The translator treats them as that scalar, so they also work by value, as arguments and results, and in arrays.

In Core MIR a structure is a row of cells, one per scalar. In Clight each scalar has its real byte offset, by C's layout rules (`lay` in `clight/ClightGen.lean`), which `repr(C)` promises in Rust. `mir2lean.py` refuses other structures without `repr(C)`, because rustc may reorder their fields.

- **`lay_ok`. [Lean]** In every supported layout the scalars are aligned, in order, don't overlap, and stay within the size. (`clight/Layout.lean`)
- **`PR.field`. [Lean]** The translated address of a field is where the layout puts it, so the simulation theorem `sim` covers structures. Its statement is unchanged.

## The kernel structure

    struct Pte(u64);                                   // bit 0: in use; frame number from bit 12
    #[repr(C)]
    struct Kernel { used: u32, map: [u64; 4], table: [Pte; 512] }

`map_page(k, v)` gives page `v` the first free frame, using the allocator of `Frames.lean` on `k.map`. `unmap_page(k, v)` takes it back. The specification speaks about a partial function `T` from pages to frames. The invariant `KInv` says that

- the table encodes `T`;
- a frame is marked as used in the bitmap **exactly if** some page has it;
- **no two pages have the same frame**;
- `used` is the number of pages that have a frame.

Results, for the code that rustc 1.97.0 emits (`src/Kernel.lean`):

- **`map_correct`. [Lean]** Either page `v` gets the first frame that no page has, and nothing else changes; or it returns false and nothing changes, because the page has a frame already or none is left. Panics only if there is no page `v`.
- **`unmap_correct`. [Lean]** Takes back that frame and nothing else. The invariant rules out that `used -= 1` underflows, or that `used += 1` overflows.
- **`isolated`. [Lean]** Said about the bits in memory: if two different entries are both present, they name different frames.
- **`KInv.zero`. [Lean]** Memory full of zeros satisfies the invariant with no page mapped. So the invariant can be met.

## To assembly

`ClightBoot.lean` now allows any supported structure or array as static memory (`static_behaves`, `static_terminates`, `asm_static_behaves`, `asm_static_terminates`). The earlier theorems for arrays are special cases, with unchanged statements.

- **`kstart_clight`, `kstart_asm`, `kstart_asm_runs`. [Lean]** A client maps pages 3 and 7, unmaps 3, and maps 9. The whole program, with a static `Kernel` full of zeros, always ends with exit code 36 and has no other effect: two pages mapped, page 7 to frame 1 and page 9 to frame 0. For assembly this assumes that compilation succeeds (tested, not proved). That the translation to Clight succeeds is proved (`compiles`).

## Automation

- `mir_call` now takes an array out of a larger memory and puts it back, so passing `&mut k.map` needs no work by hand.
- **`condAt_leaf`. [Lean]** A function that calls nothing keeps its verified specification in any other module. `alloc` and `free` were reused from `Frames.lean` this way. For functions with calls there is no such theorem yet.
- By hand for the two main functions: which auxiliary values go into each call, and the lemmas on how `KInv` changes. No loop annotation was needed beyond the one in `alloc`.

## Checks

- **Compiled Rust against Core MIR, translated C, and assembly with optimizations off and on:** 5,900 new inputs (the kernel functions, and a structure with padding, nesting, an array and a pointer), 1,484 of them panicking. No differences. With the four earlier sets, which were repeated, 78,106.
- **Layout:** `testing/tests5.rs` makes rustc check the offsets that `layout` proves for `Kernel`, and others. The C harness passes ordinary C structures to the translated code.
- **The kernel** was built and run: exit code 36.
- **Altered kernels:** 99 programs with one change each. The unchanged proofs rejected 74. The other 25 behave the same: 22 change a check, a shift amount used only in a check, or an array bound, where that decides nothing; 1 subtracts a number that is always 0 instead of adding it; 2 swap the terms of a sum.
- **Altered layout:** without padding, the proofs fail.
- **Altered assembly:** 59 changes, 51 noticed, the other 8 equivalent (such as x mod 64 < 64).

## Limits

- Structures by value, and enums, were added later; see `claude/enums.md` for what they may contain. So were arrays of structures and arrays of arrays; see `claude/tables.md`. No generics, no slices. No recursive structures such as linked lists, because the types here are finite.
- The definitions of structures are read from the Rust source with simple pattern matching, in the trusted translator. It checks each accessed field's type against the MIR.
- A null pointer has no counterpart in Core MIR, so a pointer field in static memory counts as uninitialized until it is written.
- **The page table is not yet a real one.** One level, 512 entries, frame numbers below 256, no permission bits, and nothing says that the processor uses it. Isolation is a statement about the entries, not about what a program can access. A page table for which it is, in the format of x86-64, came later; see `claude/paging.md`.
- The bitmap still has 256 frames, and nothing protects the structure from interrupts or other processors.
- Everything under "Limits" in `claude/assembly.md` still holds.
