# Giving back an address space

Status: results marked **[Lean]** are checked in `src/Discard.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). Since later on 2026-12-25 the running kernel uses the function, down to assembly: see `claude/exit.md`.

A process can give back pages that it can write (`claude/release.md`). Its pages of code and its tables stay while it exists. This is the first part of step 9(g) in the log: a verified function that takes a whole address space apart. The second part, the kernel around it, is `claude/exit.md`.

## The code

    pub fn discard(m: &mut Phys, root: usize)      // all pages, all tables, and the top table itself

It works from the bottom up. `child` reads which frame an entry names, `unlink` writes 0 into the entry and frees that frame. `empty1` does this for all 512 entries of a table of level 1; `empty2` and `empty3` first empty the table below each entry. `discard` does the same for the first 511 entries of the top table, because the last one is the kernel's, and then frees the top table.

Three functions of the same shape instead of one that calls itself: `Total.lean` asks for modules without recursion, and so does the bound for the kernel's stack that is still to come. `free` is that of `Frames.lean`, reused with its proof.

## Results

- **`discard_correct`. [Lean]** For every address space, in any larger memory, the code as compiled by rustc 1.100.1 never panics and does nothing undefined. Afterwards the kernel's invariant holds, so the kernel can go on, and `Discarded` says what changed: no frame belongs to the address space any more, and every other frame keeps its role and its contents.
- **`discard_ends`. [Lean]** It always ends.
- **`Discarded.gone`. [Lean]** Every frame that was one of its pages or tables is free.
- **`Discarded.others`. [Lean]** Every address of every other address space, for every kind of access, leads to the same place with the same contents, by the processor's own rules.
- **`Discarded.frees`. [Lean]** Exactly as many frames become free as belonged to it, and that is at least one.
- **`Good.no_leak`. [Lean]** Every frame in use belongs to an address space that exists. So no frame is lost, and when the last address space is given back, all 256 frames are free (`Discarded.last`).
- **`Discarded.room`, `Mapped.enough`. [Lean]** After `discard` there is a free frame, so by `new_space_correct` a new address space can be made. And `map` can't run out of memory if five frames are free. (`claude/release.md` listed the lack of such a statement as a limit.)
- **`Discarded.stale`. [Lean]** What a processor may still do that remembers translations: reach frames that are free now. In the kernel's machine code CR3 is written before any program runs again, and `Tlb.lean` proves that this is enough, whatever compiled code does to the tables.

**Not vacuous. [Lean]** With the two address spaces of `Paging.lean`, five frames each, ten frames are in use before and five after, and the second program reads what it read before. Some memory contains them, so the assumptions can be met. Freeing only the top table breaks the invariant.

## The proof

The invariant of `Paging.lean` gives every frame one role: a level and a part of the addresses, in one address space. `Below` says that a role lies below certain places of a level, and `cut` takes the roles below them away. So "everything below the first `i` entries is gone" is one expression, `cut own r k (π*512) (π*512 + i)`, and the same at every level. Three lemmas move it one entry further: the entry was empty (`cut_skip`), it named a page (`cut_page`), or a table that is empty now (`cut_table`). The four loops then have nearly the same proof.

That a table is empty before it is freed needs no annotation: its entries could only name frames that have lost their roles (`emptied`).

Each loop is proved once, for both purposes: with the condition that the number of entries left gets smaller, from which the ordinary obligation follows (`body_below`).

`Unmap.lean` had prepared `Good.unlink` for empty tables; it is used here for the first time in that case.

## Checks

- **Clean build** of `Discard.lean` with everything it imports, and an axiom audit. No existing Lean file, definition or statement changed.
- **Compiled Rust against Core MIR:** 1,200 inputs with 1,333 calls of `discard`, 1,619 of `new_space`, 2,732 of `map` and 306 of `child`. No differences, in results or memory. In histories where frames are reused, 868 pages were mapped after an address space had been given back, some with only five to nine frames in all. 342 inputs end in a panic, all from arbitrary memory and arguments, where entries may name each other's tables or nothing sensible. (`testing/tests14.rs`)
- **The inputs notice mistakes:** six altered versions of the Rust code (the kernel's entry taken too, the top table kept, entries left in place, pages forgotten, the last page forgotten, bits 52 to 63 not removed) all differ, on 215 to 677 inputs.
- **Altered programs:** all 99 changes in one place of the six new functions. 93 rejected; the other six change only a bounds or shift check that never fails there. (`testing/mutate14.py`)

## Limits

- The caller must name the top table of an existing address space; `discard` trusts the number, as `map` and `unmap` do. In the kernel it comes from the table of processes, which is proved to be right.
- **The contents stay in the frames** until they are used again. `new_frame` fills them with zeros first.
- It looks at all entries of every table: a program with one page costs 511 + 3 · 512 of them. While it runs there are no interrupts, and no bound on the time is proved.
- One processor.

## Next

An end for processes: done, see `claude/exit.md`. Open is a limit on how many frames one process may have. Without it, a process can still take everything while it runs.
