# Remembered translations, and unmapping

Status: results marked **[Lean]** are checked in `src/Tlb.lean`, `src/Unmap.lean`, and for the last section in `src/TlbBytes.lean`, `src/asm/TlbRuns.lean` and `src/asm/KernelTlb.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms; the files in `asm/` depend on code under INRIA's non-commercial license). The model of the processor is trusted; it was compared with an emulator, not with a real processor.

**Since 2026-12-30 the kernel in the finished file, as bytes and from the loader on, has this processor too:** see "On the machine of bytes" below.

A processor remembers translations of addresses (TLB) and parts of them, and it may walk through the page tables ahead of time. So after a page is taken out of an address space, a program may still reach it for a while, although the tables in memory say otherwise. Until now the models left that out, which was harmless only because nothing was ever unmapped. This was step 9(c) in the log.

There are two parts: the processor's memory of translations is in the model now, for the machine code of the kernel, and the kernel's theorems hold with it. And the function `unmap` is written and verified. Later on 2026-12-25 the system call `release` was built on it, see `claude/release.md`; the proofs about remembered translations stayed as they are.

## The model

**At each of the four levels of a walk, the processor may use any contents that the entry has had since CR3 was last written** (`walkO`, `Uses`). That includes every translation that it can have remembered since then, every part of one, and every mixture. It is simpler than the real rules, and allows more. For example, a real x86-64 processor doesn't remember that a page was missing; the model lets it.

Writing CR3 makes the processor forget everything. That needs `CR4.PGE = 0` and `CR4.PCIDE = 0`, as the start-up code of the tests sets them. With one processor nobody else has to be told.

The machine (`TGo`) is that of `Entry.lean` with this past. A program writes wherever old entries lead it. **While compiled code runs, it may write anything to the page tables on its way**, and the processor may remember any of that. New ways to fail: an old entry leads the kernel elsewhere than the tables do, in its own code (`Right`), while compiled code runs, or while a program runs, when an interrupt may come at any moment (`Finds`). `kernel_range` shows that this covers every address that the kernel's code uses.

`UGo` is the same for the machine of `UserCode.lean`, where user mode is a function that the compiled kernel calls. (Since 2026-12-28 it also has what is written and read between two calls as an index, `claude/input.md`.)

## Results about the kernel's machine code

- **`tlb_never_fails`, `tlb_user_never_fails`. [Lean]** Nothing goes wrong, in either arrangement: what `never_fails` and `user_never_fails` say, and no old entry ever leads the kernel astray.
- **`tlb_current`, `tlb_user_current`. [Lean]** While a program runs, whatever the processor remembers is current: every address, for every kind of access, leads where the tables in memory say now.
- **`tlb_reach`, `tlb_is_go`, `tlb_hist`. [Lean]** So the machine with a memory of translations does nothing that the machine without it doesn't do, and all theorems of `Trap.lean`, `Entry.lean` and `UserCode.lean` hold for it: isolation, saved registers, programs that don't change while they last.
- **`tlb_unnoticed`. [Lean]** As an example of that, a program doesn't notice an interrupt, whatever entries the processor uses before and after.

**Why it works.** The kernel writes CR3 on every way in and on every way out. In between, two different things help. While a program runs, no table changes, because no program can reach one (`Good.confined`). While compiled code runs, tables do change, but CR3 names the kernel's own tables, and those on the kernel's way lie outside of the memory that the code manages. The proof of the second point uses only what `Ready` already demanded (`own_finds`): if the kernel finds itself whatever is in the frames, then no table on its way is in the frames.

**None of this uses that nothing is unmapped.** So the proofs stayed as they are when a system call began to unmap pages. No `invlpg` is needed. `tlb_gives_back` says it for that call: after it, no entry from the past leads the program to the page.

**Not vacuous. [Lean]** The examples in Part 6 take a page from one program and give its frame to another. By the tables the first program finds nothing any more, but a processor that remembers the old translation, or only its last entry, lets it write into the other program's page. With a model in which writing CR3 forgets nothing, the proofs fail. And with a program's top table in CR3 while compiled code runs, `Finds` is false.

## `unmap`

    pub fn unmap(m: &mut Phys, root: usize, va: usize) -> u8        // 0: done, 1: no such address, 2: not mapped

It walks through the tables without creating any, writes 0 into the last entry, and marks the frame as free. The tables on the way stay, even if they are empty. The frame keeps its contents; `new_frame` fills it with zeros before it is used again.

- **`unmap_correct`, `unmap_ends`. [Lean]** For every address, in any larger memory, the code as compiled by rustc 1.100.1 never panics, does nothing undefined and always ends, and does what `Unmapped` says.
- **`Unmapped.answer`, `gone`, `others`. [Lean]** It answers 0 exactly if the page was mapped. Then every access of the program there faults, by the tables in memory; and every other address of every address space leads to the same place, with the same contents.
- **`Unmapped.frees`. [Lean]** Exactly one more frame is free.
- **`Unmapped.stale`. [Lean]** What a processor may still do that remembers: reach a frame that is free.
- **`Good.unlink`. [Lean]** The invariant holds after an entry is taken out, for a page or for an empty table. The second case is used by `discard`, which gives back a whole address space (`claude/discard.md`). An example shows that taking out a table that still has entries breaks the invariant.

`free` is that of `Frames.lean`, reused with its proof. `step`, which finds the next table, is verified in the same file; `Process.lean` uses this module, `step` included. The module has only these three functions.

## Checks

- **Clean build** of both files with everything they import, and an axiom audit. No existing Lean file, definition or statement changed.
- **Compiled Rust against Core MIR:** 2,000 inputs with 3,216 calls of `map` and 3,212 of `unmap` (598 done, 1,693 not mapped, 530 no such address, the others panicking or after a panic), among them address spaces with few free frames, where a frame that is given back is used again as a page or a table. No differences, in results or memory. 521 inputs end in a panic, all with arbitrary memory and arguments. (`testing/tests13.rs`)
- **Remembered translations against QEMU's emulation,** as packaged in Unicorn: 2,573 cases. The guest reads an address, writes to its page tables what compiled `map` and `unmap` changed, and uses the address again. In 868 cases it did so at once: 220 times the emulator used an old entry, as the model allows, and never did anything that the model doesn't allow. In 1,705 cases it wrote CR3 first, with the same top table or another one: it always did what the tables in memory say, also in the 571 cases where an old entry would have made a difference. These accesses are in ring 0. (`testing/tlb.py`)
- **Altered programs:** all 79 changes of `unmap` in one place. 63 rejected; the other 16 change only an overflow or bounds check that never fails there. (`testing/mutate13.py`)

## On the machine of bytes

2026-12-30, step 9(j5g). Until then the theorem about the kernel in the finished file (`kernel_loaded`, `claude/start.md`) was about a processor that uses the page tables as they are in memory at each moment. `src/asm/WholeTlb.lean` had remembered translations, but on a machine whose memory consists of parts, and on which compiled code runs in CompCert's semantics.

**The machine** (`TStep` in `TlbBytes.lean`) is that of `StartUp.lean`, which executes the bytes in its memory and finds the way into the kernel, at each interrupt, in tables in this memory. Added is the past: what memory was at all moments since CR3 was last written. A step is one of that machine, and besides:

- **`stale`:** it fails if any combination of old entries leads the kernel elsewhere than the tables in memory do, or nowhere, at any address that the kernel can get at now. That covers the next instruction, its operands, stacks, and the tables that the processor reads at an interrupt, also while a program runs. Since 2026-12-31 it also fails if old entries would let the kernel write to its code or execute data (`claude/rights.md`), and `Current` says of the tables in memory too that they give the kernel exactly its rights.
- **`write`:** a program writes a byte wherever old entries lead it. (What it reads is anything, as before.)
- After an instruction that writes CR3 the past consists of this moment; after any other step it has one more moment.

**Results.**

- **`kernel_remembers`, `Opt.kernel_remembers`. [Lean]** What `kernel_loaded` says, word for word, on this machine, from the loader on and for ever, for every image. When 64 bits are reached, the processor may remember whatever memory was at any moment since the loader started the kernel. And at every moment after that whatever it remembers is current (`Current`): every combination of old entries leads the kernel, and a program that runs, where the tables in memory lead them.
- **`tlb_starts`, `Opt.tlb_starts`. [Lean]** The same from the first instruction at a high address on, whatever the processor remembers then, if the kernel's own page tables were always there.
- **`WorksT.finds`. [Lean]** What a program finds in its memory is what `Trap.lean` says (`Trap.sees`), whatever old entries the processor uses. So the theorems there about isolation, given pages, pages given back and the image hold.
- **`not_right`. [Lean]** If at a moment that the processor remembers the top table in use didn't have the kernel's entry, the machine can fail. So a kernel that builds a new top table and loads it would fail on a processor that doesn't forget at that point; the theorem isn't true for trivial reasons.

The hypotheses are those of `kernel_loaded`, and can be met (`loaded_there`).

**How.** `Held` is what is known of the past, in two cases. If CR3 names the kernel's own top table, only this table and the two below it matter, and nobody writes to them; compiled code may change all others. If CR3 names that of a program, no table of any address space has changed since, because only `user`, the program and interrupts run then (`inside_held`; the new part is `lead_spaces`: the tables are in order during the whole call of `user`, not only while the program runs). Then every step is one of `StartUp.lean` (`tstep_is`).

**A definition changed: `Proc.at` in `OneCpu.lean`**, which says at which addresses the kernel may read, write and execute. It now asks for an address in the gigabyte that the model has at `KV`. Before, address 0 also passed if the page tables lead it to the physical address 0, though the model's byte for address 0 is another one; the page tables do that during the first instructions with 64 bits, until the entry for low addresses is gone. The machine now fails in more cases, so every theorem about it says more than before, with the same text. The kernel never did this, so no proof had to change but one of four lines.

**Checks.** All five packages built (the new files, and what depends on the changed ones, on top of a build from an empty folder in the same run), axiom audit. Altered definitions and statements: 46 rejected, three controls accepted; many of the 46 only because a hypothesis that was removed is used. No code changed; the bytes of the theorems were compared with the file again, and 32 runs in QEMU, looked at from the first instruction on, were as before. The model wasn't compared anew with an emulator; it is the one described above.

**Trusted:** that writing CR3 makes the processor forget all translations when CR4 has neither PGE nor PCIDE; that switching paging on does so too; and that there is one processor. That CR4 has neither bit after the first fifteen instructions is proved (`State.long`), and the machine has no instruction that could change CR4 later.

## Limits

- The system call `release` takes pages that a program can write, no pages of code and no tables (`claude/release.md`).
- Since 2026-12-28 the whole machine, with the assembly of the compiler, has this processor too: `src/asm/WholeTlb.lean`, see `claude/user-code.md`. What compiled code writes to the tables on its way is left open there as well ("anything"), so nothing is said about the order of its writes.
- **An emulator isn't a processor.** QEMU remembers whole translations only, no parts of walks, and doesn't walk ahead. The mixtures that the model allows are more than it ever does. That they include everything a real processor does is by reading the rules of the architecture, not by a test.
- **CR4 isn't in the older models** (`Tlb.lean`, `WholeTlb.lean`). If the start-up code allowed global pages or tagged translations, they would be wrong. For the kernel in the finished file it is proved that it doesn't, see above.
- **One processor.** With several, unmapping needs messages between them.
- Nothing is said about memory that is remembered in other ways, such as data in caches, or about timing.
- `unmap` trusts the number of the top table, as `map` does. Empty tables aren't given back, except together with the whole address space (`claude/discard.md`).

## Next

1. Done: a system call that unmaps a page of its caller (`claude/release.md`).
2. Done: an end for processes (`claude/exit.md`). Again the proofs here stayed as they are. The frames of a program that has ended soon belong to others, and no old entry leads anybody there, because CR3 is written before the next program runs.
3. Done (2026-12-28): the whole machine with `UGo` in place of the earlier steps (`tlb_whole_never_fails`, `whole_unnoticed`, `whole_gives_back`).
4. Done (2026-12-30): the machine on bytes, from the loader on (`kernel_remembers`).
5. Done (2026-12-30): `whole_unnoticed`, `whole_gives_back` and the others as statements about the machine on bytes, from the loader on (`kernel_notices` in `src/asm/KernelNotices.lean`, see `claude/user-code.md`).
