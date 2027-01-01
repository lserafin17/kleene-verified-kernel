# Giving pages back

Status: results marked **[Lean]** are checked in `src/Process.lean`, `src/Trap.lean`, `src/Entry.lean` and `src/Tlb.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The kernel with this system call has gone through the verified compiler too (`src/clight/`, `src/asm/`).

Until 2026-12-25 nothing in the running kernel was ever given back. Now a program can return a page, and its frame can be used again by anybody. This was step 9(c) in the log; `claude/tlb.md` prepared it, with a verified `unmap` and a model of a processor that remembers old translations.

## The system call

    pub fn release(s: &mut Sys, me: usize, va: usize) -> usize {
        if me >= 16 { return 4; }
        let a = s.root[me];
        if a == 0 { return 4; }
        if find(&s.phys, a - 1, va, true) == 131072 { return 6; }
        unmap(&mut s.phys, a - 1, va) as usize
    }

It is service 5, with any address in the page in rdi. Answers: 0 done, 6 no page there that the program can write. (4, no such process, can't happen when a program calls.)

**Decision: only pages that the program can write.** Pages of code are refused. The reason is what the theorems about programs say: `text_stays`, `first_program` and `same_program` promise that no program ever changes, and that what could be fetched as an instruction can always be fetched. With this restriction they keep their exact text. The price: a page that was published can't be given back while the process exists. When it ends, those frames come back too (`claude/exit.md`). Since then these three theorems have the condition that the program doesn't end.

## Results

About the running machine, for every state reached from the start:

- **`call_releases`. [Lean]** If a program finds 0 in rax, there was a page at the address. Now every access there faults, for reading, writing and executing, at each address in the page. Every other address of the program is as before. And exactly one frame more is marked as free.
- **`call_release_answers`. [Lean]** For addresses below 2^47 the answer is 0 exactly if the program could write there, by the processor's own rules, and else 6. (Above, `mmap` gives no pages.)
- **`undisturbed_faults`. [Lean]** **Nobody else gives a process a page or takes one from it.** While a process does nothing itself, an address faults afterwards exactly if it did before, also in its window for messages. This is new, and was needed for the next statement: `undisturbed` left the window open.

The same for any history of system calls, without registers, in `Process.lean`: `system_releases`, `system_release_answers`, and

- **`system_undone`. [Lean]** `mmap` for a writable page and then `release` always succeeds, and the process finds everything exactly as it was before both.

As a statement about the processor, instruction by instruction:

- **`gives_back` (`Entry.lean`). [Lean]** A program executes `int 128` with 5 in rax. Any number of steps later, whatever other programs have done, it runs again for the first time and finds 0 in rax. Then every access to the page faults, its other registers, rip and flags are as they were, and so is every other word that it finds, except in its window.
- **`tlb_gives_back` (`Tlb.lean`). [Lean]** The same for a processor that remembers translations: whatever entries from the past it uses, every access to the page faults. **No instruction that forgets a single translation (`invlpg`) is needed**, because the kernel writes CR3 on every way in and out.

And every earlier theorem holds for the new kernel, with its old text: it never fails, always answers, keeps the processes apart, and programs never change. That includes the results about assembly (`kernel_asm`, `whole_never_fails`, `whole_history`): the compiler's assembly of the new kernel, the machine code of `user`, and the programs, as one machine.

As `claude/tlb.md` expected, the proofs about remembered translations did not change at all.

## What changed in the sources

- `Unmap.lean` now comes before `Process.lean`. The function `step`, with its proof and a few facts, moved there from `Process.lean`; names are the same. In `Unmap.spec` the contract of `step` is written out instead of taken from `Process.lean`. The main theorems about `unmap` have their old text.
- `Process.lean`: `Served` has a service 5, so 5 is no longer an unknown number (answer 99). Everything that speaks about `Served` speaks about more. The whole kernel has 30 functions now, 3 more. `Aux.step` is gone; `find` uses the contract in `Unmap.lean`.
- `Served.kept'` and `Inv.away'` are stronger versions of `Served.kept` and `Inv.away`, which follow from them.
- `clight/TrapClight.lean`, `KernelMain.lean`: the three functions with their types, and the new positions of `trap` and `boot` in the module (26 and 29). No proof changed there, nor in `UserCode.lean`, `UserWorld.lean`, `KernelAsm.lean` and `WholeAsm.lean`.

## Checks

- **Clean builds** of everything that changed, with all it imports: `Unmap.lean` to `Tlb.lean` in the main package, `UserWorld.lean` in `clight/`, `WholeAsm.lean` in `asm/`. Axiom audit: standard axioms only. All 30 functions in the Lean files are what the translator makes of `tests10.rs` now.
- **Compiled Rust against Core MIR:** 1,508 inputs with 8,424 system calls, 961 of `release` (354 done, 540 refused, 56 without such a process), among them histories in which no frame is left until a page comes back; and 1,004 inputs with 16,494 calls of `trap` and 644 of `boot`. No differences; 199 and 65 inputs end in a panic, all from memory that violates the invariant. Set 13 (`unmap` alone, 2,000 inputs) again: no differences.
- **The verified compiler's code** against compiled Rust on the same 1,004 inputs: as C, and as assembly with optimizations off and on. No differences.
- **In QEMU:** 220 runs with rustc's kernel (54,030 system calls, 32,623 interrupts by the timer, 1,565 errors) and 220 with the verified compiler's (55,084, 58,734 and 1,565). All as they should be. New: programs give pages back, ask again and find zeros; go 300 times through asking and giving back, more often than there are frames; try to give back their own code; and two that read or write a page right after giving it back, which stops them.
- **The test programs notice mistakes:** a kernel that leaves the entry in the table, one that doesn't free the frame, and one that also takes pages of code. All three were noticed.
- **Altered versions:** all 23 changes of `release` in one place, 20 rejected; the other three loosen a bounds check that never fails there. All 79 of `unmap` again: 63 rejected, 16 that loosen a check, as before. All 32 of the new `syscall`: all rejected. Of 60 altered assembly programs 45 were noticed; of the others, twelve loosen a check that never fails, two change what happens for a caller with the number 16, which doesn't exist, and one uses a register that apparently is 0 already.
- The machine code of `user` is unchanged; 240 calls of it in single steps in the new kernel, 17,279 states, no differences from the model.

**A gap in the earlier tests, found and closed.** In test set 10, the only one that compares the whole kernel as assembly, a count found just two delivered messages: nearly every `send` was refused. An altered copy loop in assembly went unnoticed for that reason. The set has 120 new histories in which most calls succeed; now 276 messages arrive, and 470 pages are given back. The proofs were never affected, and set 9 tested messages in Core MIR all along.

## Limits

- **Pages of code stay** while the process exists, and so do tables, even empty ones. A program that maps pages far apart uses up frames that only its end gives back (`claude/exit.md`).
- **The contents stay in the frame** until it is used again. No program can read them there, and `new_frame` fills it with zeros first, but nothing says that they are erased.
- **A window for messages stays open** if its page is given back. Then `send` answers 7, and the window is closed.
- **`system_undone` is about one process's view.** That the number of free frames returns to its old value isn't true in general, because tables stay.
- That `mmap` succeeds after a `release` isn't a theorem when hardly any frame is left. Since 2026-12-29 it is stated how many frames `map` needs, and that it succeeds if they are free (`Mapped.enough` in `Paging.lean`; for a page whose tables have stayed that is one frame), but nobody has put the two together. The tests show it, also with no other frame left.
- `WholeAsm.lean` still has the processor of `Entry.lean`, without remembered translations. For the two other machines they are covered. This is step 9(k).
- One processor. With several, the others would have to be told before the frame is used again.
