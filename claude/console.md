# A console for the kernel: what programs write appears

Status: results marked **[Lean]** are checked in `src/Trap.lean`, `src/UserView.lean`, `src/clight/TrapClight.lean`, `KernelMain.lean`, `UserWorld.lean`, `src/asm/KernelAsm.lean`, `WholeAsm.lean` and `WholeTlb.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license.

**Later the same day input was added (`claude/input.md`).** Since then `console` has a third answer, 257 for system call 8, and the main loop reads a character then. The theorems below hold, some of them in a form that speaks about what is read too; that is noted where it matters.

Until 2026-12-28 the running kernel had no output. Programs could only leave something in memory. Now there is system call 7: the character in the low byte of rdi is written, and the answer is 0. **What the compiled kernel writes is exactly what programs have asked for, each character once and in the same order**, for ever and whatever programs do.

## The code

One new function in `testing/tests10.rs`, the 41st of the kernel:

    pub fn console(k: &Kernel, why: usize) -> usize {
        if why != 0 || k.frame[0] != 7 || k.frame[16] >= 1 << 47 { return 256; }
        k.frame[5] & 255
    }

(This is the version without input.) It says what the program that has just been interrupted asks to be written, or 256. The main loop, which is written in Clight (`KernelMain.lean`), calls it between `user` and `trap`:

    while (c) {
      uint64_t w = user(&K, c);
      uint64_t k = console(&K, w); if (k < 256) putc(k);
      c = trap(&K, w);
    }

`putc` is a second external function. In CompCert's terms a call of it is one event that shows the character, and memory stays as it is (`IOSem` of `claude/external-calls.md`). `serve` answers service 7 with 0 and does nothing else.

**Why not a call of `putc` inside `trap`?** Then every theorem about `trap` would have to speak about histories of events. This way `trap` keeps its specification and its proof, except for one more branch in `serve`.

**The third condition** is there because a program at an address of 2^47 or more ends instead of getting an answer. So a character is written exactly if the call is answered.

## Results

In Core MIR, for every reachable state (`Trap.lean`):

- **`console_ends`. [Lean]** `console` always ends, never panics, leaves the memory as it is, and answers `asked`: the low byte of rdi for system call 7 at a good address, else 256.
- **`call_writes`. [Lean]** After system call 7 the program finds 0 in rax, its character has been written once, and nothing else happens: every process keeps its memory and its window, and no frame is taken.
- **`Prints`, `prints_asked`. [Lean]** `Prints` is a history of the machine with what is written in it, each character with the number of its process. Each of them was asked for by this process: at some moment it was running, and it was interrupted by its own system call 7 with this character in rdi.

About the kernel as one program, in Clight and, if compilation succeeds, in assembly:

- **`kernel_behaves`, `kernel_asm`. [Lean]** Every behaviour is a history of the running system with all events in their places (`Told`): the hand-over to programs, then the character if one is due, then the next hand-over. After any number of events what can be seen is such a history, perhaps with its last character still due (`Sofar`).
- **`kernel_prints`, `kernel_asm_prints`. [Lean]** At every moment the characters written so far are those that programs have asked for, in the same order; only the last one may still be due, if the last event was a call of `user`.

About the whole machine, with the machine code of `user` and a processor that remembers translations (`claude/user-code.md`), for up to 2^64 calls of `user`:

- **`whole_console`. [Lean]** While a program or the code of `user` runs, exactly what the finished calls of `user` ask for has been written. (With input the record has answers of `getc` too, and this is about the written characters in it, `outs`.) `whole_due`: while compiled code runs, at most one character is missing. `whole_all_written`: at the end none is. `tlb_whole_log` carries this to the processor that remembers.
- **`whole_writes`. [Lean]** For one program: it has 7 in rax and a character in rdi, and executes `int 128`. When it runs again for the first time, it finds 0 in rax, its other registers and its memory as they were (except its window), **and its character has been written, right behind everything that had been written before**.
- **`whole_calls_back`. [Lean]** This speaks about something: a program that calls the kernel and doesn't end can always run again, on some path, after at most 17 calls of `user`.
- **`whole_goes_on`. [Lean]** Compiled code still doesn't run for ever without calling `user`, also not by calling `putc` again and again.

## Statements and definitions that changed (with this step; those of the next one are in `claude/input.md`)

- **`kernel_behaves`, `kernel_asm`, `kernel_exit`, `kernel_asm_exit`** say `Told` and `Sofar` where they said `Story`. `Story` has its old definition, and is now about the calls of `user` among the events (`Told.story`, `Sofar.story`). For the infinite case the old text said that the first n events are a history; now it is so except that the last character may still be due.
- **`kernel_always`, `kernel_room`** and their versions for assembly: each event is a hand-over, as before, *or a character*.
- **`Answered`** in `Share.lean`: service 7 is answered with 0 (before: 99). `Served` in `Process.lean`, about `syscall` alone, still says 99, but `serve` never passes 7 on.
- **The kernel's code:** `serve` has one more branch, `console` is new, and the main loop calls it.
- `outer`: `putc` is an external function too. `WStep` and `TWStep` have one more index, the character of the step, and compiled code may call `putc`; `WHist` and `TWHist` are now defined from `WLog` and `TWLog`, which record what is written. The statements that use them kept their text, but for `whole_goes_on`, which says more, and the `none` of `whole_never_fails` and `tlb_whole_never_fails`, which has the new index.

Nothing was removed, and no theorem got a new hypothesis. The proofs in `Entry.lean`, `Tlb.lean` and `UserCode.lean` didn't change.

## Checks

- **A clean build** of the kernel's modules in all three packages, and an axiom audit.
- **Compiled Rust** against Core MIR, C, and assembly with optimizations off and on: test set 10, with 100 new histories in which programs write, 1,254 inputs, at least 64,000 interrupts and 845 characters. No differences; 82 panics, all from memory that violates the invariant.
- **In QEMU,** with a new scenario `console`: up to four programs write random texts at the same time, each with characters of its own, while the timer interrupts them, with garbage in the rest of rdi. The first serial port must show exactly the text of each, in order, and nothing else, in this scenario and in all the others. 280 runs with the verified compiler's kernel, 70 without its optimizations, 280 with rustc's: 30,997 characters, all as they should be. `putc` there is a few lines of Rust, not verified: it waits until the port is ready, and writes.
- **Altered versions:** six of the main loop (the character after `trap`, no test, the bound 255, the reason written instead of the character, `console` called with `c`, nothing ever written) and one of `Told` (no character in the history), all rejected by the proofs. Of `console` and `serve`: 46 changes, 34 rejected, 12 only change a check that never fails (`mutate10.py 30 console`, `mutate10.py 16 serve`). Of the assembly: 60 changes, 51 noticed; the other nine loosen or tighten a comparison at a value that doesn't occur in the inputs.

## Limits

- **`putc` is trusted** in the theorems of this document: that it writes the character, comes back, keeps to the calling convention and leaves the kernel's memory alone. Since 2026-12-29 its machine code is proved, with a model of the port, as part of the whole machine (`claude/port.md`).
- Input: since later on 2026-12-28, see `claude/input.md` for its limits.
- **Anybody may write at any time**, so texts of different programs mix. Only the order within one program is its own.
- **One character for each call.** A call that writes a buffer would walk page tables, as `send` does.
- **The kernel waits while `putc` does.** With a slow port programs lose time; nothing is said about time.
- "Has been written" means that the event has occurred, not that somebody has read it.

## Next

1. Done on 2026-12-29: the machine code of `putc` and `getc`, with a small model of the port (`claude/port.md`).
2. Done on 2026-12-28: input, a service that asks for a character. Open: the line editor of `Tty.lean` in between.
