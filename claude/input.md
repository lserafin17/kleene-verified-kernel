# Input: a program asks for a character

Status: results marked **[Lean]** are checked in `src/Trap.lean`, `src/UserView.lean`, `src/clight/TrapClight.lean`, `KernelMain.lean`, `UserWorld.lean`, `src/asm/KernelAsm.lean`, `WholeAsm.lean` and `WholeTlb.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license.

The kernel could write (`claude/console.md`), but nothing from outside ever reached a program. Since later on 2026-12-28 there is system call 8. The kernel asks an external function `getc` once, and the program finds its answer in rdi and 0 in rax. **Each answer goes to the program that asked for it, once, and to nobody else**, down to assembly and for the whole machine.

## The code

`console` (in `testing/tests10.rs`) has one more answer, and `hear` is new, the 42nd function of the kernel:

    pub fn console(k: &Kernel, why: usize) -> usize {
        if why != 0 || k.frame[16] >= 1 << 47 { return 256; }
        if k.frame[0] == 7 { return k.frame[5] & 255; }
        if k.frame[0] == 8 { return 257; }
        256
    }
    pub fn hear(k: &mut Kernel, x: usize) { k.frame[5] = x; }

The main loop, written in Clight (`KernelMain.lean`):

    while (c) {
      uint64_t w = user(&K, c);
      uint64_t k = console(&K, w);
      if (k < 256) putc(k); else if (k == 257) { uint64_t x = getc(); hear(&K, x); }
      c = trap(&K, w);
    }

`frame[5]` is where rdi of the interrupted program is stored. `serve` answers service 8 with 0 and does nothing else.

**`getc` may answer anything**, all 64 bits. By convention (in the tests) 256 means that nothing has come in. So nobody waits in the kernel: a program that wants to wait asks again.

**The idea that made it small.** For the model of the machine, an answer is something that the program could have computed itself: a register may become anything at any time (`Step.comp`). So every reachable state stays reachable, and no invariant and no theorem about isolation, memory or fairness had to be proved again. What had to be added is the record of what really came in.

## Results

There is now one record of input and output, in one order: `out c` for a character written, `inp x` for an answer of `getc` (`Io`).

In Core MIR, for every reachable state (`Trap.lean`):

- **`hear_ok`, `hear_ends`. [Lean]** `hear` changes one word, never panics and always ends.
- **`call_reads`. [Lean]** After system call 8 with any answer x: the program finds x in rdi, 0 in rax, its other registers as they were; every process keeps its memory and its window, and no frame is taken.
- **`talk_asked`. [Lean]** `Talk` is a history of the machine with this record, each entry with the number of a process. When an entry was made, this process was running and was interrupted by its own system call, 7 with this character or 8; an answer was then given to it. What was read or written before and after is in front of the entry and behind it.

About the kernel as one program, in Clight and, if compilation succeeds, in assembly:

- **`kernel_talks`, `kernel_asm_talks`. [Lean]** At every moment, what `putc` was called with and what `getc` has answered is, in one order, the record of a history of the running system. Only the last entry may still be due, if the last event was a call of `user`.

About the whole machine, with the machine code of `user`, for up to 2^64 calls of `user`:

- **`whole_talk`. [Lean]** While a program or the code of `user` runs, the record of the machine is exactly that of a history of the running system.
- **`whole_reads`. [Lean]** On a processor that remembers translations: a program has 8 in rax and executes `int 128`. When it runs again for the first time, it finds 0 in rax. The first thing that was read or written since then, right behind the old record, is an answer of `getc`, **and that is what it finds in rdi**, whatever other programs have read and written in between. All else is as it was, except in its window. `user_reads` (`UserView.lean`) is the same without the compiler and its license.
- **`event_path`. [Lean]** (`UserView.lean`) Whatever the answer is, there is a path from the system call to the next program. So the theorems aren't about answers that can't occur. `whole_calls_back` holds for system call 8 too.

## Statements that changed

None was removed. Those that say something else than before:

- **`kernel_always`, `kernel_room`** and their versions for assembly: an event is a hand-over, a written character, *or an answer of `getc`*.
- **`kernel_behaves`, `kernel_exit`, `kernel_prints`** and their versions for assembly keep their text, but `Told`, `Sofar` and `chars` are defined with both kinds of events. For an infinite behaviour the last write *or read* may still be due.
- **`whole_writes`** says that the character is the first thing in the record since the call, and as before that exactly this and what others wrote is behind the old output. **`whole_console`, `whole_due`, `whole_all_written`** speak of the written characters in the record (`outs`), since it has answers too.
- **`user_unnoticed`, `user_gives_back`, `user_same_program`, `user_comes_back`** and the `whole_…` theorems of the same kind, `whole_history`, `whole_exit`, `user_never_fails`, `history`, `user_world`, `tlb_…`: the relations in them have one more index, for what is read and written.
- **`Answered`** (`Share.lean`): service 8 is answered with 0 (before: 99).
- The auxiliary lemmas `Rounds.life`, `Story.shows`, `Sofar.prints` and `rounds_prints` have a new hypothesis, that the state is reachable; `Answered.served` now excludes service 8 as well as 7.

Definitions that changed: the code of `serve`, `console` and the main loop; `asked`; `CStep`, `Hist`, `Rounds`, `UGo`, `THist`, `Along`, `Story`, `Told`, `Sofar`, `WStep`, `WLog`, `TWStep`, `TWLog`, `Passes` (the new index); `outer` (`getc` is an external function too). A few auxiliary lemmas were replaced, such as `fine_writes` by `fine_talks`. In the older arrangement of `Entry.lean`, which has neither `putc` nor `getc`, service 8 only answers 0.

## Checks

- **A build from scratch** of the kernel's modules in all three packages, and an axiom audit.
- **Compiled Rust** against Core MIR, C, and assembly with optimizations off and on: test set 10 with 100 new histories in which programs read, 1,354 inputs. In the comparison of the assembly, `console` answered 879 characters, 671 requests for one, and 68,917 times nothing. No differences; 87 panics, all from memory that violates the invariant.
- **In QEMU,** with a new scenario `input`: up to four programs read from the serial port at the same time and write what they get, while the timer interrupts them. Each character must go to exactly one of them, and to each in the order in which they came in. 300 runs with the verified compiler's kernel, 75 without its optimizations, 300 with rustc's: all as they should be. In the first and the last 6,759 characters each were read and 21,015 written.
- **Altered versions:** nine of the main loop (the answer thrown away, read twice, the bound 256, always read, `k` handed over instead of the answer, `hear` without `getc`, `trap` first, no test, the answer in place of the reason), all rejected by the proofs. Of `hear`, `console` and `serve`: 60 of 115 possible changes, 44 rejected; of the other 16, 15 only change a bounds or overflow check that never fails, and one counts frames needlessly for one more service (`mutate10.py 60 hear console serve`). Of the assembly: 60 changes, 50 noticed; the other ten loosen or tighten a bound or an overflow check at a value that doesn't occur in the inputs.

**Found by testing: a kernel that is too slow for its timer.** Without optimizations, 4 of 75 runs didn't end within a minute, all with the shortest interval of the timer, 7 units of 0.84 microseconds. The kernel's own work takes nearly all of that, and programs get about one instruction per turn. This isn't new: the kernel without `getc`, built again for this, does the same at 6 units (scenario `memory`), and at 7 it was at the edge (one scenario took 170,293 system calls instead of 27, and passed). The few instructions that the main loop has more now moved the edge by one unit. With optimizations both kernels get through the same scenario at 5 units and not at 4. The test without optimizations uses 10 units instead of 7 now, and then all 75 runs pass. No theorem says anything about this, as `claude/shares.md` noted before.

## Limits

- **`getc` and `putc` are trusted** in the theorems of this document: what they do with the device, that they come back, keep to the calling convention and leave the kernel's memory alone. Since 2026-12-29 their machine code is proved, with a model of the port, as part of the whole machine (`claude/port.md`).
- **System call 8 doesn't wait.** Since the evening of 2026-12-30 the port interrupts when a character has come in, and that wakes programs that sleep; so a program that gets 256 can sleep and ask again (`claude/sleep.md`). That the port does interrupt is trusted.
- **Who asks first gets the character.** There is no owner of the keyboard, and no program can keep others from reading.
- **One character for each call**: what comes in faster than programs ask for it is lost in the port. Nothing is said about that.
- **What is proved is about answers of `getc`**, not about characters that somebody typed. That there are any, or that a program gets one some day, isn't proved.
- CompCert also allows the address of a global variable as an answer of `getc`; it counts as 0 here (`answ`), as in `claude/external-calls.md`.
- **The line editor of `Tty.lean` isn't in between.** It is still a program of its own (`claude/external-calls.md`).

## Next

1. Done on 2026-12-29: the machine code of `putc` and `getc`, with `in` and `out` (`claude/port.md`).
2. The line editor between `getc` and the programs, with a line buffer in the kernel's structure.
3. Done on 2026-12-30: a program that waits sleeps until something comes in (`claude/sleep.md`).
