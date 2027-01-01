# An end for processes

Status: results marked **[Lean]** are checked in `src/Process.lean`, `src/Trap.lean`, `src/Entry.lean`, `src/clight/KernelMain.lean` and `src/asm/KernelAsm.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The kernel with this change has gone through the verified compiler too.

Until 2026-12-25 no process ever ended. A program that had done something wrong was stopped, but kept its number and its memory for good, and so 16 bad programs, or one that asked for enough pages, could stop the system. Now a process that is over gives everything back. This was step 9(g) in the log; `claude/discard.md` prepared it.

## The kernel

A program ends for one of three reasons (`Ended`):

- it asks for it: **system call 6**,
- it does something wrong,
- it would go on at an address in the upper half, where `iretq` would fault.

In all three cases `trap` marks it as one that can't run and calls

    pub fn quit(s: &mut Sys, me: usize)      // discard(&mut s.phys, s.root[me] - 1); s.root[me] = 0; s.len[me] = 0;

`discard` is the function of `Discard.lean`, reused with its proof. Then the scheduler goes on with the next process, or the processor halts. The number of the process can be used again. The kernel has 37 functions now, 7 more.

**A second leak, found on the way.** A `launch` that failed because memory ran out (answer 17) lost the frames that it had taken, up to five. As long as nothing came back anyway, that didn't matter. Now it would have, so `launch` calls `quit` too: **a failed `launch` costs nothing**.

## Results

About the running machine, for every state reached from the start, whatever programs have done:

- **`quits`. [Lean]** When a program ends, there is no such process any more. Every frame that the program could reach, in whatever way, was in use and is free, and at least one more frame is free, for its tables. Every other process is still there, with its page tables, and finds everything as it was, also in its window for messages.
- **`ends_itself`. [Lean]** A process ends only by its own doing. Whatever step of the machine isn't its own end leaves it there.
- **`all_free`. [Lean]** **No memory is ever lost.** Whenever no process is there, all 256 frames are free. Behind it is a new part of the kernel's invariant: every address space belongs to a process (`Tab.all`).
- **`live_able`, `halts_empty`. [Lean]** Every process can run. So when the processor halts, no process is there and all memory is free.
- **`fault_stops`, `born`. [Lean]** A program that has ended never runs again. If a process with its number runs later, then a running program has started it in between with `launch`, at a moment when there was no such process; `call_starts` says that it is a new one.
- **`call_launch_fails`. [Lean]** If `launch` answers 17, at most five frames were free, and exactly as many are free afterwards. (Since 2026-12-27 it never answers 17, see `claude/shares.md`, so this is about nothing any more.)

As a statement about the processor, instruction by instruction:

- **`ends_free` (`Entry.lean`). [Lean]** A program executes `int 128` with 6 in rax, or causes an exception. When the kernel's machine code has come to its end, every frame that the page tables gave to this program is free; and if the processor halts then, all are.

About the assembly that the verified compiler makes:

- **`kernel_exit`, `kernel_asm_exit`. [Lean]** The whole kernel, as an assembly program, ends only when every process has ended, with exit code 0 and all 256 frames free.

All other results hold for the new kernel: it never fails, always answers, keeps processes apart; also the one about assembly, machine code and programs as one machine (`WholeAsm.lean`), and those about a processor that remembers translations (`Tlb.lean`). The proofs in `Tlb.lean`, `UserWorld.lean` and `WholeAsm.lean` did not change at all. For remembered translations that matters most here: the frames of a program that has ended soon belong to others, and no old entry leads anybody there, because CR3 is written before the next program runs.

**Not vacuous. [Lean]** An example in `Trap.lean`: the first program asks for its end at once; then the processor halts with 256 free frames, and before there were fewer.

## Statements that changed

**Some main theorems say less than before, because what they said is no longer true.** Programs never changed, and stayed for ever; now they can end.

- **`text_stays`, `first_program`** (`Trap.lean`), **`system_text`** (`Process.lean`): programs don't change *as long as they don't end*. In `Trap.lean` this is `Stays p q s s'` (any steps, none of which ends process `q`) in place of `Life`; in `Process.lean` the hypothesis `.quit q ∉ as`.
- **`same_program`, `first_stays`** (`Entry.lean`): the same, with `Lasts` in place of `Later`. After a program's end its top table may belong to another program, so "the same page tables" no longer means "the same program".
- **`kernel_always`, `kernel_asm_always`**: the example in them, that the first process still finds the image, has the condition `Stays` too. In return they now name the state after `boot` and the history that leads to each event.
- **`fault_stops`**: before, "never again a program with this number"; now, "only one that was launched since". It covers system call 6 too, and `quits` says what else has happened.
- **`call_returns`**: a new hypothesis, that the call isn't number 6. That one doesn't return.
- **`trap_keeps`** (a lemma): the process that `trap` ends is excepted.
- **Definitions:** `Handled`, `Trapped`: the third case ends the process, and `s.r 0 = 6` belongs to it; before, 6 was an unknown service with the answer 99. `Launched`: in the case 17 as many frames are free as before. `Tab` and `KOk`, parts of the invariant, demand more. `Mapped` and `Loaded` also say that new frames belong to the address space they were asked for (`Grew` in `Paging.lean`), so `map_correct` says more. In `Process.lean` a history can contain `Act.quit`, so the theorems there speak about more histories.
- `undisturbed`, `unnoticed`, `gives_back`, `turn` and all others have their old text. While a process does nothing itself, it can't end, so nothing had to be added.

## Checks

- **Clean builds** of all files that changed or that depend on them: the main package from `Paging.lean` to `Tlb.lean` and `UserCode.lean`, `UserWorld.lean` in `clight/`, `WholeAsm.lean` in `asm/`. Axiom audit: standard axioms only. The 37 functions in the Lean files are what the translator makes of `tests10.rs`.
- **Compiled Rust against Core MIR:** set 9, 1,517 inputs with 9,236 system calls and 651 calls of `quit`, 34 of them from a `launch` that failed; set 10, 1,064 inputs with 21,879 calls of `trap` and 752 of `boot`, in which 2,153 processes end. No differences, in results or memory. 210 and 88 inputs end in a panic, all from memory that violates the invariant. New in both: histories in which many processes run one after the other, more than there are numbers or frames.
- **The verified compiler's code** against compiled Rust on the same 1,064 inputs: as C, and as assembly with optimizations off and on. No differences.
- **In QEMU:** 240 runs with rustc's kernel (82,722 system calls, 58,102 interrupts by the timer, 3,740 errors, 7,645 processes that ended) and 240 with the verified compiler's (84,325, 90,602, 3,740 and 7,645). All as they should be. At the end of each run no process is there and no frame is in use. New: two programs that start 300 processes one after the other, each with pages far apart, which end in turn by system call and by error. Since the kernel frees a program's memory, a few unverified lines look at its results just before (`note` in `testing/boot/kernel.rs`).
- **Kernels with a mistake,** seven of them, in QEMU: pages not freed, the top table not freed, the first 511 entries forgotten, the number not given back, nothing given back, the ended program goes on: all noticed. The seventh, a failed `launch` that loses its frames, is never met there; test sets 9 and 10 notice it.
- **Altered versions:** all 24 changes of `quit` in one place. The proofs reject 15; the other nine only loosen a bounds check that never fails there. (`testing/mutate9.py 999 quit`) **Not done:** the same for the new `trap` and `launch`. It was planned, but the run ended before; `mutate10.py` has the new kinds of change for it.
- **Altered assembly:** 60 changes of one instruction, 47 noticed. Nine of the others loosen a check that never fails; two change answers that can't occur; one uses a register that apparently is 0 already; and one maps the image from an address 8 bytes further on, which is the same page unless the program starts in the last 8 bytes of one, and the inputs don't try that.
- A mistake of the test harness, found before use: `Tests10.lean` tabulated 60 locals, and `trap` has 64 now.

## Limits

- **While it runs, a program could still take everything.** That was so until 2026-12-27; now every process is guaranteed a share of the memory (`claude/shares.md`). Nothing limits how many processes a program may start: it can still take all 16 numbers.
- **Nobody can end another program**, not even the one that started it. Since 2026-12-29 the program that has started another one learns that it is over, if it asks (`claude/children.md`), but not why. There is no exit code.
- **Numbers are used again.** Whoever sends to a process number may reach a new process that has the number now, if that one has opened a window.
- **`quit` takes a while:** `discard` looks at every entry of every table, with interrupts disabled: 511 + 3 · 512 entries for a small program. No bound on the time is proved.
- **The contents stay in the frames** until they are used again. No program can read them; `new_frame` fills a frame with zeros first.
- `quits` says which frames are free now in terms of what the program could reach, and "at least one more". The exact number is in `Discarded.frees`, but there in terms of the kernel's invariant.
- As before: one processor, no interrupts inside the kernel, and the trusted parts listed in `claude/entry.md` and `claude/kernel-clight.md`.

## Next

1. Done on 2026-12-27 for frames, not for children: `claude/shares.md`.
2. Done on 2026-12-29: a way for the parent to learn that a child has ended (`claude/children.md`).
3. `WholeAsm.lean` with a processor that remembers translations (step 9(k) in the log).
