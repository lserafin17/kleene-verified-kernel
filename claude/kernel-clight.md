# The kernel as one program, down to assembly

Status: results marked **[Lean]** are checked in `src/clight/UserCall.lean`, `TrapClight.lean`, `KernelMain.lean` and `src/asm/KernelAsm.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The last one depends on files under INRIA's non-commercial license, like everything in `src/asm/`.

The machine code of `user` is proved too since 2026-12-25, together with this program as one machine: `claude/user-code.md`.

The kernel of `claude/traps.md` and `claude/loading.md` (processes, system calls, messages, interrupts, scheduler, loading of programs; 27 functions, since later on 2026-12-25 37, with `release` of `claude/release.md` and an end for processes, `claude/exit.md`, since 2026-12-27 40, with shares of the memory, `claude/shares.md`, since 2026-12-28 42, with output and input, `claude/console.md` and `claude/input.md`, since 2026-12-29 43, with the exact cost of a page, `claude/shares.md`, later that day 46, with news about the processes that a program has started, `claude/children.md`, and since 2026-12-30 48, with sleep, `claude/sleep.md`) now goes through the verified compiler. What was proved about it in Core MIR holds of the assembly, for ever, whatever the programs in user mode do.

## The problem, and the way around it

CompCert's theorem is about closed programs from their start. It says nothing about a single function, such as `trap`, that machine code calls in the middle of some other history. So the kernel is made a closed program:

    static struct Kernel K;                       // zeros, and the image at its end
    int start(void) {
      uint64_t c = boot(&K, pc);
      while (c) { uint64_t w = user(&K, c); c = trap(&K, w); }
      return 0;
    }

Since 2026-12-28 the loop also writes characters, between `user` and `trap`: `k = console(&K, w); if (k < 256) putc(k);`, where `putc` is a second external function. **So the statements below are about events of two kinds since then**: hand-overs, as described here, and characters. `Story` is about the former only; `Told` and `Sofar` have both, and `kernel_prints` says what is written (`claude/console.md`). Later that day a third kind was added: the loop also reads, `else if (k == 257) { x = getc(); hear(&K, x); }`, with `getc` as a third external function (`claude/input.md`). Since the evening of 2026-12-30 there is a fourth, `else if (k == 258) rest();`, for the time when all programs sleep (`claude/sleep.md`); it shows an event without contents.

`user` is external. It loads the registers from `K.frame` and CR3 from `c`, lets the program run, and returns at the next interrupt with the reason, after storing the registers in `K.frame`. Seen from the kernel, user mode is a function call.

CompCert4Lean takes the meaning of external functions as a parameter with proof obligations. That is what makes this work: `user` gets a meaning that contains the programs.

## The meaning of `user` (`UserCall.lean`)

- The call emits one event, which **shows everything**: CR3 and all 131,463 words (131,447 until 2026-12-27) of the kernel's structure in front of the image. Since the compiler preserves events, it can't lose any of that.
- Then it changes those words, and answers, as a `World` says: a function of all that the event shows and of 64 more bits, which stand for what the kernel doesn't know.
- **`user_ok`. [Lean]** For every world this meets the ten conditions that CompCert asks of an external function.

`Lawful` (`KernelMain.lean`) is the only thing asked of a world: the words that it leaves come from steps of a program in the model of `Trap.lean`, that is, registers may become anything and words may be written where the page tables allow it. `worldOf_lawful`: every plan of what programs do, depending on all they could know, is a lawful world. `lawful_keeps`: a lawful world doesn't touch the bitmap, the table of processes, or the registers of programs that wait; an example shows a world that isn't lawful.

## Results

- **`compiles`. [Lean]** The translation to Clight succeeds for the whole kernel.
- **`trap_clight`, `boot_clight`. [Lean]** Called from anywhere in a Clight program, the translated `trap` always ends and does what `Step.trap` in `Trap.lean` says; the same for `boot`.
- **`kernel_behaves`. [Lean]** For every lawful world and image, every behaviour of the Clight program is one of two: an infinite sequence of events, or a finite one and then exit code 0. The events are a history of the running system (`Story`): the first shows the state after `boot`, and each of the others the state that `trap` makes of what the programs left. Since later on 2026-12-25 `Story` also says that what they left, and the reason, are what the world gave. In the finite case no program can run any more. So there is no undefined behaviour, no panic, and no endless loop inside the kernel.
- **`kernel_always`. [Lean]** Each event (that isn't a character written, an answer read or a rest) shows a state that is `Reached` in the sense of `Trap.lean`. So every theorem there applies to it: isolation, saved registers, fairness, programs that don't change. The last one is written out as an example: the first process still finds the image, and can execute it, as long as it hasn't ended (this condition is new since processes can end). It also names the state after `boot` and the history from there to the event.
- **`kernel_exit`. [Lean]** (2026-12-25) If the program ends, then with exit code 0, no process is there, and all 256 frames are free (`claude/exit.md`).
- **`kernel_room`. [Lean]** (2026-12-27) Whenever programs run, what each process, present or future, lacks to 12 frames is free (`claude/shares.md`; since 2026-12-29 without the one frame more that used to be left over).
- **`kernel_asm`, `kernel_asm_always`, `kernel_asm_exit`, `kernel_asm_room`. [Lean]** The same four statements about the x86-64 assembly program, if compilation succeeds, for any choice of the compiler's heuristics.

No specification of `trap` had to be proved again. The proofs use the runs in Core MIR that `trap_ends` and `total_sound` give.

- **`kernel_prints`, `kernel_asm_prints`. [Lean]** (2026-12-28) At every moment the characters written are those that programs have asked for, in the same order; at most the last one is still due.
- **`kernel_talks`, `kernel_asm_talks`. [Lean]** (2026-12-28) The same for what is written and read, in one order (`claude/input.md`).

## What changed in earlier files

- `ClightGen.lean`: `cells`, the number of cells of a type, was the length of a list. That can't be computed for 139,639 cells, so it is now a sum. `lay_len` proves that it is the same number. Two proofs (`CEval.lean`, `ClightBoot.lean`) were adapted. No statement changed.
- `asm/AsmPrint.lean`, the unverified printer for tests, prints static memory with contents, in a section `.kernel` of its own.

## Checks

(Repeated with `release` later on 2026-12-25, except the earlier sets: see `claude/release.md`; with the end of processes: see `claude/exit.md`; and with shares of the memory: see `claude/shares.md`. It turned out that test set 10 hardly ever delivered a message; it does now.)

- **Clean builds** of `clight/` and `asm/` with everything in them.
- **Compiled Rust against C and assembly:** test set 10, that is 884 histories with 10,171 calls of `trap` and 527 of `boot`, 45 of them ending in a panic; as C, and as assembly with CompCert's optimizations off and on. No differences in CR3, registers or memory. (`asm/testing/compare_kernel.sh`)
- **All earlier sets** again, because the translator's file changed: 91,308 inputs, C and assembly, no differences.
- **Altered assembly:** 60 changes of one instruction; 50 noticed. Of the others, seven loosen a check that never fails, and one uses a register that happens to be 0 already. The last two change `send` for a caller with the number 16, which doesn't exist, and for a message that starts at exactly 2^47, which the inputs don't try. (`asm/testing/mutate_kernel.py`)
- **In QEMU:** exactly the program of `kernel_asm`, printed and assembled, with a hand-made `user` (repeated with the proved one, see `claude/user-code.md`): 220 runs with optimizations (17,838 system calls, 35,945 interrupts by the timer, 1,525 errors) and 55 without (4,262, 8,834 and 376). All results as they should be, and the compiler made the same code for the first image and the last. The programs are those of `claude/entry.md`, 33 kinds of forbidden acts included. (`testing/boot/run_cc.py`)

## Limits

- **`user` is only assumed to exist here.** Its machine code, and the proof that it does what `UserSem` says with a lawful world, are in `claude/user-code.md`.
- **The same memory seen twice.** In the theorem the structure is a block of its own, and a program's writes reach it through the model in `Trap.lean`. That this block lies at 16 MB less 32 bytes of the physical memory is the linker's work, as before. Also the linker's: that nothing overlaps.
- **Compilation succeeds:** an assumption of the theorems in `KernelAsm.lean`, but proved since 2026-12-28 for this kernel, with and without optimizations, for every image and a first program that starts at 0x400000 (`kernel_compiled`, `kernel_opt_compiled`, `kernel_runs`; `claude/succeeds.md`).
- **The world is a function** of what the kernel's memory shows and 64 bits. A program can't react to anything else, such as earlier contents that have been overwritten. In a history that repeats a state exactly, at most 2^64 different reactions are possible. This excludes no single round, only some histories that repeat.
- **The stack is unlimited** in CompCert's assembly, and so in the theorems of `KernelAsm.lean`. In QEMU it has 64 KB. Since 2026-12-28 it is proved that 480 bytes are enough, or 448 with optimizations (496 and 464 since the kernel has system call 9, and still with system call 10), and that the theorems hold on a machine that has no more (`kernel_small` in `asm/KernelStack.lean`, and with the machine code of `user` on the same stack `small_never_fails` in `asm/KernelWholeStack.lean`, `claude/stack.md`).
- **Nothing is said about time.** Without optimizations the kernel's work at one interrupt takes about 6 microseconds in QEMU's count of instructions, with them about 4. If the timer comes that often, programs get hardly one instruction per turn (measured on 2026-12-28, `claude/input.md`).
- Trusted as before: rustc's front end, `mir2lean.py`, the printer, the assembler, the linker, the start-up code, and the models of the processor. The kernel's own code and stack aren't protected from the kernel.
- No interrupts inside the kernel, and one processor.

## Next

1. Done on 2026-12-28: a bound for the stack, from the calls and the frame sizes in the assembly (`claude/stack.md`).
2. Fewer checks: `boot` and `trap` never panic, so `freeC_safe` (`claude/optimization.md`) should remove them all.
