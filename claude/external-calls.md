# Input and output: calls of external functions, down to assembly

Status: results marked **[Lean]** are checked in `src/Loud.lean`, `src/Echo.lean`, `src/Tty.lean`, `src/clight/IOCall.lean`, `IOSim.lean`, `IOBoot.lean`, `EchoClight.lean`, `TtyClight.lean` and `src/asm/IOAsm.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The last one depends on files under INRIA's non-commercial license, like everything in `src/asm/`.

Core MIR has had external calls from the start: a call of a function that the module lacks shows an event and returns any value of its type. But the translation to Clight refused them, so nothing that reads or writes could reach assembly. The only exception was `user`, called from a start function written in Clight (`claude/kernel-clight.md`). This was step 2 in the log. Since 2026-12-28 a Rust function may call functions declared with `extern "C"`, anywhere, and what the logic proves about its history of events holds of the assembly program's trace.

## The meaning of an external call

- A declaration (`Ext`) is a name, the types of the arguments and the type of the result: integers and Booleans, results integers or nothing.
- **`io_ok`. [Lean]** In CompCert's terms a call is one event with name, arguments and answer, and the memory stays as it is (`IOSem`). The answer is any value of the right type, which is how a program meets every possible environment. This has the ten properties that CompCert asks of an external function. A small result takes the low bits of the answer, so the upper bits of the register may be anything, as the calling convention allows.
- `EvT` says that a CompCert trace and a Core MIR history are the same events, one by one.
- `compileX` translates a module with its declarations. It refuses a function that is neither defined nor declared, and a declaration that doesn't fit the types in the code.

## Theorems

- **`ext_call`. [Lean]** The simulation for one external call: Clight gets silently to the call with the same arguments, and goes on to a matching state for whatever answer.
- **`io_behaves`, `static_io_behaves`. [Lean]** If the module does nothing undefined, for any answers, then every behaviour of the Clight program is one of the module with the same events (`Shows`): it ends with the same result, or panics, or loops silently because the module does, or goes on for ever, and then the first n events are those of an execution of the module, for every n. The second theorem is for programs with a static structure or array, which a start function passes in. No specification is needed for either.
- **`asm_io_behaves`, `asm_static_io_behaves`. [Lean]** The same for the assembly, if compilation succeeds.
- **`io_verified`, `asm_io_verified`. [Lean]** What verification conditions add: the postcondition, with the history, at the end; and after any number of events the annotation of some block, which is where a statement about an infinite history comes from.
- **`loud`. [Lean]** (`Loud.lean`) If every loop passes through an external call, no execution is silent for ever. A computed check, from a number for each block, decides it. For such programs "runs forever silently" disappears from the theorems (`io_loud`, `Shows.good`).
- **`auto_hist`. [Lean]** (`Loud.lean`) With the tactics of `Auto.lean` only loop heads have annotations. For a property of histories that shorter histories inherit, it is enough that these, the preconditions and the postconditions imply it; then it holds at every moment. New tactic: `mir_ext n i`, an external call with answer `n`.

## Verified programs, from the MIR of rustc 1.100.1

Each theorem is about every behaviour of the assembly program, for any answers of the environment.

- **`echo_asm`. [Lean]** `loop { let x = dev_read(); if x != 0 { dev_write(x); } }` never ends, never fails and never falls silent, and after any number of events it has written what it has read, zeros left out, except possibly for the last input.
- **`filter_asm`. [Lean]** Turns small letters into capitals, with a call of another function in between. It ends with exit code 0 as soon as an answer is negative.
- **`tty_asm`. [Lean]** The part of a terminal driver that edits lines: 80 bytes of static buffer, backspace, end of line. The specification is a function on lists of ten lines (`cook` in `Tty.lean`). At every moment, what has been written is the beginning of what `cook` says about the input so far, and all of it whenever the program asks for more and when it ends. It never panics, although the code has bounds and overflow checks.

**Not vacuous. [Lean]** A loop without an external call can't pass `loudOK`; a history of a program that reads and never writes violates the specification of the line editor; wrong or missing declarations are refused. A first version of that specification only said "the beginning of", which a program that never writes meets too. That was found by rereading, and corrected.

## What changed in earlier files

`CSim.lean`, `CSound.lean`, `ClightBoot.lean`: three proofs were split so that they give more general lemmas (`term_ok_at`, `sim_at`, `static_mem_of`). **No statement and no definition changed.** The translation itself (`ClightGen.lean`) and `mir2lean.py` are as they were: the MIR of such functions was accepted already.

A declared function takes part in the translation as an entry without a body, behind the module's own functions. That gives it a number and types, and the old simulation applies to all steps but its calls.

## Checks

- **Clean builds** of `clight/` and `asm/` with every module, and an axiom audit.
- **Compiled Rust** against Core MIR, C, and assembly with optimizations off and on: test set 18, 3,400 inputs with about 44,000 external calls, results and all events compared. Every integer type as argument and as answer, Booleans, three arguments, recursion around external calls, answers that run out, the line editor with lines that are too long. No differences; 75 inputs panic. The C harness leaves garbage in the upper bits of small answers, and shows if a small argument arrives without extension.
- **As programs:** exactly the programs of the theorems, printed, assembled and connected to standard input and output: `echo` and `filter` on 100,000 random bytes, the line editor on 300 random inputs of up to 20,000 bytes against `cook` written again in Python. All as specified.
- **Altered assembly:** 249 changes of one instruction, 206 noticed. The others: extending a flag that is 0 or 1, or a value that is extended again before use; checks that never fail and the panics behind them; and three that the test can't show: an index that the inputs keep below 128, and twice a pointer that is in the right register already (judged by reading them). (`asm/testing/mutate_io.py`)
- **Altered functions:** all 119 changes that the script knows, in the five verified functions: 110 rejected by the proofs. The other nine are harmless: four loosen a check that never fails, two the bound of an index that is below 80 anyway, and three use another variable that has the same value there, or is zero in the same cases. (`testing/mutate18.py`)
- Five altered declarations: all refused.

`asm/testing/compare_io.sh` repeats the comparisons (half a minute). `externs.py` prints the list of declarations from a Rust file; it is trusted like `mir2lean.py`, except that types which don't fit are refused.

## Limits

- **No pointers in external calls.** `write(buf, len)` isn't covered: the memory doesn't change in a call, and the event shows only integers and Booleans. Passing a pointer is undefined in Core MIR.
- **The running kernel** writes characters since later on 2026-12-28, with `putc` as a second external function besides `user` (`claude/console.md`). It uses the meaning of a call from here (`IOSem`), but not the simulation of `IOSim.lean`: its main loop, which calls `putc`, is written in Clight. Since still later that day it also reads, with `getc` (`claude/input.md`). The line editor `Tty.lean` isn't part of it, but since 2026-12-31 it runs on it as a program in user mode, with `con_get` and `con_put` as verified system calls (`claude/programs.md`).
- **What the function outside really does is not part of the theorem,** nor that it keeps to the calling convention and leaves the program's memory alone. For a device, `inb` and `outb` would need a few verified instructions, as `user` has them.
- **The environment is unrestricted and unfair.** Nothing says that an answer ever comes: a call that waits for ever isn't visible.
- **Histories, not time.** No bound on the steps between two events is stated, although `loud` computes one for Core MIR.
- CompCert also allows the address of a global variable as an answer to a 64-bit call; it counts as 0 here.
- `io_verified` gives the annotation of some block of some function. So a function that is called in between must carry the caller's history in its specification (`upper` in `Echo.lean`, `flush` in `Tty.lean`).
- "Compilation succeeds" is still an assumption, tested here for all programs.

## Next

1. Done on 2026-12-28: output and input for the kernel (`claude/console.md`, `claude/input.md`). The line editor runs on the kernel as a program since 2026-12-31 (`claude/programs.md`); a line editor inside the kernel, between `getc` and the programs, is open.
2. External functions that read or write a buffer.
3. Machine code for a device, proved like that of `user`.
