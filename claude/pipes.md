# Pipes: compiled Rust programs that work together

Status: results marked **[Lean]** are checked in `src/Hosted.lean`, `src/Piped.lean`, `src/clight/FilterClight.lean`, `src/asm/Guest.lean`, `src/asm/GuestPipe.lean` and `src/asm/KernelPipe.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license. Step 10(g) in the log, first part, done on 2026-12-31. No code of the kernel changed.

**In one sentence.** Two programs in Rust, each verified by itself with the logic of this project and compiled by the verified compiler, run as two processes on the kernel in the finished file, the first one's output is the second one's input, and what goes out over the serial line is the composition of the two specifications.

## Why

`Relay.lean` (`claude/many.md`) has two programs that work together, but they are machine code, and both proofs are by hand, instruction by instruction. `GuestTty.lean` (`claude/programs.md`) has a compiled program that is verified in the logic, but it is alone. What an operating system is for is both at once. The way here is that of a Unix shell: neither program knows of the other one. Both call `con_get` and `con_put`; what these functions are is decided by the bytes that are put around the compiled code.

So nothing new has to be proved about a program in order to use it in a pipe. Its Rust code, its proof in the algebra, its compilation and the check of its bytes are those of the program alone.

## The two programs

- The line editor of `Tty.lean` (`tty`, `flush`): collects a line of at most 80 characters, with corrections, and writes it at its end. Specification: `cook`, a function on lists.
- The filter of `Echo.lean` (`filter`, `upper`): writes what it reads, small letters as capitals. Specification: `cap` for each character. In `Echo.lean` it is in one module with `echo`, which calls other external functions; `FilterClight.lean` takes it out (`filter_ok`, by `wpB_congr`: a block means the same in a module in which its calls lead to the same functions).

## The bytes around them (`Piped.lean`, no CompCert)

`dress h t l` puts 72 bytes `h` in front of the compiled code (instead of `crt`), and at most 512 bytes `t` at 3584 in the same page. The compiled code stays at its address, bit by bit.

- **First program** (`headA`, `tailA`, 123 bytes): it asks for a page for messages at 0x420000, starts the second program (a copy of the second page of the image, at 0x400000 in a memory of its own), keeps its number in that page, asks for the page of data and stack, and begins. `con_get` is that of `crt`. `con_put` writes the character into its word and sends it, again and again until the window of the other one is open.
- **Second program** (`headB`, `tailB`, 100 bytes): its two pages; `con_get` writes 256 into its word, opens its window there, sleeps until the word is another one, and returns that. `con_put` is that of `crt`.

The source is at the top of `Piped.lean`; all instructions are decoded from the bytes by computation (`ta_right`, `tb_right`).

## Results

On the machine with processes of `Many.lean`, for **any** two compiled programs that are as `Body` in `Hosted.lean` says (a program that reads and writes only in its page of data and stack, and always gets to a call again), whatever is in the rest of the image:

- **`Pipe.safe`. [Lean]** Neither program ever does anything forbidden or unknown.
- **`Pipe.calls`. [Lean]** At every moment, whoever's turn it was: what has been read are the answers that the first program has got; what it has put, the second one has got, in the same order, but for one character at most; what that one has put has been written.
- **`Pipe.waits`. [Lean]** When the first one asks for a character while the second one has its window open (`Wait`), nothing is on its way.
- **`Pipe.can`. [Lean]** For every text there are steps in which exactly this is read, up to such a moment, if neither program can write for ever without reading.

With specifications (`GuestPipe.lean`): `Meant f l` says that the compiled program in the bytes `l` has always written the beginning of what the function `f` on lists says about what it has read, and all of it whenever it asks for more.

- **`meant_of`. [Lean]** This follows from the behaviours of the compiled program and the computed check `Fits`, for any program with `con_get` and `con_put`.
- **`Meant.calls`, `Meant.can`. [Lean]** Two such programs in a pipe have written the beginning of `f2 (f1 input)`, and all of it when both wait; and for every text there are steps on which this happens. (`f2` has to be monotone: a longer input gives a longer output.)
- **`pipe_safe`, `pipe_shouts`, `pipe_can`. [Lean]** For the two programs above: `shout l = (cook l).2.map cap`.
- **`kernel_pipe`, `Opt.kernel_pipe`. [Lean]** (`KernelPipe.lean`) For the kernel in the finished file, from the first instruction that the loader starts, on every path, on bytes and with old translations, on every run on which both programs do what their instructions say: at every moment **what has gone out over the serial line is the beginning of what the line editor makes of what has come in, in capitals**; and all of it, whenever a program runs while both wait, in the bytes of the memory as they are then. Kernel, line editor and filter may each be compiled with or without optimizations.
- **`pipe_starts`. [Lean]** There are such images and such a start.

## How

- **`Body`** is what `Hosts` said about compiled code, without the 72 bytes in front. `Fits.body` proves it for all bytes `l'` that have the compiled instructions where the check has found them, and `Fits.far` that this is so if `l'` agrees with the checked bytes behind the first 72. So Lean's kernel runs the compiler once for each program, not once for each way to use it.
- **`Returned`** and `Near` say less than before: a function that the compiled code calls may change all registers but rbx, rbp, r12 to r15 and rsp, as the calling convention has it, and memory outside of the page of data and stack. Before, everything but rax and rdi had to stay. The proof against CompCert's semantics (`meets`) uses that compiled code can't read what others own (`theirs`).
- **The invariant** (`Inv`) has a part for each program: on its way to the next system call (`Ways`, whatever instructions are in between), or, for the second one while its window is open, one of six places in its loop. The only step that concerns both is the message (`Second.mailed`). Compiled code leaves the page for messages alone (`Ways.frame`).
- What follows each system call is a lemma of its own (`Pipe.a1` to `a6`, `b0` to `b5`), used both for the invariant and for the run in `can`.

## What changed in earlier definitions

`Returned` and `Near` are weaker, as above, so `Hosts`, a hypothesis of the theorems in `Hosted.lean`, asks more of compiled code (it has to go on after more kinds of returns); `Hosts` is now `Body` and two fields more. All theorems with it hold with the same text, and `Fits.hosts` still proves it. None of these definitions occurs in a theorem about the kernel (`kernel_tty` and the others have the same text and meaning).

## What is trusted

Nothing new but what the theorems say: `Shouts`, `shout` with `cook` and `cap`, `PipeIn` (the bytes in the image), `Wait`. As before `Obey`, `netAt`, the models of the processor and the port, the loader, `mir2lean.py`, and that the file contains the bytes.

## Checks

- **Build.** All five packages, CompCert4Lean too, from empty folders before the change (1,174 jobs in `asm/`), then the changed and new files and what depends on them (1,188 jobs); an axiom audit of 29,836 constants; a new clone of the pushed commit is identical.
- **In QEMU** (`testing/boot/solo.py pipe`; the bytes are written by `asm/testing/GuestMain.lean`, those of part 1 compared with what the assembler makes of the source): 80 runs, kernel, line editor and filter each with and without optimizations, five intervals of the timer, 25,719 characters, one at a time or up to 39 at once, random bytes in the rest of the image; against `cook` written again in Python, in capitals: at every moment the beginning of what it says, and at the end all of it: no differences. The line editor alone and the two programs of `Relay.lean` as before (12 and 6 runs).
- **Altered bytes around the programs, in QEMU**, eight runs each: the answer of a message ignored, 256 not written, 255 written instead, a message of two words, a character extended with its sign, sent to the next process: wrong in all eight; a limit of 254 for 255: in three, since only text with that character shows it. A window for two words changes nothing, as it should: a message of one word fits. The unaltered control: none wrong.
- `places.py make` and `compare` with this image: the same addresses, no difference.
- **Altered definitions and statements:** 34 in `Piped.lean` and 29 in `Hosted.lean`, `Guest.lean`, `GuestPipe.lean` and `KernelPipe.lean`: all rejected but one, which only leaves open what a byte is that is never executed; four controls accepted. Rejected means that a proof no longer goes through; some only because the form of a hypothesis is another one.
- **Altered bytes, by computation:** each of the bytes of part 1 changed in three ways: the tables accept only changes of the 87 bytes that are never executed, and of one bit without a meaning; each byte of the two forms of the filter, 1,671 changes: the check accepts nine, all of them other codes for the same instruction.
- **Not done:** set 10, set 18 and the other comparisons with compiled Rust, `mutate10.py` to `mutate12.py`, `run_stack.sh`: no function, translator or machine code of the kernel changed. The module with the filter alone is what `mir2lean.py` prints for the functions `filter` and `upper` of `testing/tests18.rs`, compared by a script. No single steps of these two programs against `Many.lean`, since `Step` is proved, not trusted.

## Limits

- **Safety, and that it can get on.** Nothing says that it does: a run on which the timer always interrupts first is one of the model. For a program that is alone, such as the line editor without the filter, it is proved that it does, with an assumption about the devices (`kernel_in_time`, `claude/programs.md`), and for one among any others, too, if it opens no window (`kernel_unstarved`). For the two of a pipe it is open: each runs again after at most 16 entries of `user` (`back` in `Unstarved`), but that this brings the characters on isn't proved. `pipe_can` is about the small machine; that the kernel in the finished file has a run with a given text isn't proved for two programs (step 10(i)).
- **The first program waits actively** while the other one is busy: it sends again and again, until its time is over. Sleeping there would be wrong as things are: the kernel wakes a program when a message has come, a process is over or something is typed, not when somebody opens a window.
- **What is typed while the first program is busy may be lost**, in the port, as before. The theorem is about characters that the kernel has fetched.
- **One character for each message**, and one on its way. It is simple and slow.
- **Exactly two programs, in one direction.** For three, the one in the middle needs both kinds of functions; for more general protocols a rule for proofs about several programs is missing (step 10(h)).
- **Neither program may end.** Compiled code has nothing to return to; for the filter this rests on the proof that `con_get` never gives a negative answer.
- Each program with its bytes has to fit into one page, and compiled code into 3,512 bytes; data and stack of each are one page.
- The bytes of part 1 are verified by hand on instructions, as `crt` was.

## Next

1. Services as external functions for the Rust program itself: words instead of characters, a message to one of several partners, `spawn`, `exit`; then a program that serves several others.
2. A rule for several programs, with an invariant for each and what the others may do to it; `Second.mailed` is the only place where it is needed here.
3. Pipes of any length, by a third kind of bytes (window in, message out).
4. A given text on the finished kernel for several programs, as `kernel_answers` has it for one.
