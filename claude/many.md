# All programs together: the kernel as a machine with processes

Status: results marked **[Lean]** are checked in `src/Many.lean`, `src/Relay.lean`, `src/asm/ManyRuns.lean` and `src/asm/KernelMany.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license. Step 10(c) in the log, and most of 10(d), done on 2026-12-31. No code of the kernel changed.

**Compiled programs.** Since a later run of the same day two Rust programs, each verified in the logic and compiled by itself, work together on this machine, connected by a pipe: `claude/pipes.md` (`Piped.lean`, `kernel_pipe`).

**In one sentence.** For programs whose instructions are known, the kernel in the finished file is a small machine with processes, which compute, ask for memory, start each other, send each other messages, read, write, sleep and end; and there is no scheduler, no interrupt, no page table and no kernel in that machine.

## Why

`Solo.lean` (`claude/programs.md`) is the kernel for **one** known program: four services, its window for messages closed, and nothing about anybody else. An operating system is there for programs that work together. `Serves` says what a single message or a single start does, on the machine with bytes, but nothing was said about two programs over thousands of steps.

The usual form of such a statement is a refinement: a small machine that one would write down as the specification of the kernel's interface, and a proof that the real one does nothing else. That is what this step adds. With it the kernel has a specification that somebody can read in ten minutes (part 1 of `Many.lean`), and programs can be verified against it without knowing anything of the kernel.

## The machine (`Many.lean`, part 1)

A state (`Net`) has for each number a process or none. A process (`Task`) has what `Solo.View` has: 16 registers, four flags, the address of the next instruction, a memory of bytes with the rights to read, write and execute; and a window for a message: an address and a number of words, 0 and 0 if it is closed.

In a step (`Step N q e N'`) the process `q` does one thing, and `e` is what is written and read in it:

| rax | What | Registers |
|---|---|---|
| | an instruction of `Machine.lean`, read from its own memory, with allowed accesses | |
| 0 | starts a process: 0 in its registers, one page, a copy of a page of the caller, to read and to execute, nothing else. The answer is its number, or 16 or more | rdi: address, rsi: page |
| 1 | a page of zeros, or not | rdi: address, rsi: to write? |
| 2 | opens its window: exactly if the address is below 2^47 and divisible by 8, and there are at most 512 words | rdi, rsi: words |
| 3 | sends words to the window of another process, which is closed then. The first `j` words arrive, in order: all, and the answer is 0; or as many as there are before the first one that the sender can't read or the receiver can't write. Refused only if there is no such process, the window is too small, the message is empty, or its address is bad | rdi: to, rsi: address, rdx: words |
| 4 | a copy of one of its pages, to execute, or not | rdi, rsi |
| 5 | gives a page back: exactly if it can write there | rdi |
| 6 | is over: no process has this number any more | |
| 7, 8 | writes, reads a character | rdi |
| 9 | asks which of its children are over: a number up to 16 | |
| 10 | sleeps for some time | |
| more | nothing, the answer is 99 | |

Nothing is said about whose turn it is: every process can always be the next one. `Safe` says that all processes always do something that is known: an instruction with allowed accesses, or `int 128`, **with anything in the registers**. So the whole interface of the kernel is covered.

## Results

- **`call_net`. [Lean]** (`Many.lean`) Every call of the kernel is one step of this machine: `net m` are all processes in the state `m` of `Trap.lean`; if `trap` runs once for `int 128`, then `net` of the state after it is what one step of the caller leaves, and what is written and read in it is what the kernel has written and read. **`device_net`**: an interrupt by a device changes nothing. **`user_net`**: what a program does without the kernel changes no other process.
- **`sends_exactly`. [Lean]** What a message does, exactly, for every answer. Until now nothing was said about what the receiver finds when a message fails half-way (a limit in `claude/serves.md`): the first words are there, up to the one that couldn't be read or written.
- **`Begun.everyone`. [Lean]** (`asm/ManyRuns.lean`) On the machine that executes the bytes in its memory, with interrupts at any time and a processor that remembers translations: `netAt u b` are all processes, read from the processor's registers and the bytes of the memory (page tables, saved registers, windows). `Obey` is a run on which every program does what its instructions say. If all are safe on the small machine, then on every such run, from the first program on:
  - *(runs)* whenever a program runs, `netAt` is a state to which steps of the small machine lead, and the program that runs has there what the processor has and finds;
  - *(wire)* at every moment, also while the kernel is at work, what has gone over the wire of the serial port is exactly what is written and read on some steps of the small machine;
  - *(ends)* if the kernel has come to its end, these steps lead to a state without processes;
  - *(goes)* **every process that is there can be the next one**: there is a run on to a moment at which it has made one more step, and nobody else has done anything. So nothing in `Everyone` is empty, and the freedom of the small machine to choose the next process is one that the real one has.
- **`kernel_many`, `Opt.kernel_many`. [Lean]** (`asm/KernelMany.lean`) This for the kernel in the finished file, for every image, from the first instruction that the loader starts, on every path, without and with CompCert's optimizations.

### An example: two programs that work together (`Relay.lean`)

The first program (103 bytes) starts the second one (78 bytes, in the second page of the image), then reads characters and sends each of them as a message of one word. The second one writes 256 into its word, opens its window there, sleeps until the word is another one, and writes that character. Both use the same address, 0x600000, each for a page of its own.

- **`safe`. [Lean]** Neither program ever does anything forbidden or unknown.
- **`relays`. [Lean]** At every moment, what has been written is what has been read, in the same order, but for the last two characters at most: one with the first program, one with the second. So no message is lost, doubled or overtaken, whatever the scheduler does.
- **`can`. [Lean]** For every text there are steps of the small machine on which exactly this text is read and exactly this text is written.
- **`kernel_relays`, `Opt.kernel_relays`. [Lean]** `relays` for the kernel in the finished file, down to the characters on the serial line.

The proof (`Inv.step`) has 30 places in the first program and 22 in the second. Only one step concerns both, the message (`K.mail`): the invariant of each program has to survive only what the other one can do to it, and that is a message into an open window.

## How

- `bystander`: `trap` changes nothing of a process that doesn't run, all of its window included, unless a message is sent to it. (`undisturbed` in `Trap.lean` had to leave out the window, since it is about any number of steps by unknown programs.)
- After an interrupt, and until some program runs again, `trap` has run exactly once (`user_once`, after `user_quiet`). `user_stops` is the same for the kernel's end.
- While a program runs without the kernel, the others stay (`user_alone`, with `Along.arrives`), and its own step is one of `Solo.lean` (`Begun.executed`).
- `Where` in `ManyRuns.lean`: a program runs, and the small machine is there too; or it has been interrupted, and what it has asked for is still due (`Due`).

## What is trusted

New are only `Obey`, which is `Obeys` of `asm/Obeys.lean` for all programs instead of one, and `netAt`, which reads the processes from the bytes with `regOf`, `sight`, `winAt` and `winLen` of `asm/Serves.lean`. The machine in `Many.lean` is a specification: that the kernel does this, and nothing else, is proved. `Relays` and `read`, `written` say what the example does.

## Checks

- **Build.** All five packages, CompCert4Lean too, from empty folders in this run; the new files after them (157 jobs in the main package, 1,174 in `asm/`); axioms of 29,286 constants; a new clone of the pushed commit is identical.
- **The two programs in QEMU** (`testing/boot/solo.py relay`): their bytes, compared with what the assembler makes of the source in `Relay.lean`, random bytes in the rest of the image, on the verified compiler's kernel with and without optimizations, five intervals of the timer: 40 runs, 8,368 random characters, one at a time or up to 39 at once: each came back, in order, and never anything else. Four altered pairs of programs were noticed: the answer of the message ignored (5 of 7 runs), 256 not written (8 of 8), 256 written after the window is open (6 of 8), a limit of 254 for 255 (3 of 8: only text with that character shows it).
- **Altered definitions and statements:** 35 in `Many.lean` (a word more copied, another page, rights to write for a new process, 98 for 99, a window that stays open, 15 numbers instead of 16) and 20 in `ManyRuns.lean`: all rejected, two controls accepted. Rejected means that a proof no longer goes through; some only because the form or a hypothesis is another one, and a few of the changes only make the machine allow more. **Altered bytes of the two programs:** each of the 181 changed in three ways: none is accepted by the table of instructions.
- **Not done:** set 10, `mutate10.py` to `mutate12.py`, `run_stack.sh`, `places.py`: no function of the kernel and no machine code changed. `Step` wasn't compared with QEMU step by step, since it isn't trusted but proved.

## Limits

- **All programs have to be known.** If one of them isn't, `Everyone` says nothing; `Notices`, `Serves` and `Begun.solo` still do. A mixed form, known programs among unknown ones, where a message can bring anything, isn't there.
- **A program that does something forbidden** is ended by the kernel (`quits` in `Trap.lean`), but for `Safe` that counts as not known.
- **Nothing says that anybody gets on.** Every process can be the next one, but a run on which the timer always interrupts first is one of the model too. For a program that is alone it is proved since the evening of the same day that it gets on, on every run on which the devices leave it an instruction now and then (`kernel_in_time`, `claude/programs.md`); since that night also that no program can keep another one from getting on, for a process with no window open among any others (`kernel_unstarved`). For programs that wait for each other's messages, such as the two of `Relay.lean`, it is open. `can` is about the small machine; that the kernel in the finished file has a run with a given text, as `kernel_answers` says for programs that are alone, isn't proved for two.
- **Weak where the kernel promises more:** when a page or a new process is refused (`never_starved`, `launch_works`), what 9 answers (`learns`, `told_true`), and when sleep is over (`wakes`, `no_lost_wakeup`) are theorems about `Trap.lean` that the small machine doesn't repeat. A program that relies on a guaranteed page can't be verified with `Many.lean` alone.
- **A message to oneself** closes the window, and nothing is said about its contents.
- The two programs of `Relay.lean` are machine code, verified by hand on instructions, not by the logic and the compiler. For compiled programs see `claude/pipes.md`: there the bytes around them use services 0, 2 and 3, but the programs themselves know only `con_get` and `con_put`.
- As in all theorems about the whole: `user` is entered fewer than 2^64 times, one processor, four flags, no floating-point or vector registers.

## Next

1. Done on 2026-12-31 for a pipe between two compiled programs (`claude/pipes.md`). Open: services 0, 2, 3 and 6 as external functions that a Rust program calls itself.
2. A rule for proofs about several programs: an invariant for each program, and what the others may do to it (rely and guarantee). In `Relay.lean` this is done by hand; in the algebra it could be a law about interleaving.
3. A given text on the finished kernel, for several programs (`kernel_answers` for `Net`).
4. The promises that are missing in the small machine: a share of 12 frames, news that are true, no lost wake-up.
