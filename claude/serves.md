# The system calls for processes, memory and messages, on the finished kernel

Status: results marked **[Lean]** are checked in `src/Served.lean`, `src/asm/Serves.lean` and `src/asm/KernelServes.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license. Done on 2026-12-30. No code of the kernel changed.

## Why

`kernel_notices` (`claude/user-code.md`) says for the kernel in the finished file, on bytes and with a processor that remembers translations, what a program notices of interrupts and of the system calls 5 and 7 to 10. For the calls 0 to 4 (a new process, a page, a window for a message, a message, a page to execute) there were only the theorems of `Trap.lean`: about Core MIR, about the moment when `trap` returns, and mostly about what is new, not about what stays or what happens when the answer isn't 0. Two of these calls concern a second process, which may run before the caller does or long after it.

## What is said, and how

In `Notices` a program is looked at when it runs. Here every process is looked at, at any moment at which some program runs, whether it is this one or not:

- **`regOf u b q i`**, its registers: those of the processor if it runs, else those that the kernel keeps for it.
- **`sight u b q va a`**, what it finds at an address: what its page tables lead to, by the processor's rules. These tables are bytes of the same memory.
- `winAt`, `winLen`, `count`, `lacks`: its window, the number of its frames, and how many frames a page would cost it.

`own` connects this with the processor: **for the process that runs, `regOf` are the registers of the processor, and `sight` is what the processor finds, wherever it has the translations from**; and there is always exactly one that runs.

`Asked u t0 t t' q nr Q` is a call: in `t`, any state that the machine gets to, process `q` runs at an address in the lower half, with `nr` in rax, and executes `int 128`; then come any steps, of the kernel, of programs and of devices, but no process in `Q` runs; and in `t'` some program runs.

## Results

**`kernel_serves`, `Opt.kernel_serves`** (`asm/KernelServes.lean`)**. [Lean]** For every image, from the first instruction that the loader starts, on every path, the machine gets to a state from which, for ever, `WorksT`, `Notices` and `Serves` hold. In `Serves`:

- **`rests`:** a process that doesn't run stays as it is, whatever the others do: registers, count, what pages cost it, and memory, except in its window. The window stays or is closed. (`unnoticed` in `Notices` is about the program that is interrupted; this is about all.)
- **`returns`:** after a call the caller has its registers, but for rax, where a number below 100 is. (Not for 6 and 8.)
- **`maps`** (1): if the answer is 0, there was nothing at the address, for no kind of access, and now there is a page of zeros, readable, and either writable or executable, as rsi says. All the rest is as it was; with another answer, everything. The count grows by exactly what the page costs.
- **`gets`:** a program that has nothing at the address, and has no more than 12 frames with the page, gets it. With `rests`: whatever the others have done and do. **`cheap`:** a page costs at most four frames, and at most one if there is a page in the same 2 MB. Together that is `never_starved` for the finished kernel.
- **`publishes`** (4): a page to execute, with the contents of another one; the caller can't write there.
- **`opens`** (2): the answer is 0 exactly if the address is good and the window has at most 512 words.
- **`sends`, `delivers`, `arrives`** (3): the sender's memory stays. If the answer is 0, the receiver has the sender's words in its window, the window is closed, and all the rest is as it was, its registers too. If the receiver has a window that is large enough and in which it can write, and the sender can read what it sends, then the answer is 0.
- **`launches`, `begins`** (0): the caller's memory stays; if there is a number for a new process and the page and the addresses are good, it starts; and it has 0 in its registers, the address that its parent gave, a closed window, and one page, a copy of its parent's.

Two consequences, for whoever runs before (`asm/Serves.lean`):

- **`Serves.mail`. [Lean]** When the receiver runs for the first time after a message was sent, the processor finds in its window, wherever it has the translations from, the words that the sender had when it called the kernel.
- **`Serves.birth`. [Lean]** When a new program runs for the first time, all registers are 0, it is at the address that its parent gave, its flags are 514, and the processor finds the copy of its parent's page there and nothing anywhere else.

In the main package, about `Trap.lean` (`Served.lean`): `maps_all`, `publishes_all`, `opens_all`, `sends_all`, `sends_works`, `launches_all`, `away_window`; and `user_called`, `user_rests` for the machine of `UserCode.lean`. **[Lean]**

## How

`trap` runs once for a call, and since then a process that hasn't run has done nothing in `Trap.lean` (`Away`). `user_called` carries that along the path for any set of processes at once, with `Along.track`. `Shown` says that all the bytes named above are what `Trap.lean` says about one state `m`; for page tables of processes that don't run that is `sight_same`, a generalization of `user_same`. Each field of `Serves` is then a theorem of `Trap.lean` or `Served.lean`, with `Shown` on both sides.

## Checks

- All five packages built from empty folders, with the main package, `clight/` and `asm/` brought up to date after another run's push had been merged (1,105 jobs in `asm/`); axiom audit over all packages; a new clone of the pushed commit is identical.
- **76 altered definitions and statements**, for instance a message to a process that may have run, 13 frames for 12, a page that can be written and executed, registers of the wrong place: all rejected, three controls accepted. Rejected means that the proof no longer goes through; for eight that is only because it names a hypothesis that is missing. The changes of `asm/Serves.lean` were checked against a stand-in for `asm/Notices.lean`, in which its theorems are assumed.
- Nothing was run, since no code changed.

**These theorems speak about something.** `message_there` (`Served.lean`) **[Lean]**: in the running system of `Trap.lean` there is a state with all hypotheses of `sends_works`, and the word arrives: the first program starts another one, which asks for a page and opens a window in it, and the first one sends it a word of the image. Since 2026-12-31 the same is proved for the kernel in the finished file, on bytes, from the loader on: `kernel_word` (`asm/Arrives.lean`, `asm/KernelComes.lean`).

## Limits

- **`Asked` has a path to `t'` as a hypothesis.** Since 2026-12-31 it is proved that there are such paths: after every system call to a next program, and to every process that hasn't ended by it (`Comes`, `claude/user-code.md`, "There are such paths"). `Serves.mail_comes`: a message that can be delivered arrives, on some path; `Serves.birth_comes`: a new process does run, on some path. On every path only what `WorksT` and `Notices` say holds: a next program, or the kernel's end, or the kernel waits for the port. That *every* path gets to the receiver isn't said for one that sleeps (after a message it is awake, `wakes` in `Trap.lean`, and then `turn` there bounds the wait), and not as a statement about bytes.
- **`mail` and `birth` take the answer from a state `ta`** in which a program runs and neither the caller nor the other process has run since the call. There `regOf` has the answer, also if the caller doesn't run. Every first run of the other process is covered: take `ta = t'` if the caller hasn't run before, else the caller's first run.
- **`arrives` names two processes at the moment of the call.** The sender can't know the receiver's window; only the kernel's structure shows it.
- What a message leaves behind when it fails half-way (answers 6 and 7) isn't said for the receiver in `Serves`, but that nothing outside its window has changed (`rests`). Since 2026-12-31 it is said, exactly, by `sends_exactly` in `Many.lean`, and with it for the finished kernel if all programs are known (`claude/many.md`).
- System call 6, the end, is not in `Serves` (`quits` in `Trap.lean`; `Many.lean` has it).
- As in all theorems about the whole: `user` is entered fewer than 2^64 times, one processor, and the limits in `claude/tlb.md`.
