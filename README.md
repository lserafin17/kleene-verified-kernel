# A verified kernel in Rust, on Kleene algebra

A research project: a verified toolchain for Rust, parallel to what CompCert and VST are for C, whose program logic is
based on Kleene algebra with tests instead of Hoare logic, and with it a small operating system kernel for x86-64.
Everything is written in Lean 4 (the version in `src/lean-toolchain`).

It is work in progress and not for use in production. What is proved, what was only compared or tested, and what is
trusted, is said file by file in [`src/README.md`](src/README.md). In short, for the kernel in `src/Trap.lean`, which has
processes, page tables, messages, a scheduler, programs that sleep, a console and input:

- its functions, as rustc's MIR has them after an unverified translation, are proved correct in the logic
  (`src/Trap.lean`), then as Clight (`src/clight/KernelMain.lean`), as assembly made by CompCert4Lean's verified compiler
  (`src/asm/KernelAsm.lean`), and as the bytes in the linked file, from the first instruction that a loader starts, on a
  model of the processor (`src/asm/KernelStarts.lean`), also if this processor remembers address translations and uses
  old ones (`src/asm/KernelTlb.lean`); in its own part of the addresses the page tables let the kernel execute only its
  code, and write only to what isn't code, and it is proved that it never tries anything else;
- for that file and that processor it is also proved what a program notices of all this: nothing of an interrupt, and it
  runs again when programs have got the processor 16 times, at the latest (`src/asm/KernelNotices.lean`);
- for a program whose instructions are known, all of this is a small machine on which it is alone, and what is proved
  about the program there holds on that file (`src/Solo.lean`, `src/asm/KernelSolo.lean`); a first example, 34 bytes of
  machine code that write back what is typed, is followed down to the characters on the serial line;
- the second example is a program in Rust, the part of a terminal driver that edits lines: verified in the logic
  against a specification of ten lines (`src/Tty.lean`), compiled by the verified compiler, and proved to do on that
  kernel what the specification says, down to the characters on the serial line (`src/asm/KernelTty.lean`); and at
  every moment, for every text, there is a run on which this is typed next and all is answered
  (`src/asm/KernelChosen.lean`);
- for these two programs it is also proved that they do answer, on every run, in a bounded number of turns, if the timer
  lets a program execute an instruction now and then, and the serial port sends what it has been given
  (`src/asm/KernelInTime.lean`);
- and that what is typed is what they get: a character that is in the serial port when the program asks is the answer, one
  that comes in while everything sleeps ends the sleep, and every text that is typed is answered to its end, as long as
  nobody types over a character that hasn't been fetched yet, since the port holds one (`src/asm/KernelHeard.lean`);
- for several programs whose instructions are known, the kernel is a small machine with processes, which start each
  other, send each other messages and end, with all of its system calls and without page tables, interrupts or a
  scheduler (`src/Many.lean`, `src/asm/KernelMany.lean`); the example is a pair of programs in machine code, of which
  one reads characters and the other one, to which it sends them, writes them (`src/Relay.lean`);
- two programs in Rust, each verified and compiled by itself, can be connected by a pipe, as in a shell: the line editor
  and a filter run as two processes on that kernel, and at every moment what has gone out over the serial line is the
  beginning of what the composition of their specifications says (`src/Piped.lean`, `src/asm/GuestPipe.lean`, `src/asm/KernelPipe.lean`);
- a Rust program can call the kernel's services for messages and processes itself, so one can serve several others; the
  example is a lock server with a queue and up to 14 clients at a time: each of the programs is verified by itself against
  a protocol, and from the protocols alone follows that only whole lines are written, each by one client, down to the
  serial line; and they get on, if the devices do their part (`src/Library.lean`, `src/Locks.lean`, `src/Mutex.lean`, `src/asm/KernelLocks.lean`,
  `src/asm/KernelLines.lean`);
- several programs can be verified one by one, each against what they agree on, by a law that holds in every Kleene
  algebra with tests (`src/Rely.lean`, `src/Pact.lean`); and the kernel is a machine with processes for every image,
  whatever the programs in it are: a program about which nothing is known may do anything to itself, and to others
  only send messages into windows that they have opened, so what is proved about one program in this way holds
  whoever the others are (`src/Strangers.lean`, `src/asm/KernelOpen.lean`);
- a program that has got a message can ask the kernel who has sent it, and what it is told is true for every image,
  whatever the programs in it are and whatever the message says (`src/Trap.lean`, `src/asm/KernelSigns.lean`);
- a second lock server in Rust goes by that and not by what a message says: its lock is given to one client at a time
  whatever other programs are in the image and whatever they send to anybody (`src/Guard.lean`, `src/GuardAmong.lean`,
  `src/asm/KernelGuard.lean`); that a client gets it isn't proved, and who sends often enough can prevent it;
- a store in Rust, a server with memory of its own, keeps words for other programs: what a program has put there it
  finds there again, whatever other programs are in the image and whatever they send to the store or to that program
  (`src/Store.lean`, `src/StoreAmong.lean`, `src/asm/KernelStore.lean`); that it gets an answer isn't proved;
- a program can also knock at another one, which is never refused and which nobody can prevent or forge: the other one
  learns exactly who has knocked, for every image (`src/Trap.lean`, `src/asm/KernelKnocks.lean`);
- a small server in Rust takes its questions in that way, and no other program in the image can silence it: whoever has
  knocked at it is on its list until it has answered him, and nobody gets there for somebody else (`src/Porter.lean`,
  `src/PorterAmong.lean`, `src/asm/KernelPorter.lean`), and it answers after a bounded number of turns, if
  the timer and the serial port do their part (`src/PorterFlow.lean`, `src/asm/KernelPrompt.lean`);
- a program can also say that only one other program may send it a message: then that one is heard at its first try, for
  every image, however often others try, and these are told that they are refused (`src/Served.lean`,
  `src/asm/KernelOnly.lean`);
- a process has a name that no other process gets later, though its number is used again: a program can ask who the
  process with a number is, and hail it by its name, which fails if that one is over, and who is hailed learns by whom,
  for every image (`src/Trap.lean`, `src/asm/KernelNames.lean`); no compiled program uses that yet;
- a small server in Rust listens to one process at a time in this way: who has knocked is called in, and while it waits
  for his word, nothing that other programs send reaches it, whoever they are; so what it writes behind the letter of a
  process was said by that process, when it had been called in (`src/Desk.lean`, `src/DeskAmong.lean`,
  `src/asm/KernelDesk.lean`); everybody who knocks is called in after a bounded number of turns, unless no process has
  his number any more, and the window stays open for him until his word has come or he has had 64 turns, if the timer and
  the serial port do their part (`src/DeskFlow.lean`, `src/asm/KernelCalls.lean`);
- trusted are, among other things: the translation from rustc's MIR (`src/mir2lean.py`), the models of the processor, of
  address translation and of the serial port, which were compared with QEMU, `objdump` or a real processor, that the
  linked file contains the bytes of the theorem, which is a comparison, and the loader.

## Layout

| Folder | What | License |
|---|---|---|
| `src/` | Lean package without dependencies: the algebra, Core MIR, the logic, the kernel, models of the processor; the translators | Apache-2.0 |
| `src/kat/` | a verified decision procedure for Kleene algebra with tests | Apache-2.0 |
| `src/opt/` | optimizations of Core MIR | Apache-2.0 |
| `src/clight/` | from Core MIR to CompCert's Clight; uses CompCert4Lean | Apache-2.0, uses LGPL and MIT files |
| `src/asm/` | from Clight to assembly and to bytes; uses CompCert4Lean's compiler | **INRIA non-commercial** |
| `src/testing/` | comparisons with compiled Rust and with QEMU | Apache-2.0 |
| `claude/` | design notes | Apache-2.0 |

Comments speak of documents under [`claude/`](claude/). Those are the design notes: what was done and why, the results, how they were checked, and their limits; [`claude/verified-rust-toolchain.md`](claude/verified-rust-toolchain.md) is the overview. They are copies of working documents that are kept elsewhere, so a copy can be older than the code. Some name files that are no longer used and aren't in this repository.

## Build

    cd src;    lake build      # no dependencies
    cd kat;    lake build
    cd ../opt; lake build
    cd ../clight; lake build   # fetches CompCert4Lean and lean-hardware-float
    cd ../asm; LEAN_NUM_THREADS=1 lake build   # an hour or more; two files need 5 GB of memory each

A build prints the axioms behind the main theorems: they should be `propext`, `Classical.choice` and `Quot.sound` only.

## License

**Two licenses apply; see [`NOTICE`](NOTICE).** Everything but `src/asm/` is under the Apache License 2.0
([`LICENSE`](LICENSE)). `src/asm/` is based on parts of the CompCert verified compiler that are under the INRIA
Non-Commercial License Agreement, and is under the same agreement ([`src/asm/LICENSE`](src/asm/LICENSE)): research,
teaching and evaluation only. Up to and including Clight, nothing depends on `src/asm/`; some scripts
in `src/testing/` run it for tests.

This project uses the [CompCert](https://compcert.org) verified compiler, a research project of INRIA, through
[CompCert4Lean](https://github.com/fanlong/compcert4lean). Whoever publishes results obtained with `src/asm/` has to
acknowledge the INRIA CompCert research project (paragraph 6 of the agreement).
