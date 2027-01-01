# Core MIR in Kleene algebra

Licenses: this folder is under Apache-2.0, but for `asm/`, which is under INRIA's non-commercial license; see `../NOTICE`.

**Files that aren't here.** Comments and this file name some files that were archived in December 2026, since the kernel doesn't use them: old examples and test sets, references to locals with addresses (`Places*`, `Locals*`),
recursion and its stack bounds (`Recursion*`, `Tell*`), the comparison of the model of address translation with QEMU's emulation (`mmu.py`, `tlb.py`), and in `asm/` the machines on the way to `kernel_works` and `kernel_image`: `StackFloor`, `WholeStack`, `KernelWholeStack`,
`FrameOrder`, `FlatInject`, `FlatStack`, `KernelFlat`, `StackWords`, `OneStack`, `KernelOneStack`, `PortStack`, `KernelPort`, `OneMemory`, `KernelMemory`. The documents under `../claude/` are copies of the project's design notes, and can be older than the code.

Build: `lake build` (Lean 4.38.0-rc2, no dependencies).

- `FailKAT.lean`: KAT with fault states, cylindric tests, assignment, separating conjunction, frame rule
- `CoreMIR.lean`: Core MIR syntax and semantics of single functions, its meaning in the algebra, adequacy, verification conditions, frame theorem
- `Calls.lean`: modules of functions that call each other, recursion included; call stack semantics, adequacy, modular verification
- `Auto.lean`: annotations only at loop heads, the other conditions computed and proved sound; the tactics `mir_run`, `mir_loop`, `mir_call`, `mir_auto`
- `Frames.lean`: a page-frame allocator (a bitmap in an array of 64-bit words) and a first client, verified as compiled by rustc 1.97.0
- `Paging.lean`: x86-64 address translation, verified code that builds four-level page tables, how many frames a page costs, exactly (`Mapped.cost`), isolation of programs in user mode, and the kernel's own part of every address space, in which the kernel can execute only its code, in the first two megabytes, and write only to what is behind them (`kmay`, `KTab`, `Good.kern`), and reaches nothing at any other address, with a processor that has SMEP and SMAP (`reach`, `space_only`, `own_only`); see `claude/paging.md` and `claude/rights.md`
- `Unmap.lean`: taking a page out of an address space, and giving its frame back; `Process.lean` uses it; see `claude/tlb.md`
- `Discard.lean`: giving back a whole address space, all pages and tables; `Process.lean` uses it; see `claude/discard.md`
- `Process.lean`: a kernel with up to 16 processes on top of `Paging.lean`, `Unmap.lean` and `Discard.lean`: system calls for memory, giving it back, messages and loading programs, and the end of a process, verified for any history of the running system; see `claude/processes.md`, `claude/loading.md`, `claude/release.md` and `claude/exit.md`
- `Share.lean`: how many frames each process has, counted, what each service does to that and what a page costs, and when a process may have more; no code; see `claude/shares.md`
- `Trap.lean`: entering and leaving the kernel on top of `Process.lean`: saved registers, a scheduler, the first program, the end of programs, a guaranteed share of the memory for every process, a console, input (`call_reads`, `talk_asked`), news for a program about the processes that it has started (`learns`, `told_true`), programs that sleep until a message comes, a process ends or something is typed (`wakes`, `typed_wakes`, `no_lost_wakeup`, `asleep_since`), and programs that may do anything the processor allows; what a program can reach, the kernel can't execute in its own part of the addresses (`given_not_run`); see `claude/traps.md`, `claude/loading.md`, `claude/exit.md`, `claude/shares.md`, `claude/console.md`, `claude/input.md`, `claude/children.md` and `claude/sleep.md`
- `Entry.lean`: the machine code around `trap`: 71 instructions (72 for the processor: `cld` stands for `cld` and `clac`), with ways in for system calls, the timer, the serial port and errors, a model of the processor for them, in which every access goes through the page tables, and the proof that they do what `Trap.lean` assumes; see `claude/entry.md`
- `UserCode.lean`: user mode as a function that the kernel calls: 79 instructions, mostly those of `Entry.lean` in another order, proved on the same model; see `claude/user-code.md`
- `Port.lean`: the machine code of `putc`, `getc` and `rest`, 32 instructions, `in`, `out` and `hlt` among them, with a model of the serial port, on the same model of the processor (`io_step`, `io_ends`, `get_sure`); while `rest` waits for a character, the processor halts (`rest_halts`); see `claude/port.md` and `claude/sleep.md`
- `Tlb.lean`: the machines of `Entry.lean` and `UserCode.lean` with a processor that remembers translations: nothing goes wrong, and all theorems there still hold; see `claude/tlb.md`
- `UserView.lean`: what a program notices on the machine of `UserCode.lean`: nothing of an interrupt, a page that it gives back is gone, its instructions stay, a call that writes a character changes only rax, one that asks for a character finds it in rdi, one that asks which of its children are over finds the answer in rax, one that asks to sleep finds 0 in rax only if something has happened, and it always can run again (`user_unnoticed`, `user_gives_back`, `user_writes`, `user_reads`, `user_asks`, `user_sleeps`, `user_same_program`, `user_comes_back`); see `claude/user-code.md`
- `Turns.lean`: how long a program waits on that machine: unless it has ended or sleeps, it runs again at the 16th time that a program gets the processor, at the latest, and the kernel doesn't come to its end before that (`user_turn`, `user_awaited`); and when the serial port interrupts, the same holds for every process, asleep or not (`user_typed`, `user_typed_awaited`); see `claude/user-code.md` and `claude/sleep.md`
- `Served.lean`: the system calls for processes, memory and messages (0 to 4), each with everything that stays as it was (`maps_all`, `publishes_all`, `opens_all`, `sends_all`, `sends_works`, `launches_all`); paths of the machine of `UserCode.lean` on which given processes don't run, from a call on (`user_called`) or from any moment (`user_rests`); the page tables of any process as bytes; and an example, in which a message arrives (`message_there`); see `claude/serves.md`
- `Paths.lean`: what the machine of `OneCpu.lean` can get to, if the serial port is ready when it is asked (`Can`), with a bound for the number of times that `user` is entered: `putc`, `getc` and `rest` return (`io_can`), and `user` begins at one address, where no other instruction of it is (`entry_only`); a process that isn't ended by an interrupt is still there when others have run (`user_there`), and as long as it waits, awake or asleep, the kernel doesn't come to its end (`user_open`); and after an interrupt, if no program does anything until the next one runs, that one finds what `trap` has left (`user_quiet`); see `claude/user-code.md`
- `Solo.lean`: what the kernel is for one program whose instructions are known, as a machine of its own: registers, flags, a memory of bytes with rights, the instructions of `Machine.lean`, and `int 128` for a page, a character out or in, and sleep, each as one step (`Step`); no page tables, no interrupts, nobody else. The view that a program has on the real machine (`look`), that an instruction executed there is one here (`did_look`) and the other way round (`does`); and what `trap` has done for an interrupted program (`user_after`); see `claude/programs.md`
- `Parrot.lean`: a program of 34 bytes in machine code that writes back what is typed, verified on that machine (`safe`, `echoes`, `on_wire`); see `claude/programs.md`
- `Hosted.lean`: what a compiled program needs on this kernel, 72 bytes of machine code: it asks for a page for static data and the stack, and `con_get` and `con_put` are system calls (`crt`); verified on the same machine for any code behind them that is as `Hosts` says (`Body` is the part of it about the compiled code itself, wherever it is). Then the whole is safe, what it writes and reads are the calls of the compiled code, it never computes for ever without a system call, and whatever is typed can be answered (`Hosts.safe`, `Hosts.calls`, `Hosts.asks`, `Hosts.speaks`, `Hosts.can`); see `claude/programs.md`
- `Answers.lean`: what the kernel can be got to do for a program that is alone, if one chooses what is typed: `Gets` (which views it can get to on the machine of `Solo.lean`, when a given text is typed, whatever is not chosen); for programs behind `crt`, that there is a way for every text, from every state that they get to (`Hosts.gets`); and what `asm/Chosen.lean` needs for the same on the kernel: `getc` with a given character (`pick_act`), pages for a process that is alone (`alone_gets`), and single steps on the whole machine (`step_exact`); see `claude/programs.md`
- `Soon.lean`: how long a program takes on the machine of `Solo.lean`, on every run, whatever the kernel answers and whatever is typed: after at most so many steps (`Soon`), or calls of the kernel (`Due`), it has been where one wants it; the 34 bytes of `Parrot.lean` wait for a character after at most six steps (`Parrot.soon`), and a compiled program behind `crt` after at most as many calls as it still has characters to write, and two (`Hosts.due`); and that the kernel rests only because a program that is alone has asked to sleep (`user_dozes`); see `claude/programs.md`
- `Typed.lean`: what is typed is fetched, the part about the serial port and `getc`: a character that has come in stays in the port until one is fetched, whoever makes the step (`Got.go`); if one was there when `getc` was called, the answer is a character (`Doing.sure`); what has been typed, as what has been fetched and what is in the port (`typed`); and whatever the port does on its own before a step of the kernel, there is such a step (`act_port`, `StartUp.step_port`); see `claude/programs.md`
- `Crowd.lean`: what `asm/Among.lean` needs of `Trap.lean` and `UserCode.lean`: the kernel doesn't rest while somebody who is awake waits for its turn (`user_restless`, `typed_restless`), and system calls 7, 8 and 10 take no frames, whoever else is there (`call_keeps`); see `claude/programs.md`
- `Many.lean`: **what the kernel is for all programs together**: a machine with processes, in which each has registers, a memory with rights and a window for a message (`Net`), and one step is an instruction or a call of the kernel by one of them (`Step`), for every number in rax; no page tables, no interrupts, no scheduler. It is proved that each call that `trap` handles is one such step (`call_net`), and an interrupt by a device none (`device_net`); for that, what a message does, exactly, also when it fails half-way (`sends_exactly`). See `claude/many.md`
- `Relay.lean`: two programs in machine code that work together, verified on that machine: the first one reads characters and sends them to the second one, which it has started, and that one writes them (`safe`, `relays`); whatever is typed, there are steps on which all of it goes through (`can`); see `claude/many.md`
- `Piped.lean`: **a pipe between two compiled programs**, verified on that machine: other bytes in front of the compiled code and behind it (`headA`, `tailA`, `headB`, `tailB`) make the first program start the second one, and send it what it writes, one character in each message; for any two programs that are as `Body` in `Hosted.lean` says, neither does anything forbidden, and what has been read, sent, received and written fits together at every moment (`Pipe.safe`, `Pipe.calls`, `Pipe.waits`); whatever is typed, there are steps on which it goes through (`Pipe.can`); see `claude/pipes.md`
- `Total.lean`: total correctness: a verified module whose loops count down and whose functions don't call themselves always ends (`TVC`, `total_sound`)
- `Records.lean`: memory with an array of records (`recs`), for arrays of structures, as simplification rules for the tactics; see `claude/tables.md`
- `Link.lean`: linking modules verified separately, and reusing a verified library under another specification (`link`, `link_auto`, `AVC.entry_into`)
- `Subsume.lean`: a rule of consequence for contracts, with framing (`Subsumes`, `subsumes_iff`), linking modules whose contracts differ (`link_sub`, `link_total`), and one computed check for everything about code (`link_check`); see `claude/linking.md`
- `Loud.lean`: for functions that call external ones: a computed check that no execution runs forever without events (`loud`), properties of histories from annotations at loop heads (`auto_hist`), and the tactic `mir_ext`; see `claude/external-calls.md`
- `Echo.lean`: an echo server and a filter that ends, with what they have written at any moment
- `Tty.lean`: the part of a terminal driver that edits lines, verified as compiled by rustc 1.100.1 against a function on lists (`cook`)
- `Terminate.lean`: composing finite runs block by block, for proving that a program ends
- `Machine.lean`: instructions of an x86-64 processor on numbers, with one memory of bytes; imports nothing; `asm/Lower*.lean` use it; see `claude/machine.md`
- `OneCpu.lean`: the machine code of `user`, `putc`, `getc` and `rest`, programs in user mode and the serial port on the memory of `Machine.lean`, with page tables that are bytes of this memory under every access; no step fails, all theorems of `UserCode.lean` and `Port.lean` hold there (`user_run`, `Inside.safe`, `user_ends`, `user_interrupted`, `io_run`, `io_returns`, `io_halts`), the caller finds all other bytes as they were (`Back.caller`, `Back.rest`), and compiled code runs on the same machine (`compiled_go`); no instruction of the kernel can change its code (`code_locked`), and the machine fails if one tries it, or if data were to be executed (`write_fails`, `fetch_fails`); see `claude/machine.md` and `claude/rights.md`
- `Decode.lean`: which instruction the bytes at an address are (`decode`), that machine when it reads its instructions from its own memory (`fetch`, `Step`), and an assembler for the same instructions, whose results are decoded again (`enc`, `right`); see `claude/machine.md`
- `StartUp.lean`: the start-up code in long mode, as instructions and as bytes, and a machine that finds the way into the kernel at each interrupt in tables in its memory (interrupt table, descriptors, task state segment) and knows the two interrupt controllers; with the right tables it does what `Decode.Step` does (`step_same`, `step_there`), and the start-up code makes them right and has the serial port interrupt when a character has come in (`boots`); there are two interrupt tables, the usual one and one for waiting, and `lidt` can load the other one while the kernel runs
- `Early.lean`: the first fifteen instructions, from 32 bits without paging, as the loader leaves the processor, to 64 bits (`front_runs`); see `claude/start.md` for both
- `TlbBytes.lean`: that machine with a processor that remembers translations: at each access, at each level of the walk through the page tables, it may use whatever the entry has contained at any moment since CR3 was last written (`TStep`); when nothing harmful is remembered (`Held`), every step is one of `StartUp.lean` (`tstep_is`), and steps of `user`, of programs, and of the start-up code keep it so (`inside_held`, `along_leads`); old entries give the kernel no other rights either (`Current`, `Current.locked`); see `claude/tlb.md`
- `kat/`: a verified decision procedure for KAT and FailKAT, and the tactic `kat` (a separate package, see below)
- `opt/`: optimizations of Core MIR proved with the algebra (a separate package, see below)
- `clight/`: translation of Core MIR to CompCert's Clight, proved correct (a separate package, see below)
- `asm/`: from Clight to x86-64 assembly with CompCert4Lean's verified compiler (a separate package with a restricted license, see below)
- `mir2lean.py`: translator from rustc's textual MIR (unverified): `python3 mir2lean.py [--structs=FILE.rs] [--module=NAME] [--types] [--places=NAME] [--boot=ENTRY] file.mir [function ...]`
- `externs.py`: prints the declarations of external functions from the `extern` blocks of a Rust file (unverified): `python3 externs.py FILE.rs`
- `testing/`: Rust functions, input generators and Lean harnesses for comparing the semantics with compiled Rust

MIR is produced with
`rustc --crate-type=lib -C panic=abort -C debug-assertions=off -C overflow-checks=on -C opt-level=0 --emit=mir`
from a file without `main` (cut the test files before `fn main`). The MIR in the sources comes from rustc 1.97.0 in `Frames.lean`, and from 1.100.1 in `Paging.lean`, `Process.lean`, `Trap.lean`, `Unmap.lean`, `Discard.lean`,
`Echo.lean` and `Tty.lean`; on 2026-12-24 both gave the same Core MIR for every test function.

Test sets (each `testsN.rs` with `gen_inputsN.py`, which writes `inputsN.txt`):

- 1 to 6, 8 and 16 test the translators: integers, calls, loops, arrays and bits, structures, enums, locals in memory, arrays of structures. After a change of `mir2lean.py`, `CoreMIR.lean` or `ClightGen.lean` run
  `bash compare.sh` in `clight/testing/` (C) or `bash compare_asm.sh` in `asm/testing/` (C and assembly). The Lean programs that ran sets 1 to 9 as Core MIR are archived; for set 16 `sh make16.sh` in `testing/` writes `Tests16.lean`
  from the translator's output, and is a pattern for others.
- 10 tests the whole kernel. `Tests10.lean` imports `Trap.lean`, which contains the output for `tests10.rs` from `save` on; the other functions are in `Frames.lean`, `Paging.lean`, `Unmap.lean`, `Discard.lean` and `Process.lean`.
- 18 tests external calls: `bash compare_io.sh` in `asm/testing/` (half a minute, after `lake build AsmPrint IOAsm` in `asm/`), as Core MIR, C and assembly, and `echo`, `filter` and the line editor as programs.
  `python3 testing/mutate18.py 250` alters the functions of `Echo.lean` and `Tty.lean` (from `src/`, after `lake build Echo Tty`).
- Which axioms anything in the five packages depends on: `python3 testing/audit.py` in `asm/`, after `lake build` in all of them (ten seconds)

A Core MIR comparison (from `testing/`, in a copy of `src/`, after `lake build Trap`; about eight minutes compiled, hours interpreted; `lakefile.toml` itself doesn't have the harness, so that `lake build` doesn't depend on `testing/`):

    python3 gen_inputs10.py; rustc -C debug-assertions=off -C overflow-checks=on -O -o tests10 tests10.rs; ./tests10 < inputs10.txt > rust10.out
    printf '\n[[lean_exe]]\nname = "tests10"\nroot = "Tests10"\nsrcDir = "testing"\n' >> ../lakefile.toml
    (cd ..; lake build tests10 && ./.lake/build/bin/tests10 < testing/inputs10.txt) | cmp - rust10.out && echo same

To run the kernel in QEMU with real programs, and to compare the model of the processor in `Entry.lean` with QEMU instruction by
instruction (needs `qemu-system-x86_64`, `as` and `ld`; the machine code is printed from `Entry.lean` by `testing/Stub.lean`):

    cd testing/boot
    python3 run.py 20                                  # 400 runs, three to ten minutes; programs.py makes the image with the programs, serial.out is what they write, serial.in what is typed
    python3 guard.py                                   # does the processor use SMEP and SMAP?  16 altered kernels, two minutes; `lets` in Tlb.lean says what should come out
    python3 trace.py 3                                 # single steps, about twenty minutes; writes trace.txt, about 420 MB
    (cd ../.. && lake env lean --run testing/Trace.lean < testing/boot/trace.txt)
    cd ../..; python3 testing/mutate11.py              # altered machine code, about half an hour; with 60 a random choice,
                                                       # with only '(3[7-9]|40):' the instructions 37 to 40

To run the kernel that CompCert4Lean's verified compiler makes instead of rustc's (first `lake build KernelAsm AsmPrint` in `asm/`; see `claude/kernel-clight.md`):

    cd testing/boot
    python3 run_cc.py 20                               # 400 runs, about five minutes; `run_cc.py 5 false`: without CompCert's optimizations, and with a slower timer
    python3 typist.py 10 cc                            # types one character at a time while everybody sleeps, and looks where the processor is, and whether it is halted; without `cc` rustc's kernel, `cc-false` without optimizations; a minute
    python3 solo.py parrot 20                          # after `lake build Solo Parrot KernelBoots`: the program of Parrot.lean on this kernel, 40 runs, characters one at a time and in bursts, a minute and a half
    python3 solo.py relay 20                           # the two programs of Relay.lean on this kernel, in the same way
    python3 solo.py trace 60                           # random programs on this kernel in single steps against Solo.lean (../SoloTrace.lean), five minutes
    (cd ../../asm && lake env lean --run testing/GuestMain.lean)                 # after `lake build GuestPipe AsmPrint`: writes tty_false.bin and tty_true.bin, the bytes of asm/GuestTty.lean, and pipe_*.bin, those of asm/GuestPipe.lean
    python3 solo.py tty 25                             # the line editor on this kernel, 100 runs against the specification, written again in Python, two minutes
    python3 solo.py pipe 10                            # the line editor and the filter as two processes in a pipe on this kernel, 80 runs, two minutes
    python3 solo.py ttytrace 20                        # the same in single steps against Solo.lean, four minutes
    python3 solo.py turns 6                            # counts interrupts, calls and entries of `user` for the program of Parrot.lean and the line editor, against the bounds of asm/KernelInTime.lean, 24 runs, a minute
    python3 solo.py heard 6                            # what is typed is fetched: the kernel's looks at the serial port and the characters it takes, in QEMU's log, against asm/KernelHeard.lean, 24 runs, a minute
    python3 solo.py crowd 7                            # the same two programs as one of up to 16 processes, among programs that compute for ever or call random services: who runs, in QEMU's log, against the bounds of asm/KernelAmong.lean, 28 runs, half of them typed with pauses, five minutes
    python3 trace_cc.py 3 100                          # the code of `user` in single steps, about two minutes; writes trace_cc.txt
    (cd ../.. && lake env lean --run testing/UserTrace.lean < testing/boot/trace_cc.txt)      # against the model of UserCode.lean, two minutes
    cd ../..; python3 testing/mutate12.py 70           # altered code of `user`, about a quarter of an hour

To compare the finished file with the code that the theorems of `asm/KernelImage.lean`, `asm/KernelBytes.lean`, `asm/KernelStarts.lean`, `asm/KernelTlb.lean`, `asm/KernelNotices.lean`, `asm/KernelServes.lean`, `asm/KernelComes.lean`, `asm/KernelSolo.lean`, `asm/KernelTty.lean`, `asm/KernelChosen.lean`, `asm/KernelMany.lean`, `asm/KernelPipe.lean`, `asm/KernelInTime.lean`, `asm/KernelHeard.lean` and `asm/KernelAmong.lean` are about (from `testing/boot`, after `lake build KernelBoots` in `asm/` and `python3 programs.py memory 40 0`):

    python3 ../../asm/testing/places.py make                             # builds the kernel without the lines of the tests around `user` and writes asm/KernelSpots.lean, a quarter of a minute; then `LEAN_NUM_THREADS=1 lake build KernelChosen KernelMany KernelPipe KernelInTime KernelHeard KernelAmong` in asm/
    python3 ../../asm/testing/places.py compare                          # all bytes that the theorems ask for (23,126 and 17,078, and the page tables), and 4,948 and 3,309 instructions with objdump, seconds; asm/testing/Listing.lean prints both
    python3 ../../asm/testing/places.py bytes 50000 7                    # the decoders of Decode.lean and StartUp.lean and objdump on random bytes, seconds; after each change of them
    python3 look.py                                    # stops 40 runs in QEMU at the first instruction, looks at the state, goes through the start-up code in single steps and looks again, half a minute
    python3 waits.py 150                               # stops 600 times in front of `sti; hlt` and at the first instruction behind the interrupt, and compares with the rules of OneCpu.lean, a minute

`testing/UserStub.lean` prints that code from `UserCode.lean`, and `testing/PortStub.lean` that of `putc`, `getc` and `rest` from `Port.lean`. (Single steps through `putc` and `getc` were compared with the model on 2026-12-29; the scripts `trace_port.py` and `PortTrace.lean` are in the zip of that run, which the user has.)

To check that broken versions of the kernel's functions are rejected: `python3 testing/mutate10.py 120` (for `Trap.lean`, now about 50 seconds for each change; with names of functions after the number, only these are altered. For functions in front of "Calls: some functions know only the registers", a copy of the script that cuts the file there is faster).

## kat/

Build: `cd kat; lake build` (seconds; it needs only `FailKAT.lean`; `opt/` uses it).

- `KATDecide.lean`: the check, proved sound and complete (`equiv_iff`, `language_complete`, `relational_complete`, `fail_iff`)
- `KATTactic.lean`: the tactic `kat`, with hypotheses `x = 0` and counterexamples (imports Lean's own `Lean` library)

See `claude/kat-decision.md`.

## opt/

Build: `cd opt; lake build` (under a minute; it builds what it needs of the main package and of `kat/`). `clight/` uses it.

- `Refine.lean`: refinement of modules in the algebra, for all calls (`Refines`) or from one start (`RefinesAt`), and what it preserves: verified properties, results, panics, termination
- `Optimize.lean`: merging blocks and removing dead ones, proved to be refinements for every module (`optimize_sound`, `optimize_halts`)
- `Checks.lean`: removing run-time checks that verification shows can't fail (`drop_refines`, `drop_safe`)

See `claude/optimization.md`.

## clight/

Build: `cd clight; lake build`. This fetches CompCert4Lean (pinned to one commit) and builds the part of it
that defines Clight; allow about ten minutes the first time.

- `ClightGen.lean`: the translation, with the layout of structures and the passing of enums
- `Layout.lean`: the layout is sound (aligned, in order, no overlap); memory full of zeros
- `CArith.lean`, `CEval.lean`: machine arithmetic, operands and expressions
- `CSim.lean`: the simulation, step by step, with stack buffers for the results of calls
- `CSound.lean`: what it gives for verified code; main theorems `sim`, `clight_outcome`, `clight_safe`, `linked`
- `ClightMain.lean`: whole programs with a `main`; all behaviours of the Clight program (`main_behaves`, `main_terminates`)
- `ClightBoot.lean`: a start function that passes static memory, all zeros, to an entry function (`static_behaves`, `static_terminates`; for arrays `boot_behaves`, `boot_terminates`)
- `OptClight.lean`: optimizing before the translation (`optC`): verified properties carry over, and behaviours stay the same without a specification (`TRefines.main_behaves`, `TRefines.main_same`, `main_exact`)
- `ChecksClight.lean`: leaving out checks that can't fail before the translation (`freeC`, `freeC_safe`)
- `TrapClight.lean`: the kernel of `Trap.lean`: its 48 functions, their translation, the layout of its structure, and one call of `trap`, `boot`, `console` or `hear` in Clight (`trap_clight`, `boot_clight`, `console_clight`, `hear_clight`)
- `UserCall.lean`: user mode as an external function, with the properties that CompCert asks for (`user_ok`)
- `KernelMain.lean`: that kernel as one closed program that runs for ever; every behaviour is a history of the running system (`kernel_behaves`, `kernel_always`), and it ends only when every process has ended (`kernel_exit`); there is always room for everybody (`kernel_room`); what it writes is what programs have asked for (`kernel_prints`), and what it reads goes to those that asked (`kernel_talks`); see `claude/kernel-clight.md`, `claude/console.md` and `claude/input.md`
- `UserWorld.lean`: whatever the machine code of `UserCode.lean` does is what a lawful world does (`user_world`, `user_call`), and what is written and read then (`rounds_prints`, `rounds_talk`, `told_said`); see `claude/user-code.md`
- `ImageClight.lean`: the kernel never goes wrong with a `user` that needs the image, unchanged, in the kernel's structure (`outerI`, `clight_image`); `asm/CallFacts.lean` uses it; see `claude/stack.md`
- `IOCall.lean`: external functions that show an event and give any answer, with the properties that CompCert asks for (`io_ok`)
- `IOSim.lean`: modules with declared external functions (`compileX`, `progX`): every behaviour of the Clight program is one of the module, with the same events (`io_behaves`, `io_verified`, `io_loud`); see `claude/external-calls.md`
- `IOBoot.lean`: the same with a static structure or array (`static_io_behaves`)
- `EchoClight.lean`, `TtyClight.lean`: the programs of `Echo.lean` and `Tty.lean` as whole Clight programs (`echo_clight`, `filter_clight`, `tty_clight`)
- `FilterClight.lean`: the filter of `Echo.lean` without `echo`, so with `con_get` and `con_put` only: what was verified in the larger module holds for it (`filter_ok`), and so it does as a whole Clight program (`filter_clight`)
- `CPrint.lean`, `testing/compare.sh`: prints the result as C and compares it with compiled Rust (unverified); `compare.sh opt` optimizes first, and `SETS="8"` in front selects sets of tests, also for `compare_asm.sh` below

License note: CompCert4Lean is licensed file by file. Everything imported here is LGPL-2.1-or-later
(from CompCert's dual-licensed files), LGPL-2.1, MIT, or Apache-2.0. The compiler passes below Clight are
under INRIA's non-commercial license and are not used in this package.

## asm/

Build: `cd asm; lake build`. This builds CompCert4Lean's compiler and its proof; allow half an hour or more the first time.
`KernelCompiled` and `KernelCompiledOpt` need 5 GB of memory each: on a small machine build with `LEAN_NUM_THREADS=1 lake build`.

- `AsmLink.lean`: every behaviour of the assembly satisfies what was proved in the logic (`asm_behaves`, `asm_terminates`,
  with a static structure or array `asm_static_behaves`, `asm_static_terminates`, and for arrays `asm_boot_behaves`, `asm_boot_terminates`)
- `OptAsm.lean`: optimized modules to assembly (`asm_opt_behaves`, `asm_opt_same`)
- `CheckAsm.lean`: verified modules without the checks that can't fail, to assembly (`asm_free_behaves`)
- `KernelAsm.lean`: the kernel of `Trap.lean` to assembly, for ever (`kernel_asm`, `kernel_asm_always`, `kernel_asm_exit`, `kernel_asm_room`, `kernel_asm_prints`, `kernel_asm_talks`)
- `WholeAsm.lean`: that assembly together with the machine code of `user` and the programs, as one machine (`whole_never_fails`, `whole_history`, `whole_reached`, `whole_console`, `whole_talk`); see `claude/user-code.md`, `claude/console.md` and `claude/input.md`
- `WholeTlb.lean`: the same machine with a processor that remembers translations (`tlb_whole_never_fails`, `tlb_whole`), and what a program notices in it (`whole_unnoticed`, `whole_gives_back`, `whole_writes`, `whole_reads`, `whole_asks`, `whole_sleeps`, `whole_same_program`, `whole_comes_back`, `whole_calls_back`); see `claude/user-code.md`
- `IOAsm.lean`: programs with external calls to assembly (`asm_io_behaves`, `asm_io_verified`, `asm_static_io_behaves`), with `echo_asm`, `filter_asm` and `tty_asm`; see `claude/external-calls.md`
- `Evaluate.lean`: lets Lean's kernel run functions defined by well-founded recursion (`fix_eq_fixD`, the commands `evaluable`, `public_name`, the tactic `kernel_true`)
- `EvalCompiler.lean`: the verified compiler in a form that the kernel can run, proved equal to it (`transf_clight2_program.ev_eq`)
- `Succeeds.lean`: that compilation succeeds, for a given program, with the answers of the heuristics as a table (`compiler_hints`, `asmBy_ok`); see `claude/succeeds.md`
- `Stages.lean`: the same for big programs, pass by pass and a few functions at a time (`literal`, `pieces`, `run_of`, `run_opt_of`)
- `KernelCompiled.lean`, `KernelCompiledOpt.lean`: the running kernel compiles, for every image, without and with CompCert's optimizations (`kernel_compiled`, `kernel_opt_compiled`; three to five minutes each)
- `KernelRuns.lean`: what follows for these two assembly programs, also as part of the whole machine (`kernel_runs`, `machine_starts`, `machine_never_fails`)
- `StackBound.lean`: the assembly semantics with a stack of `N` bytes, a check computed on the assembly program, and the proof that a program that passes it never needs more (`bounded_correct`, `bounded_iff`, `never_exceeds`); see `claude/stack.md`
- `StackTable.lean`: the command `stack_table`, which works out the table for that check
- `KernelStack.lean`: the running kernel needs at most 496 bytes, optimized 464, for ever and for every image (`kernel_fits`, `kernel_small`, `kernel_never_exceeds`; half a minute after `KernelCompiledOpt`)
- `Lower.lean`: CompCert's assembly instructions as instructions of `Machine.lean`; see `claude/machine.md`
- `LowerArith.lean`, `LowerSound.lean`: CompCert's semantics is right about them: arithmetic, values and memory; every covered instruction, and runs without calls (`lowered`, `num_step`, `num_run`; seconds, they need only `CompCert4Lean.X86.Asm`)
- `LowerFrames.lean`: the same for calls, returns and frames, with return addresses as tokens, and for whole programs (`calls_run`, `program_ends`, `Calls.seven_on_cpu`)
- `Transplant.lean`: the command `transplant T as T' [c => d, ...]`, which carries the proof of a theorem of a library over to other definitions; the kernel checks the copy. It imports only Lean
- `AnyReturn.lean`: compiled code uses a return address for nothing but returning: it does the same whatever the place for the return address shows (`any_correct`, `any_iff`); needs only `StackBound.lean`, `Transplant.lean` and CompCert4Lean; see `claude/machine.md`
- `PlainCalls.lean`: calls, returns and frames on numbers as the printer writes them, with plain `call` and `ret` (`plain_run`, `plain_ends`), and from a Clight program that ends to the processor (`compiled_ends`); two examples (`Seven.seven_plain`, `Peek.tells`); a program may end at any address (`End`) if the frame of its first function is no multiple of 16 (`Fair`, `skew`); `LowerFrames.lean` had tokens for this
- `PlainWorld.lean`: compiled programs that call external functions, on numbers and for ever: a machine that runs the printed instructions one by one, and in which a call of an external function is one step that a relation on numbers describes (`CStep`, `Meets`); whatever it shows, the program shows in CompCert's semantics, it is never stuck, and it always gets to the next call or to the end (`on_ready`); see `claude/machine.md`
- `OutsideNums.lean`: what external functions read and write as words, and what they have to keep (`Returns`, `back_num`, `puts_num`)
- `Loads.lean`: every compiled program that passes two computed checks can be loaded so that all hypotheses of `on_ready` hold (`can_load`), also at addresses that are chosen, with instructions of any length (`Plan`, `load_plan`), and whatever else is in memory (`load_in`)
- `KernelAny.lean`: the running kernel does the same whatever the places for its return addresses show, and all its instructions are covered (`kernel_any`, `kernel_covered`; half a minute after `KernelStack`)
- `KernelCpu.lean`: the running kernel on numbers, for ever, with 496 bytes of stack, optimized 464 (`kernel_on_cpu`, `cpu_talks`, `cpu_always`, `kernel_loads`), and what `user`, `putc`, `getc` and `rest` do there (`KOut`, `kernel_meets`; a minute after `KernelAny`)
- `KernelUser.lean`: the machine code of `user`, `putc`, `getc` and `rest` does what `KOut` says (`user_code`, `putc_code`, `getc_code`, `rest_code`), one call at a time
- `CallFacts.lean`: at every call of `user` rdi is the address of the kernel's structure, and there is room on the stack (`Checks.calls`); all that is known of the compiled kernel, optimized or not, in one structure (`Checks`)
- `KernelOneCpu.lean`: the whole kernel on the machine of `OneCpu.lean`, from the first instruction on, for ever: nothing goes wrong (`never_fails`), what a program sees is a state of the running system (`program_runs`), how it ends (`at_the_end`), and a program runs again after each entry, unless the kernel waits for the port for ever, which it does also while all programs sleep and nothing is typed (`comes_back`); half a minute after `KernelUser`; see `claude/machine.md`
- `KernelBoots.lean`: that for the running kernel, with 496 bytes of stack, optimized 464 (`kernel_works`, `Opt.kernel_works`), and a start for every image and any address where it ends (`kernel_boots`, `Opt.kernel_boots`; a minute)
- `KernelCalled.lean`: the last two instructions of the start-up code, which set rsp and call the kernel, lead to that start, and at its end the kernel is back behind this `call` (`called`, `kernel_called`, `Opt.kernel_called`; `kernel_waits` says that there is such a state; a quarter of a minute)
- `Linked.lean`: a compiled program at the addresses that a linker has chosen, given as a table with the length of each instruction: if it passes computed checks, it is a possible choice (`plan_of`); what memory has to contain (`Shown`, `shown_same`); and the whole code as a list (`codeOf_at`)
- `KernelLinked.lean`: that for the kernel: from a state as `Start` says, all hypotheses of `KernelCalled.lean` hold (`linked_waits`; half a minute)
- `KernelSpots.lean`: the table, written by `asm/testing/places.py make`; after a change of the kernel, the start-up code or rustc it has to be made anew
- `KernelImage.lean`: the running kernel in the finished file, for ever (`kernel_image`, `Opt.kernel_image`; a minute and a half); see `claude/machine.md`
- `ByteRuns.lean`: the theorems of `KernelOneCpu.lean` for a machine that decodes the bytes in its own memory: nobody changes the code (`Mid.keeps`), so both machines do the same (`bytes_works`, `bytes_called`); the check that a list of bytes is a list of instructions (`agree`, `reads_of`)
- `KernelBytes.lean`: that for the running kernel in the finished file (`kernel_bytes`, `Opt.kernel_bytes`): its code is the list of bytes `text`; there are states as the theorem asks for (`bytes_there`); a minute, 4.6 GB: build with `LEAN_NUM_THREADS=1`; see `claude/machine.md`
- `StartRuns.lean`: the theorems of `ByteRuns.lean` on the machine of `StartUp.lean`: nobody changes the tables, so both machines do the same (`full_works`, `full_called`), and the start-up code leads there (`linked_starts`)
- `KernelStarts.lean`: **the running kernel in the finished file, from the first instruction that the loader starts, for ever** (`kernel_loaded`, `Opt.kernel_loaded`; from the first instruction in long mode `kernel_starts`); there are states as the theorems ask for (`loaded_there`); a quarter of a minute; see `claude/start.md`
- `TlbRuns.lean`: the theorems of `StartRuns.lean` on the machine of `TlbBytes.lean`, which remembers translations: no step of the kernel or of a program leaves anything harmful to be remembered (`Mid.held`), so both machines do the same (`tlb_works`, `linked_tlb`), and all the time the kernel is confined to its own memory (`Confined`, `linked_confined`)
- `KernelTlb.lean`: **`kernel_loaded` on a processor that remembers translations** (`kernel_remembers`, `Opt.kernel_remembers`; from the first instruction at a high address on `tlb_starts`); a program finds what `Trap.lean` says, wherever its translations come from (`WorksT.finds`); at every moment the page tables let the kernel execute only its code, and write only to what isn't code (`WorksT.guarded`), and nothing at all at any other address, those of programs included (**`kernel_confined`**, `Opt.kernel_confined`); see `claude/tlb.md` and `claude/rights.md`
- `Notices.lean`: **what a program notices on that machine**, from one moment at which it runs to a later one: a path of the machine on bytes, through compiled code, `user`, `putc`, `getc`, `rest` and other programs, is one of the machine of `UserCode.lean` (`Follow.go`), so the theorems of `UserView.lean` and `Turns.lean` hold for it (`Notices`, `Begun.notices`)
- `KernelNotices.lean`: **the same for the running kernel in the finished file, from the loader on** (`kernel_notices`, `Opt.kernel_notices`); see `claude/user-code.md`
- `Serves.lean`: **what the system calls 0 to 4 do on that machine**, for the caller, for the receiver of a message, for a new process, and for all that don't run, whoever runs before (`Serves`, `Begun.serves`, `Serves.mail`, `Serves.birth`)
- `KernelServes.lean`: **the same for the running kernel in the finished file, from the loader on** (`kernel_serves`, `Opt.kernel_serves`); see `claude/serves.md`
- `Comes.lean`: **there are paths on which programs run again, on that machine**: from every state to a next program or to the end, and after every interrupt and system call to every process that isn't ended by it, awake or asleep (`Comes`, `Begun.comes`); so what `Notices` and `Serves` say is about something, and a message that can be delivered arrives on some path, and a new process runs (`Notices.comes`, `Serves.mail_comes`, `Serves.birth_comes`)
- `Arrives.lean`: **an example on which `Notices`, `Serves` and `Comes` are about something**: a run on which the first program starts another one, that one asks for a page and opens a window, the first one sends it a word, and it runs and finds the word (`Begun.message_`, `Begun.word_arrives`)
- `KernelComes.lean`: **both for the running kernel in the finished file, from the loader on** (`kernel_comes`, `kernel_word`, `Opt.kernel_comes`, `Opt.kernel_word`); see `claude/user-code.md`
- `Obeys.lean`: **a program that does what its instructions say, on that machine** (`Obeys`): whatever the kernel, the devices and other programs do in between, its view is always one to which the steps of `Solo.lean` lead, and what it writes and reads there goes over the wire in this order (`Begun.solo`); if there is no other program, exactly that has gone over the wire, at every moment (`Begun.wire_`); how the first program begins (`Begun.first_view`); and that a program can always go on (`Begun.obeys_on`)
- `KernelSolo.lean`: **the same for the first program on the running kernel in the finished file, from the loader on**, for every image whose program is safe in `Solo.lean` (`kernel_solo`); and with the 34 bytes of `Parrot.lean` in the image: at every moment what has gone out over the wire is what has come in, but for one character at most (`kernel_parrot`, `Opt.kernel_solo`, `Opt.kernel_parrot`; half a minute); see `claude/programs.md`
- `Guest.lean`: a program that the verified compiler has made, behind the start-up code of `Hosted.lean`: an assembler and linker in Lean make a list of bytes of it (`layout`, `text`), one computed check looks at the result again (`Fits`; Lean's kernel decodes the bytes), and then all holds that `Hosted.lean` asks (`Fits.hosts`), if the program never ends; also in other bytes that have the compiled code at the same place (`Fits.body`, `Fits.far`); see `claude/programs.md`
- `GuestTty.lean`: the line editor of `Tty.lean`, a Rust program verified with the logic, as such a list of 646 bytes, or 518 with optimizations: whatever is typed, what it has written is the beginning of what the specification says, and all of it whenever it asks for a character (`text_edits`); and whatever is typed, there is a run on which it is answered (`text_can`); a minute
- `KernelTty.lean`: **this Rust program on the running kernel in the finished file, from the loader on, down to the characters on the wire** (`kernel_tty`, `Opt.kernel_tty`; seconds); see `claude/programs.md`
- `Chosen.lean`: **whatever is typed, there is a run of the kernel on which the program gets it**: what a program that is alone can get to on the machine of `Solo.lean`, when a given text is typed, it can get to on the machine on bytes, and exactly this text has come in over the wire then (`Begun.gets`); for the first program from every moment on every run at which it runs, and it can always get there (`Begun.anytime`; half a minute); see `claude/programs.md`
- `KernelChosen.lean`: **so the line editor on the kernel in the finished file never gets stuck**: at every moment, whatever has been typed until then, it can still answer every text completely (`kernel_answers`); the same for the 34 bytes of `Parrot.lean` (`kernel_echoes`), and for every program that is safe in `Solo.lean`, as far as it can answer there (`kernel_gets`; all three also with `Opt.`; seconds)
- `InTime.lean`: **a program that is alone gets on, on every run**, if devices interrupt it at most `D` times in a row before its next instruction (`Steady`), and the serial port sends what it has been given (`Kindly`): what it does on the machine of `Solo.lean` after at most `M` steps, it has done on the machine on bytes before `user` has been entered more than `M (D + 1)` times, or it sleeps and the kernel halts (`Begun.in_time_`); if devices interrupt it at most `K` times between two calls (`Slow`), only the number of calls matters (`Begun.in_calls`); see `claude/programs.md`
- `Endless.lean`: there are endless runs of this kind, from every moment on (`Begun.runs_on`)
- `KernelInTime.lean`: **so what is typed is answered in time, on the running kernel in the finished file**: with the 34 bytes of `Parrot.lean`, from every moment on, before `user` has been entered more than `6 D + 7` times, the program waits for input and all that has come in has gone out (`kernel_parrot_in_time`); with the line editor, all that the specification says has gone out, after a number of entries that is known if the timer is slow (`kernel_tty_in_time`); and for every program that is safe in `Solo.lean` (`kernel_in_time`; all also with `Opt.`; seconds)
- `Heard.lean`: **what is typed is fetched**: a character that is in the port when a program asks for one is the answer, on every path (`Begun.heard`); and on every run on which nobody types over a character that hasn't been fetched (`Unhurried`), all that had been typed at some moment has been fetched after a bounded number of turns (`Begun.round_steady`, `Begun.round_slow`), and so has every text that is typed (`Begun.text_steady`, `Begun.text_slow`); see `claude/programs.md`
- `Typist.lean`: from every moment on, for every text, there is an endless run on which exactly this text is typed, each character as soon as there is room for it, and on which the devices do what `Heard.lean` and `InTime.lean` ask of them (`Begun.types_on`)
- `KernelHeard.lean`: **so whatever is typed is answered, on the running kernel in the finished file, from the fingers to the wire**: it comes back with the 34 bytes of `Parrot.lean` (`kernel_parrot_typed`), and it is edited and goes out as the specification says with the line editor in Rust (`kernel_tty_typed`), with a known bound for the number of entries of `user`; and for every program that is safe in `Solo.lean` (`kernel_hears`; all also with `Opt.`; seconds)
- `Among.lean`: no program can keep another one from getting on, on every run on which the timer ends every other program's turn some time and the port does its part. Whatever the others are and do: a program that is interrupted, or calls the kernel but not for its end or for sleep, runs again after at most 16 entries of `user` (`Begun.back`), and so does everybody, awake or asleep, when the serial port interrupts a program (`Begun.back_typed`); and a program that is known (`Member`), among others that aren't, needs for `M` steps of `Solo.lean` at most `16 M (D + 1)` entries (`Rounds.in_time`), and for `c` calls `16 (K + c (K + 1))` (`Rounds.in_calls`)
- `Crowded.lean`: there are such runs, from every moment on (`Begun.lives_on`, `Begun.lives_any`)
- `KernelAmong.lean`: **so no program can starve another one, on the running kernel in the finished file** (`kernel_unstarved`); and the line editor in Rust, started as a new process by any program and among any others, gets to its next question and has then written exactly what its specification says about what it has read (`kernel_tty_among`; both also with `Opt.`; half a minute)
- `ManyRuns.lean`: **on a run on which all programs do what their instructions say (`Obey`), the processes in the memory of the machine (`netAt`) are always those of the machine in `Many.lean`**, and exactly what is written and read there has gone over the wire; also when the kernel comes to its end; and in every state any process can be the next one to make a step (`Everyone`, `Begun.everyone`); see `claude/many.md`
- `KernelMany.lean`: **the same for the running kernel in the finished file, from the loader on**, for every image whose programs are safe in `Many.lean` (`kernel_many`); and with the two programs of `Relay.lean` in the image: at every moment what has gone out over the serial line is what has come in, but for the last two characters at most (`kernel_relays`); both also with `Opt.`; see `claude/many.md`
- `GuestPipe.lean`: the filter, compiled (`Guest.Filter.checked`), and the line editor and the filter in a pipe: what a compiled program with `con_get` and `con_put` means, as a function on lists (`Meant`), and that any two such programs in a pipe do what the composition of their functions says (`Meant.calls`, `Meant.can`), so these two (`pipe_safe`, `pipe_shouts`, `pipe_can`); see `claude/pipes.md`
- `KernelPipe.lean`: **these two Rust programs on the running kernel in the finished file, from the loader on, down to the characters on the wire** (`kernel_pipe`, `Opt.kernel_pipe`; seconds); see `claude/pipes.md`
- `testing/insn/run.sh`: compares `Machine.lean`, `Lower.lean` and the printer with this computer's processor on random instructions and states, after `lake build Lower` (`bash run.sh 6000 50 11`: 300,000 cases in three minutes); run it after each change of one of the three.
  `testing/insn/calls.sh` runs the example of `LowerFrames.lean` as machine code, after `lake build LowerFrames`
- `AsmPrint.lean`: runs the compiler and prints assembly (the printer is unverified; it writes calls, returns and frames as `frame` in `PlainCalls.lean` has them, also in the first function of a whole program, if its frame is no multiple of 16)
- `testing/compare_asm.sh`: compares the assembly with compiled Rust, `compare_asm.sh opt` that of the optimized modules; `testing/mutate_asm.py` checks that the comparison notices altered assembly
- `testing/compare_io.sh`: compares programs with external calls, results and events, with compiled Rust on test set 18; then `testing/mutate_io.py` tries altered assembly
- `testing/run_stack.sh`: runs the programs of `KernelStack.lean` in single steps, the kernel with a `user` that puts random numbers into the registers (`kernel_stub.c`), and compares the lowest rsp with the bounds (after `lake build AsmPrint KernelStack`; `bash run_stack.sh 8 60` takes about twenty minutes, `1 10` three)
- `testing/compare_kernel.sh`: compares `trap`, `boot`, `console` and `hear`, as C and as assembly, with compiled Rust on test set 10 (seconds); then `testing/mutate_kernel.py 60` tries altered assembly (a minute)

**License: this package depends on CompCert4Lean files under INRIA's non-commercial license**
(`LicenseRef-INRIA-CompCert`): research, teaching and evaluation only. Nothing outside `asm/` does.
