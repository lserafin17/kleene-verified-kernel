# User mode as a function: the whole kernel as machine code

Status: results marked **[Lean]** are checked in `src/UserCode.lean`, `src/UserView.lean`, `src/Turns.lean`, `src/clight/UserWorld.lean`, `src/asm/WholeAsm.lean`, `src/asm/WholeTlb.lean`, `src/asm/Notices.lean`, `src/asm/KernelNotices.lean`, `src/Paths.lean`, `src/asm/Comes.lean`, `src/asm/Arrives.lean` and `src/asm/KernelComes.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license.

**Corrected on 2026-12-30: `whole_same_program` and `user_same_program` said too little.** Their hypothesis "the program doesn't end in between" (`Lives` in `UserView.lean`) was false for every interrupt of this program, also by the timer, because its definition compared states and allowed "exceptions" with numbers that don't exist. So these two theorems held only for a program that hadn't been interrupted at all. `Lives` now asks for an event that exists (`e.ok`), the texts of the theorems are the same, and they say what was meant; `lives_irq` shows that an interrupt by a device is allowed. `same_program` in `Entry.lean` is defined differently and was right.

**Added in the evening of 2026-12-29:** `user_asks` (`UserView.lean`) and `whole_asks` (`asm/WholeTlb.lean`): what a program finds after system call 9, which tells it which of the processes that it has started are over; see `claude/children.md`. The machine code of `user` is unchanged.

**Added on 2026-12-30:** `user_sleeps` and `whole_sleeps`: the same for system call 10, by which a program sleeps; see `claude/sleep.md`. `turn_path` and `whole_turn_path` ask now that the process is awake; `whole_calls_back` holds for system call 10 too, with its old text.

**Added in the evening of 2026-12-30:** the serial port interrupts when something has been typed, and that wakes every program that sleeps (`claude/sleep.md`). The code of `user` has a way in for it, three more instructions, and all later ones have other numbers. New: `user_typed`, `user_typed_awaited` (`Turns.lean`), and `port`, `typed`, `typed_awaited` in `Notices`.

**Added late that evening:** when all programs sleep, the kernel waits until something is typed. `user_sleeps`, `whole_sleeps` and `sleeps` in `Notices` say so for a program that finds 1 in rax after system call 10. The code of `user` is unchanged.

`claude/kernel-clight.md` made the kernel one closed C program, compiled by the verified compiler, which calls an external function `why = user(&kernel, c)` to let programs run. `claude/entry.md` proved machine code that enters and leaves the kernel, but in another arrangement, in which machine code calls `trap`. So the two results didn't meet. Now `user` itself is written and proved, and **one theorem covers both halves: the compiler's assembly, the machine code that it calls, and the programs in between.**

## The code

79 instructions (76 until the evening of 2026-12-30), as a list in Lean (`ucode`); `testing/UserStub.lean` prints it for the assembler. 62 of them are instructions of `Entry.lean`.

1. **The call** (48 to 55): the six registers that belong to the caller (rbx, rbp, r12 to r15) go on the caller's stack, and rsp into a word of static memory, `KSP`. Then `c` goes from rsi to rax.
2. **The way out** (56 to 78): the instructions 43 to 65 of `Entry.lean`, up to `iretq`.
3. **The way in** (0 to 38): the instructions 0 to 38 of `Entry.lean`, with the same five places to enter (a system call, the timer, the serial port, errors without and with a code), up to the kernel's own page tables in CR3.
4. **The return** (39 to 47): the reason goes to rax, rsp and the six registers come back, `ret`.

**The caller has a stack of its own.** The processor takes a fixed address for the stack at every interrupt and writes over what is there. In `Entry.lean` that stack is empty while a program runs. Here the caller's registers wait, so they must be somewhere else. `ULay` says that the two stacks and `KSP` don't overlap, and leaves open where they are.

## The model

That of `Entry.lean`, with six more instructions (`uexec`). Two notions describe the call:

- **`Called`:** the caller is at the first instruction, with 88 bytes free on its stack and the kernel's own page tables in use. Everything else may be anything.
- **`Kept`:** what the caller relies on when it goes on: the right address, rsp, the six registers, all that is on its stack, a clear direction flag, and its memory at every moment, whatever it writes there.

In `UserCode.lean` the compiled kernel between two calls is one step: `trap`, as Core MIR. If `Kept` doesn't hold, that step fails. In `WholeAsm.lean` this step is gone: there the compiled kernel runs by the steps of CompCert's assembly semantics.

## Results

About `user` alone, with `trap` in Core MIR:

- **`user_never_fails`. [Lean]** No instruction ever faults, the kernel can always be entered, and whenever `user` returns, `Kept` holds.
- **`user_ends`, `user_returns`. [Lean]** The code always comes to an end. After an interrupt `user` returns, with the right reason, and with the program's registers in the kernel's structure and nothing else changed.
- **`history`, `history_back`, `history_done`. [Lean]** What the caller sees is a history of the running system of `Trap.lean`.
- **`reached_fits`. [Lean]** New about `Trap.lean`: in every reached state all 131,463 words (131,447 until 2026-12-27) of the kernel's structure are below 2^64. So nothing is lost when C sees them as words.

The bridge to CompCert:

- **`user_world`. [Lean]** Whatever a run of the machine does, with up to 2^64 calls of `user`, there is a `Lawful` world in which these calls do the same. The world is allowed to depend on 64 bits that the kernel doesn't know; here they are the number of the call.
- **`user_call`. [Lean]** Seen from the C program, each of these calls is a call of the external function in this world, in CompCert's sense.

And the whole, in `WholeAsm.lean`. The machine starts in the initial state of the assembly program that the compiler makes of the kernel. It goes by CompCert's steps until that program is about to call `user`; then the processor's model takes over, one instruction at a time, with programs that do what they like; and after `ret` the assembly program goes on with the words that are in the kernel's structure then, and with the answer. If compilation succeeds, for any choice of the compiler's heuristics, any image and any layout, up to 2^64 calls:

- **`whole_never_fails`. [Lean]** Nothing goes wrong on either side: the assembly program never gets stuck, so there is no undefined behaviour and no panic, and the code of `user` never faults and never gives back anything wrong.
- **`whole_history`. [Lean]** What happens is a history of the running system of `Trap.lean`, with exactly the rounds that have taken place.
- **`whole_reached`. [Lean]** While a program runs, the machine is in a state of `Trap.lean`. So all theorems there apply: isolation, saved registers, fairness, programs that don't change while they last.
- **`whole_goes_on`. [Lean]** The compiled kernel doesn't run for ever without calling `user`.
- **`whole_exit`. [Lean]** It ends only when no program can run any more, and then with exit code 0. Since later on 2026-12-25 that means that every process has ended, and all memory is free (`halts_empty`, `claude/exit.md`).

The proof doesn't look into the compiled code. It takes the world that does what has happened so far, for which `kernel_asm` says what the assembly program shows next.

## What a program notices, on a processor that remembers

Added on 2026-12-28. Two things were missing in the theorem about the whole. Its processor didn't remember translations. And it was about single states: "while a program runs, all theorems of `Trap.lean` apply". What one program finds before and after compiled code and other programs have run was stated only for the arrangement of `Entry.lean`, in which machine code calls `trap`.

**The machine** (`TWStep` in `WholeTlb.lean`) is that of `WholeAsm.lean` together with the past: all contents that the page tables may have had since CR3 was last written, as in `claude/tlb.md`. The code of `user` and programs go by the steps of `Tlb.lean`. The compiler's assembly goes by CompCert's steps, and at each of them it may write anything to the kernel's structure on its way; all of that may be remembered. It is a new failure if an old entry leads compiled code astray, or the code of `user`, or the processor on its way into the kernel.

If compilation succeeds, for up to 2^64 calls:

- **`tlb_whole_never_fails`. [Lean]** Nothing goes wrong: what `whole_never_fails` says, and none of these new failures.
- **`tlb_whole`. [Lean]** This machine reaches nothing that the one without a memory of translations doesn't reach. So `whole_history`, `whole_reached`, `whole_goes_on` and `whole_exit` hold for it.
- **`tlb_whole_current`. [Lean]** While a program runs, whatever the processor remembers is current.
- **`whole_unnoticed`. [Lean]** A device interrupts a program. `user` returns, compiled code runs, other programs run and call the kernel, any number of times. When the program runs again for the first time, its registers, address and flags are as they were, and so is every word that it finds, or a fault where there was one, except in its window. That holds whatever old entries the processor uses, before and after.
- **`whole_gives_back`. [Lean]** A program gives a page back by service 5 and finds 0 in rax. Then every access to the page faults, whatever the processor remembers, and everything else is as before.
- **`whole_same_program`. [Lean]** As long as a program doesn't end, every instruction that the processor could fetch for it stays.

**These theorems speak about something.** They have a path as a hypothesis, from the interrupt to the moment when the program runs again. Such paths exist:

- **`whole_starts`. [Lean]** From the initial state of the assembly program, the first program gets to run.
- **`whole_comes_back`. [Lean]** From every state in which a program runs at an address in the lower half, and whatever device interrupts it, there is a path on which it runs again, after at most 17 calls of `user`. On this path the timer interrupts the others.
- **`kern_goes`. [Lean]** Compiled code always gets to the next call of `user` or to its end, after finitely many steps.

**The console** (later on 2026-12-28, `claude/console.md`): compiled code may also call `putc` between two calls of `user`, and the machine records the characters (`WLog`, `TWLog`). `whole_console`: exactly what the finished calls of `user` ask for has been written. `whole_writes`: a program that asks for a character finds 0 in rax when it runs again, everything else as it was, and its character has been written. `whole_calls_back`: like `whole_comes_back`, for a program that has called the kernel.

**Input** (still later that day, `claude/input.md`): compiled code may call `getc` too, and the machine records characters and answers in one order. `whole_reads`: a program that asks for a character finds 0 in rax when it runs again, and in rdi the answer of `getc` that came first after its call, whatever others have read since. `whole_talk`: the whole record is that of a history of the running system. For this the relations in the theorems of this document (`UGo`, `THist`, `Along`, `TWLog`, `Passes` and others) have one more index, what is written and read; for a program that isn't concerned nothing else changed.

`UserView.lean` has the same for the machine of `UserCode.lean`, without the compiler and its license (`user_unnoticed`, `user_gives_back`, `user_same_program`, `user_comes_back`). The proof there carries a property of the state of `Trap.lean` along the steps (`Along.track`); other theorems of `Trap.lean` about two states, such as `never_starved`, can be carried over in the same way.

### For the kernel in the finished file

Added on 2026-12-30. The theorems above are about the machine of `WholeTlb.lean`, where compiled code runs in CompCert's semantics. The machine that executes the bytes in its memory, from the loader on (`claude/start.md`, `claude/tlb.md`), had only statements about single moments: whenever a program runs, memory and registers show a state of `Trap.lean`. Nothing said how the states at two moments belong together.

**`kernel_notices`, `Opt.kernel_notices`** (`asm/KernelNotices.lean`)**. [Lean]** For every image, from the first instruction that the loader starts, on every path, the machine gets to a state from which, for ever, `WorksT` holds (what `kernel_remembers` says) and `Notices`. In `Notices`, `t` is any state that the machine gets to in which a program runs, at an address in the lower half; it is interrupted (`Interrupted`); then come any steps, of the kernel and of other programs, but none of this one (`Passes`, `Elsewhere`); and in `t'` it runs again. "Finds" means: wherever the processor has the translations from, before and after.

- **`left`, `timer`, `port`:** a program is left by an interrupt only, and at every moment the timer and the serial port can interrupt it.
- **`typed`, `typed_awaited`:** when the port interrupts, every process that is there, also one that sleeps, runs at the 16th time that a program gets the processor, at the latest, and the kernel doesn't come to its end before that (`claude/sleep.md`).
- **`unnoticed`:** after an interrupt by a device all 16 registers, the address and the flags are as they were, and it finds at every address what it found there, or a fault as before, except in its window.
- **`turn`:** it runs again at the 16th time that a program gets the processor, at the latest, on every path. That holds after a system call too, but not after 6 (the end) and 10 (sleep).
- **`awaited`:** the kernel doesn't come to its end before that.
- **`gives_back`, `writes`, `reads`, `asks`, `sleeps`:** what it finds after system calls 5, 7, 8, 9 and 10. The character that it writes is the first thing that goes over the wire after its call, and a character that it reads is the first one that has come over the wire since.
- **`same_program`:** every instruction that the processor could fetch for it is still there, whatever it and others do, unless it ends (`Lasts`).

`turn` and `awaited` are new for the older machine too: **`user_turn`, `user_awaited`** (`Turns.lean`)**. [Lean]** They count how often a program gets the processor (`AlongN`), and carry along how far away the turn of the waiting process still is (`Soon`).

**How.** `Follow` says where the machine on bytes is and by which path of the machine of `UserCode.lean` it got there since an earlier moment. `Follow.go` keeps that for each step, whoever makes it: compiled code, `user`, `putc`, `getc`, a program, or the processor at an interrupt. Then the theorems of `UserView.lean` apply to the path, and `Mirror` and `Current` bring their conclusions back to bytes.

Stronger since then: the theorems in `UserView.lean` and `WholeTlb.lean` say of the process `q`, whose window is excepted, that it is the one that runs (`Whose`); before, only that it is there.

The system calls 0 to 4 (processes, memory, messages) are in `Serves`, since late on 2026-12-30: `kernel_serves`, `claude/serves.md`.

**Checks.** Build of everything that uses the changed files, on top of a build from empty folders in the same run; axiom audit; 43 altered definitions and statements, all rejected, 11 of them only because a hypothesis that is missing is used in the proof; three controls accepted. Nothing was run, since no code of the kernel changed.

**Limits.** What is proved here is for every path: a program can be interrupted at any moment, the machine always gets on to a next program, or the kernel waits for the port, in `putc` or, while all programs sleep, in `rest` (`WorksT`), and after 16 of them it is this one's turn. That there is a path on which the program runs again was proved in the next step, see below. As in all theorems about the whole, `user` may be entered fewer than 2^64 times. `turn` counts turns, not instructions or time.

### There are such paths

Added on 2026-12-31. `Notices` and `Serves` (`claude/serves.md`) say what is true when a program runs again, *if* there is a path from one moment to the other. If there were none, they would say nothing.

**`kernel_comes`, `Opt.kernel_comes`** (`asm/KernelComes.lean`)**. [Lean]** For every image, from the first instruction that the loader starts, on every path, the machine gets to a state from which, for ever, `WorksT`, `Notices`, `Serves` and `Comes` hold. In `Comes` (`asm/Comes.lean`):

- **`starts`:** there is a path to a first program.
- **`next`:** from every state that the machine gets to there is a path to a program or to the kernel's end, on which no program does anything and `user` is entered once at most; also from where the kernel waits for the port.
- **`interrupts`:** while a program runs, it can execute `int n`, cause an exception, or be interrupted by the timer or the port, at any moment.
- **`answered`:** after an interrupt or a system call there is a path to a next program, if there is a process that isn't ended by it (`Spares`): any other process; or the one that is interrupted, if it is at an address in the lower half and hasn't asked for its end or made an error.
- **`back`:** after an interrupt or a system call, sleep included, there is a path to *every* such process, awake or asleep, with at most 17 entries of `user`, and none of it running before. **`reaches`:** the same from any moment at which a program runs, with at most 16.

With the older theorems that gives `Notices.comes` (a program that a device interrupts can run again, and then finds everything as it was), `Serves.mail_comes` (a message that can be delivered arrives, on some path) and `Serves.birth_comes` (a new process does run, on some path). **[Lean]**

**An example with all of that: `kernel_word`, `Opt.kernel_word`. [Lean]** On the kernel in the finished file, from the loader on, there is a run on which the first program starts another one, that one asks for a page and opens a window for one word in it, the first one sends it the first word of its image, and the other one runs and the processor finds the word, wherever it has the translation from; before, there was 0 (`Arrives` in `asm/Arrives.lean`; `user` is entered at most 77 times). It is `message_there` of `Served.lean`, step by step on bytes.

**Also new:** `user_open` (`Paths.lean`) **[Lean]**: as long as a process waits that hasn't ended, awake or asleep, the kernel doesn't come to its end. `user_awaited` said that of programs that are awake.

**How.** The two things that were missing: *(1)* The kernel may wait for the port. The port does what it likes between two steps, so it may also be ready just then. `Can` (`Paths.lean`) is a path on which one may choose what the port does before each step, and all the rest is as on every path. *(2)* A bound for the entries of `user`, because the theorems hold for fewer than 2^64 of them. Entries are counted by the address of the next instruction, so nothing else may be at the address where `user` begins: no other instruction of `user` (only that one is `push rbx`), none of `putc`, `getc` and `rest`, and none of compiled code, because compiled code calls `user` there (`gate_entry`). To a given process: the port interrupts, which wakes everybody, and then the timer interrupts each other program before it does anything; after 16 of them it is this one's turn (`typed` in `Notices`).

**Limits of this part.** The paths exist in the model, where the devices may do at any moment whatever they are allowed to. On these paths the port is ready when it is asked, something is typed when all programs sleep, or somebody is asleep who has to run, and the timer comes at once. Nothing says that a path is likely, or that a real port or timer behaves like that. What holds on every path is in `WorksT` and `Notices`.

**Checks of this part.** All five packages built from empty folders in the same run, and then the new files; axioms of all 27,051 constants in 111 modules (`asm/testing/audit.py`, new); 74 altered definitions and statements, for instance no process that is left, a program at any address, 15 entries for 16, another word or address, a window that is too small: all rejected, three controls accepted. Rejected means that the proof no longer goes through; for many that is only because it uses the hypothesis that was removed, and three were stopped by a limit of Lean. Nothing was run, since no code of the kernel changed.

### Checks of the first part

Clean builds and an axiom audit. An example shows that the new failure can happen: if the processor could remember tables full of zeros at the start, compiled code would be led astray. Eight altered versions of the definitions and hypotheses, all rejected by the proofs: compiled code may leave any memory behind; no condition on the past at the start; compiled code runs with a program's page tables; the program itself may run in between; it may be at any address; no exception for the window; it may end in between; the answer to service 5 isn't looked at. Nothing was compared with QEMU, because neither the code nor the model of the processor changed.

## What changed in earlier files

On 2026-12-28 the proof of `WInv.call` in `WholeAsm.lean` was split into lemmas (`last_round`, `call_next`, `call_stop`, `call_first`); no statement or definition changed.

On 2026-12-25: `Story` in `clight/KernelMain.lean`, the definition of a history, now says more: that programs do in each round what the world says, and that `trap` runs with the reason that the world gives. Before, it only said that they do something that the processor allows, for some reason. So `kernel_behaves` and `kernel_asm` say more than before, with the same hypotheses, and their texts mention the world (`Story X img U`). `kernel_always` and `kernel_asm_always` kept their text then (they changed with the end of processes, `claude/exit.md`). Nothing was removed.

`testing/boot/user.py`, which made an unproved `user` for the tests, isn't used any more.

## Checks

- **Clean builds** of the files above with everything they import, and an axiom audit.
- **In QEMU**, the program of `whole_never_fails`, printed and assembled: 220 runs (17,882 system calls, 36,193 interrupts by the timer, 1,525 errors) with CompCert's optimizations and 55 (4,244, 8,953 and 376) without. All results as they should be, 33 kinds of forbidden acts included. For the test, a few lines around `user` put other numbers into the caller's registers at each call, and check them, rsp, a word on the stack, the direction flag and CR3 afterwards.
- **Instruction by instruction:** 3,075 calls of `user` in single steps, 221,384 states compared with the model: registers, two flags, CR3, both stacks, `KSP`, `frame`. No differences, and every one of the 76 instructions was met. The linker's layout meets `ULay` and `KTab`, every call was as `Called` says and every return as `Kept` says. (`testing/boot/trace_cc.py`, `testing/UserTrace.lean`)
- **Altered code:** 70 changes of one or two instructions, chosen at random. The proofs reject 67. The other three exchange two loads of registers that don't depend on each other. (`testing/mutate12.py`; the unaltered code, written out in the same way, is accepted.) Eleven more, by hand, in QEMU: all noticed. Exchanging the pops of r12 and r13 was noticed only after the test put different numbers there.

## Limits

- **CompCert's assembly isn't the processor's memory.** In `WholeAsm.lean` the compiled code runs in CompCert's semantics, with blocks of memory, an unlimited stack and a return address in a register of its own; `user` runs in the model of `Entry.lean`. At each call the 131,463 words, `c` and the answer are handed from one to the other. That real machine code does the same with one flat memory is the printer's, assembler's and linker's work, as for every program compiled with CompCert. Since 2026-12-29 there is the same machine with one stack for both halves, the contents of the frames included (`kernel_shares` in `asm/KernelOneStack.lean`, `claude/stack.md`). There it is proved that rsi and rax are the places for `c` and the answer, and that `Kept` lists what CompCert's code relies on (`one_rsi`, `one_returns` in `asm/OneStack.lean`); in the theorems of this document that is by reading the calling convention.
- **`putc` and `getc`** are one step each of the assembly program here, which shows the character or the answer. Since 2026-12-29 there is the same machine with their machine code and the serial port (`kernel_ports` in `asm/KernelPort.lean`, `claude/port.md`); all theorems here hold for it.
- **The image** isn't among the words that are handed over. That compiled code leaves it alone is proved for Clight, but the machine of `WholeAsm.lean` takes it for granted.
- **Compilation succeeds** is an assumption of the theorems in `WholeAsm.lean` and `WholeTlb.lean`. Since 2026-12-28 it is proved for this kernel, with and without optimizations and for every image, if the first program starts at 0x400000 (`machine_starts`, `machine_never_fails` in `asm/KernelRuns.lean`, `claude/succeeds.md`).
- **The stack is unlimited** in the theorems of this document, and `Called` is a condition on the processor's state at each call. In QEMU the stack has 64 KB. Since 2026-12-28 there is the same machine on one stack of 480 bytes, for compiled code and `user` together, where rsp at the call is computed from the bytes in use and `Called` is a consequence (`small_never_fails` in `asm/KernelWholeStack.lean`, `claude/stack.md`). All theorems here hold for it.
- **2^64 calls**, which take centuries.
- **The page tables under compiled code.** `WholeTlb.lean` takes the kernel's own tables to be in use while compiled code runs. `user` returns with them, that is proved (`Kept`); that compiled code never writes CR3 is so because CompCert has no such instruction, not by a theorem.
- **Coming back is a possibility** in `whole_comes_back`, which says that there is a path. That every path gets there, if the timer never stops, is `turn` in `Trap.lean`, which counts interrupts; for the machine on bytes it is `turn` in `Notices`, and that there is a path is `back` in `Comes`, see above.
- As in `claude/entry.md`: the start-up code, the model of the processor (compared with QEMU only), no non-maskable interrupts, one processor, no vector registers.

## Next

1. Done on 2026-12-28: a bound for the stack, and the whole machine on a stack of that size, with rsp at each call computed from the bytes in use (`claude/stack.md`).
2. One flat memory for both halves, at least for the kernel's structure and the image. The first part is done (2026-12-29): the compiled kernel alone runs with all its frames in one block of 480 bytes, and `small_frames` says where they are in the machine of `WholeStack.lean` (`claude/stack.md`). The second part too, on the same day: that block and the processor's stack are one (`asm/OneStack.lean`). Next, the kernel's structure at its address.
3. Done on 2026-12-28: a processor that remembers translations under the whole. Unmapping and the end of processes are done too (`claude/release.md`, `claude/exit.md`).
4. Done for `turn` on 2026-12-30 (`user_turn`, and on bytes); and late on the same day for `never_starved`, messages and new processes, on bytes: `kernel_serves`, see `claude/serves.md`.
5. Done on 2026-12-31: a path on which the program comes back, on the machine on bytes, and one to every other process (`kernel_comes`).
7. Done on 2026-12-31: what all of this is for a program whose instructions are known, from its first instruction on, with any number of interrupts and calls: a small machine on which it is alone (`Solo.lean`, `asm/Obeys.lean`, `claude/programs.md`).
6. Open, small: every history of `Trap.lean` in which programs have flags that the processor allows is one of the machine on bytes. `Comes` and `Arrives` have its steps one by one (`Begun.calls_with`, `Begun.beat`), but for service 8, where the path has to choose what is typed. Since later on 2026-12-31 there is such a path for service 8 too (`Begun.typed_way` in `asm/Chosen.lean`, `claude/programs.md`). Then each example in `Trap.lean` would be one about the finished kernel.
