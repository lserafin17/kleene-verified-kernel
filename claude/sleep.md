# Sleep: a program waits until something happens

Status: results marked **[Lean]** are checked in `src/Trap.lean`, `src/UserView.lean`, `src/Turns.lean`, `src/Port.lean`, `src/OneCpu.lean`, `src/StartUp.lean`, `src/asm/WholeTlb.lean`, `src/asm/KernelOneCpu.lean` and `src/asm/KernelNotices.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Those in `asm/` depend on files under INRIA's non-commercial license. The kernel with this change has gone through the verified compiler. This was the first part of step 2(f) in the log, done on 2026-12-30; the second part, 2(f2), "until something is typed", followed in the evening of the same day, and later that evening the first half of 2(f3), "all may sleep". The second half, 2(f3b), "the processor halts", was done on 2026-12-31. They have sections of their own below.

Until now a program that waited for a message, or for the end of a process that it had started, asked again and again, and got its turn for that each time. Now it can sleep: it gets no turn until something has happened.

## System call 10

A program with 10 in rax sleeps until

- **its window has been used**: another program has sent it a message, or has tried and failed half-way because of a gap in the memory of one of the two (answers 6 and 7 of service 3), which closes the window too; or
- **a process is over**, whichever; or
- **something has been typed**: the serial port has interrupted (since the evening of 2026-12-30).

When it goes on, it finds 0 in rax, and has to look for itself what has happened, as with a condition variable. So it is used like this: *look; if there is nothing, sleep; look again.*

- **Nothing is lost between looking and sleeping.** If something happens while the program is awake, the kernel makes a note, and the next system call 10 comes back at once with 0 and takes the note away. (Rust's `thread::park` works the same way.)
- **If nobody else is awake,** the kernel itself waits, until something is typed; then the program goes on and finds 1 in rax, and everybody else is woken too. (Until the evening of 2026-12-30 it found 1 at once.)


## The code

The structure of the kernel is the same, and so are its size and the machine code around it. Two free bits of the word `ready[q]` are in use now: bit 33 is the note, bit 34 says that `q` sleeps.

    pub fn wake(k: &mut Kernel, a: usize, b: usize)      // for a ≤ q < b: whoever sleeps can run again; the others get a note
    pub fn nap(k: &mut Kernel, me: usize) -> usize       // service 10; asks `pick` whether somebody else can run

`pick`, the scheduler, takes only processes that are there (bit 0) and don't sleep, with one comparison: `ready[n] & 0x400000001 == 1`. `trap` calls `wake(k, x, x + 1)` after service 3 to `x`, and `wake(k, 0, 16)` when a process is over or the serial port has interrupted. The kernel has 48 functions. **The bound for its stack is the same**: 496 bytes, 464 with optimizations.

## Results

About the running machine, for every state reached from the start, whatever programs have done. `Naps p q` is a step in which program `q` executes system call 10; `Rings p q` one in which something happens that `q` may be waiting for, as above. `awake` says that a process can run; it is defined by the kernel's word, and the theorems say what it means: who runs is awake (`runs_awake`), and who is awake runs before 16 more interrupts have happened (`turn`).

- **`wakes`. [Lean]** After a step `Rings p q`, `q` is awake, if it is there.
- **`no_lost_wakeup`. [Lean]** Something happens (`Rings`) while `q` is awake; then come any steps in which `q` neither ends nor asks to sleep. When it asks now, the answer is 0 and it is awake.
- **`sleeps_itself`. [Lean]** Whoever is awake stays awake in every step in which it neither ends nor asks to sleep itself. So nobody can put another process to sleep.
- **`asleep_since`. [Lean]** If a process sleeps, then it has asked for that at some moment, and got the answer 0, and since then it hasn't run and nothing has happened that it may be waiting for. So nobody oversleeps, and nobody is forgotten.
- **`wait_true`** (and `nap_true`)**. [Lean]** When a program goes on after the answer 0, something has happened: before it asked, but after it had asked the last time; or since then, while it slept.
- **`watched`. [Lean]** While somebody sleeps, somebody else runs, or is the one for which the kernel waits: the last one that asks is never marked as sleeping. `halts_empty` still says that the kernel stops only when no process is left, asleep or awake.
- **`call_naps`. [Lean]** The answer is 0 or 1; if it is 1, the program is awake and every other process sleeps; all other registers are as they were; every process is still there with its memory and its window; no frame is taken.
- **`window_rings`. [Lean]** Whenever the window of a process that isn't running changes, the step is one that wakes it. So the kernel doesn't forget a way in which a message can come.

With the machine code of `user`:

- **`user_sleeps`** (`UserView.lean`), **`whole_sleeps`** (`asm/WholeTlb.lean`)**. [Lean]** A program has 10 in rax and executes `int 128`. When it runs again for the first time, it finds 0 or 1 in rax and everything else as it was, except in its window; and if it finds 0, something has happened, as in `wait_true`. The second is about the compiled kernel, on a processor that remembers translations.
- **`whole_calls_back`** keeps its text: also for a program that has asked to sleep there is a path on which it runs again, after at most 17 calls of `user`. On this path another program does something wrong and ends.

**Not vacuous. [Lean]** An example in Part 6 of `Trap.lean`: the first program starts another one and asks to sleep; the answer is 0 and it sleeps; the other one ends, and the first one is awake.

**How it is proved.** One lemma, `nap_step`, says how the two bits change in each step of the machine; the theorems about histories follow the steps from the start. That somebody can always run is `Handled.fit`: whoever ends wakes all others, and nobody falls asleep as the last one.

## Until something is typed

Added in the evening of 2026-12-30. Until then a program that waited for a character asked again and again, and so kept everybody else from being the last one awake. Now the port interrupts, and the program waits like this: *ask for a character (system call 8); if there is none (256), sleep (system call 10); ask again.*

**The way of the interrupt.** The start-up code tells the port to interrupt when a character has come in, and the interrupt controller to let that through: vector 36. The machine code of `user` has a new way in for it, three instructions, which hand the reason 3 to `trap`; the timer has 1. `trap` does what it does for the timer, and wakes everybody. It doesn't read the character: that is still the work of system call 8, so everything about who gets which character (`claude/input.md`) stays as it was.

**Why nothing is lost between asking and sleeping.** If the character comes after the answer 256, the port interrupts as soon as a program runs, and the kernel makes a note for whoever is awake; then the next system call 10 comes back at once. This is `no_lost_wakeup` again, whose text is the same; `Rings` has a third case now.

- **`typed_wakes`. [Lean]** After an interrupt by the port every process is awake.
- **`user_typed`, `user_typed_awaited`** (`Turns.lean`)**. [Lean]** On the machine of `UserCode.lean`: the port interrupts the program that runs, and `q` is any process that is there, asleep or not. Then `q` runs at the 16th time that a program gets the processor, at the latest, on every path, whatever the others do; and the kernel doesn't come to its end before that. (If `q` itself is interrupted, it has to be at an address in the lower half, or it ends.)
- **`typed`, `typed_awaited`, `port` in `kernel_notices`. [Lean]** The same for the kernel in the finished file, instruction by instruction on bytes, with a processor that remembers translations. `port` says that the interrupt can come at any moment at which a program runs: the controller lets it through.
- An example in Part 6 of `Trap.lean`: the first program sleeps, the port interrupts the other one, and the first one is awake.
- For a program that is interrupted by the port `unnoticed` holds as for the timer, and `turn`, `same_program` and the others too: their texts speak of any device.

**What isn't proved: that the port does interrupt.** The model of the port has no moment at which it must. That a character leads to an interrupt is the port's promise, and was only tested. So the theorems say: *if* it interrupts, everybody who waits runs soon.

**What changed.** The code of `trap` (one more branch, and 3 is no longer an error), the machine code around it (71 instructions in `Entry.lean`, 79 in `UserCode.lean`), the interrupt table, and six more instructions of start-up code. Definitions that main theorems use: `Handled`, `Ended`, `Rings`, `Event.why`, `idt`, and `Round.ok` (four reasons). `Away` allows an interrupt by either device, so `undisturbed`, `undisturbed_faults`, `undisturbed_frames` say more than before, and `resumes` too. `asleep_since`, `nap_true`, `wait_true`, `user_sleeps` keep their texts, but "something has happened" now includes the port. The rules of the machine in `OneCpu.lean` allow two writes to the port that were failures before (`Arms`). `whole_comes_back`, `turn_path` and others keep their texts. No main theorem was removed. The stack is the same: 496 and 464 bytes.

**Checks of this part.**

- All five packages built in this run, with every module (1,094 jobs in `asm/`), and an axiom audit. The Core MIR of `trap` is what the translator makes of `tests10.rs`.
- **Set 10**, now 2,464 inputs, 360 of them new, with 2,766 interrupts by the port, as compiled Rust, Core MIR, C, and assembly with optimizations off and on: no differences, 93 panics, all from memory that violates the invariant.
- **In QEMU**, with a new scenario `typed`: up to four programs sleep until something is typed, write it back, and send a message at the end; one program is awake until it has all these messages. Each counts how often it was woken; a character that wakes nobody would leave everything waiting for ever. With the verified compiler's kernel 180 runs of all scenarios, 72 without its optimizations, and with rustc's 18; then 150 more of `typed`, and 30 in which the characters come one by one with pauses of up to 30 milliseconds (8,299 characters, 673,149 interrupts by the timer, only 54,465 system calls: the programs do sleep). All as they should be. **Before that, one of 180 runs hung, because of a mistake in the test, not in the kernel:** a reader that was done early sent its message into the window of the loader of a program that wasn't there yet. The scenario starts the receiver first since then, and the 180 runs were made again.
- **The finished file:** all bytes that the theorems ask for (22,646, and 16,672 with optimizations), 4,871 and 3,253 instructions and the 61 of the start-up code are those in the file. 36 runs stopped at the start, where the port's registers and the controllers' masks were as they should be too.
- **Single steps** of `user` against the model: 158,390 states with 54 interrupts by the port, and 293,000 others, no differences; each of the 79 instructions was met. In single steps the timer is always waiting and comes first, so the script switches it off half of the time. The older arrangement of `Entry.lean` with rustc's kernel: 564,133 states, no differences, 70 of 71 instructions met (the last one is never executed).
- **Kernels with a mistake:** ten (nobody is woken, one process is forgotten, only the interrupted one is woken, the timer wakes instead, the port ends the program, and so on). Set 10 notices all of them.
- **Altered definitions and statements:** 38 in `Trap.lean`, `Entry.lean`, `Turns.lean`, `OneCpu.lean`, `StartUp.lean` and `asm/Notices.lean`, all rejected; six controls accepted. Of 30 altered versions of the code of `user` the proofs reject 27; two of the others exchange loads that don't depend on each other, and one changes a number on the stack that nobody looks at.
- **Altered assembly:** 60 changes of one instruction, 48 noticed; the other 12 loosen or tighten a check of a bound at a value that doesn't occur in the inputs.

## When all sleep

Added late in the evening of 2026-12-30. Until then the last program that was awake got the answer 1 at once and had to ask again and again, so somebody always had to be busy. Now the kernel waits for it.

**The way.** `console`, which looks at the registers of the interrupted program before `trap` does, has a new answer, 258: the program asks to sleep, there is no note for it, and `pick` finds nobody else who can run. Then the loop of the kernel calls a new external function, `rest`, and then `trap` as always, which gives the answer 1. `rest` waits until a character has come in (`claude/port.md`): at first with five instructions that asked the port again and again, now halted (next section). It doesn't fetch the character. The port's interrupt comes as soon as a program runs, and wakes everybody, as before.

- **`call_rests`. [Lean]** A program asks to sleep. Then either the kernel rests and the program finds 1, and all others sleep, or there are none; or the kernel doesn't rest and the program finds 0. So 1 now means: the kernel has waited.
- **`talk_rests`. [Lean]** In any history, each time that the kernel has rested, some process had asked to sleep, all others slept, and it found 1. So the kernel never rests while somebody is awake.
- **`user_sleeps`, `whole_sleeps`. [Lean]** They have one more line: if the program finds 1, the kernel has rested in between, and that was the first thing that went on at the port.
- **`sleeps` in `kernel_notices`. [Lean]** For the kernel in the finished file, on bytes, with old translations: if the program finds 1, there was a moment between its call and its return at which the kernel ran and a character was there that nobody had fetched (`Typed`). This is a theorem about the instructions of `rest`, not an assumption.
- `io_ends`, `io_returns` say that `rest` returns as soon as a character is there; `kernel_always` and `kernel_room` have one more kind of event.

**A main theorem says less now, on purpose.** `kernel_works` and those that build on it (`kernel_image`, `kernel_bytes`, `kernel_starts`, `kernel_loaded`, `kernel_remembers`, `kernel_notices`) say that from everywhere a program runs again after finitely many steps, or the end comes, or the kernel waits for the port. The last case (`Waits`) was only `putc` with a port that is busy. Now it is also `rest` with a port to which nothing has come. Without this, the statement would be false: if all sleep and nobody types, no program runs.

**What else changed.** `Talks` and `Io` in `Trap.lean` have one more case, and `Talks` depends on the kernel's memory, because the answer does; so do the statements that contain it. `console_ends` and `console_clight` say `bidden` where they said `asked`. `outer`, `Told`, `Shown`, `Kind` (`clight/`) and `KOut` (`asm/`) have one more external function. In assembly `rest` is `f69`. `trap` and the machine code of `user` are the same as before, and so is the bound for the stack: 496 and 464 bytes.

**Checks of this part.**

- All five packages built from empty folders (CompCert4Lean's own files were built before), and an axiom audit. The 48 functions in the Lean files are what the translator makes of `tests10.rs`.
- **Set 10**, now 2,664 inputs, 200 of them new, with 2,389 answers 258: compiled Rust, Core MIR, C, and assembly with optimizations off and on: no differences, 93 panics as before.
- **In QEMU**, with a new scenario `rest`, in which no program stays awake: 475 runs of all 19 scenarios with the verified compiler's kernel, 95 without its optimizations, and 190 with rustc's: all as they should be. In single steps `user` did what its model says (79,554 states), and the stack was at most 352 of 496 bytes deep, or 336 of 464.
- **One character at a time** (`testing/boot/typist.py`): it types a character, waits, and looks where the processor is; it has to be in `rest` whenever everybody sleeps, and every character has to be answered. 20 runs with the verified compiler's kernel (584 characters, 1,752 looks), 14 with rustc's (382 and 1,146): all right.
- **The finished file:** the 22,905 bytes that the theorems ask for (16,857 with optimizations), and 4,938 and 3,299 instructions, are those in the file; 38 runs stopped at the start.
- **Kernels with a mistake:** nine altered versions of the new line in `console`, all noticed by set 10; three of `rest` (it returns at once, it takes the character, it looks at the wrong bit), all noticed by `typist.py`.
- **Altered definitions and statements:** 43, in `Trap.lean`, `Port.lean` and `asm/`; six controls accepted, 42 rejected, some only because a term no longer fits. For the one that `Port.lean` accepts see `claude/port.md`.
- **Not done:** `mutate10.py`, `mutate11.py`, `trace.py`, altered assembly, and the sets of the translators, which didn't change.

## The processor halts

Added on 2026-12-31. Until then `rest` asked the port again and again, so the processor was as busy as with programs. Now it halts, and looks only once for each interrupt.

**The way.** `rest` looks at the port. If nothing is there, it loads another interrupt table (`lidt`) and executes `sti; hlt`: interrupts are let in, and the processor stands still until one comes. The interrupt comes while the kernel runs, in ring 0, so the processor stays on the kernel's stack and puts five words there. In the other table every entry in use leads to the instruction behind `hlt`, which loads the usual table again; then rsp gets its old value, and `rest` looks again. So there is no handler and no `iretq`, and the machine code of `user`, `trap` and all compiled code are the same as before. The timer still interrupts at each tick; the processor halts again some instructions later.

**The character is announced once more.** If the port's own interrupt ends the waiting, it is gone, and the programs that sleep would not be woken by it. So before it returns, `rest` tells the port not to interrupt and then to interrupt again (0 and 1 to port 0x3f9). With a character there, that makes a new interrupt, which comes as soon as a program runs and wakes everybody, as before.

**What is proved.**

- **`rest_halts`** (`Port.lean`), **`io_halts`** (`OneCpu.lean`)**. [Lean]** Wherever `rest` is, at most thirteen more instructions are executed before the processor halts or `rest` returns, on every path. So the kernel never waits busily for a program's input.
- **The theorems about the finished file say more now,** with the same text, because `Waits` is stricter: from everywhere, on every path, after finitely many steps a program runs, or the end comes, or `putc` waits for a busy port, or **the processor is at `sti; hlt` with nothing typed**. Before, it was anywhere in `rest`. This holds for `kernel_works`, `kernel_image`, `kernel_bytes`, `kernel_starts`, `kernel_loaded`, `kernel_remembers` and `kernel_notices`, so on bytes, from the loader on, with old translations, for every image, optimized or not.
- **`io_step`, `io_ends`, `Done`. [Lean]** `rest` still does what it did: it returns as soon as a character is there, after at most seventeen instructions, and leaves it there; the registers of the caller, rsp, its part of the stack, the direction flag and the page tables are as they were. **One thing is new:** the 48 bytes below the caller's part of the stack may have changed. Compiled code never relied on them (`KOut` allows 416).
- **No program ever runs with the wrong interrupt table, and the kernel never waits with the usual one.** Both are failures of the machine (`Act.astray`, `Proc.halt`), and no step fails.
- **`set_of`, `nest_is`** (`StartUp.lean`)**. [Lean]** On the machine that reads its tables from memory: the entries 32 to 39 of the second table are gates to the instruction behind `hlt`; the interrupt controllers send nothing else; and the timer can always interrupt, so there is a next step.

**The model.** `sti; hlt` is one instruction there (bytes fb f4), because the processor lets no interrupt in between the two: after `sti` it first executes the next instruction. So a character that comes in after the look isn't missed: its interrupt waits, and ends the `hlt` at once. When an interrupt comes, isn't said, only that one can. `lidt` moved from the start-up code's instructions (`StartUp.lean`) to those of the running kernel (`Decode.lean`): it reads its ten bytes from memory at this moment, as an instruction with a constant in memory does.

**Definitions that main theorems use have changed:** `pcode` (32 instructions, before 22), `Arms` (0 to port 0x3f9 is allowed too), `Proc` (it has IDTR; `Full` had it before), `Act` (rules `wait` and `astray`; `event` asks for the usual table), `Decode.decode`, `Move`, `Set`, `Book`, `ULay`, `Spots`, `Waits` (stricter), and what is asked of calls of `putc`, `getc` and `rest` (`Roomy`: 48 bytes below rsp, which every call has). No main theorem was removed. Those about one call of `putc`, `getc` or `rest` (`io_step`, `io_run`, `Did`) say a little less, as above: 48 bytes of the stack may have changed. No theorem about the whole kernel says less.

**Checks of this part.**

- All five packages built, 1,120 jobs in `asm/`, and an axiom audit. No function of the kernel and no translator changed, so set 10 wasn't run.
- **The finished file:** the 23,120 bytes that the theorems ask for (17,072 with optimizations), 4,948 and 3,309 instructions and the 61 of the start-up code are those in the file. The decoder agrees with `objdump` on 300,000 random strings (95,182 decoded). 40 runs stopped at the start, the second table included.
- **The new rules against QEMU** (`testing/boot/waits.py`, new): 600 times stopped in front of `sti; hlt` and at the first instruction afterwards: registers, rsp, the five words on the stack, flags, both tables: no differences. rsp was 8 modulo 16 each time, as in all calls that follow the convention.
- **Whole runs in QEMU:** 200 with the verified compiler's kernel, 40 without its optimizations, 79 with rustc's: all as they should be. New scenario `announce`: the last program that is awake never reads, so the others go on only if the port announces the character once more. Without that scenario a kernel that forgets it passed all tests.
- **One character at a time** (`typist.py`): 15 runs with the verified compiler's kernel; in 1,215 of 1,266 looks while everybody slept the processor was halted, in the others it was in the few instructions around.
- **Kernels with a mistake:** ten altered versions of `rest` (character not announced again in three ways, one of the tables not loaded, rsp not restored or wrongly, interrupts off, and so on): all noticed.
- **Altered definitions and statements:** 38 in `Port.lean`, `OneCpu.lean`, `Decode.lean` and `StartUp.lean` (another jump, a table not loaded, rsp saved elsewhere, 32 bytes of room for 48, one instruction less in a bound, programs with any interrupt table, seven entries instead of eight, the timer off, and so on): all rejected, some only because a proof term no longer fits; four controls accepted.
- **Not done:** set 10, single steps of `user` (`trace_cc.py`), `run_stack.sh`, `mutate10.py` to `mutate12.py`: the code that they test is the same. The compiled kernel's stack isn't compared with the 48 bytes that an interrupt takes; that they fit is proved.

**Limits.** That the port interrupts again after 0 and 1 is trusted, and was tested in QEMU only. So is that `hlt` ends with an interrupt that was waiting already. Non-maskable interrupts aren't covered; the second table has no entry for them, so one that comes while the kernel waits would reset the machine. The timer isn't stopped while the processor waits.

## What changed in the first part

- **`turn` (main theorem) has another hypothesis:** `awake` instead of `able`. It has to: a process that sleeps gets no turn. For a program that never uses system call 10 the two are the same (`sleeps_itself`). `turn_path` and `whole_turn_path` changed in the same way.
- `able` keeps its definition, "the kernel's word isn't 0", but no longer means that the process can run; `live_able` says only that the kernel knows every process.
- **Service 10** was an unknown service, answered with 99.
- **What theorems are about**: the code of `trap` and `pick`, and two new functions behind the others, so that the numbers of the others stay. In assembly the start function, the structure, `user`, `putc` and `getc` have the numbers 64 to 68. `Handled` has a new case, and in the case of system calls a message wakes its receiver; `Kt.over` wakes everybody; `Picked` asks for a process that doesn't sleep; `KOk`, the invariant, has a new part, `up` (who runs doesn't sleep).
- Auxiliary lemmas: `Inv.served` excludes service 10 too; `over_ready` needs the invariant; words in `ready` are below 2^35 (before: 2^33) in `Small`, `reached_marks` and others; `closer` asks that the process is awake after the step.

No other main theorem got another text. Isolation, saved registers, shares of the memory, the console, input and news about children are proved for the new kernel by the same theorems as before.

## Checks

- **A build from empty folders** of all five packages with every module (CompCert4Lean was built before; 1,083 jobs in `asm/`), and an axiom audit. The functions in the Lean files are what the translator makes of `tests10.rs`. Commit `769edb6`.
- **Compiled Rust against Core MIR, C, and assembly with optimizations off and on:** set 10, now 2,104 inputs. No differences; 93 panics, all from memory that violates the invariant. New: 160 histories in which programs open windows, send, end and sleep, and 200 with any words in `ready`.
- **In QEMU,** with a new scenario `sleep`: a receiver, two programs that send each other messages in turn, and a program that starts up to 30 processes, all sleep while they wait, and a last one sleeps until nobody else is awake. Each counts its calls: an answer 0 without a reason, or a lost wake-up, would be noticed. With the verified compiler's kernel 204 runs of all scenarios (80,790 system calls, 86,930 interrupts by the timer, 6,845 processes that ended) and 68 of this one; 85 without its optimizations; with rustc's 85, and 100 of this one, 40 of them after the programs had been made stricter. All as they should be.
- **The finished file:** all bytes that the theorems ask for (22,547, and 16,573 with optimizations) and 4,904 and 3,288 instructions are those in the file; 34 runs stopped at the start; 16,704 states of `user` in single steps. No differences.
- **Kernels with a mistake** (compiled by rustc), 14 of them: no note, sleepers not woken, one process forgotten, the note not taken away, the last one falls asleep too, the scheduler runs sleepers, and so on. Set 10 notices all of them, the scenario `sleep` in QEMU 12; it misses the two that forget one process at an end.
- **Altered versions** of the translated functions, chosen at random: 32 of `nap`, 22 of `wake`, 12 of `pick`, 24 of `trap`. The proofs reject 23, 17, 10 and 15; the other 25 loosen or tighten a bounds or overflow check at a value that doesn't occur, or say 17 for 16 where `trap` isn't called. The unaltered code was accepted.
- **Altered statements:** 32 changes of the new theorems and definitions and of `turn`, all rejected, about a third only because a hypothesis that is gone is used in the proof.
- **Altered assembly:** 60 changes of one instruction, 49 noticed; the others loosen or tighten a check of a bound, an address or an overflow at a value that doesn't occur in the inputs.
- **Not done:** the bound for the stack wasn't compared with single steps again (`run_stack.sh`), nor were the test sets of the translators run, since the translators didn't change.

## Limits

- **Nobody is told what has happened**, only that something has. Every end of a process wakes everybody, also those that wait for something else. With at most 16 processes this costs little.
- **No theorem says that a waiting program gets its message**, since that depends on the sender. `wakes` and `turn` say that it gets its turn soon after.
- **A character wakes everybody**, whatever they wait for, and the first one that asks gets it. The others ask in vain and sleep again.
- **That the port interrupts** when a character has come in is trusted, and that the two writes to its registers don't disturb it otherwise. A program that sleeps before it has seen the answer 256 may miss a character that was there already: the port interrupts once for each.
- **While everybody sleeps the timer goes on**, and wakes the processor at each tick for some instructions.
- **If all programs wait for each other, nobody is told.** Until the evening of 2026-12-30 one of them found 1 at once and could do something about it. Now the kernel waits until something is typed, for ever if nothing is. The kernel doesn't end anybody.
- **After the answer 1 everybody runs once,** because the port's interrupt still comes: `rest` only looks at the port, and what wakes the others is the interrupt.
- **A new flow of information, on purpose:** whoever sleeps learns when any process ends, and with the answer 1 that all others have slept.
- When everybody but one sleeps, the timer still interrupts that one, and the kernel copies its registers out and in again.

## Next

1. Done in the evening of 2026-12-30: waiting for a character, by an interrupt of the port.
2. Done late that evening: all programs may sleep. Done on 2026-12-31: the processor halts then. Left, small: stop the timer meanwhile, which takes two writes to the interrupt controller.
3. The line editor between `getc` and the programs (2(e)).
