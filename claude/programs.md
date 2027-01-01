# Programs that are known, on the finished kernel

Status: results marked **[Lean]** are checked in `src/Solo.lean`, `src/Parrot.lean`, `src/Hosted.lean`, `src/asm/Obeys.lean`, `src/asm/KernelSolo.lean`, `src/asm/Guest.lean`, `src/asm/GuestTty.lean`, `src/asm/KernelTty.lean`, `src/Answers.lean`, `src/asm/Chosen.lean` and `src/asm/KernelChosen.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Those in `src/asm/` depend on files under INRIA's non-commercial license. Step 10 in the log, parts (a), (b) and (e), done on 2026-12-31. No code of the kernel changed.

**Two compiled programs.** Since the evening of that day the line editor below also runs with a second Rust program behind it, connected by a pipe (`claude/pipes.md`, `kernel_pipe`). For that, `Hosts` in `Hosted.lean` was split: `Body` is what is asked of compiled code, wherever it is, and `Hosts` adds the 72 bytes in front; and a function that compiled code calls may change more registers and memory than before (`Returned`).

**Several programs.** Since a later run of the same day there is a machine for all processes together, with all system calls, windows and messages included, proved for the finished kernel, and an example of two programs that work together: `claude/many.md` (`Many.lean`, `kernel_many`, `Relay.lean`, `kernel_relays`). This document is about one program.

**It does get on.** Since the fourth part, done in the evening of the same day (step 10(e2); `src/Soon.lean`, `src/asm/InTime.lean`, `src/asm/Endless.lean`, `src/asm/KernelInTime.lean`): on every run on which the timer lets the program execute an instruction now and then, what the kernel has fetched is answered, in a bounded number of turns. See "It gets on, on every run" below.

**What is typed is what it gets.** Since the fifth part, done in the night of the same day (step 10(e3); `src/Typed.lean`, `src/asm/Heard.lean`, `src/asm/Typist.lean`, `src/asm/KernelHeard.lean`): "typed" can stand for "fetched" in all of this, if nobody types over a character that hasn't been fetched yet. See "From the fingers to the wire" below.

**Also among others.** Since the sixth part, done later that night (step 10(e4); `src/Crowd.lean`, `src/asm/Among.lean`, `src/asm/Crowded.lean`, `src/asm/KernelAmong.lean`): no program can keep another one from getting on, whatever it is and does (`kernel_unstarved`), and the line editor gets on among any others (`kernel_tty_among`). See "Among others" below.

**It never gets stuck.** Since the third part: at every moment on every run at which this program runs, and whatever is typed from then on, there is a run on which it answers all of it (`kernel_answers`). See "Every text can be answered, at any time" below.

**A verified Rust program on the verified kernel.** Since the second part, the line editor of `Tty.lean`, written in Rust, verified in the logic and compiled by the verified compiler, runs on the kernel in the finished file, and its specification, a function on lists of ten lines, is a theorem about the characters on the serial line (`kernel_tty`). See "A compiled program" below.

## Why

Everything proved about the kernel until now is about programs that nobody knows: a program may do anything that the processor lets it do. That is right for the kernel. But an operating system is there for programs that do something, and nothing could be proved about one of them: `Notices` and `Serves` say what a program finds after one interrupt or one call, not what a whole program does, instruction by instruction, with thousands of interrupts in between.

Now there is a small machine for one program (`Solo.lean`). What is proved about a program there holds of the kernel in the finished file, on bytes, from the loader on, with a processor that remembers translations. It is the interface between the kernel and verified programs.

## The small machine

A state (`View`) has 16 registers, four flags, the address of the next instruction, a memory of bytes, and for each byte whether the program may read, write or execute it. A step (`Step`) is

- an instruction of `Machine.lean`, decoded from the program's own memory (`View.next`), if its accesses are allowed; or
- `int 128` with one of four numbers in rax: **7** writes the low byte of rdi; **8** puts an answer from outside into rdi; **10** is over some time later, with 0 or 1 in rax; **1** gives a page of zeros where nothing was before, or a number below 100 that says why not. Otherwise 0 is in rax, and all the rest is as it was.

There are no page tables, no interrupts, no other programs, no kernel. What is written and read is a list of events.

A program is **`Safe`** if it never gets to a state in which something else would happen: a forbidden access, an instruction that isn't covered, another service, an address in the upper half.

## Results

About any process, on the machine that executes the bytes in its memory (`Obeys.lean`):

- **`Begun.solo`. [Lean]** In `t` a process `q` runs, its window for messages is closed, and with its view in `t` the program is safe. Then, on every run on which it does what its instructions say (`Obeys`), whatever the kernel, the devices and the other programs do: there are steps of the small machine from this view on; whenever `q` runs, its view is the one to which they lead: every register, flag, byte and right; and what is written and read in them has gone over the wire of the serial port, in this order.
- **`Begun.wire_`. [Lean]** If there was no other process in `t`, then exactly that has gone over the wire, and nothing else; at every moment, also while the kernel is at work.
- **`Begun.obeys_on`. [Lean]** From every moment at which it runs, there is such a run to a later one, one step further. So the theorems are about something, for programs that run as long as one likes (`user` has to be entered fewer than 2^64 times).
- **`Begun.first_view`. [Lean]** On every path from the loader on, the first program begins with 0 in all registers, at 0x400000, with the 16 pages of its image there, to read and to execute, and nothing else; no window is open, and no other process is there.

For the running kernel in the finished file, for every image, without and with CompCert's optimizations (`KernelSolo.lean`):

- **`kernel_solo`, `Opt.kernel_solo`. [Lean]** From the first instruction that the loader starts, on every path, the machine gets to a state from which, for ever, all of that holds for the first program (`Alone`): its behaviour is that of `Solo.first img`, which depends only on its image.
- **`kernel_parrot`, `Opt.kernel_parrot`. [Lean]** The first example, and the first theorem of this project that goes from a program in user mode to the wire. If the image begins with the 34 bytes of `Parrot.lean`, whatever follows them, then at every moment **what has gone out over the serial line is what has come in, in the same order, but for the last character, which may still be on its way.** The program asks for a character, writes it, and sleeps if there is none.

About the 34 bytes on the small machine (`Parrot.lean`): `safe`, `echoes`, `on_wire`. **[Lean]** The proof is an invariant with ten places in the code; each instruction is decoded from the bytes by computation (`Code.next`).

## How

- `user_after` (`Solo.lean`): after any interrupt, the kernel first writes or reads what the program has asked for, then `trap` runs once, and since then a process that hasn't run has done nothing. If it is the only process, nothing else has been written or read.
- `Begun.resumed`: with the theorems of `Trap.lean` about each call, the view after it is that of one step of the small machine; after an interrupt by a device it is the same view.
- `did_look`: an instruction that the processor has executed for the program is one of the small machine, since its page tables lead to the same places before and after. That they do, whatever the program has written, follows from `Current`: the processor might still use the entries from before, and it is proved that these lead where the entries lead now.
- The run is followed step by step (`State`): the program runs, or it waits after an interrupt.

## A compiled program

**What a compiled program needs** (`Hosted.lean`, no CompCert). 72 bytes at the beginning of the image (`crt`): they ask for one page at 0x410000 (again and again, if there is none), for static data from below and the stack from above, put rsp at its last word and jump to the first compiled function; behind that are `con_get` and `con_put`. `con_get` asks with system call 8, and sleeps with 10 while there is no character, so its answer is always a number below 256. `con_put` is system call 7. `Hosts` says what is asked of any code behind these bytes: it reads and writes only in its page, and from every state every way leads to a call of one of the two functions. Then, on the machine of `Solo.lean`:

- **`Hosts.safe`, `Hosts.calls`. [Lean]** The whole program is `Safe`, and what it has written and read are the calls of the compiled code, in this order.
- **`Hosts.asks`. [Lean]** When it asks for a character, there is no call left that hasn't been carried out.
- **`Hosts.speaks`. [Lean]** It never computes for ever without a system call.
- **`Hosts.can`. [Lean]** Whatever is typed, there is a run on which exactly this is read, if the code can't write for ever without reading.

**From the compiler to bytes** (`Guest.lean`). `layout` and `text` are an assembler and a linker in Lean for such programs, a few lines on top of `enc` in `Decode.lean`; no other tool is needed to make the image. They aren't trusted: `fits` is a computed check of the table and the bytes, in which Lean's kernel decodes every instruction again and compares it with the compiled program. **`Fits.hosts`. [Lean]** If the check gives `true`, the program always shows something again and never ends, then compiled code behind `crt` is as `Hosts` asks. The proof joins `on_ready` (`PlainWorld.lean`), which has a call as one step, with the instructions of the two functions; `meets` says that they do what CompCert's semantics of external calls allows.

**The line editor** (`GuestTty.lean`), 646 bytes, or 518 with optimizations; at most 104 bytes of stack. Compilation is run by Lean's kernel (`checked`), so nothing is assumed about it.

- **`text_edits`. [Lean]** For every image that begins with these bytes: at every moment, what has been written is the beginning of what `cook` says about the characters read so far, and all of it whenever the program asks for a character.
- **`text_can`. [Lean]** Whatever is typed, there is a run on which exactly this is read, and then exactly what `cook` says has been written.
- **`kernel_tty`, `Opt.kernel_tty`. [Lean]** (`KernelTty.lean`) The first statement for the kernel in the finished file, from the first instruction that the loader starts, on every path, with old translations: `v` is what has gone over the wire, and what went out is the beginning of `cook` of what came in, and all of it whenever the program is about to ask. Kernel and program may each be compiled with or without optimizations. `tty_starts`: there are such images and such a start.

So for this program nothing between the Rust function (as `mir2lean.py` translates its MIR) and the wire is left to tests but the models of the processor and the port, the loader, and that the file contains the bytes.

## Every text can be answered, at any time

`kernel_tty` is about every run: nothing wrong goes out. A kernel that never gave the program a character would meet that too. `text_can` said that the program can answer everything, but only on the small machine. Now both are statements about the kernel in the finished file.

**`kernel_answers`, `Opt.kernel_answers`** (`KernelChosen.lean`)**. [Lean]** From the first instruction that the loader starts, on every path, the machine gets to a state from which, for ever, `EditsLines` holds (that is `kernel_tty`) and `AnswersLines`:

- there is a path on which the first program begins;
- from every moment on every run on which it does what its instructions say, there is a run on to a moment at which it runs, also from where the kernel is at work or waits for the port;
- **at every moment at which it runs, `v` being what has gone over the wire until then, and for every list of bytes `x`: there is a run on from there on which exactly `x` comes in, and at the end exactly what `cook` says about all that has come in, before and after, has gone out.**

`kernel_echoes` says the same for the 34 bytes of `Parrot.lean`. **`kernel_gets`** is the general theorem, for every image whose first program is safe on the small machine: whatever it can get to there from its view when `x` is typed from now on, it can get to on the kernel. All three also with `Opt.` **[Lean]**

**`Gets`** (`Answers.lean`) is what "can get to when `x` is typed" means on the small machine. Only what is typed is chosen, and the flags about which nothing is said. When the program sleeps, there has to be a way for both answers, since the kernel decides. When it asks for a page where it has none, it gets it. `Gets.steps`: this is a run of `Solo.lean`, so `Gets` promises nothing that isn't possible there. `Hosts.gets`: for a compiled program behind `crt` there is a way for every text, from every state that it gets to. `Gets` is a hypothesis in `kernel_gets` only; it doesn't occur in what `kernel_answers` says.

**How.** Three things were missing (`Chosen.lean`):

- *The character.* The paths of `Comes` leave open what `getc` answers, because on them only the port may be chosen before each step, and the model lets it do something once more in the step itself. Now `getc` is followed instruction by instruction, on steps that are chosen completely: `step_exact` says that a given step of the kernel is one of the whole machine, and `pick_act` that the character that is in the port at the call is the answer. In between, compiled code and `user` are followed as before, and all that has been fetched since the call is known (`typed_way`).
- *The page.* `never_starved` guarantees 12 frames, and the first program has more from the beginning, for its image. `alone_gets`: a process that is alone gets each page as long as it has no more than 76 frames with it. `boot_frames`: it begins with 65 at most. `slim`: that is so on every run until it has got a page.
- *The rest of the run.* Between two system calls each instruction of the small machine is one of the real one (`does`, from the first part). `user` is entered at most twice for each system call.

## It gets on, on every run

`kernel_tty` says that nothing wrong goes out, on every run, and `kernel_answers` that there is a run on which everything is answered. A kernel that never let the program execute an instruction would meet the first, and the second says nothing about the run that happens. Now there are theorems about every run, if the devices do their part.

**What is assumed of the devices** (`InTime.lean`):

- **`Kindly`:** when the kernel waits because the port hasn't sent the last character yet, some time it has.
- **`Steady D`:** devices interrupt the program at most `D` times in a row before it has executed its next instruction, or called the kernel. `D` is any number; the bounds depend on it.
- **`Slow K`**, instead of that, for a bound without the number of instructions: they interrupt it at most `K` times between two of its system calls.

Nobody is assumed to type. If nothing comes in and the program sleeps, the kernel halts, and that is one of the possible ends.

**An endless run** (`Run`) is a sequence of states and what each step is (`Move`), with the cases of `Obeys`, word for word; `moves_iff` says that a run as in `Obeys` is a sequence of such steps. "Time" is how often `user` has been entered, that is, how often a program has got the processor.

**`kernel_in_time`, `Opt.kernel_in_time`. [Lean]** For the kernel in the finished file, from the loader on, for every image whose first program is safe on the small machine and asks for a page only while it has none (`Modest`), from every moment on every run on which it does what its instructions say (`Timed`):

- there is an endless run on which the devices do their part, even with `K` = 0 (`Endless.lean`);
- on every endless run on which the port does its part, the program runs again before `user` has been entered twice, or it sleeps and the kernel halts;
- if it takes at most `M` steps on the small machine until `P` holds, whatever happens there (`Soon`), then on every endless run with `Steady D` there is a moment with `P`, before `user` has been entered more than `M (D + 1)` times, or before that it has gone to sleep, and the kernel halts;
- if it takes at most `c` calls (`Due`), then with `Slow K` this number is `K + c (K + 1)`.

**`kernel_parrot_in_time`. [Lean]** With the 34 bytes of `Parrot.lean`, from every moment on: after at most `6 D + 7` entries the program waits for input (it is about to ask, or it sleeps and the kernel halts), and exactly what has come in has gone out.

**`kernel_tty_in_time`. [Lean]** With the line editor, from every moment on at which it runs, there is a moment at which it waits for input and exactly what `cook` says has gone out:

- after at most `M (D + 1)` entries, if `M` steps are enough on the small machine from its view then; there is such a number, but it isn't computed;
- with `Slow K`, after at most `K + c (K + 1)` entries, where `c` is the number of characters that are still to be written, and two. For a full line of 80 characters and `K` = 2 these are 251.

Both also with `Opt.`

**How.** On the small machine (`Soon.lean`): `Due` for programs behind `crt` follows from `Ways`, since every way of compiled code leads to a call, and from a bound for what is written before the next question; `Due.soon` makes a number of steps of it, because each state has finitely many next ones. On the kernel: `Must` and `Reach` say, for every path, what `Can` says for one, and count the entries; `Begun.round` is one interrupt or one call. That the kernel halts only if this program has asked to sleep, and that nothing has gone over the wire since, is `Begun.halts_`: `rest` could return, and then the kernel's record would say so, which it does only after system call 10 (`user_dozes`). That a page isn't refused is `alone_gets`, now on every path (`Begun.page_given`).

**What a test has changed.** The first version assumed that the program executes an instruction in every turn. That is false on a real machine: an interrupt that comes while the kernel is at work is there as soon as the program gets the processor. In QEMU nearly every interrupt of the program is of this kind (482 of 483 in the first run). So the assumption is now `Steady D`, and `D` was 2 at most.

## From the fingers to the wire

Until here "what has come in" was what the kernel has fetched. A `getc` that always answered "there is nothing" would have met every theorem above about every run, and nobody would ever have got an answer. `get_sure` in `Port.lean` excluded it for the instructions of `getc`, but not for a program on the kernel.

**What has been typed** at some moment is what has been fetched, and the character in the port, if there is one (`pending`; `typed` in `Typed.lean`). That is right as long as nobody types over a character that hasn't been fetched, since the port has room for one. So one more thing is assumed about the outside, `Unhurried`: a character that is in the port is there after the next step, or has been fetched in it. `Fair` collects what the theorems ask of the devices: an endless run, `Kindly`, `Unhurried`; `Steady D` or `Slow K` comes beside it.

**`kernel_hears`, `Opt.kernel_hears`. [Lean]** For the kernel in the finished file, from the loader on, for every image whose first program is safe on the small machine and asks for one page at most (`Attends`):

- `gets`: when the program is about to ask, and a character is in the port, it gets a character, after at most `D + 1` entries of `user`, and nothing else goes over the wire meanwhile. This is without `Unhurried`. (On every path, for any program on the kernel, alone or not: `Begun.heard`.)
- `typed_`: if it takes at most `M` steps from everywhere until it asks, then from every moment on there is one, after at most `(2 M + 1) (D + 1) + 1` entries, at which it waits for input, and all that had been typed at the first moment has been fetched. That includes the case that everybody sleeps when the character comes: the processor wakes, and the program asks again.
- `text`: a text that is typed from now on, each character as soon as there is room for it (`Types`), is fetched to its end, in `|x| + 1` times as many entries.
- `slow`, `slow_text`: the same with a slow timer, where only the calls of the program are counted.
- `runs`: for every text there is an endless run on which exactly this text is typed, and on which the devices do all that is asked, with `D` = `K` = 0.

**`kernel_parrot_typed`. [Lean]** With the 34 bytes of `Parrot.lean`, from every moment on: after at most `13 D + 14` entries the program waits for input, all that had been typed has been fetched, and all that has been fetched has gone out; and if the text `x` is typed, then after at most `(|x| + 1) (13 D + 14)` entries exactly what had been typed before, and `x`, has come back.

**`kernel_tty_typed`. [Lean]** With the line editor in Rust: from every moment at which it runs, after at most `2 K + c (K + 1)` entries it waits for input, all that had been typed has been fetched, and exactly what `cook` says has gone out; `c` is the number of characters that are still to be written for what has been typed, and five. And if the text `x` is typed from any moment on, there is one, before a known number of entries, at which exactly what `cook` says about everything that has been typed has gone out.

All also with `Opt.`

**How.** The path from system call 8 to the next program is followed as in `Notices.lean`, with two things in addition (`Hears`): since the call a character has been in the port, or one has been fetched (`Got`), whoever made the step; and while `getc` runs after that, its registers show it (`Sure`, now on bytes: `Doing.sure`). So the answer in the kernel's record is below 256. On a run (`Begun.next_char`): when the program asks, all that had been typed at some earlier moment has been fetched, or its last character is in the port and is the answer. The runs of `Typist.lean` aren't put together from paths that are known to exist, as those of `Endless.lean`, but chosen step by step: whatever the port does on its own, the kernel has a next step (`act_port`, `StartUp.step_port`), so a typist can do what he likes.

With this `kernel_answers` is less interesting: its run had characters that the kernel fetches, and perhaps others that were typed over. On the runs of `types_on` nothing is lost.

## Among others

The fourth and fifth parts are about a program that is alone. A kernel with one program isn't an operating system, and the question there is another one: can one program keep another one from getting on? It could compute for ever, take all the memory, start processes until there are no numbers left, call the kernel all the time, or send messages. The answer is no, and nothing has to be known about the others.

**What is assumed of the devices**, besides `Kindly` and, where it is needed, `Steady D` or `Slow K`: **`Ticks`**, when another program runs, some time the kernel does. That is what the timer is for. Nothing is assumed of any other program.

**`kernel_unstarved`, `Opt.kernel_unstarved`** (`KernelAmong.lean`)**. [Lean]** For the kernel in the finished file, from the loader on, for every image, on every endless run (`Unstarved`):

- `back`: **a program that is interrupted, or has called the kernel but not for its end or for sleep, runs again**, before `user` has been entered more than 16 times. Whatever it is, known or not, and whatever the others are and do.
- `typed`: when the serial port interrupts a program, the same holds for everybody who is there, awake or asleep.
- `steps`, `calls`: a program that is known (`Member`: no window open, safe on the small machine, asks for a page only while it has none, 8 frames at most until then) among others that aren't: if something takes `M` steps on the small machine, it takes at most `16 M (D + 1)` entries here, and `c` calls take at most `16 (K + c (K + 1))`; or the program asks to sleep before.
- `known`: what it has written and read there has gone over the wire, in this order, among what others have written and read.
- `born`: what a new process begins with, whoever has started it: its view is `newborn` of `Many.lean`, no window, 5 frames at most. So a new process with a known program is a `Member`.
- `runs`, `runs_any`: there are such endless runs, from every moment on, whatever is typed meanwhile, for known and for unknown programs.

**`kernel_tty_among`. [Lean]** Any program starts the line editor as a new process: it asks for one at 0x400000, with a copy of a page that begins with the bytes of the line editor (`TtyBorn`). From the first moment at which the child runs, on every run on which it does what its instructions say, whoever else is there: after at most `16 (K + c (K + 1))` entries it asks for a character or asks to sleep, since there was none, and has then written exactly what `cook` says about what it has read; `c` is the number of characters that it still has to write, and two. Both also with `Opt.`

**How.** `turn` and `awaited` in `Notices.lean` already said for every path that a process that waits runs at the 16th time that a program gets the processor. For every run three more things are needed. The kernel must get from everywhere to a program (`Stage.reach`, from the fourth part). Another program must leave the processor (`Ticks`, `Others.walk`). And the kernel must not halt meanwhile, which it does when all sleep: its record would say that it rests, and that happens only if nobody else is awake (`user_restless` in `Crowd.lean`). `Awaited.back` puts these together. The page that a program asks for comes from the guaranteed share of 12 frames (`call_gets`), where the fourth part had 76 for a program that is alone. The bounds for steps and calls (`Rounds`) are the old proofs with a number of entries for each round, 16 here.

## What is trusted

The sixth part adds what its theorems say: `Unstarved`, `Others`, `Ticks`, `GoesOn`, `Member`, `TtyAt`, `TtyAmong`, `TtyBorn`; and `newborn` of `Many.lean`.

The fifth part adds what its theorems say: `pending`, `Unhurried`, `Fair`, `Types`, `Attends`, `EchoesTyped`, `EditsTyped`; and that the model of the port, with room for one character, describes a real one.

The fourth part adds what its theorems say: `Run` with `Move` and `ent`, `Steady`, `Slow`, `Kindly`, `Awaits`, `Asking`, `Soon`, and `EchoesInTime`, `EditsInTime`.

The third part adds only what its theorems say: `AnswersLines`, `EchoesAll` and `Reaches`, with `Gets` in the last one.

The second part adds only what its theorems say: `cook`, `EditsLines`, `TtyIn`, and `ints` (bytes as numbers of the logic). `Hosts`, `SOut`, `Fits` and the rest are used in proofs only.

From the first part come the definitions that connect a program with its instructions:

- **`Obeys`**: when `q` runs, the processor reads the bytes at its address through the page tables, wherever it has the translations from. If they are a known instruction, whose accesses are allowed, this instruction is what happens, as `Machine.lean` says, with no interrupt in the middle (`Did`). If they are `int 128`, the kernel is entered with the address behind it. **In all other cases anything may happen** that the machine allows; a safe program never gets there.
- `View.next`, `View.calls`, `look`, on top of `Machine.lean` (compared with a real processor) and `Decode.lean` (compared with `objdump`).

That this describes something the machine can do is proved: `does` says that each instruction of the small machine is a sequence of steps of the real one.

## Checks

- **Build.** All packages, from empty folders (CompCert4Lean too), 1,134 jobs in `asm/`; an axiom audit; a new clone.
- **The example in QEMU** (`testing/boot/solo.py parrot`): the 34 bytes, compared with what the assembler makes of the source in `Parrot.lean`, random bytes behind them, on the verified compiler's kernel as the theorems have it: 40 runs, half of them without CompCert's optimizations, with five intervals of the timer, 10,129 random characters (all 256 values), one at a time or up to 39 at once: each came back, in order, and never anything else. `places.py compare` with this image: the finished file has the bytes of the theorem, and the image where it should be.
- **The small machine against QEMU** (`solo.py trace`, `testing/SoloTrace.lean`): random programs, which ask for pages, compute, use memory and a stack, jump, call, write, read and sleep, in single steps on this kernel, with interrupts by the timer in between: 60 programs, 31,853 steps of 31 kinds and 443 interrupts, after which the state was the same: no differences. Flags that `Machine.lean` leaves open, and the answers of the kernel where `Step` allows several, are taken from what is seen.
- **Altered definitions and statements:** 38, all rejected by the proofs, seven of them only because a name or a field that the proof uses is gone; and the program with one byte altered, 34 times, once for each byte: all rejected. Two controls accepted. Most of the changes make a definition say something else that is wrong for this kernel: 128 for 256, the answer in another register, a page with the wrong rights, `int 128` three bytes long, service 6 or 2 allowed.
- **Not done:** set 10, `mutate10.py` to `mutate12.py`, `run_stack.sh`: no function of the kernel and no machine code changed; the addresses in the finished file are the same (`places.py make`)

Second part, the line editor:

- **Build.** All packages from empty folders before the change (one file, `KernelBytes`, was killed for lack of memory beside other work and built again), then the new files, 1,149 jobs in `asm/`; an axiom audit; a new clone.
- **In QEMU** (`solo.py tty`; the bytes are written by `asm/testing/GuestMain.lean`): 100 runs, kernel and program with and without optimizations, five intervals of the timer, 34,091 characters, one at a time or up to 39 at once, against `cook` written again in Python: at every moment the beginning of what it says, and at the end all of it. An earlier version of the test had hardly any full lines and didn't notice a buffer of 79 bytes; now seven altered programs are noticed (79 and 81 bytes, another character for the end of a line or for backspace), the last one only with more runs than four.
- **Single steps** (`solo.py ttytrace`): 20 runs, 60,000 steps and 1,375 interrupts against `Solo.lean`: no differences.
- `places.py make` and `compare` with this image: the same addresses, no difference.
- **Altered definitions, statements and bytes of `crt`:** 37, all rejected, a few only because a name or the form of a proof no longer fits; two controls accepted. **Altered bytes of the program:** each of the 1,164 bytes changed in three ways: the check accepts 37 changes, all of them other codes for the same instruction (bits without a meaning in REX and SIB).

Third part, every text:

- **Build.** All packages in this run, from empty folders, CompCert4Lean too (1,160 jobs in `asm/`); axioms of 28,668 constants; a new clone is identical.
- **Altered definitions and statements:** 49, all rejected, for instance another character, 77 frames, 64 at the beginning, three pages, one call less, a way for one answer after sleep only, what came in before is forgotten. Rejected means that a proof no longer goes through; some only because a hypothesis that was removed is used. Three controls accepted.
- **Nothing was run**, since no code changed. That everything typed is answered at the end was seen in the 100 runs of the second part.

Fourth part, every run:

- **Build.** All packages in this run, from empty folders, CompCert4Lean too, then the new files (1,203 jobs in `asm/`); axioms of 30,346 constants; a new clone of the pushed commit is identical.
- **The bounds in QEMU** (`solo.py turns`): 24 runs with the echo program and the line editor, kernel and program with and without optimizations, six intervals of the timer, 12,000 characters. QEMU's own log shows each entry of `user`, each interrupt and each call, so nothing disturbs the timer. Devices interrupted the programs at most twice in a row, and at most twice between two calls (`D`, `K` ≤ 2). From about 40,000 moments the entries until the program waits again were counted: at most 7 for the echo program, for a bound of 19, and at most 113 for the line editor, never more than the bound for `Slow K`; and whenever a program waited, everything was answered. That all assumptions hold for ever isn't shown by that.
- **Altered definitions and statements:** 41, all rejected, for instance 5 steps for 6, `6 D + 6`, one call less, 77 frames, nothing asked of the port or of the timer, a program that isn't alone. Rejected means that a proof no longer goes through; many only because a name or the form of a hypothesis is another one. Three controls accepted. One more change was accepted at first: a bound without its first `D`. It was right, and the theorem says it now.
- **Not done:** set 10 and the other tests of the kernel (no code changed).

Fifth part, what is typed:

- **Build.** All packages in this run, from empty folders, CompCert4Lean too (1,218 jobs in `asm/`); axioms of 30,597 constants; a new clone of the pushed commit is identical.
- **In QEMU** (`solo.py heard`): 24 runs with the echo program and the line editor, kernel and program with and without optimizations, six intervals of the timer, 5,520 characters, half of the runs from a file, the others typed with pauses. QEMU's log shows each time that the kernel reads the status of the port or takes a character. Whenever a character was there when the program asked, it was the answer; one that was there stayed until it was taken; the port never reported that a character had come in over another one, so `Unhurried` held (QEMU holds characters back while there is no room); at most 2 entries until the answer, for a bound of `D + 1`, 2 to 4; and between two characters at most 12 for the echo program and 113 for the line editor, for bounds of at least 27 and 64.
- **The test notices wrong kernels:** three altered versions of `getc`, one that says now and then that nothing is there although a character is, one that loses characters from 128 on, one that takes two. The first one answers everything in the end, so the older tests can't see it.
- **Altered definitions and statements:** 42, all rejected, for instance a character that may be typed over, service 7 or 10 for 8, one entry less, 4 for 5, the character in the port forgotten, `Fair` without one of its parts. Rejected means that a proof no longer goes through; many only because of the form of a hypothesis. Three controls accepted. (For the eleven in `KernelHeard.lean` the part about the finished file was cut off, and Lean got a limit for its work: without one, one of them never came to an end.)
- **Not done:** set 10 and the other tests of the kernel (no code changed).

Sixth part, among others:

- **Build.** All packages in this run, from empty folders, CompCert4Lean too (1,233 jobs in `asm/`); axioms of 30,902 constants; a new clone of the pushed commit is identical.
- **In QEMU** (`solo.py crowd`): the echo program or the line editor, started by another program, among up to 14 that compute for ever and up to 13 that call services 0 to 5 and 9 to 15 with random arguments, so that all memory and all 16 numbers of processes are taken; the parent ends, sleeps or computes. 28 runs, half of them typed with pauses, five intervals of the timer, 3,360 characters. QEMU's log shows who runs, by CR3. All text was right; 7,273 times the program ran again after at most 16 entries, and 16 did occur, so this bound can't be smaller; 89 times it was woken by the port; and from 7,280 moments the entries until it asked again were never more than the bound.
- **`D` can be large.** Devices interrupted the program up to 16 times in a row before its next instruction (2 at most for a program that is alone), in the runs with 15 others and a fast timer: before its very first instruction, once for each process that its parent started meanwhile. Later on it wasn't interrupted at all before an instruction in the run that was looked at. QEMU's timer probably makes up for ticks that came while the kernel was starting a process; that wasn't looked into.
- **The test notices wrong kernels:** three altered schedulers, changed in the assembly: one that lets the program that runs go on, one that skips every second number, one that begins with the number behind the next one. All three noticed, two of them only by the number of entries: all characters came back.
- **Errors in the first version of the test**, not in the kernel: QEMU sometimes shows the beginning of `user` twice, and `c` has to be counted after the answer has come.
- **Altered definitions and statements:** 45, all rejected, for instance 15 for 16, service 11 for 10 or 5 for 6, the timer for the serial port, nothing asked of the port or of other programs, 13 frames for 12, 9 for 8, 4 for 5, `D` for `D + 1`, one call less. Rejected means that a proof no longer goes through; many only because of the form of a hypothesis. Four controls accepted.
- **Not done:** set 10 and the other tests of the kernel (no code changed).

## Limits

- **Four services only**, on the machine of `Solo.lean`. A program that opens a window for messages, sends one, starts another program, publishes code, gives back a page or ends isn't covered here: for `Safe` that is a forbidden step. `Many.lean` has all services, if all programs are known (`claude/many.md`).
- **It gets on only if the timer lets it.** A run on which the timer always interrupts first, so that the program never gets on, is one of the model too. `Steady` and `Slow` exclude it; they are assumptions about the devices and about how fast the kernel is, and nothing in the model has a clock.
- **`Unhurried` is an assumption about whoever types.** The port has room for one character and nothing that tells the other side to wait. If a character comes in before the last one has been fetched, that one is lost, and the theorems of the fifth part say nothing, but for `gets`: the program gets one of the two. How long somebody has to wait is known in turns (`gets`, `typed_`), not in time. The chip's buffer for 16 characters isn't used, nor in the model.
- **The bounds for a text** are for one that is typed as fast as there is room for it (`Types`). For any other typist who doesn't type over characters, `typed_` and `slow` say it from each moment on.
- **Turns, not time**, and fewer than 2^64 of them in all. For the line editor the number of its instructions between two calls isn't known, only that there is one; so the bound with `Steady` could be larger than 2^64 as far as the theorem says, and then it would say nothing. The one with `Slow` is a small number.
- **The fourth and fifth parts are for a program that is alone** and asks for one page.
- **Among others, characters may go to somebody else.** The kernel gives a character to whoever asks first. So the sixth part speaks about what this program has read, not about what has been typed, and `kernel_hears` has no counterpart there.
- **A program that sleeps among others** runs again soon if the serial port interrupts a program (`typed`), and `wakes` in `Trap.lean` says what else wakes it. Nothing is said about the case that all sleep, the processor halts, and then something comes in: the program that asked last goes on, the others may sleep on until the port interrupts a program.
- **A known program among others has no window open** and uses four services. So the sixth part doesn't cover the two programs of a pipe, which send each other messages, nor the first program, if that has more than 8 frames, as with its image of 16 pages; for `back` and `typed` all that doesn't matter.
- **16 entries are 16 turns of others**, each as long as the timer allows. A program among 15 that compute gets a sixteenth of the time; that is the scheduler, not the proof.
- **The runs of `kernel_answers`** are ones that the model allows: a character is in the port whenever the kernel looks, the port is ready when something is to be sent, and no device interrupts the program. The wire shows characters that the kernel has fetched. The model lets a character come in over one that nobody has fetched, and the theorem doesn't say that this doesn't happen on its runs.
- **`kernel_gets` is for a program that is alone**, and it may ask for two pages at most, before it has got any other. Its own system calls are bounded by the condition that `user` is entered fewer than 2^64 times.
- **Compiled programs:** only `con_get` and `con_put`; one page for data and stack together; static data all zeros; no constants of more than 32 bits in arithmetic (the check would refuse the program); and a program must never end, since there is nothing to which it could return, and system call 6 isn't in the small machine. The first function's frame is a multiple of 16 bytes here, so CompCert's code overwrites its own return address (`Fair` in `PlainCalls.lean`); that is why `crt` jumps to it instead of calling it.
- **With optimizations** the program is compiled without jumps instead of calls at the end of a function (`Opt.cfg` in `GuestTty.lean`), because `PlainCalls.lean` doesn't cover a first function that ends with one. So it isn't quite the program that `compare_io.sh` tests.
- **`Begun.wire_` is for a program that is alone.** With others, `Begun.solo` says that its characters are on the wire in the right order, among theirs. It doesn't say which of those that came in were for it.
- **What is typed while nobody asks may be lost** in the port, which holds one character: see `Unhurried` above. The theorems of the first four parts are about characters that the kernel has fetched.
- **What `sleep` means isn't in the small machine:** only that it is over some time. `Notices.sleeps` says more.
- The program of `Parrot.lean` is machine code, and its proof is by hand, on instructions. The line editor is verified in the logic; the 72 bytes in front of it are verified by hand.
- The kernel's console and input say nothing about echo: what is typed isn't shown until the line is written.
- No floating-point or vector registers, no flags but four; an instruction that `Decode.lean` doesn't know isn't safe.

## A small change in `Trap.lean`

`Booting`, which says what `boot` does while it unpacks the image, says now that the first process has no window, and `boot_closed` says so for the state in which it begins. Nothing else there changed.

## Next

1. Done on 2026-12-31: a compiled program, see above. With it step 2(e), the line editor, exists as a program rather than as a part of the kernel. Small things left: more external functions (sleep, a page), more pages for bigger programs, and `echo`, `filter` or another program with the same files, which should be routine.
2. Done on 2026-12-31 for programs in machine code: messages, and two known programs that work together (`claude/many.md`). Done on the same day: two compiled programs in a pipe, the line editor and a filter that gets its lines (`claude/pipes.md`). Open: services 0, 2 and 3 as functions that a Rust program calls itself.
3. Done on 2026-12-31 in `Many.lean`: service 6, the end, and 0, starting another known program. Open: compiled programs that end.
4. Done on 2026-12-31, for a program that is alone: it gets on, on every run (`kernel_in_time`); and what is typed is fetched (`kernel_hears`, `kernel_tty_typed`). Open: (a) small: the port's buffer for 16 characters, so that somebody may type a little ahead; (b) done the same night for a process among any others, as long as it doesn't sleep (`kernel_unstarved`); left: programs that wait for each other, first the pipe of `claude/pipes.md`; (c) a computed bound for the instructions of a compiled program between two calls, so that `M` is a number; (d) small: who runs when all have slept and something comes in.
