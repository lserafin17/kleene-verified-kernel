# Compiled code on numbers

Status: results marked **[Lean]** are checked in `src/Machine.lean`, `src/Decode.lean`, `src/asm/ByteRuns.lean`, `src/asm/KernelBytes.lean`, `src/asm/Lower*.lean`, `src/asm/AnyReturn.lean`, `src/asm/PlainCalls.lean`, `src/asm/PlainWorld.lean`, `src/asm/OutsideNums.lean`, `src/asm/Loads.lean`, `src/asm/CallFacts.lean`, `src/asm/Linked.lean` and `src/asm/Kernel{Any,Cpu,User,OneCpu,Boots,Called,Linked,Spots,Image}.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). The files in `asm/` depend on code under INRIA's non-commercial license. First version: 2026-12-29; return addresses settled and the kernel added the same day.

**The whole kernel, one theorem.** Since 2026-12-30 everything runs on one machine: compiled code, `user`, `putc`, `getc`, programs and the port, instruction by instruction, on one memory of bytes with the page tables in it, from the first instruction on and for ever (`src/asm/KernelOneCpu.lean`, `src/asm/KernelBoots.lean`, `src/asm/CallFacts.lean`). See the section "The whole kernel on this processor" below.

**The kernel's own code on the same bytes.** Since the night of 2026-12-29 `src/OneCpu.lean` (main package, no CompCert) has `user`, `putc` and `getc` on the memory of `Machine.lean` too, with the page tables under every access. See the section "One processor for all of the kernel's code" below.

**From the loader on.** Since the third step of 2026-12-30 (11:30 UTC) the state `Start`, which the last theorems below assume, is a theorem: the start-up code is verified from its first instruction on, and the interrupt table and the task state segment are bytes in memory, no longer parameters. See `claude/start.md`; where this document says that these are assumed, it describes the steps before.

**Remembered translations.** Since the fourth step of 2026-12-30 all this is also proved for a processor that may use old entries of the page tables (`kernel_remembers`, `src/TlbBytes.lean`, `src/asm/TlbRuns.lean`, `src/asm/KernelTlb.lean`; see `claude/tlb.md`). Where this document says that the processor doesn't remember translations, it describes the steps before. On that occasion `Proc.at` in `OneCpu.lean` became stricter: the kernel may read, write and execute only in its gigabyte. All theorems below hold with it, with the same text.

**Newer numbers.** Later on 2026-12-29 the kernel got system call 9 (`claude/children.md`). It has more instructions than the 4,302 and 2,979 mentioned below, and the theorems about it now say 496 bytes of stack instead of 480, and 464 instead of 448 with optimizations. All of them were proved again for it, without another change. On 2026-12-30 system call 10 came, and in the evening the interrupt of the serial port (`claude/sleep.md`). The kernel has 48 functions now. With `user`, `putc` and `getc` the finished file has 4,871 instructions, 3,253 with optimizations, and 61 of the start-up code; all of them are what `objdump` shows. The theorems about the file ask for 22,646 bytes, 16,672 with optimizations, tables and start-up code included. The bound for the stack is still 496 and 464 bytes. Late that evening `rest` came, a fourth function of the kernel's own code, which waits for the port while all programs sleep: `KOut`, `OneCpu.lean`, `KernelUser.lean` (`rest_code`) and the theorems about the whole treat it like `putc` and `getc`, also where this document names only those two. The file has 4,938 instructions since then, 3,299 with optimizations, and the theorems ask for 22,905 and 16,857 bytes. On 2026-12-31 `rest` learned to halt the processor (`claude/sleep.md`): 4,948 and 3,309 instructions, 23,120 and 17,072 bytes. Numbers of instructions and bytes further down are those of the day on which the step was done.

The theorems about the running kernel in `KernelAsm.lean` end at CompCert's assembly semantics: registers contain values, among them pointers as a block and an offset, and memory is a set of separate blocks. A processor has numbers. **Since the evening of 2026-12-29 the compiled kernel runs on numbers, instruction by instruction and for ever: see the next section.** The sections after it are the steps that led there. `claude/stack.md` joins the two at each call of `user`. This step does it **for every single instruction**: a model of the processor with 64-bit numbers and one memory of bytes, a translation of CompCert's instructions into it, a proof that CompCert's semantics is right about them, and a comparison of the model with a real processor.

## The kernel on numbers

**The machine** (`PlainWorld.lean`). Its state is only a state of the processor: 16 registers, flags, one memory of bytes, and an address. A step (`CStep`) is an instruction as the printer writes it, with plain `call` and `ret`; or, at the address of an external function, all that this function does, and then the return to the address on the stack. A relation `Out` describes that, on numbers too.

- **`on_ready`. [Lean]** For every compiled program that passes the computed checks, whose behaviours end or always show something again: if each external function does on numbers what its semantics says (`Meets`), then after any run of this machine, what it has shown is the beginning of a behaviour of the program; it isn't stuck, and whatever happens it gets to the next call or to the end after finitely many instructions (`Speaks`); and at the end eax has the exit code.
- **`can_load`. [Lean]** The hypotheses about addresses (`Ready`) can be met: for every program that is covered, isn't too big, and whose static data are zeros and 64-bit numbers, there are addresses and a state for which they hold, with code where the processor can't write. The addresses are not those of our linker script (code from 2^60 on); this only shows that nothing impossible is asked.

**What `user`, `putc` and `getc` do** (`KOut` in `KernelCpu.lean`). `user` finds the address of the kernel's structure in rdi and the value for CR3 in rsi; the event shows the 131,463 words that are there; at the return the words are those that the world `U` leaves, and rax has the reason. `putc` shows rdi, `getc` returns any number. All keep rbx, rbp and r12 to r15. They may write to 96 and 416 bytes of the stack, the return address included, and to bytes of their own, which compiled code may not read. Every other byte stays.

- **`kernel_covered`, `kernel_stills`. [Lean]** Each of the kernel's 4,302 instructions (2,979 with optimizations; 44 functions with the start function) is one of those that are covered. That was by reading before.
- **`kernel_any`. [Lean]** The kernel does the same whatever the places for its return addresses show.
- **`kernel_on_cpu`. [Lean]** On this machine, with 480 bytes of stack (448 with optimizations), for every image, whatever programs in user mode do within what the processor allows (`Lawful`), and for ever: what it has shown is the beginning of a behaviour of the compiled kernel, so all theorems of `KernelAsm.lean` hold for it; it is never stuck, always gets to the next call, and ends only with 0 in eax.
- **`cpu_talks`, `cpu_always`. [Lean]** Two of these theorems, stated for this machine: input and output are what programs have asked for, in order; and at each call of `user` the words at rdi are a state of the running system, in which the first process still finds its image.
- **`kernel_loads`. [Lean]** The kernel can be loaded so that all hypotheses hold.
- **`user_code`, `putc_code`, `getc_code`. [Lean]** (`KernelUser.lean`) The machine code of these functions, proved in `UserCode.lean` and `Port.lean` on another model, does what `KOut` says: if two states of compiled code's processor show what the machine code finds at the call and leaves at the return (`View`), after any history of the running system, they are a step of `KOut`, in one `Lawful` world for all calls so far, and it goes on where `call` has said.

**How it is proved.** Compiled code between two calls is `plain_run`, as before. The difficulty was where new frames lie: `plain_run` chooses the addresses for a whole run in advance, and the kernel's never ends. The invariant (`On`) therefore looks ahead only to the next call, and says of every choice of addresses that agrees on the blocks there are so far that the processor is on its way there. So no invariant about dangling pointers was needed.

**What is missing for one theorem about everything.** In `kernel_on_cpu` a call is one step, and `KernelUser.lean` speaks about one call at a time. It assumes (`Rest`) that bytes which are in no part of the other model stay as they are, among them those of the stack below the 96. **Settled on 2026-12-30:** on the machine of `OneCpu.lean` `Rest` is a theorem, and the kernel's theorems hold there (the section after the next).

## One processor for all of the kernel's code

`OneCpu.lean`, 2026-12-29. **[Lean]**, checked with the kernel that has system call 9.

**The machine** (`Proc`, `Act`, `Go`). Registers, flags and one memory of bytes as in `Machine.lean`; and the direction flag, CR3, the address of the next instruction, rflags while a program runs, and the serial port of `Port.lean`. An instruction is one of `Machine.lean`, or `cld`, a write to CR3, `iretq`, `in` or `out`. All else that `user`, `putc` and `getc` need was there already, so these instructions are the ones that were compared with a real processor (`tr`, `trp`).

- **The page tables are bytes of this memory** (`tabs`): word k of the physical memory is the 8 bytes at `KV + 8k`. Every read, write and instruction fetch of the kernel is translated by the tables that CR3 names, as they are at that moment. Before, the kernel's own tables were a constant part of another memory.
- A program in user mode puts anything into its registers, and writes single bytes, at any address that its page tables allow. (In `UserCode.lean` it writes whole words.) It can be interrupted at any time; then the processor pushes five or six words.
- The port does what it likes between any two steps.
- **Two writes tell the port to interrupt** (`Act.arm`, since the evening of 2026-12-30): `out` of 1 to port 0x3f9 or of 11 to port 0x3fc (`Arms`) is allowed and changes nothing in the model of the port. Every other `out` to a port but 0x3f8 is a failure, as before. Only the start-up code makes these writes; since 2026-12-31 `rest` too, with 0 and 1 to port 0x3f9.
- **The processor can halt** (`Act.wait`, since 2026-12-31). IDTR is part of the state (`Proc.idtr`), and `lidt` changes it. `sti; hlt` is one instruction: an interrupt comes, the processor puts five words on the stack in use and goes on at `u.wake`. That is a failure unless the interrupt table for waiting is loaded; and that a program runs is a failure unless the usual one is (`Act.astray`).
- `none` is a fault or something else that must not happen, as in the other models.

**What is proved.**

- **`Inside.act`, `user_run`, `Inside.safe`.** In a call of `user`, one step on bytes is one step of `UserCode.lean`; no step fails, and there is always a next one; and at every moment the bytes show a state of that model with the same history. So all theorems there, and those of `Trap.lean`, are about these bytes.
- **`user_ends`, `user_interrupted`.** The code gets to a program, or returns; and after an interrupt it returns, with the right reason in rax, whatever happens.
- **`Back.caller`, `Back.rest`, `Back.shows`, `Back.tables`.** At the return: rsp is 8 higher, the address is the one that `call` has pushed, rbx, rbp and r12 to r15 are what they were, the direction flag is clear, the kernel's own tables are in use and unchanged; and every byte outside of the kernel's structure, of the 96 bytes for interrupts, of the word `ksp` and of the 88 bytes below rsp is what it was. That is `Rest`, which was assumed.
- **`Doing.act`, `io_run`, `Doing.safe`, `io_returns`.** The same for `putc` and `getc`, which change no byte of memory at all, and for `rest`, which changes at most the 48 bytes below the caller's part of the stack. (Since `rest` halts, the theorem says these 48 bytes for all three.) `io_halts`: while `rest` waits, the processor halts.
- **`compiled_go`, `Tables.step`.** Where compiled code has a next step in the model of `Machine.lean`, this machine makes it, through the kernel's page tables, and nothing else can happen. What is asked (`Rights`): compiled code uses only the gigabyte at `KV`, and may not write to frames 4092 to 4094.
- **`possible`, `placed0`.** For every image there are bytes, and a place for the code, that meet all hypotheses at the first call of `user`.

**How.** `ucode` is a list of 79 instructions (76 until the evening of 2026-12-30, when the serial port got a way in of its own), and a table says how many bytes are in use at each of them (`depths`). A check, computed by Lean's kernel, compares the table with the code (`all_fit`). Then the proof goes by kind of instruction, not by place (`step_ok`).

**Tests.** No code has changed, so nothing was run. 49 altered definitions: the two controls accepted, the other 47 rejected, a few only because a proof term no longer fits. The translations `tr` and `trp` were compared with the printers by reading; the only difference is `testb`, which has a model with 32 bits here, with the same ZF.

**Limits.** The processor doesn't remember translations here (`Tlb.lean` has that for the other model). There is one gigabyte of memory and nothing behind it. The table of interrupts and the address of the stack for interrupts are parameters, not bytes; so is the code. The theorems of this file speak about one call; the next section has all of them, with compiled code between them. That the two writes of `Act.arm` make the port interrupt when a character has come in, and don't disturb what it does otherwise, is trusted. The model doesn't say when the port interrupts. An interrupt can come at any moment, so nothing is proved about the port keeping this promise.

## The whole kernel on this processor

2026-12-30, **[Lean]**, `CallFacts.lean`, `KernelOneCpu.lean`, `KernelBoots.lean` in `asm/`, for the running kernel (with system call 9), 496 bytes of stack, or 464 with CompCert's optimizations, every image of the first program.

**The run.** It begins in a state `Booted`: the kernel is in memory, the next instruction is the first one of compiled code, rsp points to the word 0, and the kernel's own page tables are in use. Every step after that is one of `OneCpu.lean` (`Go`), whoever's instruction it is; between any two steps the port may do what it likes, and a program may be interrupted at any time. Nothing is a single big step any more. `Runs` counts how often `user` has been entered; the theorems are for fewer than 2^64 times.

(Since later the same day the word to which rsp points is any address `stop`, not 0; the kernel ends there. See "The start and the end" below.)

- **`never_fails`.** After any run the kernel has come to its end, or no step can fail and there is a next one. So no instruction, compiled or not, ever gets at memory that the page tables don't give it, divides by 0, reads the port too early, and so on.
- **`program_runs`.** Whenever a program runs, the bytes show a state `m` of `Trap.lean` (`Visible`): the words of the kernel's structure, all registers, rip, rflags, CR3; and the page tables, as bytes, lead every address where they lead in `m`, to the same word. `m` is reached from a state that `boot` leaves by a history in which programs do what the processor allows and `w` is written and read. Exactly that has gone over the wire. By `Visible.sees`, theorems of `Trap.lean` about what a program finds in its memory are theorems about these bytes.
- **`at_the_end`.** The kernel ends only when no process is left; then all 256 frames are free, eax is 0, and everything has been written.
- **`comes_back`.** From everywhere, on every path, after finitely many steps a program runs, or the end has come, or `putc` waits because the port hasn't sent the last character; since the evening of 2026-12-30 also: or `rest` waits because all programs sleep and nothing has been typed, and since 2026-12-31 more exactly: the processor is at `sti; hlt` then (`Waits`, `claude/sleep.md`). So neither compiled code nor `user` nor `getc` runs for ever, and the hand-over between them doesn't go round in circles.
- **`kernel_works`, `Opt.kernel_works`** are the four together. **`kernel_boots`, `Opt.kernel_boots`**: for every image, and every address `stop` where the kernel has no instruction, there are a memory, addresses and a code for which all hypotheses hold, all in the kernel's gigabyte.

**What was missing for it.** At a call of `user`, `KOut` said what happens whatever rdi and rsp are; its machine code relies on rdi being the address of the kernel's structure, and on room below rsp. `Checks.calls` proves that for every call (`Handed`). For rdi, the assembly semantics is taken with the `user` of `ImageClight.lean`, which is stuck with any other pointer: the compiled kernel never goes wrong with it, so the pointer is right.

**How.** `Kern` is the invariant while compiled code runs. It keeps no state of CompCert's semantics; it says that *in every world in which the calls of `user` do what they did so far*, the machine of `KernelCpu.lean` gets to this state and shows the same. Then the theorems of `KernelAsm.lean` give the history at the next call.

**Changed on the way.** `Meets` in `PlainWorld.lean` now asks external functions to be right only where the blocks of the start are at their addresses; that weakens a hypothesis of `on_ready`, so the theorem is stronger than before. `Loads.lean` can load a program at addresses that are chosen (`Plan`, `load_plan`); `can_load` says what it said.

**Tests.** No code has changed, so nothing was run. 47 altered definitions and statements: three controls accepted, the other 44 rejected, about half of them only because a proof term no longer fits. Each of the 17 hypotheses of `BootedAt` besides `ready` was dropped alone, and each time the proof failed; so all are used, which doesn't show that all are necessary.

**Limits.** The processor doesn't remember translations here. The code is a function from addresses to instructions, not bytes; the table of interrupts and the stack for interrupts are parameters. `kernel_boots` shows that a start is possible, not that our linker script and `start.s` make one. A program's reads aren't steps: it may put anything into its registers, which allows more than a real one can do.

### The start and the end: settled

Later on 2026-12-30, **[Lean]**. Before, the printed start function differed from the proved one: it stored the old rsp in its frame, not 0, and no 0 for its return address; and the proof had it return to address 0, where nothing is, while the start-up code calls it.

- **Any return address.** `End` in `PlainCalls.lean` is the address where a program ends, `stop`: whatever is on the stack at the start. All theorems from `plain_run` to `kernel_works` now hold for every `stop`; with 0 they say what they said before. What is asked (`Fair`): `stop` is 0, or no frame of the first function has a size that is a multiple of 16 (`skew`, a computed check). Then the real return address is 8 bytes above CompCert's place for it, so the 0 that the function stores there leaves the real one alone. For a multiple of 16 it would be overwritten, and the program would end at 0. The kernel's start function has 24 bytes (`kernel_fair`). No instruction that the model has may be at `stop` (`stop` in `Gates` and `BootedAt`).
- **The printer** (`AsmPrint.lean`) writes the start function's frame as `frame` in `PlainCalls.lean` has it: `sub`, 0 into rax, and two stores. By comparison of the whole output, with and without optimizations, nothing else of the kernel's code has changed, and nothing of the modules that the tests call function by function. If the frame of a whole program's first function were a multiple of 16, the printer would write it as before; the theorems don't cover that case.
- **`called`, `kernel_called`, `Opt.kernel_called`** (`KernelCalled.lean`). The last two instructions of the start-up code, `lea own_top(%rip), %rsp` and `call`, are in the model. From a state in which the kernel is in memory and these come next (`Waits_`), whatever is in the registers and on the stack, the machine gets to `Booted` on every path, nothing fails, and `stop` is the address behind the `call`. So `Ended` now means that the processor is back in the start-up code, with 0 in eax.
- **`kernel_waits`, `Opt.kernel_waits`.** For every image there is such a state, with a `stop` that isn't 0.

**Tests.** The kernel with the new start function ran in QEMU: 320 runs with optimizations, 48 without, no difference. The start-up code of the tests now looks whether the kernel comes back behind the `call` with 0 in eax and the same rsp; three wrong start functions (0 over the real return address, rsp 8 lower, 1 in eax) were noticed, a control passed. With the old rsp in the frame, as before, the run passes too, as it must, since compiled code doesn't look at it. In single steps (`run_stack.sh 2 20`): at most 352 of 496 bytes, 336 of 464. 33 definitions tried: two controls accepted, 31 altered ones rejected, about a third of them only because a field or a term is missing.

**Limits.** The rest of `start.s` isn't in the model: from 32 to 64 bits, the segments, the interrupt table, the task state segment, taking the first entry out of the top page table, and `setup`, which rustc compiles. `Waits_` assumes what they leave, and that the image is loaded. Nothing is proved about rsp at the end. (The addresses that `link.ld` chooses are settled since the next run: see the next section.)

**Tests of the step before** (compiled code on numbers). No code had changed, so nothing was run. 45 altered definitions: two controls accepted, 43 rejected, a few only because a proof term no longer fits; twelve of them, about `KOut`, changed consistently in two places. One of the 43 is harmless for the kernel: 8 more bytes of stack for external functions; only `KernelUser.lean` rejects it.

### The addresses of the finished file: settled

Later on 2026-12-30, **[Lean]**. Until then the theorems said "if there are addresses such that ...", and `kernel_boots` and `kernel_waits` had addresses of their own, with one byte for each instruction. Now they hold for the addresses in the file that the assembler and `ld` have made.

- **The table** (`KernelSpots.lean`, written by `asm/testing/places.py make`). For each of the 51 definitions of the compiled program (53 since system call 10) its address, and for a function the length of each instruction; the same for the code of `user`, `putc` and `getc` and the last two instructions of the start-up code; the two stacks, and the word `ksp`. With and without optimizations.
- **`kernel_image`, `Opt.kernel_image`** (`KernelImage.lean`). If the start-up code has got to its `lea` and `call`, in a state as `Start` says, everything holds that `kernel_works` says, for ever, and at the end the processor is behind this `call`. No hypothesis about addresses is left. **`Start` asks for:** these two come next, and no program runs; the direction flag is clear; CR3 names frame 4092, and the bytes in frames 4092 to 4094 are the kernel's page tables; the kernel's structure contains zeros, and the image of the first program in its last 8,192 words. Nothing about registers, rsp included, or other memory. `start_there`: there are such states.
- **The code is a list** (`Spots.whole`) that can be computed and printed: address, instruction, address of the next one. `codeOf_at`: none hides another.
- **For any compiled program** (`Linked.lean`): `plan_of`: a table that passes computed checks (it belongs to the program, nothing overlaps, nothing is in the stack or behind the `call`) is a possible choice of addresses; `shown_same`: a memory in which the static data are at their addresses is all that is asked of memory. `Loads.lean` now takes the place of each instruction (`off`) and any memory with the data in it (`load_in`).

**Compared with the file** (`places.py compare`): each of the 4,618 instructions of the list, 3,078 with optimizations, is the one that `objdump` shows at this address in `kernel.elf`, and ends where the next one is said to be; no difference, and the file has nothing in between. Known differences in form: 27 and 38 constants of 64 bits, which the printed code reads from memory and the model has in the instruction; and `testb` for `testl` in `putc` and `getc`. The structure in the file is zeros and the image. Of 120 files with one changed bit in an instruction all were noticed.

**Looked at in QEMU** (`look.py`): 32 runs, 16 scenarios with and without optimizations, stopped at the `lea`. Each time the state was as `Start` says, the code in memory was that of the file, the interrupt table led to the instructions that the model assumes, and the task state segment named the stack for interrupts. After two single steps rip, rsp and the word on the stack were as proved; then each run went to its end without a mistake. Five changed start-up codes (direction flag, a word of the structure, the page tables, the interrupt table, a byte of the code) were noticed.

These files are built with `PLAIN=1`: the kernel calls `user` itself. The kernel of `run_cc.py` has a few lines of the tests in between, so its addresses are others, and the theorem isn't about it.

**Altered definitions.** One control accepted, 41 altered tables, checks and hypotheses rejected; some only because a proof no longer fits.

**Limits.** (That the bytes are these instructions was only compared here; since the next run it is proved, see the next section.) `Start` is assumed: that the loader puts the file into memory, and what the rest of `start.s` and `setup` (compiled by rustc) do, isn't proved. The interrupt table and the stack for interrupts are still parameters of the model, looked at in QEMU only. The table has to be made anew after each change of the kernel, the start-up code, or rustc.

### The bytes of the instructions: settled

Later on 2026-12-30, **[Lean]**. Until then the machine had its code as a list of instructions beside its memory. Now it has only its memory: at each step of the kernel it decodes the bytes at rip.

- **The decoder** (`Decode.lean`, main package, no CompCert). `decode` reads prefixes (66, REX), one or two bytes of opcode, ModRM, SIB, displacement and constant, for 87 kinds of instructions, all that occur in the kernel and some more. For other bytes it has no answer, and then the machine fails. `fetch` is what a state finds in its own memory, from at most 15 bytes; `Decode.Step` is the machine of `OneCpu.lean` with it. Instructions that take a constant of 64 bits from memory are executed as such: the constant is read at this moment, through the page tables. So the 27 and 38 places where the listing and the file differed in form are covered too.
- **`kernel_bytes`, `Opt.kernel_bytes`** (`KernelBytes.lean`). If the start-up code has got to its `lea` and `call` in a state as `Start` says, and memory contains the bytes `text` (17,232 bytes, or 11,533 with optimizations, each instruction and each constant at its address), then the machine that decodes its own memory does, for ever, all that `kernel_image` says. `WorksB` is `Works` word for word, for runs up to the end; behind it the processor goes on with the start-up code. `bytes_there`: there are such states, for every image.
- **Nobody changes the code** (`Mid.keeps` in `ByteRuns.lean`). That had to be shown for it, since the page tables let the kernel write everywhere in its gigabyte: compiled code writes only to its stack and its structure, `user` and interrupts only where `Out` allows it, `putc` and `getc` nowhere, and programs only to their own frames.
- **`text` is a list of numbers**, the same for every image. An assembler in `Decode.lean` (`enc`) makes it from the compiled program. Nothing is proved about this assembler, and nothing has to be: Lean's kernel decodes each piece and finds the instruction of the compiled program (`textR`). So for this kernel the assembler and the linker are no longer trusted, only that the file contains `text`, which is a comparison of bytes.
- **What is trusted instead:** `decode`, together with `Machine.exec` and the rules of `OneCpu.lean`: they say what the processor does.

**Compared.** `places.py compare`: all bytes of `text` are those in the file; so the assembler in Lean writes these 7,696 instructions as GNU's does. The older comparison with `objdump` is still made, without a difference; it now tests the decoder on the kernel. `places.py bytes`: on random strings of 15 bytes, mostly with known opcodes, instruction and length are those of `objdump` wherever `decode` has an answer: 1,050,000 strings, 352,233 decoded, no difference. Of 229,544 files with one changed bit in an instruction 219,375 no longer pass the check; the other 10,169 are other codes for the same instruction (REX bits without a meaning), as `objdump` says too.

**Altered definitions.** 35 altered decoders: 24 are rejected by the check of the kernel's bytes, 9 only by the comparison with random strings, 2 by neither: a different sign for the constant of a 32-bit `mov`, which changes nothing, since only 32 bits are used; and `testb` with constants from 128 on, where the sign flag would be wrong and `objdump`'s text doesn't show it (the kernel has 1 and 32 there). 26 altered theorems and checks: all rejected. Three controls accepted.

**How the check is computed.** Lean's kernel computes with big numbers only in closed terms. With the image as a variable in the program the check ran out of memory; so it is run for the image of zeros and carried over: the code depends only on names and functions (`whole_same`, `items_bare`), and the programs for two images differ only in the contents of the structure (`bareR_same`).

**Limits.** An instruction is read from memory as data are, at each step; that a processor may have read it earlier makes no difference while nobody changes it, but isn't in the model. The bytes of `user`'s programs are not decoded: a program may still do anything that the processor allows. `Start`, the loader, and the start-up code before the last two instructions are as open as before.

## The model

`Machine.lean` imports nothing and knows nothing about CompCert. A state is 16 registers, the flags ZF, CF, SF and OF, and a byte for each of 2^64 addresses. `exec E nxt o s` is the state after the instruction `o`, and where the processor goes on.

- Covered: moves, `lea`, loads and stores of 1, 2, 4 and 8 bytes, extensions, arithmetic, shifts and rotations with 32 and 64 bits, products of double length, division, comparisons, `cmov`, `set`, jumps, `call`, `ret`, `push` and `pop`.
- `E.rd` and `E.wr` say where the processor may read and write. An access elsewhere has no result, nor has a division by 0 or one whose result doesn't fit.
- `E.any`: after most arithmetic the model doesn't say what the flags are. A theorem has to hold for whatever is there.

## The translation

`lower` (`Lower.lean`) translates about 90 kinds of instructions, `frame` (`LowerFrames.lean`) the five for calls, returns and frames. That is everything that occurs in the running kernel's assembly, but for calls of external functions (`kernel_covered`). Left out: calls and jumps through registers, jump tables, jumps on two conditions (`Pjcc2`), floating point, builtins.

## Results

`adr` says at which address each block of memory is. `Holds adr v x` says that a register with the value `v` contains the number `x`, as in `claude/stack.md`: exact for 64-bit numbers and pointers, the lower half for 32-bit numbers, nothing for undefined values. `Map` asks that different bytes have different addresses, none of them 0, and that the processor may read and write where compiled code may. `Leads P` means that every way leads to `P`, whatever is in the flags, and that there is one.

- **`lowered`, `num_step`, `num_run`. [Lean]** Without calls: where CompCert's semantics makes a step, the processor makes one or a few, and afterwards has again what compiled code has, in the registers, the flags and at every address. So it never touches memory that it may not, and never divides by 0. This holds whatever is in registers and bytes that are undefined for CompCert.
- **`calls_run`. [Lean]** The same for any run with calls, tail calls, returns and frames. Frames lie one below the other in one part of memory. Where they are isn't a hypothesis: because a block is never used again, one choice of addresses does for the whole run (`place_frames`).
- **`program_ends`. [Lean]** If a whole program ends with exit code `r` in CompCert's semantics, the processor gets to the address `stop`, with `r` in eax.
- **`Example.sample`, `Calls.seven_on_cpu`. [Lean]** Two small examples from beginning to end, without any hypothesis left but the processor's state at the start: a store and a jump; and `main` calling `g`, which returns 7. So the hypotheses can be met together.

What is asked of a run with calls (`Turn`): a function gets its frame before anything else, and there is room for it; it leaves the frame that it got; no other instruction changes rsp; a return goes to an instruction of the program or ends it. For the running kernel all this is settled by `kernel_any` and `plain_run`, see above.

## Return addresses: settled, plain `call` and `ret` do

Added later on 2026-12-29. The section after this one describes the first way, with tokens, which is no longer needed.

**Compiled code uses a return address for nothing but returning** (`AnyReturn.lean`). `Any.semantics` is CompCert's assembly semantics, but when a function makes its frame, something else is written in the place for the return address: whatever a function `sh` says, another number or an undefined value. The machine remembers where the function really returns to. Compiled code can read the place like any other. The flags are undefined after a frame is made or removed, as after `sub` and `add`. And the machine is stuck if frames aren't made and removed in order, if anything else changes rsp, or if more than `N` bytes are in use.

- **`any_correct`, `any_iff`. [Lean]** For every Clight program that the compiler accepts, if the result passes two computed checks (`check` of `StackBound.lean`, and `stills`: nothing but the two instructions for frames writes to rsp): the compiler is correct for this machine, whatever `sh` is, and if the Clight program never goes wrong, the compiled program does exactly what it does in CompCert's semantics. External functions and events are covered.
- **`Peek.tells`. [Lean]** This isn't true of every assembly program. One that passes the same checks, but returns what it finds in the place for its return address, ends with 5 if 5 is shown and with 7 if 7 is.

What `sh` may be: any value of 64 bits, chosen by the size of the frame and the place to return to. The return address of `main` is 0 in CompCert's semantics and has to stay 0.

**On numbers** (`PlainCalls.lean`), with the instructions that `AsmPrint.lean` prints today: `call`, `ret`, `jmp`; `sub`, `lea`, `mov` to make a frame; `add` to remove it.

- **`plain_run`. [Lean]** For any run of `Any.semantics` without external functions, in a program that passes the check `covered`: the processor goes along, step by step, and has what compiled code has, in registers and at every address that compiled code can reach. If the size of a frame is a multiple of 16, compiled code sees the real return address in CompCert's place. If not (24, 40, 72 bytes), `call` has pushed it 8 bytes higher, where compiled code can't reach, and in CompCert's place is whatever was there. So `sh` is the real address in the first case and undefined in the second.
- **`plain_ends`, `compiled_ends`. [Lean]** If a Clight program ends with exit code `r` and shows no events, the processor gets to the address 0 with `r` in eax. No hypothesis about the run is left: that frames fit, come in order and lie where the processor puts them follows. What is assumed: four computed checks, that code and data are loaded (`Loaded`), and the state at the start.
- **`Seven.seven_plain`. [Lean]** An example without any hypothesis but the state at the start, in which the function that is called has a frame of 24 bytes.

**Only `main` has to be printed differently:** it has to store 0, not the old rsp, in its frame, and 0 for its return address. That is because CompCert's semantics starts with both 0. Since 2026-12-30 `AsmPrint.lean` does that, and the start-up code can go on calling `main`, because its frame is no multiple of 16; see "The start and the end" above.

**How it is proved.** CompCert's proof of the pass that lays out frames (Stacking) asks nothing of a return address but its type. So it can be exchanged between a call and the moment in which the next frame is made. Two things were missing in CompCert's theorems, which only say that some steps lead from one state to the next: that no frame is made in the middle of these steps, and that none of the instructions on the way is a call, a return or one for frames. Instead of copying these proofs (about 100 KB), the command `transplant` (`Transplant.lean`) takes them from the library, puts stronger definitions in place of `plus`, `star` and a few lemmas, and has Lean's kernel check the result. The library is unchanged, and nothing new has to be trusted. It should be useful elsewhere: a third machine for compiled code would need little more than its definition.

**Tests.** 300 random Clight programs with nested calls, local arrays and pointers to them, through the compiler, with and without optimizations: 2,626 functions, 1,586 of them with a frame that is no multiple of 16, sizes from 16 to 104 bytes. All four checks hold for all of them (also that no external function is left: the compiler removes the helpers that it wants declared). The machine that shows the real addresses, the one that shows 5 everywhere, the one that shows nothing, the instructions on numbers (451,457) and the printed code on a real processor: no differences. With 16 bytes less stack every program is stuck. 33 altered definitions, all rejected by the proofs, a few only because a proof term no longer fits; two controls without a change accepted.

## The first way: return addresses as tokens

CompCert's semantics counts instructions, so a return address is `Vptr fb k`, the k-th instruction of a function, and compiled code may load, store and compute with it like any other pointer. The address that the processor pushes with `call` is another number: instructions have different lengths. If both should be the same value, then either `Holds` is wrong about one of them, or one needs a proof that compiled code never looks at a return address.

Here the processor doesn't push the address. It pushes the number `adr fb + k`, the token, and jumps; and `ret` first fetches the address that belongs to the token from a table that can only be read. Then `Holds` is right about every value, without an exception.

**This is not what the kernel does today.** Its printer writes `call` and `ret`. With tokens a call has 2 instructions and a return 6, one of them a load from the table; the code would have to be printed differently. The other way, now done, is in the section above.

The instructions for frames differ from CompCert's in two more ways, which settle the "two details" of `claude/stack.md` for this code: the return address is copied to the place where CompCert has it, also if the frame's size isn't a multiple of 16; and in `main` the old rsp is stored as 0, as in CompCert's semantics.

## The comparison with a real processor

`asm/testing/insn/run.sh` makes random instructions of CompCert's, writes them with the project's own printer (`AsmPrint.lean`) and runs them on this computer from random states; `exec` works out what `lower` says, and all registers, defined flags and 256 bytes of memory are compared. So it tests the model, the translation and the printer together.

- 300,000 cases: 6,000 instructions of 104 kinds, each kind with at least 2,850 cases, on an Intel Xeon at 2.1 GHz. About 6,100 of them have no result in the model, and there the processor raised an exception. **No differences.** Before that, 300,000 other cases of 97 kinds, without `push` and `pop`, also without a difference. In this run the part of `AsmPrint.lean` that prints instructions was a retyped copy, not checked by hash; the script takes it from the file itself.
- `calls.sh` runs the example with calls as machine code: 7, rsp is back, and nothing outside the zone has changed.

Altered definitions: 48 in the model, the translation and the first two theorems. The proofs reject 45. The other three are two errors in `call` and `ret`, which no theorem used then, and rsi and rdi exchanged, which is consistent and which no proof can see. The comparison notices all three, and all 36 others that it was tried on. Then 22 altered definitions in `LowerFrames.lean`, all rejected, and 6 in the model's `push`, `pop` and `ret`, all rejected and all noticed.

That is the first comparison of the compiler's instructions with a processor, one by one, in this project. Until now whole functions were compared.

## Limits

- **A call of `user`, `putc` or `getc` is one step** for the kernel on numbers, and the machine code behind it is joined to it one call at a time (`KernelUser.lean`, with the assumption `Rest`). On the machine of `OneCpu.lean` they are instructions too, and the kernel's theorems hold there (`KernelOneCpu.lean`), without that assumption. The whole machine of `OneStack.lean` and `PortStack.lean` has that, but compiled code there still runs in CompCert's semantics; it isn't proved that `Holds` and the memory here are those of these files, whose definitions have the same shape on purpose.
- **The first function** may return to an address other than 0 only if its frame is no multiple of 16 (`Fair`); see above.
- **Bytes.** In `Machine.lean` `code` gives an instruction for an address. For the kernel in the finished file the bytes are decoded (`kernel_bytes`); for other programs that is up to the assembler, and so are the limits of the encoding: the printer loads long constants from memory, where the model has them in the instruction, and distances have to fit into 32 bits.
- **Page tables** occur only as `rd` and `wr`; interrupts not at all. `OneCpu.lean` has both.
- The addresses of functions in `adr` are tokens too. Nothing is stored there, but `Map` wants them to differ from all other addresses.
- One processor of one maker was used.

## Next

1. Done on 2026-12-30: the kernel's theorems on the machine of `OneCpu.lean`.
2. Done the same day: any return address for the start function, the printer, and the `call` of the start-up code. Then the addresses of the finished file (`kernel_image`). Then, the same day, all of `start.s`, with the interrupt table and the task state segment as bytes (`kernel_loaded`, `claude/start.md`); `setup` is gone.
3. Done the same day: the bytes of the instructions (`kernel_bytes`).
4. Done the same day: a processor that remembers translations, on bytes (`claude/tlb.md`).
5. Done on 2026-12-31: the page tables don't let the kernel write to its code or execute data (`claude/rights.md`). `Mid.keeps` had shown that it never tries. `Rights`, `Own`, `Spots.Fine` and `WaitsAt.near` ask for code below 2 MB and for stacks behind it, and the example in `KernelBoots.lean` has compiled code from `KV` on, no longer from `KV` + 2^28 on, so the condition of `kernel_boots` for the address `stop` is another one.
