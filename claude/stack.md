# A bound for the stack

Status: results marked **[Lean]** are checked in `src/asm/` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). Everything here depends on files under INRIA's non-commercial license, like the rest of `src/asm/`. First version: 2026-12-28.

**Newer numbers.** Since the evening of 2026-12-29 the kernel has 46 functions (`claude/children.md`), and `trap` has a bigger frame: it needs at most **496 bytes** of stack, **464** with optimizations. Wherever this document says 480 or 448 for the running kernel, the theorems now say 496 and 464, and nothing else about them has changed. The measurements below are those of the kernel before.

In CompCert's assembly semantics every call gets a new block of memory for its frame, so the stack never ends. A real kernel has a few kilobytes, and what happens below them is outside every theorem so far. Now it is inside: **the compiled kernel needs at most 480 bytes of stack, 448 with CompCert's optimizations, for ever and whatever programs do.**

## The machine with a bounded stack

`Bounded.semantics cfg xi ext N p` (`StackBound.lean`) is CompCert's assembly semantics with a number added to the state, the bytes of stack in use:

- Making a frame (`Pallocframe`) adds its size, removing it (`Pfreeframe`) subtracts it. The size is rounded up to 16 bytes, as CompCert's expansion of these two pseudo-instructions does it. The return address is part of the callee's frame.
- A step after which more than `N` bytes are in use isn't possible. The program is stuck there, which counts as going wrong.
- A step that calls an external function `ef` and shows an event needs `ext ef` bytes more at that moment.

## The check

`check c ext N p` is computed on the assembly program. `c` says how many bytes a call of each function may take, and the check looks at every function: its own frame, and that frame together with every function that it calls, must fit; for a jump to another function at the end (a tail call) the frame is already gone. `main` must fit into `N`. A table `c` can't exist for recursive functions, and calls through registers are refused.

The table is worked out by an ordinary program (`stack_table` in `StackTable.lean`), which nothing depends on.

## Results

For every Clight program that the compiler accepts, any heuristics and optimizations, if the result `p` passes the check:

- **`bounded_correct`. [Lean]** The compiler is correct for a machine with `N` bytes of stack: a backward simulation from the Clight program to `p` on the bounded machine, as in CompCert's own theorem.
- **`bounded_iff`. [Lean]** If the Clight program never goes wrong, `p` has exactly the same behaviours with `N` bytes as with an unlimited stack. So every theorem of this project about an assembly program carries over.
- **`never_exceeds`. [Lean]** After any run of `p` on the ordinary machine, at most `N` bytes are in use, and when an external function is called that shows an event, there is still room for what it needs.
- **`too_small`, `recursive_refused`. [Lean]** If `main`'s own frame doesn't fit, the program goes wrong at once. A function that calls itself never passes, whatever the table.

For the running kernel (42 functions), **for every image** of the first program (`KernelStack.lean`):

- **`kernel_fits`. [Lean]** The check, computed by Lean's kernel: 480 bytes, and 448 with optimizations (`Opt.kernel_fits`).
- **`kernel_small`. [Lean]** On a machine with that much stack the assembly program has a behaviour, and each one is a history of the running system, as in `kernel_runs`: no undefined behaviour, no panic, and no end of the stack.
- **`kernel_never_exceeds`. [Lean]** The same as a statement about the ordinary machine, at every moment.

In these numbers `user` has 96 bytes: the return address, and the 88 bytes that `Called` in `UserCode.lean` asks for. That this is enough for `user`, with the stack pointer where the number of bytes in use puts it, is the next section. `putc` and `getc` may use up to 416 bytes each, return address included, without changing the bound, because the main loop calls them.

For two smaller programs (`StackRuns.lean`): **`pages_bounded`** (112 bytes) and **`syscalls_bounded`** (256 bytes): the assembly program ends with exit code 36 and does nothing else. **`syscalls_no_stack`**: without a stack the same program always goes wrong. [Lean]

## The whole machine on one stack

Added later on 2026-12-28. In `WholeAsm.lean` and `WholeTlb.lean` (`claude/user-code.md`) compiled code, the machine code of `user` and programs run together, but compiled code has an unlimited stack there, and it calls `user` from anywhere where 88 bytes happen to be free (`Called`). That was a condition on the machine. Now it is a consequence.

**Never more is given back than was taken** (`StackFloor.lean`). An upper bound alone doesn't say where rsp is: the number of bytes in use could be negative, with rsp above its start.

- **`floor`. [Lean]** In every run of an assembly program from its start, the number is never negative, and it is a multiple of 16. This needs no compiler and no simulation. `Pfreeframe` has to free the block that rsp points to, nothing but `Pallocframe` makes blocks that can be freed, and global variables can't be. So the bytes in use are at least those of all frames that could still be freed. The condition is a computed check (`tame`): no `malloc`, no assembly by hand; and external functions make no blocks (`Steady`, proved for the kernel's in `outer_steady`).

**The machine** (`SStep` in `WholeStack.lean`) is that of `WholeTlb.lean` with the number `d` of bytes in use. `StackAt u top N` says where the stack of compiled code is: `N` bytes from `top` down, inside the part that the layout `ULay` has for the caller. When `user` is called, rsp is `top - d - 8` (`Enters`), and nothing is assumed about room. New failures: compiled code needs more than `N` bytes; `putc` or `getc` has less left than it was promised; more is given back than was taken; `user` is called where its code would write below the stack.

For every compiled kernel that passes the two checks (`Checked`), and up to 2^64 calls of `user`:

- **`stack_never_fails`. [Lean]** None of that happens, nor anything that `tlb_whole_never_fails` excludes.
- **`stack_whole`, `SPasses.passes`. [Lean]** What this machine reaches, that of `WholeTlb.lean` reaches, and its paths are paths there. So all theorems there and in `WholeAsm.lean` hold: histories, the console, input, what a program notices.
- **`stack_called`, `stack_kept`. [Lean]** While `user` or a program runs, rsp at the call was `top - d - 8`, and at least 96 bytes were free. When `user` returns, rsp is `top - d` again, and all that lies above it on the stack, where the callers' frames are, is as it was.
- **`stack_goes_on`, `stack_starts`, `stack_calls_back`, `stack_comes_back`. [Lean]** The machine can always go on until compiled code has come to its end; the first program does run; and one that calls the kernel or is interrupted can run again. So the first theorem isn't true for want of steps.
- **`stack_too_small`. [Lean]** On a stack that is too small for the frame of `main` the machine fails at its first step.

For the running kernel, for every image, with no hypothesis about the compiler left (`KernelWholeStack.lean`): **`small_never_fails`** and the others with 480 bytes, and with 448 in `Opt`. `tight` is a layout with exactly 480 bytes, in which the first program is proved to run. **`too_small_fails`**: with less than 32 bytes the kernel fails at once. What happens between 32 and 480 isn't said. [Lean]

## All frames in one block of memory

Added on 2026-12-29. Up to here a program has the right amount of stack, but each frame is still a block of memory of its own, as in CompCert: a pointer into one frame can never reach another, and nothing says where a frame is. On a real processor all frames lie in one stretch of memory. Now that is proved, contents included.

**Frames are removed in order** (`FrameOrder.lean`). `Pfreeframe` frees whatever block rsp points to and fetches the next rsp from memory, so the semantics alone doesn't say that it is always the last frame that goes. `Ordered.semantics` keeps a list of the frames, and is stuck when another one is removed, or when rsp doesn't point to the last one.

- **`ordered_correct`, `ordered_iff`. [Lean]** The compiler is correct for that machine, and it makes no difference, if the Clight program never goes wrong.
- **`in_order`. [Lean]** At every moment of every run of the compiled program: rsp points to the last frame, all bytes of all frames are there, nothing else can be freed, and the frames take as many bytes as are in use.
- **`one_stretch`, `place_keeps`. [Lean]** `place` gives each frame an address in the `N` bytes below `top`, right below the frame made before it. rsp is `top - n` if `n` bytes are in use, different bytes have different addresses, and a frame keeps its address as long as it exists.

**One block** (`FlatInject.lean`, `FlatStack.lean`). On the machine `Flat.semantics` the stack is one block of `N` bytes, made at the start. `Pallocframe` subtracts the rounded size from rsp and stores the old rsp and the return address; `Pfreeframe` fetches the return address and adds the size to rsp; no memory is made or taken away, and what a removed frame has left stays there. Every other instruction is CompCert's. If there is no room for a frame, the program is stuck.

- **`flat_iff`. [Lean]** A compiled program does exactly the same on this machine as in CompCert's semantics, if it passes the checks and the Clight program never goes wrong. So every theorem of this project about its behaviour carries over to it.
- **`flat_run`. [Lean]** The same for every moment: memory and registers are those of CompCert's run with each frame moved to where `place` puts it, and rsp is `N - n`.
- **`step_inj`. [Lean]** What makes this work: every instruction and every external function does the same wherever the blocks are. That covers about 130 instructions, comparisons of pointers included.
- **`flat_too_small`. [Lean]** In a block that is too small for the frame of `main` the program goes wrong at once.

What is asked (`Tidy`): the check `tame` from above, a second one (`calm`: no instruction but these two writes to rsp, no frame is empty, no `free`), and that external functions make no memory and take none away. For the kernel's three this is proved (`outer_steady`, `outer_keeps`).

For the running kernel, for every image, without any hypothesis about the compiler (`KernelFlat.lean`): **`kernel_flat`**, **`kernel_flat_runs`** (with one block of 480 bytes it has a behaviour, and each one is a history of the running system), **`kernel_flat_run`**, **`kernel_flat_small`** (with less than 32 bytes it goes wrong), and the same in `Opt` with 448 bytes. **`small_frames`**: in the machine of `WholeStack.lean` the last frame of compiled code is at the address `top - d`. So the rsp at a call of `user`, which `Enters` defines as `top - d - 8`, is the address of that frame less the return address. [Lean]

Two things are still not as on the processor, both without effect on compiled code, but outside the theorem:

- The upper end of the stack, where rsp is at the start, shows as the null pointer, as in CompCert's initial state. So 0 is saved in the frame of `main`, where the real code saves that address.
- The return address lies where CompCert has it, right behind the other contents of the frame. The real one is in the last 8 bytes of the rounded frame. That is the same place if the size is a multiple of 16, and 8 bytes higher if not, as for a few of the kernel's functions (24, 40 or 72 bytes).

The proof: assembly states are compared with those of Mach, which has a list of callers. In a run between two states of Mach that makes no block, no frame can have been removed if the last one is still there at the end, because nothing brings a removed block back. If a step of Mach makes or removes a frame, the first instruction does it, as before. Then CompCert's memory injections, which its own passes use to put local variables into a frame, put the frames into the stack.

## Compiled code and `user` on the same words

Added later on 2026-12-29 (`StackWords.lean`, `OneStack.lean`, `KernelOneStack.lean`). Until then the whole machine had two memories for one stack: CompCert's blocks for compiled code, and words for `user`. **Now the block of `N` bytes in which compiled code has its frames is the processor's stack from `top - N` to `top`.**

**Values as numbers.** CompCert's memory contains pointers as a block and an offset, the processor numbers. `Holds adr v x` says that a register that contains the value `v` is the number `x`, if `adr` says where each block is: exact for 64-bit numbers and pointers, the lower half for 32-bit numbers, nothing for undefined values. `WordAt` says it of eight bytes of memory. The stack is at `top - N`; where static memory and code are is a parameter `A`, about which nothing is assumed.

- **`stored_word`. [Lean]** After compiled code has stored a 64-bit number or a pointer, the word there is the one that a register with this value has, and no other. **`spot_holds`:** rsp as a value is the right address. [Lean] These two check the definitions, which nothing else would.

**The machine** (`OneStep`). Compiled code goes by `FStep`. When it calls `user` (`Meets`), rsp is 8 less than it was, the return address lies there, and every other word of the stack and every register is what compiled code has. Then the code of `user` and programs run as before. When `user` returns, compiled code goes on with **whatever the processor has on the whole stack** (`refresh`), also where that is something else than at the call; and it is asked only for rsp, the return address, the six registers, the direction flag and its memory (`Resumes`), no longer that it leaves the caller's stack alone. How many bytes are in use isn't counted any more: rsp says it. There are seven ways to fail, among them: no room for a frame, for `user`, or for what `putc` and `getc` were promised.

For every compiled kernel that passes the checks, up to 2^64 calls:

- **`one_never_fails`. [Lean]** None of that happens.
- **`one_whole`, `one_passes`. [Lean]** What this machine reaches, those of `WholeStack.lean` and `WholeTlb.lean` reach, with the processor in the same states, and its paths are paths there. So histories, the console, input and what a program notices hold here.
- **`one_returns`. [Lean]** After a return every word of compiled code's stack, also below rsp, is what the processor has; rsp is the same address; every general register contains what the processor has in it, as far as compiled code relies on it; and it goes on at the processor's address. So `Kept` is what CompCert's calling convention needs. Until now that was by reading. **`one_rsi`:** rsi is `c` and rdi the pointer, by the same convention. [Lean]
- **`one_goes_on`, `one_starts`, `one_calls_back`. [Lean]** It isn't true for want of steps. **`one_too_small`:** on a stack too small for `main`'s frame the machine fails at once. [Lean]

For the running kernel, for every image and without a hypothesis about the compiler: **`kernel_shares`** with 480 bytes, **`Opt.kernel_shares`** with 448; `kernel_shares_not` with less than 32. [Lean]

The proof: `refill_lies` says that compiled code can't tell what lies below its last frame, because CompCert's memory has nothing there. `lie_step` and `lie_back` say that, whatever is there, the machine with one block and CompCert's do the same. That `user` leaves the frames alone (`Kept`, proved in `UserCode.lean`) shows that `refresh` changes only that part. No earlier file changed.

## One memory: the structure, the image and the stack at their addresses

Added on 2026-12-29 as well (`clight/ImageClight.lean`, `asm/OneMemory.lean`, `asm/KernelMemory.lean`). `OneStack.lean` left three things open about the kernel's static memory. It was handed over as words, and nothing said that the pointer in rdi is the address where the machine code of `user` looks for the structure. Nothing said anything about the 8,192 words of the image: a call shows the other 131,463 words only, so compiled code could have changed the image without any theorem noticing. And nothing said that compiled code has no other memory. All three are now proved, about the machines of `OneStack.lean` and `PortStack.lean` as they are.

`Cpu.mem1` is the memory of the processor's model as one function from addresses to words: from `kv` on the structure with the image, below it the stacks. What the code of `user` loads is what this function says (`mem1_rd`, `mem1_stk`). `Shares` says that every word that compiled code can read, in whatever block, is the word that the processor has at the address of this word. The only condition on `A` is `Placed`: static memory is at `kv`.

For every compiled kernel that passes the checks, up to 2^64 calls of `user`, whatever programs do (each of these also for the machine with the serial port, as `port_...`):

- **`one_memory`. [Lean]** At a call of `user`, rdi is `kv`, the image is as at the start (`Has`), and every word that compiled code can read is what the processor has at its address. The only exception is the word below rsp, where the instruction `call` has just written the return address.
- **`one_memory_back`. [Lean]** After the return every such word, without an exception, is what the processor has there then.
- **`one_places`. [Lean]** At every moment, also while compiled code runs: all that it can read lies in the first gigabyte from `KV` on, which the kernel's page tables map, and different bytes have different addresses.
- **`one_rdi`. [Lean]** If static memory is anywhere else, rdi is that other address. So `Placed` is needed; `kernel_misplaced` is the variant with 8 bytes more, in which rdi is wrong at every call.

For the running kernel, for every image, without a hypothesis about the compiler: **`kernel_memory`**, with 480 bytes, and `Opt.kernel_memory` with 448. What is assumed is where the stack and the structure are. In the kernel that runs in QEMU, `testing/boot/link.ld` puts the structure at `V + 0x1000000 - 32`, which is `kv`, and `build_cc.sh` compares rdi with it at each call.

**The proof for the image.** CompCert's theorem is about events, and no event shows the image. So `user` gets a second meaning, `outerI`: it needs a pointer to the beginning of the structure and the whole image in it, and without them the program is stuck. That is a possible external function for CompCert (`guarded`). The Clight program never gets stuck with it (`clight_image`), so the assembly program doesn't either, and since assembly is deterministic, a run with the ordinary `user` is one with this `user` too (`star_image`). The same way works for anything else that should be true of compiled code's memory at a call and that the events don't show.

**The proof that there is nothing else.** `lone` is a check computed on the assembly program: it has one global variable, of 139,655 words. Functions can't be read (`init_read`), and no step makes anything readable that wasn't.

## The proof of the bound

The last language before assembly, Mach, still has a list of the callers in its state. There the invariant is simple: the frames of all callers, and what the check allows for the function that runs, fit into `N`. It remains to see that the assembly program does nothing else on its way between two states of Mach, about which CompCert's theorem only says that some steps lead from one to the other. For this the proof counts blocks of memory. A step that makes a frame makes a block, and the proof of CompCert says that both languages have equally many. So if a step of Mach makes none, no step in between has made a frame. If it makes one, the first instruction made it; if it removes one, the first instruction removed it. An external call that shows an event is one step, because assembly is deterministic.

So CompCert's simulation is used as it is and not proved again, and nothing in CompCert4Lean is changed. Only the composition of the passes up to Mach is written out once more (`to_mach`).

## Checks

- **Clean build** of the four new files with everything they import (912 jobs with CompCert4Lean's, which weren't rebuilt a second time), and an axiom audit.
- **The real stack pointer.** The programs of the theorems, printed and assembled, were run in single steps, and the lowest rsp in their own code was recorded (`asm/testing/run_stack.sh`). The two small programs use exactly what is proved: 112 of 112 and 256 of 256 bytes. The kernel, with a `user` that puts random numbers into the registers: in 8 histories with up to 60 calls of `user` each it used at most 432 of 480 bytes, optimized 416 of 448 (21.7 million instructions in all), and 40 bytes at a call of an external function, return address included. In the printed programs nothing but making and removing a frame changes rsp, checked by a search.
- **Weakened definitions:** eleven versions of the check or the machine, each with one condition left out or loosened or one number changed by one. The proofs fail for all of them.
- **Tables:** 8 bytes less for any one function of the kernel with system calls, or one byte less for the whole program, and the check says no (`less_refused`, `total_refused`). [Lean]

For the whole machine on one stack: a build from scratch of the three new files with everything they import, an axiom audit, and 19 altered versions of the definitions (rsp 8 bytes higher or lower at the call, a stack 8 bytes short or 8 bytes too high, one that isn't aligned, 88 bytes for `user`, 16 bytes less for compiled code, 8 more for `putc`, frames that aren't counted, 16 bytes in use at the start, 16 lost at each return, `malloc` allowed, checks left out, and so on). The proofs fail for all of them. Nothing new was run: that rsp is `top - 40` when the real kernel calls an external function, as measured above, fits `main`'s frame of 32 bytes.

For the frames in one block: a build from scratch of the four new files with everything they import, an axiom audit, and 23 altered versions of the definitions (the next frame 16 bytes higher or at the wrong end, sizes not rounded, no room needed, the return address fetched from the wrong place, a stack 16 bytes shorter or not aligned, instructions that may write to rsp, `free` allowed, empty frames, and so on). The proofs fail for all of them, for a few only because a proof term no longer fits. Nothing new was run.

For the same words: a build from scratch of the three new files with everything they import, an axiom audit, and 23 altered versions of the definitions (rsp 8 bytes off, no return address, a word not asked for, the stack never refreshed or turned into numbers altogether, bytes or fragments in the wrong order, the address 8 off, registers that survive the call, rbx and rbp exchanged, 8 more bytes for `putc`, and so on). The proofs fail for all of them. Nothing new was run.

For one memory: a build from scratch of the three new files with everything they import, an axiom audit, and 29 altered versions of the definitions (the image one word lower or higher, shifted, one word longer, zeros, another variable, the pointer 8 bytes further, a structure one word longer, two variables or any number, the structure 8 bytes higher or lower, the processor's words one further, the other side of the border between structure and stack, no gap for the return address or one 8 bytes higher, the pointer in rsi, words at odd places, a memory that ends at 16 MB, no static memory, and so on). The proofs fail for all of them, for a few only because a proof term no longer fits; where only seven bytes of a word have to be readable, the statement itself would still be true. Nothing new was run, since no code changed.

## Limits

- **What `N` counts.** `Flat.semantics` moves rsp as CompCert's expansion of the two pseudo-instructions does, but that expansion itself is outside CompCert's theorem and done here by the unverified printer. The measurements test it. In the whole machine `Enters`, which says where rsp is at a call of `user`, is a definition that agrees with where the frames are placed (`small_frames`); it rests on that expansion and on the start-up code, which has to call `main` with rsp at `top`.
- **External functions.** The bound for `putc` and `getc` is an assumption about their machine code in the theorems of this document; the code that is now proved needs only the 8 bytes of the return address (`claude/port.md`). And that `user` writes only to the 88 bytes is part of `UserCode.lean`, not of this theorem. External functions that show no event, such as CompCert's helpers for floating-point numbers, are counted by the check, but the bounded machine doesn't look at them. The kernel has none.
- **One memory at the calls, but still two semantics.** Since `OneMemory.lean` both halves have the same words at the same addresses whenever `user` is called and when it returns. In between, compiled code still runs by CompCert's semantics, on blocks and values, and not instruction by instruction on this memory. That each of its instructions, on numbers and one memory of bytes, does what CompCert's semantics says is proved since 2026-12-29 (`LowerSound.lean`, `LowerFrames.lean`, `claude/machine.md`), but not yet applied to the kernel, and for calls that are printed differently; that the bytes of the machine code are these instructions is outside every theorem.
- **While `putc` or `getc` runs, the model says nothing about the structure.** `MeetsIo` asks for the stack and the registers only. Their code doesn't touch the structure, and compiled code goes on with its own words.
- **Code has no addresses.** `A` may put functions anywhere, also on top of each other or of the structure. That compiled code can't read or write there is proved (`one_places`), that the linker keeps them apart isn't.
- **Where static memory is** (`Placed`) is up to the linker script.
- **The two details above**, the 0 in the frame of `main` and the place of the return address in frames of 24, 40 or 72 bytes, are the same in `OneStack.lean`: at a call `Meets` asks for a stack that has them. So these words differ from those on a real processor. That compiled code never uses a return address for anything but returning is proved since 2026-12-29 (`any_iff` in `AnyReturn.lean`, `claude/machine.md`), but the theorems of this document don't use it yet.
- **No recursion, no function pointers.** Neither occurs in the kernel. Since 2026-12-29 there is a second way for programs with recursion: the bound comes from the program logic, calls are announced by annotations, and another check on the assembly says that the frames are those of the announced calls (`told_iff`, `told_never` in `TellStack.lean`, for the same machine `Bounded.semantics`; see `claude/recursion.md`). The theorems about the whole machine and about one block of memory still use the check described here.
- The bound is by the graph of calls. The deepest path of the kernel, `trap`, `serve`, `syscall`, `launch`, `quit`, `discard`, can't happen, because `launch` never fails (`launch_works`). So the kernel really needs a little less.
- The processor's own stack for interrupts is another one, of which 96 bytes are used (`ULay`).

## Use

    stack_table T, N := ext, r                      -- r : the compiler's result; defines the table and the bound
    theorem fits : checkR T ext N r = true := by kernel_true

and then `bounded_iff` or `never_exceeds`; see `StackRuns.lean` for small programs, `KernelStack.lean` for the kernel. After a change of the kernel the numbers in `stack_is` have to be adapted, nothing else.

## Next

1. Done (2026-12-28): the whole machine on one stack, with rsp at a call of `user` from the number of bytes in use.
2. Done (2026-12-29): frames are removed in order, and all of them lie in one block of `N` bytes.
3. Done (2026-12-29): the whole machine with that block, which is the processor's stack.
4. Done (2026-12-29): the kernel's structure and the image at their address, in one memory with the stack.
5. Small: the return address in the last 8 bytes of the rounded frame, and the real rsp in the frame of `main`. The first is settled in general for today's code by `PlainCalls.lean`; for the second `main` has to store 0 (`claude/machine.md`).
6. Compiled code instruction by instruction on this memory: the general theorems are there, the kernel is open; see `claude/machine.md`.
