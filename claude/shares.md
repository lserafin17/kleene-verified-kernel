# A guaranteed share of the memory for every process

Status: results marked **[Lean]** are checked in `src/Paging.lean`, `src/Share.lean`, `src/Trap.lean`, `src/clight/KernelMain.lean` and `src/asm/KernelAsm.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The kernel with this rule has gone through the verified compiler too.

Until 2026-12-27 one program could take all memory while it ran, and nobody else got anything until it ended. Processes were isolated from each other in what they could see, but not in what they could get. The first version of the rule, of that day, asked for four free frames for every page, and so guaranteed only 8 of the 12 frames. **Since 2026-12-29 the kernel works out what a page really costs**, and the guarantee is 12.

## The rule

**Every process is guaranteed 12 of the 256 frames**, for its pages and tables together. It may have more, as long as that leaves 12 for each of the other 15 numbers, whether there is such a process at the moment or not. With `held[q]` for what process `q` has, the kernel keeps

    max(held[0], 12) + ... + max(held[15], 12) <= 256

A page **costs** the frames that are missing for it: the page itself, and each table on the way that isn't there yet, so 1 to 4; and 0 if there is no such address or it is mapped already. A request for a page (services 1 and 4) is refused, with the answer 3, exactly if that many more frames would break the rule. Whoever has no more than 12 frames with the page is therefore never refused. The other 64 frames go to whoever asks first, so one process can have up to 76.

**Why not a fixed limit?** The first process needs up to 23 frames for its image alone, and 256 / 16 is 16. A fixed limit would have to treat it as a special case, or waste the memory of processes that don't exist.

## The code

    pub struct Kernel { sys: Sys, cur: usize, ready: [usize; 16], frame: [usize; 18], regs: [usize; 288], held: [usize; 16], image: [u64; 8192] }
    pub fn in_use(map: &[u64; 4]) -> usize                          // how many frames are in use
    pub fn need(m: &Phys, root: usize, va: usize) -> usize          // what a page costs: walks down the tables, changes nothing
    pub fn may_grow(k: &Kernel, me: usize, more: usize) -> bool     // the rule
    pub fn serve(k: &mut Kernel, me, nr, x, y, z) -> usize          // the rule, then `syscall`, then `held` is made right again

`trap` calls `serve`. `serve` counts the frames in use before and after the call; the difference belongs to the caller, or, for `launch`, to the new process. `need` is new since 2026-12-29, `may_grow` got the argument `more` and `<=` for `<`; all other functions are as they were. The kernel has 43 functions, and its structure is the same.

**Found by testing, not by proof (2026-12-27):** the first version counted before and after every system call. That was correct, and all theorems held. But the count takes longer than the shortest interval of the timer in the tests in QEMU, so a few programs that asked again and again whether a message could be sent took all the time, and others hardly got one instruction per turn. Now only the services that can change a count (0, 1, 4, 5) do it. `turn` says that everybody gets a turn, not how long it is.

## Results

About the running machine, for every state reached from the start, whatever programs have done. `frames p h q` is the kernel's number for process `q`; `Grants` is the rule; `costs p s q va` is what the page at `va` costs process `q`, **defined with the processor's own way through the tables** (`X86.lacking`: from the first entry on that isn't present, everything is missing).

- **`never_starved`. [Lean]** Process `q` has nothing at some address in the lower half, and with what a page there costs it has no more than 12 frames. Let the others do what they like, for as long as they like: ask for memory, start processes, send messages. Whenever `q` runs again and asks for a page there, it gets it, finds zeros, and has exactly that many frames more.
- **`neighbour_gets`. [Lean]** The same for a process with 11 frames or less that has some page in the same 2 MB: it gets the page, for one frame at most. So a new process, which has 5 frames at most, one of them a page with its program, is sure of seven pages more next to it, one after the other. (That last sentence is seven times the theorem; it isn't written out as one.)
- **`call_takes`. [Lean]** A request for a page takes exactly what the page costs if the answer is 0, and nothing with any other answer.
- **`call_refuses`. [Lean]** The answer 3 comes exactly if the rule forbids what the page costs. So the kernel never runs out of memory in a call that the rule allows.
- **`costs_near`, `costs_nothing`, `costs_most`. [Lean]** At most one frame if there is a page in the same 2 MB; none for a page that is there; never more than four.
- **`launch_works`. [Lean]** Starting a process never fails for want of memory. If there is a number for it, and the page and the address are good, it starts, with 5 frames at most.
- **`room`. [Lean]** What every process, present or future, lacks to 12 frames is free, all of it at the same time.
- **`undisturbed_frames`. [Lean]** While `q` does nothing itself, neither its number changes nor what any page costs it. So nobody can use up somebody else's share, by messages, say.
- **`frames_are`. [Lean]** The number is right, in terms of the processor: it is how many of the kernel's frames the page tables of the process lead to, tables and pages (`Leads`). **`frames_sum`:** these numbers and the free frames add up to 256.
- **`frames_most`, `call_costs`. [Lean]** Nobody has more than 76 frames, and a system call costs four at most.

About `map` itself (`Paging.lean`):

- **`Mapped` with `Took`. [Lean]** `map` takes exactly the `need m s va` frames that are missing, unless it answers 3; and it answers 3 only if so many weren't free. **`Mapped.cost`:** with the answers 1 and 2 that is none. **`Good.need_eq`:** `need` counts what the processor doesn't find, whatever is outside of the kernel's frames.

About the Clight program and the assembly that the verified compiler makes of it:

- **`kernel_room`, `kernel_asm_room`. [Lean]** Whenever programs run, there is room for everybody, as in `room`. All the others apply too, since each event shows a `Reached` state.

**Not vacuous. [Lean]** An example in `Trap.lean`: the first program starts another one, which has 5 frames or less, can run, and for which every page in the first 2 MB costs one frame at most; so it meets the hypotheses of `never_starved` and `neighbour_gets`.

The theory is in `Share.lean`, which contains no code: counting frames per address space, what each service does to the numbers (`Served.held`, `Served.cost`), that others don't change anybody's frames or their roles (`Served.roles`), and that the rule is kept (`Answered.room`).

## Statements that changed on 2026-12-29

**`room`, `kernel_room` and `kernel_asm_room` say one frame less:** what everybody lacks is free, but no longer "and one frame more" (`≤` for `<`). That frame was never used; now it is. **`frames_most`** says 76 for 75.

These say more than before, and the old form follows, because a page never costs more than four frames (`costs_most`):

- `never_starved` and `call_gets` ask for `frames + costs ≤ 12` instead of `frames ≤ 8`; the former also says how many frames the process has afterwards. The second half of `call_refuses` in the same way.
- `undisturbed_frames` also speaks of the costs.

`call_refuses` says exactly when the new rule refuses; that is another rule than before.

**Definitions:** `Mapped` and `Loaded` have `Took` in addition. `Grants` has the number of frames asked for as an argument, and `≤ 256` for `< 256`; `Shares` too. In `Answered` the refusal is by the exact cost. `Spawned` and `Launched` say in the case 17 that a number was free, and `Launched` that fewer than five frames were (it said "at most five"). `Mapped.enough` is in `Paging.lean` now and asks for what the page needs instead of five frames. No other main theorem changed, in any layer: the files for the processor's code, for remembered translations, for the whole machine and for the stack are the same as before.

What changed on 2026-12-27, when the rule came: `Handled` in `Trap.lean` says `Answered` instead of `Served`, so **an answer of 3 to services 1 and 4 means a refusal** that changes nothing; `Kt` has `held`; `Launched` says that at most five more frames are in use. **`call_launch_fails` is empty since then:** it speaks about the answer 17, and `launch_works` proves that this never comes. The theorems of `Process.lean` are about `syscall` without the rule, as before.

## Checks

On 2026-12-29:

- **A build from scratch** of the kernel's modules in all three packages, `KernelCompiled.lean` and everything about the stack included, and an axiom audit. The compiled kernel still needs 480 bytes of stack, 448 with optimizations; measured in single steps, 432 and 416.
- **Compiled Rust against Core MIR, C, and assembly with optimizations off and on:** set 10, now 1,414 inputs. No differences; 102 panics, all from memory that violates the invariant. New: 60 histories in which one program takes all it can get and others then take pages next to their program, up to their share and beyond.
- **In QEMU:** 300 runs with the verified compiler's kernel (117,842 system calls, 116,436 interrupts by the timer, 3,740 errors, 8,703 processes that ended), 75 without its optimizations, 300 with rustc's. All as they should be. In the scenario `greedy` each of 40 new processes must now get **seven** pages at the first attempt, after two programs have taken all they can.
- **Kernels with a mistake,** 13 of them (no limit, the bound one too high or too low, always four frames, each of the numbers in `need` one too small, `y` for `x`, and so on): all noticed by set 10. The last kind, a cost for addresses that don't exist, only after inputs for that were added. In QEMU three were tried: a share of 11 is noticed, the bound one too high and one table too few aren't.
- **Altered versions** of `need`, `may_grow` and `serve`: 45 changes in one place, chosen at random. The proofs reject 34. Of the other 11, nine loosen a check that never fails, one swaps the two terms of a sum, and one is `> 11` for `> 12`, where both give 12. (`testing/mutate10.py`)
- **Altered definitions:** 17 changes of `lacking`, `need`, `Took`, `Grants`, `Shares`, `Answered`, `costs` and the hypotheses of the two main theorems (a table less, another bit, the bound one higher or lower, a share of 13, and so on). The proofs reject all, some only because a proof term no longer fits: the weaker `Took` with 255 for 256 would be true as well.
- **Altered assembly:** 60 changes of one instruction, 47 noticed. The other 13 loosen or tighten a bounds or overflow check at a value that doesn't occur (judged by reading them).

The checks of 2026-12-27 (260 runs in QEMU with each kernel, 70 altered versions, nine kernels with a mistake) were about the first version.

## Limits

- **Numbers of processes aren't shared out.** One program can still start others until all 16 numbers are taken. Then nobody can start any (answer 16), until one ends. Their memory is limited, but each of them has its own guarantee and its own turn, so a program with many children gets more of both.
- **Tables count, and they stay.** A page far from all others costs four frames, so 12 frames can be as few as three such pages. When a program gives back a page, the tables on the way to it stay and count until the process ends (`claude/release.md`).
- **Time isn't shared out either,** apart from `turn`. The kernel's own work for a program, such as counting, comes out of everybody's time.
- What a refusal reveals: a program can learn from it how much the others have.
- The numbers 12 and 256 are built into the code and the proofs.

## Next

1. A limit on the number of processes that one may start, or shares that a program can hand on to those that it starts.
2. Done later on 2026-12-29: a way for the parent to learn that a child has ended (`claude/children.md`).
