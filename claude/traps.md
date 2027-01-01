# Entering and leaving the kernel: registers, scheduler, interrupts

Status: results marked **[Lean]** are checked in `src/Trap.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). This is about Core MIR; since 2026-12-25 the results also hold of the assembly that a verified compiler makes, see `claude/kernel-clight.md`. The two pieces of machine code around it were assumed here; since 2026-12-25 they are written and proved, see `claude/entry.md`.

In `claude/processes.md` the kernel had to be told which process was calling. Here it knows. The state of the machine now includes the registers and CR3, and **a program is whatever runs while CR3 names its page tables**. Programs may do anything a processor lets them do in user mode.

## The kernel

    pub struct Kernel { sys: Sys, cur: usize, ready: [usize; 16], frame: [usize; 18], regs: [usize; 288], held: [usize; 16], image: [u64; 8192] }
    pub fn trap(k: &mut Kernel, why: usize) -> usize
    pub fn boot(k: &mut Kernel, pc: usize) -> usize

On every interrupt the 18 registers (the 16 general ones, rip, rflags) are stored into `frame`, and `trap` is called. It

1. copies `frame` into the interrupted process's part of `regs`,
2. handles the interrupt: a system call (`why` = 0), the timer (1), the serial port (3, since the evening of 2026-12-30), or anything else, which ends the program, as system call 6 does; then all its memory is given back and its number is free again (`claude/exit.md`, since 2026-12-25),
3. picks the next process that can run and doesn't sleep, round robin,
4. copies its registers into `frame`, and answers what belongs in CR3, or 0 if nobody can run.

Since 2026-12-27 a system call goes through `serve`, which refuses a page to a process if that would endanger the share of the memory that every other one is guaranteed, and counts the frames of each process in `held` (`claude/shares.md`).

Since the evening of 2026-12-29 the words in `ready` also note which processes a process has started and which of them are over, and system call 9 tells a program about them (`claude/children.md`). A word is still 0 exactly if there is no such process. Since 2026-12-30 two more bits say whether a process sleeps, which it asks for with system call 10, and whether something has happened meanwhile (`claude/sleep.md`).

**The reason 3** is new since the evening of 2026-12-30. The serial port interrupts when a character has come in. For the program that was interrupted this is like the timer: it goes on later as if nothing had been. But `trap` also calls `wake(k, 0, 16)`: everybody who sleeps can run again, and the others get a note. So a program can sleep until something is typed. The kernel doesn't look at the port here and doesn't say who gets the character; whoever wakes has to ask with system call 8.

Since 2026-12-28 there is a function `console` too, which the main loop calls before `trap`: it says what character the interrupted program asks to be written, with system call 7 (`claude/console.md`), or that it asks for one, with system call 8. In the second case the main loop puts an answer from outside into `frame[5]`, the program's rdi, with the function `hear` (`claude/input.md`).

A system call takes its number from rax and its arguments from rdi, rsi and rdx, and leaves the answer in rax. The services are those of `claude/processes.md`. Service 0, `launch`, takes the address where the new process starts and the page that becomes its program. `boot` gives the first process the image (`claude/loading.md`).

## The model of the machine

`Mach` is the memory, the 18 registers and CR3. A step (`Step`) is one of these:

- the running program changes its registers in any way,
- it writes a word anywhere its page tables allow,
- it is interrupted: the registers are stored, **the compiled code of `trap` runs as a whole**, and CR3 and the registers are loaded.

Nothing in the model tells the kernel who is running. `Reached` says that a state is reached from memory full of zeros, but for the image, through `boot` and any steps. Since 2026-12-25 it asks for room for the 16 pages of the image: `pc + 65536 ≤ 2^47`.

## Results

The kernel's invariant occurs in none of these statements. `reg p s q i` is register `i` of process `q`: the processor's if `q` is running, else the one the kernel keeps.

- **`trap_safe`, `trap_ends`. [Lean]** Whatever the reason and the registers, `trap` does nothing undefined, never panics, and always ends. `boot_safe`, `boot_runs`: the same for `boot`, and afterwards a process is running.
- **`kernel_knows`. [Lean]** Unless the processor has halted, CR3 names the page tables of exactly one process, and `cur` is its number. So no program can act as another one.
- **`undisturbed`. [Lean]** Let time pass in which process `q` does nothing itself, with any number of switches and whatever the others do. Then all its registers are as they were, and so is every word it finds in memory, except in the window it has opened for a message. An interrupt by a device, the timer or the serial port (`Beat`), isn't something that `q` does itself. `resumes` says it for one program: interrupted by a device, it later goes on with the same registers. (Until the evening of 2026-12-30 both allowed only the timer; so they say more now.)
- **`call_returns`. [Lean]** A system call, except number 6, which ends the program, changes only rax of the caller's registers. `call_maps`, `call_delivers`, `call_starts`: if the program finds 0 in rax, its new page works, or its message has arrived; if it finds the number of a new process, that one is there, with a copy of the caller's page as its only memory and nothing in its registers but the start address and the flags. `call_publishes`: if it finds 0, the copy can be executed. `call_releases`: if it finds 0, the page is gone and its frame is free (`claude/release.md`).
- **`undisturbed_faults`. [Lean]** (2026-12-25) While `q` does nothing itself, nobody gives it a page or takes one from it: an address faults afterwards exactly if it did before, also in the window.
- **`text_stays`, `first_program`. [Lean]** (2026-12-25) Programs don't change as long as they don't end (`Stays`), and until then the first one is the image. See `claude/loading.md`.
- **`fault_stops`. [Lean]** A program that did something wrong, or asked for its end, never runs again. If its number runs later, that is a process launched since.
- **`quits`, `ends_itself`, `all_free`, `live_able`, `halts_empty`. [Lean]** (2026-12-25) What the end of a program does: its frames are free, nobody else notices, and no memory is ever lost. See `claude/exit.md`.
- **`never_starved`, `launch_works`, `room`. [Lean]** (2026-12-27, exact since 2026-12-29) Whatever the others do, a process gets the page that it asks for if it has no more than 12 frames with it, tables included, and starting a process never fails for want of memory. See `claude/shares.md`.
- **`call_writes`, `console_ends`, `prints_asked`. [Lean]** (2026-12-28) A character is written exactly when a program asks for it, once, and nothing else happens. See `claude/console.md`.
- **`call_reads`, `hear_ends`, `talk_asked`. [Lean]** (2026-12-28) Whatever the answer from outside is, the program that asked finds it in rdi, and nothing else happens. See `claude/input.md`.
- **`learns`, `none_over`, `told_true`, `told_once`, `call_asks`. [Lean]** (2026-12-29) A program that asks with system call 9 is told which of the processes that it has started are over, each once, and only what is true. See `claude/children.md`.
- **`turn`. [Lean]** A process that is awake gets its turn before 16 more interrupts have happened. (Until 2026-12-30 every process was.) **`halts_idle`:** the processor halts only when nobody is there.
- **`wakes`, `no_lost_wakeup`, `sleeps_itself`, `asleep_since`, `watched` and others. [Lean]** (2026-12-30) A program can sleep until a message has used its window, a process is over, or the serial port has interrupted; no wake-up is lost, nobody sleeps without a reason, and never do all sleep. See `claude/sleep.md`.
- **`typed_wakes`. [Lean]** (2026-12-30, evening) After an interrupt by the serial port every process that is there can run. With `turn`: each gets its turn before 16 more interrupts have happened.
- **`returns_low`. [Lean]** When `trap` lets a program go on, it is at an address in the lower half. See below.
- **`machine_confined`, `machine_disjoint`. [Lean]** As in `claude/processes.md`: nothing outside the kernel's frames changes, no memory is shared, nothing writable is executable.
- **`kernel_mapped`. [Lean]** (2026-12-25) With the page tables that are in use, and with those of every other process, the kernel reaches the first gigabyte of the physical memory at -2 GB; and no process finds anything there. It asks that the start-up code has written the kernel's own tables (`KTab`, see `claude/paging.md`).

`Trapped` is the exact specification of `trap`, from which these follow. A scheduler that always goes on with the same program would meet all of them but `turn` (example in Part 6).

## The address where a program goes on

`iretq`, the instruction that returns to user mode, faults if the address isn't canonical, and it does so in the kernel. The documentation of the Fuchsia kernel describes the problem for `sysret` and `iretq` ([sysret problem](https://fuchsia.googlesource.com/fuchsia/+show/a8b1df8/docs/concepts/kernel/sysret_problem.md)). The first version of `trap` here had this hole: a program could give any address to a new process. The proofs didn't notice, because the model had no such fault. Now `trap` ends a program at an address of 2^47 or more, and `launch` refuses to start one there. No program loses anything, since `map` gives no pages there. This is why `undisturbed` and the theorems about calls ask for `s.r 16 < 2 ^ 47`.

The lesson: what the machine code needs has to be written down as theorems about `trap`. `returns_low` is the first; `claude/entry.md` has the others.

## Proofs

The verified module of `Process.lean` is used as it is (`AVC.entry_into`), and so is the proof that it ends. No earlier Lean file changed. Four loops needed an annotation of one line each. Functions that touch only registers are verified for that part of memory alone (`call_ext`), and system calls for the rest (`call_sys`).

## Checks

- (Repeated later on 2026-12-25 with `release` and with 120 new histories in which most calls succeed, see `claude/release.md`.)
- **Compiled Rust against Core MIR** (repeated on 2026-12-25 with images, `launch` and `publish`): 884 inputs with 10,171 calls of `trap` and 527 of `boot`: histories in which programs change registers, read, write, call the kernel, are interrupted and fail; more processes than there is room for; memory running out; and arbitrary memory. 45 end in a panic, all from memory that violates the invariant. No differences in CR3, registers or memory. `Tests10.lean` runs the very program that is verified, stores and loads the registers as `Step.trap` says, and lets programs access memory by the hardware model.
- **Altered programs, first version:** 120 with one change each, chosen at random out of 186. The unchanged proofs rejected 88. Of the other 32, 29 change a bound or a check that never fails, and three change what `trap` does when nobody is running, where it isn't called. (`testing/mutate10.py`)

## Limits

- **The two pieces of machine code** (`Step.trap`) are assumed in `Trap.lean`, and proved in `Entry.lean` (`claude/entry.md`), with the kernel's own stack, the right reason, and the table of interrupts.
- The kernel is mapped while programs run (`kernel_mapped`), but `trap` as a whole is one step here. That it finds its memory all the way through is in `Entry.lean`, which gives CR3 the kernel's own top table first.
- **Only 18 registers.** Floating-point and vector registers aren't saved, so they would leak between programs. Programs must not have them (CR4 and CR0 can forbid them). Segment bases aren't in the model either.
- **An interrupt never happens inside the kernel**, and there is one processor. The timer is assumed to come: `turn` counts interrupts, not time. That the serial port interrupts when a character has come in is assumed too: the model allows its interrupt at any moment and promises none.
- How programs get into memory: `claude/loading.md` (since 2026-12-25).
- Processes end since 2026-12-25, but only by their own doing. Since 2026-12-29 the program that has started one can ask whether it is over, but not why (`claude/children.md`). Numbers are used again. See the limits in `claude/exit.md`.
- Since 2026-12-30 a program can sleep until there is a message, the end of a process, or input (`claude/sleep.md`). It isn't told which of them it was. An interrupt by the serial port wakes everybody, and only one of them gets the character. The last program that is awake can't sleep, so it still has to ask again and again.
- What answers reveal (frames left, open windows, number of processes) isn't covered, nor is timing. `turn` doesn't say how long a turn is: if the kernel's own work takes longer than the timer's interval, a program may get hardly one instruction per turn. That happened in a test on 2026-12-27 (`claude/shares.md`).
- **Down to assembly:** done on 2026-12-25 for the kernel as one closed program, with user mode as an external function (`claude/kernel-clight.md`), whose machine code is proved as well (`claude/user-code.md`).
