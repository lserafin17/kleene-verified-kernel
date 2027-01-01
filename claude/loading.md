# Loading programs

Status: results marked **[Lean]** are checked in `src/Process.lean`, `src/Trap.lean` and `src/Entry.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The kernel is verified as Core MIR; for its translation to Clight and assembly see `claude/kernel-clight.md`.

Until 2026-12-25 executable pages were full of zeros, so no program could run except where unverified code put one. Now programs get into memory only through verified code, and the theorems say which program a process runs.

## Three ways in, all by copying

A page is either writable or executable, never both, and permissions never change. So code is always a **copy** that the kernel makes in a new page, which was never mapped before. Nothing has to be unmapped, and no remembered translation (TLB) can be wrong.

- **`boot(k, pc)`** gives the first process the **image**: 16 pages that are part of the kernel's structure, put there by the linker. They appear at `pc` and after it, for reading and executing. An image can contain other programs as data.
- **`launch(pc, y)`**, system call 0: a new process whose only page is a copy of the caller's page that contains `y`. It appears at the page of `pc`, and the process starts at `pc`. Before, this call made a process without memory.
- **`publish(va, y)`**, system call 4, new: the caller gets a new executable page at `va`, a copy of its own page that contains `y`. So a process can run what it has written, or what it received as messages.

With one page to start with, a process can load the rest itself: ask for memory, receive messages, publish them. The test programs do that.

| Answer | `launch` | `publish` |
|---|---|---|
| success | the number of the process, below 16 | 0 |
| too many processes / no frame left | 16 / 17 | - / 3 |
| `y` can't be read (or, for `publish`, 4: no such process) | 18 | 6 |
| no such address / mapped already | 18 / - | 1 / 2 |

## Results

About the running machine, for every state reached from the start, whatever programs have done:

- **`boot_runs`. [Lean]** After `boot` the first process runs at `pc`, and by the processor's own rules it finds the image from there on, not writable, **and nothing else**.
- **`first_program`. [Lean]** At any later time it still finds the image there.
- **`text_stays`. [Lean]** **Programs don't change.** What a process could fetch as an instruction at some address, it can always fetch there, the same word. That includes the process itself: it can't change its own code either.
- **`call_starts`. [Lean]** If `launch` succeeds, there was no such process before. Now there is one, it can run, its registers are zero but for the address and the flags, and its memory is exactly one page: the copy.
- **`call_publishes`. [Lean]** If `publish` answers 0, nothing was at `va` before. Now the copy is there, and every other address is as before.

The same for any history of system calls, without registers, in `Process.lean`: `system_launches`, `system_publishes`, `system_text`.

And as statements about the processor, instruction by instruction (`Entry.lean`):

- **`first_runs`. [Lean]** The start-up code's jump leads to the first program, and the page tables in CR3 lead to the image.
- **`same_program`, `first_stays`. [Lean]** Whenever later a program runs with the same page tables, every instruction that could be fetched is still the same.

All earlier theorems hold for the new kernel: it never fails and always answers, processes stay apart, nothing writable is executable.

**Since later on 2026-12-25 processes can end** (`claude/exit.md`), and then their numbers and page tables may belong to other programs. So `text_stays`, `first_program`, `system_text`, `same_program` and `first_stays` now have the condition that the program hasn't ended in between (`Stays`, `.quit q ∉ as`, `Lasts`). Before, "always" had no condition.

**`boot` can't run out of memory.** A new count (`used`, `Few` in `Paging.lean`) says that a call of `map` takes at most four frames. So `boot` takes at most 65 of 256, and the case in which it gives up is excluded for a start from zeros. [Lean]

## Statements and definitions that changed

- `call_starts` says that a new process has one page, where it used to say that it has none. It no longer needs `s.r 5 < 2^47` for the process to be able to run, because `launch` refuses other addresses.
- `Boots`, `Reached` (`Trap.lean`) and `Starts` (`Entry.lean`) ask that there is an image, and that 16 pages fit below 2^47 from `pc` on (`pc + 65536 ≤ 2^47` instead of `pc < 2^47`). So `boot_safe`, `boot_runs` and `first_runs` have stronger hypotheses, and the last two stronger conclusions.
- `Served` has the new meaning of service 0 and service 4. `Found` also says that the address is below 2^47, and `Mapped` that few frames were taken.
- In `Process.lean` a history can contain `Act.spawn`, the kernel making a process without memory. Without it no process could ever begin there, since `launch` needs a caller, and the theorems would be empty. An example shows that a process can begin.
- The other main theorems have their old text.

## Checks

- **Compiled Rust against Core MIR** (sets 9 and 10, extended): 1,504 inputs with 7,308 system calls, among them 433 of `launch` and 347 of `publish` with every possible answer, and 884 inputs with 10,171 calls of `trap` and 527 of `boot`. Programs now also fetch instructions. No differences; 195 and 45 inputs end in a panic, all from memory that violates the invariant.
- **In QEMU, without any unverified loader:** `boot` starts a program `init` from the image. It launches the others with a small loader each and sends them their code in messages of half a page; the loader publishes each page and jumps to it. 220 runs: 16,773 system calls, 23,219 interrupts by the timer, 1,525 errors, all as they should be. New: programs that write a function, publish it, call it, then change what they wrote and see that the copy stays; programs that launch a process from the middle of their own page; and one that tries to write to a page it has published.
- **Instruction by instruction:** the machine code around the kernel, unchanged, against QEMU with these programs: 16,607 trips and 963,761 states, no differences (`claude/entry.md`).
- **Altered programs:** one change each in the new functions, 60 in `Process.lean` and 60 in `Trap.lean`, chosen at random. The unchanged proofs reject 49 and 51. The other 20 change a check that never fails there or that a later one repeats, or swap the operands of a sum, so they meet the same specification. (`testing/mutate9.py`, `testing/mutate10.py`)

## Limits

- **Trusted:** that the linker puts zeros and the image into the kernel's structure (`Starts`), besides what `claude/entry.md` lists. That compiled `trap` and `boot` do what Core MIR says is only tested for rustc's code; for the code of the verified compiler it is proved (`claude/kernel-clight.md`).
- **Everybody may launch**, up to 16 processes at a time, and use up the frames. Nothing limits a process. Since later on 2026-12-25 a program can give back pages that it can write, but no pages of code (`claude/release.md`); those come back when it ends (`claude/exit.md`).
- A `launch` that fails for lack of frames (answer 17) used to lose the frames it had taken, at most five. Since later on 2026-12-25 it gives them back (`call_launch_fails`, `claude/exit.md`).
- **One page, or half a page at a time.** Large programs need many calls. There is no shared code: each process has its own copy.
- **The caller must know what it launches.** The kernel checks nothing about the program, and the child isn't told who started it.
- The theorems speak of whole words at the addresses that the processor translates. Caches for instructions aren't in the model. The kernel maps a page and fills it in one system call, without interruption, so the program can't run what was there before, and the way back to it goes through `iretq` and a change of CR3.
- The programs used for testing (`init`, the loader) are not verified. The isolation theorems don't need them to be.
