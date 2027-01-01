# Processes: memory and messages, for any history

Status: results marked **[Lean]** are checked in `src/Process.lean` and `src/Total.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). This is about Core MIR; the code is not translated to Clight or assembly yet (see Limits).

`claude/paging.md` proved what programs can do with page tables that the kernel builds. There a caller named an address space by a frame number, which the kernel had to trust. Here the kernel has a table of processes, and everything in the registers of a system call is untrusted. The theorems are about **the running system**: any number of writes and system calls, by any processes, in any order.

## The kernel

    pub struct Sys { phys: Phys, root: [usize; 16], buf: [usize; 16], len: [usize; 16] }
    pub fn syscall(s: &mut Sys, me: usize, nr: usize, x: usize, y: usize, z: usize) -> usize

(Since 2026-12-25 services 0 and 4 bring programs into memory; see `claude/loading.md`. The kernel's own function `spawn` still makes a process without memory. Service 5 gives a page back; see `claude/release.md`. A process can end; see `claude/exit.md`. For that the kernel has the function `quit(s, me)`. Number 6 isn't a service of `syscall`: `trap` handles it before.)

| `nr` | Service | Effect |
|---|---|---|
| 0 | `launch(x, y)` | a new process, with a copy of the caller's page at `y` as its only page, at `x` |
| 1 | `mmap(x, y)` | a new page full of zeros at `x`, writable or executable |
| 2 | `recv(x, y)` | opens a window: at most `y` ≤ 512 words may be put at `x` |
| 3 | `send(x, y, z)` | copies `z` words at `y` into the window of process `x`, and closes it |
| 4 | `publish(x, y)` | a new executable page at `x`, a copy of the caller's page at `y` |
| 5 | `release(x)` | the page at `x`, if the caller can write there, is gone, and its frame is free |

`send` copies word by word. For each word `find` walks the page tables in software, once for the sender and once for the receiver, with the permission needed. A process whose window is closed can't be written to by anybody else. `root` holds the frame plus 1, so memory full of zeros is a valid start.

## Results

`Reached p X H0 s` says that state `s` is reached from memory full of zeros by any history. `view p s q va` is what process `q` finds at `va` by the processor's own rules, with CR3 from the kernel's table. The kernel's invariant occurs in none of these statements.

- **`system_safe`. [Lean]** After any history, a system call with anything in the registers does nothing undefined and never panics.
- **`system_answers`. [Lean]** And it always ends, with an answer.
- **`system_isolated`. [Lean]** Let the other processes write and call the kernel as often as they like. Process `q` still exists and finds every word as it was, or a fault where there was one, except in the window that it opened itself.
- **`system_delivers`. [Lean]** If `send` answers 0, the receiver's window was large enough, and it contains what the sender had.
- **`system_maps`. [Lean]** If `mmap` answers 0, the address faulted before and now reads 0.
- **`system_launches`, `system_publishes`. [Lean]** (2026-12-25) What the services 0 and 4 leave in memory, exactly.
- **`system_releases`, `system_release_answers`, `system_undone`. [Lean]** (2026-12-25) What service 5 does and when it succeeds; `mmap` and then `release` leave everything as the process found it before.
- **`system_text`. [Lean]** (2026-12-25) What a process could fetch as an instruction never changes, whoever does what, itself included, as long as the process doesn't end (`.quit q ∉ as`; that condition is new since processes can end).
- **`system_all_free`. [Lean]** (2026-12-25) No memory is ever lost: whenever no process is there, all 256 frames are free.
- **`system_disjoint`. [Lean]** Two processes never reach the same frame, and no frame that somebody can write can be executed by anybody.
- **`system_kernel`. [Lean]** (2026-12-25) In the address space of every process the kernel finds itself at -2 GB, and the process finds nothing there (see `claude/paging.md`).
- **`system_confined`. [Lean]** Physical memory outside of the 256 frames, and the kernel's other data, never change.

Below them, `Sys.syscall` gives the exact answer of each service (`Served`), and `Found` says that the software walk agrees with the processor's: `find` returns a place exactly when the program could make this access itself, for addresses below 2^47. So the kernel can't be tricked into reading or writing for a process what that process couldn't.

**Not vacuous. [Lean]** The start is possible, the kernel can make a first process there (`Act.spawn`, since `launch` needs a caller), every call ends, and `system_delivers`, `system_maps`, `system_launches` and `system_publishes` say what changes. An example copies a word into another address space, whose view then differs: so the exception for the window in `system_isolated` is needed, and a kernel that didn't look at the window would break isolation. A second example shows a copy refused because the receiver's page isn't writable.

## Total correctness

`Total.lean` is general. Until now `Auto.lean` proved only that a call does nothing wrong; it could run forever. Two additions suffice for modules without recursion:

- each annotated loop has a number that is smaller each time around,
- each function has a rank, and calls only functions of smaller rank.

**`total_sound`. [Lean]** Then no execution of a call runs forever, in any larger memory and whatever the environment answers to external calls, and some execution ends as specified. The proof works directly on the steps of the semantics, not in the algebra. `body_below` makes the usual proof about a loop and the one about its number the same proof: the annotation just gets `∧ number < n`. `spin`, a module that meets the obligations of `Auto.lean` and runs forever, shows that the additions are needed.

For the kernel (`prog_total`) this took two lines in the loops proved here, and a second proof for the two loops of the reused library, `alloc` and `clear`.

## Reuse

The verified module of `Paging.lean` is used as it is, through `AVC.entry_into` of `Link.lean`. No earlier Lean file changed. `call_frames` calls a function that knows only the frames while the tables of processes stay as they are.

## Checks

- (Repeated later on 2026-12-25 with `release`, see `claude/release.md`.)
- **Compiled Rust against Core MIR** (repeated on 2026-12-25 with the services 0 and 4): 1,504 inputs with 7,308 system calls, 6,918 reads, writes and fetches by processes, and 295 calls of `find`: histories with more processes requested than there is room for, memory running out, messages across page boundaries, bad addresses, and arbitrary memory. 195 inputs end in a panic, all from memory that violates the invariant. No differences, in answers or memory. `Tests9.lean` runs the very program that is verified, and the processes' own accesses follow the hardware model there and the kernel's `find` in Rust, so `find` is tested against the model too.
- **Altered programs:** 58 with one change each, chosen at random out of 309. The unchanged proofs rejected 48. Of the other 10, nine loosen an overflow or bounds check that never fails there, and one swaps the operands of a sum. (`testing/mutate9.py`)

## Limits

- **The kernel described here believes `me`**, the number of the calling process. Since 2026-12-25 `Trap.lean` removes this limit: registers, a scheduler, and a kernel that knows who was running. See `claude/traps.md`.
- **Only memory is isolated.** Answers tell something about others: how many processes there are, whether frames are left, whether a window is open. Timing isn't in the model.
- **Anybody may send to an open window**, and a message that fails half way closes it with some words written. The receiver isn't told who sent.
- Until 2026-12-25 new processes couldn't run anything useful, because executable pages were full of zeros. See `claude/loading.md`. Pages from `mmap` that aren't writable still are.
- **Only pages that a program can write are given back** while it runs, by the program itself. Pages of code and tables come back when it ends. Nothing limits what a process may take while it runs. See `claude/release.md` and `claude/exit.md`.
- No bound on the time of a system call is proved, only that it ends.
- Whole aligned words only, as in `claude/paging.md`. Between two actions of processes a system call runs as a whole: no interrupts, one processor.
- **Down to assembly:** done since 2026-12-25, as part of the kernel of `Trap.lean` (`claude/kernel-clight.md`).
