# Children: a program learns that a process it has started is over

Status: results marked **[Lean]** are checked in `src/Trap.lean`, `src/UserView.lean` and `src/asm/WholeTlb.lean` (Lean 4.38.0-rc2, no `sorry`, no `native_decide`, only Lean's three standard axioms). The last one depends on files under INRIA's non-commercial license. The kernel with this change has gone through the verified compiler. This was step 9(l) in the log, done on 2026-12-29.

Until now nobody was told that a process had ended (`claude/exit.md`). A program could start another one with system call 0, and then only guess. Since numbers are used again, asking "is there a process with this number?" wouldn't have helped: it may be somebody else's by now.

## System call 9

A program with 9 in rax gets the lowest number of a process that **it has started, that is over, and that it hasn't been told about**; and 16 if there is none. Each end is told once. Nothing else happens, and the kernel doesn't wait: who wants to wait asks again.

- Only the process that has started another one is told, and only as long as it lives itself. When it ends, nobody is told about its children any more.
- A program that gets a number from `launch` which it had before, and which it wasn't told about, knows from this alone that the earlier process is over. The kernel then forgets the old news, so the next one is about the new process.

## The code

The kernel's structure is the same as before, and so are its size and the machine code around it. The word `ready[q]`, which was 1 for a process that is there and 0 otherwise, has more bits now: bit 0 as before, bit c + 1 if `q` has started process `c` and that one isn't over, bit c + 17 if it is over and `q` hasn't been told. The scheduler asks only whether the word is 0.

    pub fn leave(k: &mut Kernel, c: usize)                    // c is over: in every word with bit c + 1 this bit goes to c + 17
    pub fn adopt(k: &mut Kernel, me: usize, c: usize)         // me has started c: sets bit c + 1, clears bit c + 17
    pub fn ended(k: &mut Kernel, me: usize) -> usize          // service 9: the lowest c with bit c + 17, which is cleared

`trap` calls `leave` before `quit`, `adopt` after `start`, and `ended` for service 9. The kernel has 46 functions.

## Results

About the running machine, for every state reached from the start, whatever programs have done. The kernel's words occur in none of these statements, only what has happened: `Starts p q c` is a step in which program `q` gets the number `c` from `launch`; `Told p q c` one in which service 9 answers `c`; and `Since p q c s s' e` says that from `s` to `s'` anything has happened, except that `q` has ended, has started another process with the number `c`, or was told about `c`. `e` says whether a process with the number `c` has ended in between.

- **`learns`. [Lean]** Program `q` has started `c`; then come any steps as in `Since`; then `q` asks. If the process has ended in between, the answer is `c` or a lower number of another one that is over. If not, the answer isn't `c`, and the process is still there, the same one.
- **`none_over`. [Lean]** If the answer is 16, every process that `q` has started, and wasn't told about, is still there, the same one.
- **`told_true`. [Lean]** If the answer is a number `c` below 16, then `q` has started a process with this number at some moment, that one has ended since, and `q` hadn't been told.
- **`told_once`. [Lean]** After it was told about `c`, `q` isn't told so again, unless it has started a new process with this number.
- **`call_asks`. [Lean]** The answer is at most 16; all other registers are as they were; every process is still there with its memory and its window; no frame is taken.

With the machine code of `user`:

- **`user_asks`** (`UserView.lean`), **`whole_asks`** (`asm/WholeTlb.lean`)**. [Lean]** A program has 9 in rax and executes `int 128`. When it runs again for the first time, it finds the answer in rax and everything else as it was, except in its window. The answer is the one that `trap` gave in a state of the running system in which this program was running with these registers, so the theorems above say what it means. The second is about the compiled kernel, on a processor that remembers translations.

**Not vacuous. [Lean]** An example in Part 6 of `Trap.lean`: the first program starts another one, that one gets its turn and ends at once, the first one runs again and asks, and the answer is a number below 16.

**How it is proved.** One lemma, `mark_step`, says how the two bits for `q` and `c` change in each step of the machine; `learns` and `told_once` follow the steps forwards, `told_true` carries for every set bit the story of how it was set. The code needed only an invariant about the size of the words and bit 0. Isolation, saved registers, shares of the memory, the console and fairness are proved for the new kernel by the same theorems as before.

## What changed

**No main theorem was removed or got another text**, but for these numbers: **the compiled kernel needs 496 bytes of stack, before 480; with optimizations 464, before 448** (`stack_is`, and all statements in `asm/Kernel*.lean` with these numbers). The frame of `trap` has grown.

What they are about has changed:

- **The code**: `trap`, and three new functions behind the others, so that the numbers of the others stay. In assembly the start function, the structure, `user`, `putc` and `getc` have the numbers 62 to 66.
- **`Handled`** (and with it `Trapped`): service 9 is a case of its own (before, it was an unknown service with the answer 99); a process that is started or ends is noted. `Kt.over` includes that. `KOk`, the invariant, has a new part, `word`.
- Auxiliary lemmas: `Handled.ready` says "0 or not 0" instead of "the same word"; `Handled.able`, `alive`, `low`, `flags` have a new hypothesis; `Inv.served` excludes service 9 as well as 6; in `UserCode.lean` `reached_marks` says `< 2 ^ 33` instead of `≤ 1`, and `Handled.ready_le` is gone.

## Checks

- **A build from empty folders** of the kernel's modules in all three packages (81, 576 and 1,014 jobs, with CompCert4Lean, which was built before; `lakefile.toml` files cut down to 77 modules; copies identical by hash), and an axiom audit: 954 `#print axioms`, standard axioms only. The 46 functions in the Lean files are what the translator makes of `tests10.rs`.
- **Compiled Rust against Core MIR, C, and assembly with optimizations off and on:** set 10, now 1,744 inputs. No differences; 102 panics, all from memory that violates the invariant. New: 180 histories in which programs start others, end in different ways and ask again and again, and 150 with any words in `ready`.
- **In QEMU,** with a new scenario `parent`: up to two programs start 100 processes from their own pages, several at a time, which end by system call 6, by an error or at a bad address, some at once, some after a while, some after starting another process themselves. Each parent keeps its own list, and is told about each of its own once and about no others. 320 runs with the verified compiler's kernel (131,864 system calls, 124,964 interrupts by the timer, 4,620 errors, 10,977 processes that ended), 80 without its optimizations, 320 with rustc's. All as they should be.
- **Kernels with a mistake,** 24 of them (no `leave`, no `adopt`, old news stay, told twice, all news cleared, one bit too low, one process forgotten, and so on): all noticed by set 10, the one that forgets process 15 only after inputs for that were added. Two harmless changes of the order make no difference. Three were tried in QEMU, and noticed.
- **Altered versions** of the translated functions: 48 of `leave`, `adopt` and `ended`, 22 of `trap`, chosen at random. The proofs reject 33 and 15; the other 22 loosen or tighten a bounds or overflow check at a value that doesn't occur. (`testing/mutate10.py`; it was stopped before the end, because each change takes a minute now.)
- **Altered statements:** 16 changes of the new theorems and definitions (`< c` for `≤ c`, `Since` without one of its conditions, 15 for 16, and so on). All rejected, five of them only because a proof term no longer fits.
- **Altered assembly:** 60 changes of one instruction, 45 noticed. Of the others, 14 loosen or tighten a bounds or overflow check, and one uses a register that is 0 already.
- **Stack:** in single steps at most 352 bytes were in use, with optimizations 336 (four histories of 60 calls each; longer tests of the kernel before had reached 432 and 416).

## Limits

- **Nobody waits in this call.** A program that waits for a child asks again and again. Since 2026-12-30 it can sleep in between, with system call 10 (`claude/sleep.md`).
- **It isn't told why** the process has ended, and there is no exit code. Nobody can end another process.
- **"Soon" isn't proved.** If several are over, the lowest number comes first; that all are told after at most 16 questions is plain from `learns` and `told_once` as long as none is started in between, but it isn't written out as a theorem.
- `whole_asks` speaks about one call. A theorem for the machine that has the `launch`, the end of the child and the question in one statement would have to carry `Since` along `Along`; the pieces are there (`Along.arrives`).
- **A new flow of information, on purpose:** a parent learns the moment, up to its own questions, at which its child ends.
- A program can still take all 16 numbers (`claude/shares.md`).

## Next

1. Done on 2026-12-30 for children and messages: programs that sleep (`claude/sleep.md`). Bits 33 and 34 of the word are in use for that; the words are below 2^35 now, and the functions have the numbers given there. Open: sleeping until a character is there.
2. An exit code: one more word for each pair, or one for each process, which is kept until the parent has asked.
