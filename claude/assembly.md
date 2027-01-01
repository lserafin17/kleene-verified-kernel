# Clight to x86-64 assembly

Status: results marked **[Lean]** are checked in `src/asm/` and `src/clight/ClightMain.lean` (Lean 4.38.0-rc2, no `sorry`). The compiler and its proof are CompCert4Lean's, commit 0dff26a.

**License.** `src/asm/` depends on files under INRIA's non-commercial license, by the user's decision of 2026-12-24. Nothing outside `src/asm/` does.

## The axiom audit

`#print axioms` on the end theorems, which go through every pass from Clight to assembly, lists only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`. So there is no hidden gap on the path we use, even though CompCert4Lean's README still calls its proofs work in progress. The audit doesn't show that its definitions, such as the meaning of x86-64 instructions, are right. The tests below check that in part.

## Theorems

For a whole program: a verified module whose `main` takes no arguments and returns an `i32`.

1. **`main_behaves`. [Lean]** At the Clight level, the program ends without events, with an exit code that satisfies `main`'s postcondition, or runs forever silently. It is never undefined.
2. **`main_terminates`. [Lean]** If Core MIR reaches the end of `main` with result r, then ending with exit code r is the only behaviour.
3. **`asm_behaves`, `asm_terminates`. [Lean]** The same two statements about the assembly program. They hold for every choice of the compiler's heuristics (register allocation and so on), because those are checked and not trusted.

4. **`asm_boot_behaves`, `asm_boot_terminates`. [Lean]** The same for a kernel whose entry function receives a static array of zeros from a small start function (`ClightBoot.lean`). See `claude/bits-and-arrays.md`, also for the second end-to-end result, a page-frame allocator.
5. **`asm_static_behaves`, `asm_static_terminates`. [Lean]** The same for a static structure. The third end-to-end result is a kernel structure with a page table; see `claude/structs.md`. The fourth puts it behind system calls that never panic; see `claude/enums.md`.

6. **`asm_opt_behaves`, `asm_opt_same`. [Lean]** The same for modules optimized before the translation, and: optimizing changes no behaviour. In `OptAsm.lean`; see `claude/optimization.md`.
7. **`asm_free_behaves`, `asm_free_static_behaves`. [Lean]** The same for verified modules compiled without the run-time checks that can't fail. In `CheckAsm.lean`; see `claude/optimization.md`.

8. **`kernel_asm`, `kernel_asm_always`. [Lean]** The kernel with processes, system calls, interrupts and a scheduler, which runs for ever and calls the programs in user mode as an external function. The first theorem here about a program with events. In `KernelAsm.lean`; see `claude/kernel-clight.md`.
9. **`whole_never_fails`, `whole_history`, `whole_reached`. [Lean]** That assembly program together with the machine code that it calls and the programs in user mode, as one machine. In `WholeAsm.lean`; see `claude/user-code.md`.

10. **`asm_io_behaves`, `asm_io_verified`, `asm_static_io_behaves`. [Lean]** Since 2026-12-28: programs that read and write through external functions. Every behaviour of the assembly has the events of an execution of the module, also when it runs for ever. Applied to an echo server, a filter and a line editor. In `IOAsm.lean`; see `claude/external-calls.md`.

11. **`gcd_runs`, `syscalls_runs`, `kernel_runs`, `machine_starts` and others. [Lean]** Since 2026-12-28: for given programs, the running kernel among them, "if compilation succeeds" is proved and gone. In `Runs.lean` and `KernelRuns.lean`; see `claude/succeeds.md`.

12. **`bounded_iff`, `never_exceeds`, `kernel_small`. [Lean]** Since 2026-12-28: with a computed number of bytes of stack a compiled program without recursion does exactly what it does with an unlimited stack. The running kernel needs at most 480 bytes, optimized 448. In `StackBound.lean` and `KernelStack.lean`; see `claude/stack.md`. And **`floor`** (`StackFloor.lean`): no program gives back more stack than it took; **`small_never_fails`** (`KernelWholeStack.lean`): the machine of number 9 with all of this on one stack of that size.

13. **`flat_iff`, `kernel_flat`. [Lean]** Since 2026-12-29: with all frames in one block of memory, where making and removing a frame only moves rsp, a compiled program does exactly what it does in CompCert's semantics, where every frame is a block of its own. For the running kernel with 480 bytes, optimized 448. In `FlatStack.lean` and `KernelFlat.lean`; see `claude/stack.md`.

The chain is now closed: Kleene algebra → Core MIR → optimized Core MIR (optional) → Clight → x86-64 assembly.

## The first end-to-end result

    pub fn gcd(a: u32, b: u32) -> u32 { let mut x = a; let mut y = b; while y != 0 { let t = x % y; x = y; y = t; } x }
    pub fn main() -> i32 { gcd(A, B) as i32 }

**`gcd_asm`, `gcd_asm_runs`. [Lean]** For all 32-bit A and B, starting from the MIR that rustc 1.97.0 emits: if compilation succeeds, the assembly program always ends, with exit code gcd(A, B) taken as an `i32`, and has no other effect. The proof combines the logic's result with a separate termination proof (`main_ends`, using `Terminate.lean`). `gcd_asm_partial` is what the logic gives alone: the same exit code, or running forever.

## What had to change

CompCert's back end refuses a program that doesn't declare fifteen run-time helper functions for 64-bit integers. CompCert's C front end adds them, so now `progE` does too, and `linked` was proved again. No statement of an earlier theorem changed. This came to light only by running the compiler: the theorem alone was true, but its assumption that compilation succeeds could not be met.

## Testing

- (First version; the numbers with arrays and bit operations are in `claude/bits-and-arrays.md`.) CompCert4Lean compiled all three test modules (32 functions) in under a second each. The printed assembly was assembled with gcc and compared with compiled Rust on 52,591 inputs, 5,547 of them panicking, with the compiler's optimizations off and on. No differences.
- 35 altered versions of the assembly: 31 noticed. The other four changes make no difference to behaviour, for example comparing n − 1 < n or n − 1 ≤ n.
- The program of `gcd_asm` with A = 1071 and B = 462 was built and run: exit code 21.

## Limits

- **"Compilation succeeds" is an assumption of the general theorems.** For a given program it can be proved, by letting Lean's kernel run the compiler (`claude/succeeds.md`; an earlier version of this document said wrongly that this is impossible). That is done for `gcd` with two given numbers, the allocator, the kernel structure, the kernel with system calls and the running kernel, and not yet for the others.
- **Whole programs only**, with a `main` without arguments or an entry function that takes one static structure or array, with input and output through external functions on integers and Booleans; or the kernel of `KernelMain.lean`, with one external function of its own kind. A theorem about single functions called from other assembly would need a compositional version of CompCert. The way around it for a kernel is to make user mode the external function. `WholeAsm.lean` shows how a proof about that function's machine code is joined with CompCert's theorem.
- **The stack is unlimited** in the assembly semantics too, as in CompCert. Since 2026-12-28 there is a second semantics with a bounded stack, and a proof that it makes no difference for programs that pass a computed check (`claude/stack.md`). That is done for the kernel structure, the kernel with system calls and the running kernel, not yet for the other programs.
- A panic loops forever in the proved version. In the tests it calls the test harness instead.
- Trusted: rustc's front end, `mir2lean.py`, the printer of `AsmPrint.lean` with its expansion of stack-frame instructions, the assembler and linker, the model of x86-64, and Lean's kernel. For a kernel, add the boot code.
- The language limits of `claude/clight.md` still hold: no slices, and enums with fields only by value.
