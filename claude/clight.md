# Core MIR to Clight

Status: results marked **[Lean]** are checked in `src/clight/` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). Clight, its semantics and the memory model are CompCert's, as ported in CompCert4Lean, commit 0dff26a of 22 Dec 2026.

## CompCert4Lean: what was found

- The code is public: github.com/fanlong/compcert4lean. An earlier version of the roadmap said that it couldn't be opened.
- **The license is per file.** Clight, its semantics, memory, global environments and small-step semantics are LGPL-2.1-or-later, as in CompCert. The passes from Clight down to assembly are under INRIA's non-commercial license. This step uses only the first group, plus MIT and Apache-2.0 files.
- It proves a backward simulation from exactly our target, `Clight.semantics2`, to x86-64 assembly: `transf_clight2_program_correct` in `Driver/ClightCompiler.lean`. Its README still calls the proof work in progress, while the paper says that all obligations are discharged. An axiom audit on 2026-12-24 found only Lean's three standard axioms on the path we use; see `claude/assembly.md`.

## The translation

- A local becomes a C temporary of its own type. None has its address taken, so functions allocate no memory. Rust locals that need an address are put into static memory by `mir2lean.py`, before this translation (`claude/locals.md`). (Since the addition of enums, a function that calls one returning an enum has a buffer on its stack for the result; see `claude/enums.md`.)
- Integers are widened to 64 bits, computed, and cast back. One proof then covers all eight integer types.
- Checked arithmetic becomes two temporaries, value and overflow flag. The flag formulas avoid anything undefined in C, for example (b < 0) ≠ (a+b < a) for addition.
- Blocks become labels and jumps become `goto`.
- **A panic runs a statement chosen by the user** of the translation, here an endless loop (`halt`), as in a kernel's panic handler. The simulation holds for any statement without labels.
- Core MIR lets a function return without setting its return value; Clight doesn't. A dataflow check rules this out.
- The translation returns nothing at all for a function outside its subset.

## Theorems

1. **`sim`. [Lean]** Every Core MIR step that isn't undefined behavior is matched by one or more silent Clight steps, calls, returns and recursion included. Memory outside the module's cells is unchanged.
2. **`linked`. [Lean]** In the Clight program made of the translated functions, every function is found under its name. The other theorems assume only this property, so they also hold inside a larger program.
3. **`clight_outcome`. [Lean]** Take a function verified with the Kleene-algebra logic and call its translation from any Clight context that meets the precondition. It returns with the postcondition, or panics where the specification allows it, or runs forever. The code is deterministic, so nothing else can happen.
4. **`clight_safe`. [Lean]** No execution gets stuck: every reachable state can step, or is a return with the postcondition.

5. **`main_behaves`, `main_terminates`. [Lean]** Whole programs with a `main`, in `ClightMain.lean`. They connect to the compiler; see `claude/assembly.md`.
6. **`main_exact`. [Lean]** The same without any specification, for a `main` that has no undefined behaviour: exit code r if `main` returns r, and otherwise the program runs forever. In `OptClight.lean`; see `claude/optimization.md`.

7. **`kernel_behaves`. [Lean]** The whole kernel of `claude/traps.md` as a program that never ends, with the programs in user mode as an external function. In `KernelMain.lean`; see `claude/kernel-clight.md`.

8. **`io_behaves`, `static_io_behaves`. [Lean]** Since 2026-12-28: programs whose functions call external ones, with matching events. No specification is needed. In `IOSim.lean` and `IOBoot.lean`; see `claude/external-calls.md`.

Theorems 3 to 5 also exist in versions ending in `_of`, which start from what the module does in one call (`Does`) instead of verification conditions. That is how modules optimized before the translation are covered.

The chain is now: Kleene algebra → Core MIR → every Clight execution, and from there to assembly.

## End-to-end examples

From the MIR that rustc 1.97.0 emits, about every Clight execution. **[Lean]**

- `gcd`: in any memory, the only possible result is the greatest common divisor, with all of memory unchanged. It never panics.
- `sort2`: for two 64-bit cells that don't overlap, anywhere in memory, they hold the two values in order on return, and no other byte has changed.

All twelve functions of that module translate, and the general theorems apply to each. Only these two have their result written out at the Clight level.

## Testing

The translated code was printed as C, compiled with gcc (at -O0 and -O2) and compared with compiled Rust: all three test modules (32 functions, some of them repeated between modules), 52,591 inputs, 5,547 of them panicking. No differences. The printer and gcc are outside the proofs; this tests that the MIR translator, the types and the model fit together.

## Limits

- **External calls take and return integers and Booleans only**, no pointers, and they don't change memory (`claude/external-calls.md`). Theorems 1 to 7 are about modules without them. The kernel's external function, `user` in `KernelMain.lean`, is called from a start function written directly in Clight; both kinds in one program haven't been joined yet.
- **No comparison of pointers**, no overflow check for signed 64-bit multiplication, and none of what Core MIR lacks, such as slices. Arrays, shifts, bit operations, structures behind a pointer and enums by value were added on 2026-12-24; see `claude/bits-and-arrays.md`, `claude/structs.md` and `claude/enums.md`.
- Memory cells have to exist beforehand: no allocation, and the only static memory is one structure or array that a start function passes in: of zeros in `ClightBoot.lean`, with initial contents in `KernelMain.lean`. Each cell has one fixed type.
- These theorems don't show that a function returns; `call_runs` in `TrapClight.lean` does, from a run in Core MIR, for example one from `Total.lean`. The stack is unlimited. CompCert's theorem doesn't cover stack overflow either.
- Local types come from `mir2lean.py`, which is trusted. A wrong type makes the translation refuse or changes what the final theorem says; it can't make a proof wrong.
- The step to assembly covers only complete programs with a `main`; see `claude/assembly.md`.
