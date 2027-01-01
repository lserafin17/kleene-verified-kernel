# Function calls in Core MIR

Status: results marked **[Lean]** are checked in `src/Calls.lean` and `src/CallExamples.lean` (Lean 4.24.0, no `sorry`). This extends `claude/core-mir.md`; the statements, terminators and single-function theorems there are unchanged.

## Semantics

- A **module** is a list of named functions. A MIR `call` runs the named function if the module contains it. Otherwise it is an external call and produces an event, as before.
- A running program has an explicit **call stack**. Each frame records the caller, its locals, where the result goes and where to continue.
- On entry `_1, _2, …` hold the arguments and every other local is uninitialized. Any value can be passed, pointers included.
- A wrong number of arguments, or an uninitialized argument, is undefined behavior.

A running program is never silently stuck. **[Lean]**

## In the algebra

- Locals are the algebraic variables. The current function, label, call stack and event history form a control component that ∗ doesn't touch.
- A module means (Σ_{f,l} [at f, l]·block)\*, over all blocks of all functions. A call is a jump that pushes a frame, and recursion needs no fixed-point operator.
- **Adequacy. [Lean]** Every finite execution, stopped at any point, also inside a callee, is matched by a run in the algebra. Only this direction is proved here; the converse is `star_runs` in `src/opt/Refine.lean` (`claude/optimization.md`).

## Modular verification

Each function gets one specification with auxiliary values chosen by the caller: precondition, postcondition, when it may panic, and an annotation for each block. All of them speak only about **the memory the function uses**.

At a call, the caller

1. chooses the auxiliary values,
2. splits its memory into the part the callee needs and the part it keeps,
3. shows the callee's precondition, and that the callee's panics are allowed,
4. continues from the callee's postcondition, with the kept part unchanged.

Bodies are checked against specifications only, their own included, so recursion needs nothing extra.

**Main theorem. [Lean]** If every function meets its conditions, then calling any of them with its precondition, in any larger memory, gives executions that never reach undefined behavior, panic only where allowed, return only with the postcondition, and leave all other memory untouched. The same holds at every moment of an infinite execution.

**How the proof uses the algebra.** The invariant says that every suspended caller owns its own part of memory and can continue once its callee meets its specification. One block is verified on the current function's memory alone; the frame rule adds everybody else's; the star rule does the rest.

## Verified examples

All are the MIR that rustc 1.97.0 emits. **[Lean]**

- `pair` calls the allocator `bump` twice and stores the first result through a pointer. It is verified from `bump`'s specification alone, and `bump` never needs to mention the output cell.
- `fact` is recursive. It returns n! and panics only if n! doesn't fit in 64 bits.
- `even` and `odd` are mutually recursive. They return the right answer and never panic.

## Testing against real Rust

The interpreter is proved to follow the semantics **[Lean]**, so testing it tests the semantics the theorems are about. On 12,898 inputs to ten functions (nested, mutual and deep recursion, pointer arguments, functions returning nothing), 1,021 of them panicking, it agreed with compiled Rust every time.

## Limits

- **The stack is unlimited.** Real programs can overflow it, and Rust then aborts. For a kernel, stack use needs a separate bound. Since 2026-12-29 the logic can prove one for the open calls, recursion included (`stack_sound`, `claude/recursion.md`); for the assembly there is one without recursion (`claude/stack.md`).
- **Partial correctness.** With this file alone, nothing shows that a recursive function returns. `Recursion.lean` does (since 2026-12-29, `total_rec`), also for `fact`, `even` and `odd`.
- No function pointers, closures, generics or trait calls. Generic functions would have to be specialized first.
- With this file alone, every block is annotated by hand. `claude/automation.md` reduces that to one annotation per loop.
- The limits on memory, moves and data types in `claude/core-mir.md` still apply.
