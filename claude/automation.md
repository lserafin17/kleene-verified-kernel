# Proof automation for Core MIR

Status: results marked **[Lean]** are checked in `src/Auto.lean` and `src/AutoExamples.lean` (Lean 4.24.0, no `sorry`, only Lean's three standard axioms). This extends `claude/calls.md`; nothing in the earlier files changed.

## What has to be written now

For each function: a precondition, a postcondition, when it may panic, and **one annotation per loop**. The conditions for all other blocks are computed backwards from the code. Straight-line code, branches and recursion need no annotation.

## Why it is sound

- `condAt` is the computed condition of a block: the annotation if the block has one, otherwise the weakest precondition of its code, followed through its successors.
- **Theorem `auto_sound`. [Lean]** If each function's precondition implies the condition computed at its entry, and each loop annotation implies the condition computed for the loop's own block, then every call behaves as specified, in any larger memory: no undefined behavior, a panic only where allowed, the postcondition on return, and all other memory untouched.
- The proof fills in the computed conditions as the block annotations of `Calls.lean` and applies its main theorem. The algebra (frame rule and star rule) therefore still carries the argument; the automation itself works on the control-flow graph, not by algebraic rewriting.
- The computation follows a bounded number of blocks (50 in the examples) between annotations. If the bound is too small the condition is `False` and the proof fails, so it is safe.

## The tactics

| Tactic | Effect |
|---|---|
| `mir_run` | Executes the code symbolically up to a call, an annotated block or a return, splitting on branches |
| `mir_loop k` | The same, starting from a loop head where `k` lists the known locals |
| `mir_call γ with p [S]` | Uses the callee's specification with auxiliary values `γ`, finds the part of memory it needs, and runs on |
| `mir_auto [S]` | `mir_run`, then closes what linear arithmetic and computation can close |
| `mir_ext n i` | Since 2026-12-28, in `Loud.lean`: a call of an external function, with answer `n` in its type `i`, and runs on |

`Loud.lean` also has `auto_hist`: a property of histories that shorter histories inherit holds at every moment if the annotations at loop heads, the preconditions and the postconditions imply it. See `claude/external-calls.md`.

The tactics only produce proofs for Lean's kernel to check, so none of them is trusted.

Two pitfalls found on the way, worth remembering when extending them: Lean's `refine` and `split` may try to evaluate a condition such as `x ≤ 2^32 - 1` and run out of recursion depth, so branches are split by rewriting (`ite_both`); and full `simp` on a whole program blows up, so code is unfolded one block at a time.

## Results

Twelve functions, as compiled by rustc 1.97.0, are verified **[Lean]**: `bump`, `pair`, `fact`, `even`, `odd`, `clamp`, `abs_diff`, `swap`, `sort2`, and three with loops:

- `gcd` returns the greatest common divisor, never divides by zero and never panics.
- `tri` returns 0 + 1 + … + n and never overflows.
- `bump_n` adds 1 to a memory cell n times, and panics only if the sum doesn't fit in 64 bits.

Effort for the five functions that `CallExamples.lean` had already verified by hand:

| | By hand | With automation |
|---|---|---|
| Lines of proof | 163 | 36 |
| Lines of block annotations | 38 | 0 |

`AutoExamples.lean` compiles in about 8 seconds.

## Checks

- **Broken programs.** The translated code was changed in one place at a time (a comparison, an operator, a constant, swapped operands, a dropped store), giving 69 altered programs, and the unchanged proofs were run on each. 65 were rejected. The 4 accepted ones behave the same as the original, such as `>=` for `>` in `sort2`, which only swaps equal values. Repeat with `src/testing/mutate.py`.
- **Compiled Rust.** 16,096 new inputs to eleven of the functions (all but `bump`, which runs inside `pair`), 1,329 of them panicking: no differences. The 36,495 earlier inputs were rerun: no differences.
- The translator now also accepts a read through a pointer inside a larger expression (as in `*p > *q`). Its output for the earlier test files is unchanged.

## Limits

- Loop annotations, the auxiliary values at each call, and facts that go beyond linear arithmetic (n! grows, properties of gcd) are still supplied by hand.
- Memory is described as an explicit list of distinct pieces: cells, and since 2026-12-24 arrays (`claude/bits-and-arrays.md`). Calls on an array inside a larger memory are handled, and verified functions can be reused in another module: since 2026-12-24 also those that call others, and since 2026-12-28 under any weaker contract, by a rule of consequence that includes framing (`Subsume.lean`, `claude/linking.md`). Ranges of cells with arbitrary contents, needed for the frames of functions with locals in memory, are in `Locals.lean` (`cel`, `Own`, `claude/locals.md`); there `mir_call` leaves one goal, which `sub_same` or `sub_skip` closes. Data structures of unknown size will need new predicates and lemmas for ∗.
- Functions with more than eight arguments need one more lemma each.
- Long functions on several large pieces of memory can need `set_option maxRecDepth 4000`.
- `Auto.lean` alone proves partial correctness, with an unlimited stack. Since 2026-12-25 `Total.lean` adds that calls end, for modules without recursion, from a number per loop that gets smaller (`total_sound`, `claude/processes.md`). Since 2026-12-29 `Recursion.lean` does it for recursion too, and bounds the stack of open calls, with the same tactics: there is one more goal at each call (`claude/recursion.md`).
- These tactics don't use the KAT decision procedure, which exists since 2026-12-24 (`claude/kat-decision.md`). It isn't needed to verify one program against a specification; it is meant for proving two programs equivalent, for example across an optimization.
