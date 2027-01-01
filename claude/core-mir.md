# Core MIR: a model of Rust's MIR inside the algebra

Status: results marked **[Lean]** are checked in `CoreMIR.lean` and `Examples.lean` (Lean 4.24.0, no `sorry`), on top of `FailKAT.lean`. Notation follows `claude/failkat-embedding.md` and `claude/frame-rule.md`.

## The language

A program is a list of basic blocks, as in MIR.

- **Statements:** assign to a local, store through a pointer, StorageLive/StorageDead.
- **Values computed:** copies, constants, fields of a pair, load through a pointer, wrapping arithmetic, AddWithOverflow and friends, Div and Rem, comparisons, Boolean operators, integer casts. All integer types up to 64 bits.
- **Terminators:** goto, switchInt, return, assert (panics), call to an external function, unreachable.

**Undefined behavior** covers: load or store outside allocated memory, use of uninitialized data, division by zero or overflow in Div/Rem, reaching `unreachable`, a jump to a missing block, and any ill-typed operation. External calls produce an event (name, arguments, result), and the environment may return any value of the declared type.

The semantics is an ordinary small-step relation, defined without reference to the algebra. A running program is never silently stuck. **[Lean]**

## Meaning in the algebra

- The program counter and the history of events are two extra *variables* of the store. A jump is an assignment.
- A program means (Σ_l [pc = l]·block_l)\*. Arbitrary control flow needs no structuring.
- Faults are the fault states ub and panic.

**Design change.** The roadmap proposed relations labelled with events. Keeping the history as a variable does the same job, and every earlier theorem applies without change.

## Theorems

1. **Adequacy. [Lean]** Every finite execution, stopped at any point, is matched by a run in the algebra with the same events, faults and final state. Only this direction is proved. It is the one soundness needs.
2. **Verification condition. [Lean]** Annotate each block with a condition on heap, locals and events. If every block re-establishes the annotation, the triple holds for the whole program. The proof uses the algebra's sequence, choice and star rules.
3. **Main theorem. [Lean]** Then every execution, stopped at any point, is free of undefined behavior, panics only if allowed, satisfies the postcondition if it has returned, and has events allowed by the annotation. The same holds at every moment of an infinite execution.
4. **Locality. [Lean]** Every Core MIR program is local, changing only the variables it assigns.
5. **Frame theorem. [Lean]** Verify a program on just the memory it uses. In any larger memory it meets the same specification and leaves the rest untouched.

## Verified examples

Both are the MIR that rustc 1.97.0 emits, translated automatically.

- **`bump`**, a bump allocator, in any memory containing its counter cell. No undefined behavior; it panics only if the addition overflows; it returns the old counter and advances it if the block fits, and otherwise returns 0 and changes nothing. No other memory is touched. **[Lean]**
- **`echo`**, a server that never returns. At every moment of every infinite execution, the outputs are the inputs with zeros dropped, except possibly for one input still in hand. It can always take another step. **[Lean]**

## Testing against real Rust

The Lean semantics is executable. On 23,597 inputs to eight functions (random and edge cases, 3,197 of them panicking), it agreed with the compiled Rust program every time. The functions cover 8- to 64-bit integers, signed division, casts, loops, switches and the allocator. This is evidence for the model, not proof.

## What is trusted

rustc's front end and MIR construction, the translator `mir2lean.py`, the claim that this semantics matches Rust, and the Lean kernel. The translator stops on anything it doesn't recognize.

MIR is taken with panic = abort, overflow checks on, and debug assertions off (which removes rustc's added null and alignment checks).

## Limits

- Single functions only. Calls between functions are added in `claude/calls.md`.
- No slices. Arrays behind a pointer, integer bit operations and shifts were added later (`claude/bits-and-arrays.md`), and so were structures behind a pointer (`claude/structs.md`) and enums, tuples and structures by value (`claude/enums.md`).
- Locals of Core MIR have no address. The translator places locals that need one in memory (`claude/locals.md`).
- `move` is treated as `copy`. This relies on rustc rejecting use after move.
- A memory cell holds a whole value. No bytes, layout, alignment or pointer provenance. The layout in bytes appears in the translation to Clight.
- References are not distinguished from raw pointers, so Rust's aliasing rules are not modelled.
- Safety properties only. "Eventually" properties need an ω-operation or a separate argument.
- With this file alone, annotations are written by hand for every block. `claude/automation.md` reduces that to one per loop.
