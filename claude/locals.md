# References to locals, local arrays and structures, enums in memory

Status: results marked **[Lean]** are checked in `src/Locals.lean`, `src/clight/LocalsClight.lean` and `src/asm/LocalsAsm.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). Core MIR, its semantics, the tactics and the proofs of the translations are unchanged. What is new is in the translator `mir2lean.py`, which is trusted, and in the proofs about programs. **Since 2026-12-28 the placement in frames is a theorem,** with a semantics in which locals have addresses, and a logic for it: see `claude/places.md`.

## What can be translated now

- **References to locals**: `&x`, `&mut x`, `&mut s.f`, `&a[i]`, pointers to pointers, arguments whose address is taken, results that go to memory.
- **Local arrays**, `[x; n]` and `[a, b, c]`, and copies of arrays (up to 64 elements).
- **Local structures** with arrays, structures or enums as fields, and **methods** with `&self` and `&mut self`.
- **Enums with fields in memory**: behind a reference, and as fields of structures. Reading and writing whole values, `match` on a reference, references to a field of a variant.
- **From the standard library**: `is_some`, `is_none`, `is_ok`, `is_err`, `unwrap`, `expect`, `take`, `mem::replace` and `mem::swap`. The translator writes them out. `unwrap` becomes a run-time check that panics.

## How: frames

A local lives in memory if its address is taken or if a register can't hold it. The **frame** of a function is a structure with these locals, followed by the frames of the functions it calls. The function gets a pointer to its frame as an extra last argument and passes each callee a pointer to the callee's part. The outermost frame is static memory, which `ClightBoot.lean` already supported. With `--boot=ENTRY` the translator writes a function that hands an entry function its own static memory and its frame.

    median(a, b, c, frame)      frame = [x, y, z]
    kstart(frame)               frame = [frame of median | frame of reverse | frame of minus]

An enum in memory takes one cell for the discriminant and one for each field of each variant. This is our own layout, not rustc's, whose layout is unspecified.

Reasons for this design:

- **It changes no semantics and no proof below the source.** The simulation, the adequacy theorem and the compiler theorems apply as they are, down to assembly.
- **Each frame cell has one fixed type,** as the translation to Clight requires. An ordinary stack reuses cells for different types.
- **The stack for these locals is bounded, provably.** Its size is known at translation time, and access outside it would be undefined behaviour, which verified code doesn't have. (`frame_needed`: with one cell too few, `median` does run into undefined behaviour.)

**The price: no recursion** through a function that needs a frame, because there is only one copy of each frame. The translator refuses it. Recursion elsewhere still works.

## Why reusing a frame is right

Without recursion a function runs at most once at any moment, so its frame belongs to that one activation. Between two activations nothing survives that safe Rust can still refer to. This was an argument at first, supported by tests that call the same function several times, with old data in its frame. Now it is `place_refines` in `Places.lean`, for every module that passes a computed check.

## Verified examples

From the MIR of rustc 1.100.1, in any larger memory, whatever the frame holds at the start:

- **`median_correct`. [Lean]** Sorts three locals through references to them and returns the median, for all arguments.
- **`reverse_correct`. [Lean]** Another function fills a local array with the digits of `n`; for every 32-bit `n` the result is the number with its digits reversed. No index is out of bounds, nothing overflows.
- **`minus_correct`. [Lean]** Uses a stack with methods `push` and `pop` in a local structure, and two `Option`s in memory. The specification of the stack is about lists (`Stk`). Neither `unwrap` can fail.
- All three: no undefined behaviour, no panic, and **nothing outside the frame changes**.
- **`kstart_clight`, `kstart_asm`, `kstart_asm_runs`. [Lean]** A program that calls all of them always ends with exit code 37. For assembly this assumes, as before, that compilation succeeds (tested, not proved).

In a specification a frame is `cel p n f`: `n` cells from `p` on with contents `f`, initialized or not. Afterwards `Own p n h` says that the function gives back `n` cells. Two annotations were needed, one per loop.

## Checks

- **Compiled Rust against Core MIR, translated C, and assembly with optimizations off and on:** 9,102 inputs to 15 functions, 993 of them panicking. No differences. The C and assembly versions ran with garbage in the frames. (`testing/tests8.rs`)
- **Earlier programs:** for all nine earlier test files the changed translator gives exactly the output of the old one. The earlier comparisons were therefore not repeated.
- **Altered translators:** 13 versions of `mir2lean.py` with one mistake each, such as overlapping frames or a missing store. The comparison notices 12. In the other one the variants of an enum share cells, which is harmless in Core MIR. (`python3 testing/mutate8.py translator`)
- **Altered programs:** 120 chosen at random out of 246 with one change each. The unchanged proofs rejected 105. The other 15 behave the same: eight tighten an array bound that decides nothing there, two swap the terms of a sum, one reads another element of an array of zeros, one swaps equal values, one loosens a check that never fails, and two change branches that are never taken.

## Limits

- **More depends on the translator.** Copying enums field by field, the sizes of locals in cells, and the library functions above are its work, and only tests check them. Placing locals in frames no longer belongs here: Lean compares the translator's output with `place` (`claude/places.md`).
- **A dangling pointer isn't noticed in the module with frames.** The end of a local's life does nothing to its cells. In safe Rust the borrow checker excludes this. In unsafe code, a program that is undefined in Rust can be defined here. What is proved then holds for our compiled code, but not for what rustc makes of the same source. Verified before placing, as in `PlacesExamples.lean`, such a pointer is undefined behaviour.
- **No recursion with frames, no interrupts, one processor.** An interrupt handler that calls a function which may be running would overwrite its frame.
- Frames of different callees don't overlap, even though only one is in use at a time. So they are larger than a stack, and memory for them is reserved for good.
- Arrays and structures that contain arrays or enums can't be arguments or results by value; references to them can. Arrays of structures and of enums were added on 2026-12-28 (`claude/tables.md`). No slices, no references to `()`, no closures, no iterators.
- Methods only from plain `impl T` blocks, not from traits, so no `==` on enums and no `clone()`.
- Overflow checks for signed 64-bit multiplication are still missing in the translation to Clight.
- Long initializations are written out store by store.
