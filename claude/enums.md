# Enums by value; system calls

Status: results marked **[Lean]** are checked in `src/` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). This extends every layer, from Core MIR to assembly.

## What was added to the language

- **Enums held by value**: in locals, as arguments and as results. `Option`, `Result` and enums of one's own, with any number of variants and fields. A field is a scalar: an integer, bool, pointer, newtype, or an enum without fields.
- **Tuples and structures by value**, treated as an enum with one variant.
- **Enums without fields** count as their discriminant, an integer. With `repr(u8)` or similar they also work in memory.
- **`?` on `Result`**, if the error type stays the same.

Core MIR has three new expressions: `mk d os` builds the variant with discriminant `d`, `disc x` reads the discriminant, and `vfld x d i` reads field `i` of variant `d`. Reading a field of a variant that isn't the present one is undefined behaviour, so a verified program provably never does it.

## Results on the stack

A Clight function can return only one scalar. So:

- A local of enum type becomes one temporary for the discriminant and one for each field of each variant (its slots).
- As an argument it is passed as so many scalars.
- As a result, the discriminant is returned. The slots go through a buffer on the caller's stack, whose address is a hidden first argument.

These are the first stack variables in the project. The simulation proof now follows them: each suspended function's buffer is separate from all others and from the Rust memory, stays usable until its function returns, and is freed then. The design works for recursion, and would for interrupts, which a single global buffer would not.

- **`sim`. [Lean]** The simulation theorem has the same statement and now covers all this.

**Two theorems changed slightly.** In `clight_outcome` (and `run_far`), a panic can now happen while the function has a stack buffer, so the state reached mentions some environment instead of the empty one. And `CallPre`, the condition for calling verified code from other Clight code, now also asks that the function returns a scalar or nothing. Earlier programs always met this. The other main theorems, down to assembly, have their old statements.

## System calls

    pub enum Call { Map(usize), Unmap(usize), Count }
    #[repr(u8)] pub enum Error { BadPage = 1, Mapped, NotMapped, NoFrame }
    pub fn syscall(k: &mut Kernel, c: Call) -> Result<usize, Error>

This is the kernel of `claude/structs.md` with `alloc` returning an `Option`, and errors instead of panics. The specification is a relation `Serve T q a T'`: request `q`, made when pages have the frames `T`, gets answer `a`, and afterwards pages have the frames `T'`. Results, for the code that rustc 1.97.0 emits (`src/Syscall.lean`):

- **`syscall_correct`. [Lean]** For **every** request, valid or not, the kernel **never panics**, does nothing undefined, answers as specified, keeps the invariant and touches no other memory.
- **`always_isolated`. [Lean]** Start with zeros and make any finite sequence of requests. Afterwards the entries of two different pages, if both are present, name different frames, and the rest of memory is unchanged.
- **`kstart_clight`, `kstart_asm`, `kstart_asm_runs`. [Lean]** A client that makes five system calls and passes errors on with `?`. The whole program always ends with exit code 36 and has no other effect. For assembly this assumes that compilation succeeds (tested, not proved). That the translation to Clight succeeds is proved (`compiles`).

The proofs reuse `free` and the page-entry functions from `Kernel.lean`. The tactics needed four more simplification rules and nothing else.

## Checks

- **Compiled Rust against Core MIR, translated C, and assembly with optimizations off and on:** 4,100 new inputs, 289 of them panicking: system calls in random states, an enum with four different variants, tuples, structures by value, `?`, and recursion that passes and returns an `Option`. No differences. With the five earlier sets, which were repeated, 82,206.
- **The kernel** was built and run: exit code 36.
- **Altered kernels:** 141 programs with one change each. The unchanged proofs rejected 109. Of the other 32, 20 loosen a check or array bound that decides nothing there, and 3 don't change the result of a sum. The remaining 9 change error branches of the client and `kstart`. Their specifications only cover an empty kernel, where no request fails, so these branches are never taken; only the tests check them.
- **Altered assembly:** 71 changes, 60 noticed. The other 11 make no difference, for example a test for an error from `Count`, which never fails.

## Limits

- Enums with fields behind a reference, in structures and in locals whose address is taken were added later, with `is_some`, `unwrap` and a few others; see `claude/locals.md`. So were arrays of them; see `claude/tables.md`. Methods that take closures, such as `map`, can't be translated.
- Fields are scalars: no `Option<(u32, u32)>` and no enum with fields inside another.
- `?` on `Option`, and `?` that converts the error, are refused.
- A function that returns an enum can't be the entry function of a program.
- The definitions of enums are read from the Rust source with simple pattern matching, in the trusted translator, which also knows `Option`, `Result` and what `?` does. The tests cover this; the proofs don't.
- `always_isolated` is about the page-table entries. The page table is still not connected to the processor; see `claude/structs.md`.
- The stack is unlimited, as before. That matters more now that functions use it for buffers.
