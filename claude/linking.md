# Linking verified modules

Status: results marked **[Lean]** are checked in `src/Link.lean`, `src/LinkExamples.lean`, `src/opt/LinkChecks.lean`, and since 2026-12-28 `src/Subsume.lean`, `src/SubsumeExamples.lean` and `src/asm/SubsumeAsm.lean` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms).

## Why

A kernel can't be verified as one module: every change would touch every proof, and a library verified once should serve many programs. At first a proof about a module could only be used for exactly that module, except for functions that call nothing (`condAt_leaf`).

## The idea

A function is checked against its own code and the contracts of what it calls: precondition, postcondition, and whether it may panic. It never looks at the code of what it calls. So its proof carries over to every module in which its own code is the same, and the functions it calls have the same number of arguments (`SameFn`) and contracts that are at least as good.

## Linking with the same contracts

- **`link`. [Lean]** Each function of `M` was verified in some module, its home. All homes use the same contracts, but may have different loop annotations and different code for the other functions. Then `M` meets its verification conditions, so `module_sound` applies to it.
- **`link_auto`. [Lean]** The same for the computed conditions of `Auto.lean`. The result is the ordinary obligation `AVC` for the linked module, so every later theorem applies, down to assembly.
- **Declarations.** A module may contain functions without verifying them (`AVCon`, `VCon`), like declarations in a C header. They have a number of arguments and a contract, but no code.
- **`AVC.entry_into`, `AVC.loop_into`. [Lean]** A library verified under its own specification can be used in a program with another one, if the contracts of the library are contained in those of the program (`Into`: equivalent, up to an embedding of the auxiliary values). Functions that call each other are included. This generalizes `condAt_leaf`.

## Linking with different contracts (2026-12-28)

This is what VST calls subsumption of function specifications, for this logic.

- **The rule.** `Subsumes S S' g`: wherever the precondition of `g` in `S'` holds, some contract of `g` in `S` applies to a *part* of the memory, and its postcondition, with the rest as it was, gives that of `S'`. So the better contract may ask for less, promise more, own less memory, panic less often, and have quite different auxiliary values, chosen after the arguments and the memory are known.
- **It is as general as it can be. [Lean]** `subsumes_iff`: `Subsumes S S' g` holds exactly if the contracts of `S` serve every use that a caller can make of those of `S'`. It is reflexive and transitive, and `Into` is a special case (`Into.subsumes`).
- **`link_sub`. [Lean]** Each module has its own specification. For each call from one home to another, what the caller's home assumes of the function has to be subsumed by what was proved of it. Then the linked module meets `AVC`, with every function keeping its own, strongest contract. Calls in both directions, and recursion through several modules, are allowed.
- **`link_total`. [Lean]** The same for total correctness (`TVC`). Each module keeps its own numbers for its loops; only the ranks of functions are about the whole program, since recursion can arise by linking.
- **`sub_sound`, `sub_total`. [Lean]** A verified function used by a weaker contract, without linking.
- **One computed check. [Lean]** `sameCode` compares code and signatures (Core MIR has decidable equality now), `ranked` the ranks, and `crossing` lists the calls between homes, which is the list of contracts left to compare. With `link_check` and `link_check_total` everything about code is `by decide +kernel`, which adds no axiom.

## Applied

- **`sort3`. [Lean]** An application that sorts three cells is verified in a module where `sort2` is only declared. The library (`swap`, `sort2`) comes from `AutoExamples.lean`, whose specification doesn't know `sort3`. Linked, with no further proof about code: `sort3` sorts the three cells, never panics, and leaves all other memory alone (`sort3_correct`).
- **Linking is needed. [Lean]** The application alone runs into the missing code, which is undefined behaviour (`app_alone`). With a wrong declaration of `sort2` it can't be linked (`wrong_contract`).
- **Nine of twelve checks at once. [Lean]** `claude/optimization.md` had removed seven checks by one proof and two by another, in different modules, and the combination was only tested. `nine_refines` and `nine_same` now prove it for the module of all twelve functions.
- **One client, two allocators, down to assembly. [Lean]** `iface Rep` is an interface with an abstract predicate: `Rep p F h` says that `h` is an allocator at `p` of which the client holds the frames `F`. Three clients (`pair`, `churn` with a loop, and `kmain`, which calls both) are verified once, for every `Rep` (`client_ok`, `client_dec`). They are linked with
  - the bitmap of `Frames.lean`, by the proof that was there. Its contract promises more (the *first* free frame, and 256 only if there is none);
  - a counter that never takes anything back. Its `alloc` owns one of the four words, its `free` no memory at all, so the interface follows only because a contract may be about a part of the memory.

  For both, every call ends, never panics, and leaves the client with the frames that it had (`bitmap_works`, `bump_works`). The assembly program always ends, with an exit code of at most 210 (`bitmap_asm`, `bump_asm`, if compilation succeeds). The interface doesn't say how often `alloc` succeeds, so 210 itself, which both programs return, is not proved.
- **What the rule refuses. [Lean]** An allocator that always returns 0 serves the interface for no `Rep` that has a starting point (`no_rep`), and with it the client does panic (`stuck`). The contract of the second allocator doesn't follow from the interface (`one_way`), so `Into` could not make this link (`not_into`).

**Tested.** `sort3` as rustc compiles it (`src/testing/link.rs`), through the translation to assembly with CompCert's optimizations on, against compiled Rust: 5,000 inputs, no differences. The clients with both allocators, test set 19 (`src/testing/compare19.sh`, `src/asm/testing/compare_subsume.sh`): 5,833 inputs for each allocator, as Core MIR and as assembly with CompCert's optimizations off and on, against compiled Rust (no differences, 5 panics, all from `free` with a number that is no frame); the whole programs end with exit code 210. Of 97 altered versions of the five functions and of the contracts (`src/testing/mutate19.py 90`) the proofs reject 87; the other ten alter the second `alloc` in a check that never fails, or take a local with the same value, and still meet its contract, which fixes the result and the memory.

## Limits

- **This links Core MIR, before compilation.** The linked module is compiled as a whole. Linking separately compiled assembly files would need a compositional version of CompCert.
- `Subsumes` is proved by hand for each function and pair of specifications (five to fifteen lines each in the example); there is no tactic for it yet.
- An interface like `iface` is a specification with a parameter. Lean's quantifier does the hiding: a client is verified for all `Rep`. There is no notion of an interface as an object, so what a client needs to know about `Rep` beyond the contracts has to be a hypothesis of its proof.
- The rule is for `ASpec`, the specifications of `Auto.lean`. The logic for locals with addresses (`PlacesLogic.lean`) has no linking yet; the running kernel (`Trap.lean`) is still one module in this sense.
- Names are global: two libraries can't both have a function with the same name.
- External functions have no contracts, as before.
