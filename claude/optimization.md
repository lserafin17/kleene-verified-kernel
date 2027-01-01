# Optimizing Core MIR by algebra

Status: results marked **[Lean]** are checked in `src/opt/`, and those about Clight and assembly in `src/clight/` (`OptClight.lean`, `OptClightExamples.lean`, `ChecksClight.lean`) and `src/asm/` (`OptAsm.lean`, `CheckAsm.lean`), with Lean 4.38.0-rc2, no `sorry` and only Lean's three standard axioms. Since 2026-12-24 both optimizations are part of the chain to assembly: merging and pruning blocks, which gains almost nothing there, and removing checks that verification shows can't fail, which does gain.

## Removing checks that can't fail

rustc puts a check before every addition, division and array access that could go wrong. A compiler can seldom remove one, because the reason why it can't fail lies in the specification: a loop invariant, or a precondition that every caller meets. Here the verification conditions are the invariant of the refinement.

**Refinement from one start.** A verified function is only known to behave on calls that meet its precondition, so removing its checks can't be a refinement for all calls. `RefinesAt M′ M a` asks for r·S′ ≤ S·S\* with an invariant r that holds in the start state a, not in all of them. Everything known about `Refines` is proved for `RefinesAt`, and the old theorems follow with unchanged statements. That the start matters is itself proved: for `x + 1` on `u8`, removing the check is a refinement from every call with x ≤ 254 (`right_drop`) and not from 255 (`wrong_drop`). **[Lean]**

**Two versions of a module.** `drop D M` turns the checks that `D` selects into plain jumps. `harden D M` keeps them, but failing is undefined behaviour instead of a panic. Verification excludes undefined behaviour, so verifying the hardened module says exactly that these checks can't fail.

- **`drop_refines`. [Lean]** If the hardened module meets its verification conditions, then from every call that meets its precondition, in any larger memory, `drop D M` refines `M`.
- **`harden_refines`. [Lean]** `M` refines the hardened module, so one verification is enough for both.
- **`drop_safe`. [Lean]** A function that is proved never to panic needs no further proof: all its checks can go, by the conditions already proved.
- **`dropOpt_sound`, `drop_same`. [Lean]** After dropping, merging and pruning: every verified property holds, and for calls without external events the results are the same, including panics from the checks that stay.
- **`under_refines`. [Lean]** The general form, for any change of blocks: each new block has to do only what the old one does where the annotation holds. Other optimizations that use verified facts can start here.

**Applied in Core MIR. [Lean]** Of the 12 checks in `AutoExamples.lean`, 7 go with no new proof (`gcd`, `tri`, `even`, `odd`, `abs_diff`). `fact` and `bump_n` may panic, but each only in one of its two checks. In a module of these two functions the other check goes too, after verifying the hardened module (`mixed_ok`; proofs close to the old ones, with one more step for each check). `fact` without that check still panics exactly when the original does (`fact_free_same`).

**Down to assembly. [Lean]** `freeC` drops checks, merges and prunes, and never makes the translation fail (`compiles_freeC`). `asm_free_behaves` and `asm_free_static_behaves`: verify a module, compile it without the checks, and every behaviour of the assembly satisfies what was proved. The kernel with system calls loses 22 of its 26 checks and still always ends with exit code 36 (`kstart_free_asm`). The four that stay are in `free`, whose specification allows it to panic. `gcd` without its check for division by zero: `gcd_free_asm`.

**Measured** (`src/asm/testing/compare_free.sh`). Instructions executed inside the translated functions, with CompCert's optimizations on, for up to 200 inputs per function:

| | original | without checks | change |
|---|---|---|---|
| `tri` (a loop with two overflow checks) | 722,744 | 331,966 | −54% |
| `abs_diff` | 5,400 | 3,083 | −43% |
| `even` | 9,615 | 6,945 | −28% |
| `gcd` | 23,218 | 17,602 | −24% |
| `bump_n` (one of two checks) | 87,479 | 73,491 | −16% |
| `fact` (one of two checks) | 15,480 | 14,175 | −8% |
| kernel with system calls | 689 | 576 | −16% |

The code of the test module is 17% shorter (347 to 289 instructions), that of the kernel 11% (427 to 381). Merging and pruning alone changed at most 3% of the instructions executed. With CompCert's optimizations off the gain is larger (`tri` −67%, kernel −31%).

**Tested.** The module of `tests3.rs` without 9 of its 12 checks gives the same answers as compiled Rust on all 16,096 inputs, as assembly with CompCert's optimizations off and on. As a control, without any check 1,329 answers differ. The programs give their exit codes, 36 and 21.

**Limits.**
- The test module combines the 7 checks and the 2 checks above. Since the evening of 2026-12-24 this combination of 9 is proved too, by linking the two proofs (`nine_refines` in `src/opt/LinkChecks.lean`; see `claude/linking.md`). **[Lean]**
- The test inputs of the kernel functions (`tests6.rs`) include kernel states that break the kernel's invariant, where the version without checks may differ. So the kernel without checks was tested only as a whole program, not on those 4,100 inputs.
- `D` is chosen by hand, and the user proves that the selected functions may not panic. That is a few lines, but not automatic.
- Only checks on a flag computed as a Boolean in the same block are removed (`flagB`). All checks rustc produced in our examples are of this form; others would silently stay.
- A checked addition still computes its overflow flag in Core MIR. CompCert removes the unused flag only with its optimizations on.
- Safety now rests on the preconditions. A caller outside the verified program that breaks one gets undefined behaviour or a wrong result, where the original would have panicked.

## Merging and pruning blocks

`optimize` takes a module (functions that may call each other, recursion included) and

1. **merges** a block that ends in `goto` with the block it jumps to, last blocks first; the target stays in place for other jumps,
2. **prunes** blocks that nothing reaches any more: they become `unreachable`, so labels keep their numbers.

rustc without optimizations produces many such jumps. Merging alone also turns loops around: the loop test is copied to the end of the body, which saves one jump per round.

## Refinement

A module means an iteration over its blocks, S\*, where S is one step of any block. A fault keeps the program counter, so a panic that moves from block 1 to block 0 is a different state.

- **The repair.** `forget` sets the counter of a fault to anything and does nothing else. Steps are compared as S;forget. This is a fault that forgets one variable, as in `claude/failkat-embedding.md`.
- **It is needed (`forget_needed`). [Lean]** For a two-block example, the merged module is not below the original without `forget`.
- **Definition.** M′ refines M if, under an invariant r of M′ that holds at the start of every call, r·S′ ≤ S·S\*. Each new step is one or more old ones.

`kat` proves the facts about iteration that this rests on: refinements compose, an invariant can be tested before every step, and the invariant rule for triples whose tolerated faults may change.

## Theorems

For any M′ that refines M, in particular `optimize M`:

- **Verified properties carry over (`Refines.sound`, `optimize_sound`). [Lean]** If M meets its verification conditions, every execution of M′ satisfies what `module_sound` says about M. Nothing is verified again. `Refines.infinite` says the same for infinite executions.
- **Same behaviour, without a specification (`Refines.exec`). [Lean]** Whatever M′ ends in (a result with its memory, a panic, undefined behaviour), M can end in too, with the same events.
- **Termination (`Refines.terminates`). [Lean]** If every execution of a call ends in M, so does every one in M′.
- **Same results (`Refines.halts_iff`, `optimize_halts`). [Lean]** For executions without external events, M′ ends in a given result exactly when M does.

The last three needed the converse of the adequacy theorem in `claude/calls.md`: what the algebra reaches is reached by an execution (`star_runs`). **[Lean]** For the single-function semantics of `claude/core-mir.md` the converse is still not proved.

The passes themselves are `merge_refines`, `prune_refines` and `optimize_refines`, for every module. **[Lean]** The proof about merging uses one fact about blocks: a block doesn't read the counter, and it sets it unless it faults.

## Down to Clight and assembly

The theorems about Clight used verification conditions only through what they say about the executions of one call. That is now a definition of its own, `Does`, and the theorems start from it (`run_far_of`, `clight_outcome_of`, `clight_safe_of`, `main_behaves_of`, `static_behaves_of`, `asm_behaves_of`, `asm_static_behaves_of`). The earlier theorems are corollaries with the same names and statements.

`optC` optimizes a module with its types. `TRefines` is refinement of typed modules: same functions, same places, same types of locals. The theorems hold for every such refinement, so later optimizations can use them as they are.

- **Verify the original, compile the optimized module (`asm_opt_behaves`, `asm_opt_static_behaves`). [Lean]** The same conclusions as before, from the same verification conditions of the *original*. With a known run of the original, the optimized assembly ends with the same exit code (`asm_opt_terminates`, `asm_opt_static_terminates`).
- **Nothing observable changes (`asm_opt_same`, `asm_opt_static_same`). [Lean]** If `main` has no undefined behaviour, the assembly of the optimized module and that of the original have exactly the same behaviours. No specification is needed, and the compiler may use different options for the two.
- **What a translated program does (`main_exact`, `static_exact`). [Lean]** If `main` has no undefined behaviour: exit code r when `main` returns r, and otherwise it runs forever. This needs no specification either, and holds for any module.
- **Optimizing never makes the translation fail (`compiles_optC`). [Lean]** That is by design: if the optimized module were outside the translator's subset, the original would be used. For all six test modules and the kernel the optimized form is the one used (for the kernel proved, `optimizes`).
- **Applied. [Lean]** The kernel with system calls, optimized: exit code 36 always (`kstart_opt_asm`). `gcd`, optimized: exit code gcd(A, B) always (`gcd_opt_asm`). A `main` that always panics runs forever, optimized or not (`boom_diverges`).

**Tested.** All six test modules, optimized: 82,206 inputs against compiled Rust, as translated C and as assembly with CompCert's optimizations off and on. No differences. The four whole programs give their expected exit codes. Of 72 altered versions of the optimized assembly 59 were noticed; the other 13 make no difference.

## Applied in Core MIR

To the twelve functions of `AutoExamples.lean`, as rustc compiled them:

- `gcd`, `sort2` and `fact` keep their correctness theorems after optimization, each in about five lines from the old proof. **[Lean]**
- Two wrong optimizations, a merge that loses a statement and a pruned block that is still in use, are proved not to be refinements. **[Lean]**
- Measured with the interpreter on 1,861 inputs (376 of them panicking): results equal everywhere, as the theorem says; 8% fewer steps and 20% fewer jumps in total; for `gcd`, a third fewer jumps. `lake env lean --run testing/Compare.lean` repeats this.

## Limits

- **Merging and pruning alone bring practically no gain in assembly.** CompCert's own passes simplify jumps too. In a small sample (five functions, test harness included) at most 1% fewer instructions were executed with CompCert's optimizations off, and 0.01% fewer with them on. The code of a test module gets up to 8% longer, because merging copies blocks. The point is the method: later optimizations need only show that each new block is a path of old ones. To pay off, they must do what CompCert can't, as removing checks does (above).
- **"The same behaviours" doesn't tell a panic from an endless loop**, since the proved panic action is an endless loop. In Core MIR the two are kept apart (`Refines.exec`, `Refines.halts_iff`).
- The theorems about assembly cover whole programs, and still assume that compilation succeeds.
- With external events, only one direction is proved: M′ does nothing that M couldn't do. That M′ can still do everything M can is not proved.
- Pruned blocks stay as empty `unreachable` blocks. Merging copies the target, so the code can grow; each block is merged at most once per pass.
- No optimization inside blocks yet: constants, copies, dead assignments.
- That the set of reached blocks is closed is computed for each function, not proved in general. If the check failed, that function would only not be pruned.
- The decision procedure is used for laws of iteration, not to compare whole control-flow graphs, where its time doubles with each label.
