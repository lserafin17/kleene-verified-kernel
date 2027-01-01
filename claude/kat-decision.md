# Deciding KAT, and the tactic `kat`

Status: results marked **[Lean]** are checked in `src/kat/` (Lean 4.38.0-rc2, no `sorry`, only Lean's three standard axioms). The package adds to `src/FailKAT.lean` and changes nothing in it. `src/opt/` uses the tactic for optimizations of Core MIR; see `claude/optimization.md`.

## What it does

`kat` proves an equation x = y or an inequality x ≤ y that holds in every Kleene algebra with tests, in any algebra of the project, including the relations that Core MIR programs denote. `kat [h1, h2]` also uses hypotheses of the form x = 0, such as Hoare triples, and inequalities between tests.

If the goal isn't valid, it prints a counterexample. For the false claim that `while b { p }` equals `while b { p; p }` it says: possible on the left but not on the right, `[b] p [¬ b]`.

## Results

Terms s, t are those of `FailKAT.lean`. ⊢ means provable from the axioms.

- **The check decides KAT (`equiv_iff`). [Lean]** `equiv s t` computes to `true` iff KAT ⊢ s = t. In particular a proved equation holds in every KAT (`equiv_sound`), whether or not it is an algebra of relations.
- **Guarded strings (`language_complete`). [Lean]** KAT ⊢ s = t iff s and t accept the same guarded strings.
- **Relations (`relational_complete`). [Lean]** KAT ⊢ s = t iff the equation holds in all algebras of relations. So the axioms miss no equation that is true of all programs seen as relations on states.
- **FailKAT (`fail_iff`). [Lean]** For finitely many exceptions and terms without try-catch, FailKAT ⊢ s = t iff `equiv (T s) (T t)` computes to `true`, where T is the translation of `claude/failkat-embedding.md`.
- **Hypotheses (`incl_zero_hyps`, `equiv_zero_hyps`). [Lean]** If h = 0 for each hypothesis, and the check accepts s ≤ t + Σ ⊤·h·⊤ with ⊤ = (sum of the actions)\*, then s ≤ t. Only this direction is proved here.

The second and third results, decidability, and the reduction for hypotheses r = 0 are due to Kozen and Smith (1996). Pous's Coq library RelationAlgebra has tactics `kat` and `hkat` that do the same job for Rocq. Nothing was copied from either.

## How it works

1. **Derivatives.** For truth values f of the primitive tests, `lf f e` lists the pairs (a, e') such that e can do the action a and continue as e' (Antimirov's partial derivatives, extended with tests). A term has finitely many of them (`dv`).
2. **Search.** `explore` looks for a simulation: pairs (r, F), F a set of derivatives of t, such that whatever r can do some member of F can do.
3. **Why a simulation gives an inequality in every KAT (`sim_sound`).** Two lemmas carry the proof. `closure` solves a finite system of linear inequalities by eliminating one unknown at a time. `least` says that a term is the least solution of the system of its derivatives. So no algebra of matrices is needed.
4. **Completeness.** In the algebra of relations whose states are the remaining parts of guarded strings, a term denotes exactly the strings it accepts (`gV_acc`). The search therefore never fails on a true inclusion, and a count of the possible pairs shows that its step limit is large enough.

The tactic only translates the goal into a term. Lean's kernel then runs the check. A mistake in the tactic's own code can make it fail, but can't make it prove something false. The counterexample is computed by unverified code and is only a message.

## Examples proved by `kat` alone [Lean]

- **Program transformations:** loop peeling and unrolling, a loop in a loop turned into one loop, branches on known conditions, common code moved out of branches.
- **Under hypotheses:** a check removed from a loop whose body preserves it, loop unswitching, a guard moved across code that leaves it alone.
- **Hoare rules**, and for this project's triples with tolerated faults the rules for sequence, choice, iteration and `while`. The first three were proved by hand in `CoreMIR.lean`; here each is one line, after a lemma that programs leave faults alone (`fault_stays`).
- **Control-flow graphs:** a dispatch loop over basic blocks, the form in which Core MIR programs get their meaning, equals the structured program it encodes (two blocks in a row, and a loop as rustc compiles it). Merging two blocks adds no behaviour to a dispatch loop (`merge_refines`).
- **FailKAT:** checking twice is checking once; (x + fail)\* = x\* + x\*·fail; and as non-theorems, x·fail ≤ fail and fail·0 = 0.

Nine false variants of these are in the file too. For each one the tactic reports a counterexample, and all nine were read to confirm that the statement is false and not merely mistyped.

## Speed

Time in the kernel, on the machine of the scheduled run:

| Goal | Time |
|---|---|
| Most examples | under 0.3 s |
| Loop as a control-flow graph: 3 labels, 1 condition, 6 hypotheses | 2.7 s |
| Four labels in a row, 9 hypotheses | 5.0 s |
| Swapping tests in a product of 8 tests | 1.5 s |
| (a+b)\*·a·(a+b)⁴ with itself; the same with ⁶ | 1.5 s; 29 s |

The problem is PSPACE-complete, so bad cases are unavoidable. The number of atoms doubles with each primitive test, and the check visits all of them.

## Limits

- **Labels.** Each block label is a separate test, so a control-flow graph with more than four or five blocks is out of reach as it stands. Atoms ruled out by the hypotheses, such as two labels at once, should be dropped before the search.
- **Use on Core MIR.** The control-flow examples here are about arbitrary blocks. `src/opt/` applies the tactic to laws of iteration that hold for modules of any size, not to whole control-flow graphs. A fault keeps the program counter, so programs are compared there up to that variable in fault states.
- Completeness under hypotheses is not proved.
- Laws beyond KAT are not used: assignments, havoc, ∗, and p·⊤.
- Hypotheses that a program commutes with a test must first be split with `comm_zero`.

## Sources

Search extracts and abstracts were read, not the full papers.

- [Kozen and Smith, Kleene Algebra with Tests: Completeness and Decidability](https://ecommons.cornell.edu/entities/publication/3640eb22-7e95-4649-96d4-c60085ce6e75)
- [Pous, Kleene Algebra with Tests and Coq Tools for While Programs](https://www.arxiv.org/abs/1302.1737), and his library [RelationAlgebra](https://perso.ens-lyon.fr/damien.pous/ra)
- [Antimirov, Partial derivatives of regular expressions and finite automaton constructions](https://cflmark.nms.kcl.ac.uk/hg/lexing/raw-file/tip/Literature/antimirov1996.pdf)
- [PSPACE-completeness, as cited in arXiv 2601.09986](https://arxiv.org/pdf/2601.09986v2)
