# Embedding FailKAT into KAT with fault states

Status: the results marked **[Lean]** are checked in `FailKAT.lean` (Lean 4.24.0, no libraries, no `sorry`). FailKAT is from K. Mamouras, "Equational Theories of Abnormal Termination Based on Kleene Algebra", FoSSaCS 2017.

## Setting

M is an ordinary KAT, with p·0 = 0. Fix a test k ("ok") and let F = ¬k (the fault states). Write lift(x) = F + k·x.

- p is a **program** if F·p = F. This one equation gives f·p = f for every test f ≤ F.
- A program p is **fail-free** if also p·F = F.
- Each exception e has an action u_e, and raising it is fail_e = lift(u_e·F).

## Results

**1. Programs form a FailKAT. [Lean]** The programs of M, with zero F and tests lift(b), satisfy every FailKAT axiom that doesn't mention try-catch. FailKAT's restricted law x·0 = 0 becomes the definition of fail-free.

**2. The translation is exact. [Lean]** Define T by

- T(a) = F + k·a·k
- T(b) = F + k·b
- T(fail e) = F + k·u_e·F

and homomorphically on +, ·, \*. T(0) equals F and T(1) equals 1. For finitely many exceptions and try-catch-free s, t:

> FailKAT ⊢ s = t  iff  T(s) = T(t) holds in every KAT  iff  KAT ⊢ T(s) = T(t).

k and the u_e are fresh symbols with no hypotheses on them.

*Proof idea.* Left to right is result 1. For the converse, evaluate T(t) in the KAT of matrices [[x, φ], [0, δ]] with δ diagonal, over the fail-free terms modulo provability. The value is [[t_P, (t_e)], [0, 1]], where t = t_P + Σ_e t_e·fail_e is the normal form of t. Equal translations therefore have provably equal components.

*Consequences.* The try-catch-free equational theory of FailKAT is decidable, by a verified check on T(s) and T(t) **[Lean]** (`fail_iff` in `src/kat/`, see `claude/kat-decision.md`). T has linear size, and KAT equivalence is PSPACE-complete, so the theory is PSPACE-complete (not in Lean).

**3. Fault atoms give FailTKAT. [Lean, model level]** In the same matrix model, start u_e by an arbitrary fail-free h_e. The value of T(t) is then [[t_P, (t_e·h_e)], [0, 1]].

- h_e = 1: the fault keeps the final state. This is FailKAT.
- h_e = ⊤: the fault forgets it. Equality is then Mamouras's ≈, the FailTKAT equivalence. In relational models this is one atom per fault.
- h_e = "havoc the variables V": the fault forgets only V. This is the cylindric h_V, developed in results 6 to 9.

**4. Try-catch is definable. [Lean]** Let f_e ≤ F be the test for faults of kind e, and v_e the handler's entry, from f_e back to ok. Put

> try p catch_e q = lift( p·(¬f_e + f_e·v_e·q) )

With faults of different kinds disjoint, Mamouras's axioms (8), (9), (11, binary) and (12) hold for any v_e. In place of (10):

> try fail_e catch_e q = F + (k·u_e·f_e·v_e)·q

This equals q when k·u_e·f_e·v_e = k, that is, when the fault keeps the whole state.

**5. Atoms and exact catching are incompatible. [Lean]** If x·fail_e ≤ fail_e for all fail-free x, and axioms (10), (11), (12) hold, then x·w ≤ w for all fail-free x and all w. In particular x ≤ 1: no fail-free program can change the state.

## Cylindric tests and faults that forget some variables

**Axioms added (class `CylKAT`).** Each variable x has an action h_x ("set x to anything"), a cylindrification c_x on tests, and there are diagonals d_xy ("x = y"):

- 1 ≤ h_x, h_x·b·h_x = c_x(b)·h_x, and h_x·h_y = h_y·h_x
- d_xx = 1; d_yz = c_x(d_yx·d_xz) for x ≠ y, z; and c_x(d_xy·b)·c_x(d_xy·¬b) = 0 for x ≠ y

For a finite set V, h_V and c_V are the composites over V.

**6. Cylindric laws and assignment are theorems. [Lean]** The laws c(0) = 0, b ≤ c(b), c(a·c(b)) = c(a)·c(b) and c_x c_y = c_y c_x follow from the three h_x axioms. With x := y defined as h_x·d_xy (x ≠ y),

> (x := y)·b = b[y/x]·(x := y), where b[y/x] = c_x(d_xy·b).

The law also holds between programs, using lift for commands and guards.

**7. A fault can't simply delete one variable. [Lean]** Suppose a set of states G satisfies c_x(G) = G and G·h_x = G for one x, so that x no longer exists there. Then G ≤ d_yz for all y, z: every variable is equal to every other. So a fault that forgets only V must keep the variables in V, holding arbitrary values. Dropping them is consistent only in the degenerate world where all variables are equal, as with an atom.

**8. Faults that forget exactly V. [Lean]** Assume

- c_x(k) = k for every variable x (changing a variable neither causes nor repairs a fault)
- k·u·f·v = k·h_V (raise, then catch, forgets V)
- h_V·(k·u·f) ≤ k·u·f (the raised state has already forgotten V)

Then, for fail-free programs p, p':

- *Catch:* try fail catch q = lift(h_V)·q
- *Absorption:* p·fail ≤ fail iff k·p ≤ k·h_V, that is, iff p changes only variables in V
- *Equality:* p·fail = p'·fail iff k·p·h_V = k·p'·h_V
- *Dead stores:* (x := y)·fail = fail when x ∈ V
- *Handler precondition:* if b held at the fault, c_V(b) holds on entry to the handler, and it is the strongest such test. An equation x = y with x, y ∉ V survives unchanged.

V = ∅ gives FailKAT. If V contains every variable the programs use, all fail-free code is absorbed, as in FailTKAT.

**9. The assumptions are consistent. [Lean]** They all hold in the KAT of relations on (tag, store) pairs, where the tag is "ok" or an exception. Each exception can have its own V, all within one model.

## General assignment

An **expression** e is given by its graph: a test g_z ("z = e") for each variable z not occurring in e, such that g_z has at most one solution z, depends on no other fresh variable, and respects equality of fresh variables. It may be partial. Its domain is dom(e) = c_z(g_z).

For a scratch variable z, fresh for e and different from x, define

> x := e  as  h_z · g_z · h_x · d_xz · h_z

**10. Laws. [Lean]** For tests b that don't use z:

- *Assignment:* (x := e)·b = b[e/x]·(x := e), where b[e/x] = c_z(g_z·c_x(d_xz·b)). It holds in the raw algebra and between programs. e may mention x.
- *Scratch variable:* the result doesn't depend on which fresh variable is used, once both candidates are hidden.
- *Simple case:* if e is a variable y ≠ x, this is h_z·(x := y).
- *Overwrite:* (x := e)·(x := e') = (x := e') if e is total and e' doesn't use x.
- *Dead stores:* (x := e)·h_V = h_z·h_V if e is total and x ∈ V.

**11. Checked assignment. [Lean]** Let x :=! e run x := e where e has a value and raise the fault elsewhere. If b ≤ dom(e), then after the guard b it equals x := e. If b ≤ ¬dom(e), then after the guard b it equals the fault. This is the shape of Rust's checked arithmetic and bounds checks.

**12. Correctness in the store model. [Lean]** On (tag, store) pairs, x := e evaluates e in the old store and writes the value to x, leaving only z arbitrary. So x := x + 1 increments x. A heap write \*p := v, with the heap held in one variable H, is the instance H := store(H, p, v).

## Independent check of results 2 to 5

On 8,000 random terms without try-catch and 8,000 with it (3 states, 2 exceptions), the state-keeping translation matched the direct FailKAT semantics every time. The atom version matched the state-forgetting semantics on all 8,000 without try-catch, and differed from exact catching on 670 of the 8,000 with it, as result 5 leads one to expect.

## Open

- A syntactic version of result 3 against Mamouras's FailTKAT proof system.
- Result 2 with try-catch included. Handlers need the hypothesis k·u_e·f_e·v_e = k, so the translation is no longer hypothesis-free. The try-catch axioms do eliminate try-catch through normal forms, but the size may grow.
- A proof-system (syntactic) version of result 8.
- Separating conjunction and the frame rule are done: see `claude/frame-rule.md`.
