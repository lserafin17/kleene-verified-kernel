# Separating conjunction and the frame rule in KAT

Status: everything below marked **[Lean]** is checked in `FailKAT.lean` (Lean 4.24.0, no libraries, no `sorry`). It builds on the notation of `claude/failkat-embedding.md`: k is the ok test, F = ¬k, h_x sets x to anything, and p·0 = 0 throughout.

## Axioms added (class `SepKAT`)

- **Weakest preconditions.** A test [p]b for each program p and test b, with x·p·¬b = 0 iff x·¬[p]b = 0 for *all* x, not only tests. This gives [p·q]b = [p][q]b.
- **Separating conjunction on ok states.** ∗ is commutative and associative, b ∗ r ≤ k, b ∗ emp = k·b, and −∗ is its adjoint: b ∗ r ≤ c iff k·b ≤ r −∗ c.
- **Quantifiers.** c_x(b ∗ r) = c_x(b) ∗ r when c_x(r) = r.

Fault states are outside ∗ altogether. This replaces the earlier idea of making each fault its own unit.

## The frame rule

Fix a test g ≤ F, the **tolerated faults**. A program p is **local**, changing only variables in V, if for all b ≤ k and all r not mentioning V:

> [p](b + g) ∗ r ≤ [p]((b ∗ r) + g)

**Frame rule. [Lean]** If p is local and {b} p {c or g}, then {b ∗ r} p {c ∗ r or g}, for r not mentioning V.

**Locality is preserved by every construct. [Lean]** Sequence, choice, \*, if and while. Conditions must be *pure*, that is, not read the heap. The star case uses the invariant ([p\*](b + g) ∗ r) + g.

**Local building blocks. [Lean]** Pure guards, h_x, x := e, raising a fault, checked x := e, and any command whose weakest precondition has the small-axiom form P ∗ (Q −∗ c). For x := e and checked x := e, the expression must be pure.

## Heap model

States are (tag, heap, store); a heap is a partial function on values. All the axioms hold there. **[Lean]**

A command given by a step relation and a fault condition is local if faults are monotone (a fault on a larger heap is a fault on the smaller one), steps restrict to the safe part, only V changes, and its own memory fault is not tolerated. **[Lean]** This covers load, store, free and alloc. Assignment, panic and checked assignment are local for any choice of tolerated faults.

**Example. [Lean]** `t := *p; *p := t + 1` is proved for a heap of exactly one cell, {p ↦ n} … {p ↦ n+1}. The frame rule then gives {p ↦ n ∗ r} … {p ↦ n+1 ∗ r} for any r not mentioning t.

## Memory faults must not be tolerated

**[Lean]** If the memory fault counts as tolerated, the frame rule is false for load. On the empty heap a load can only fault, so it meets any postcondition of the form "c or a memory fault". Framed with a cell, it succeeds, and c need not hold.

Panics may be tolerated. So the specification "may panic, never undefined behavior" supports local reasoning, and "any fault allowed" does not.

## Limits

- After a tolerated panic, the rule says nothing about r. For caught panics we would want r to survive, which needs ∗ on fault states that keep the heap.
- Locality of try-catch is not proved.
- Sequential only. No shared ownership (fractions, ghost state) and no concurrency.
- The heap is indexed by single values. Bytes, layout and pointer provenance are not modelled.
- The model relates start and end states, so there are no events and no infinite runs.
