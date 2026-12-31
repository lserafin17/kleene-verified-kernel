-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The whole kernel as bytes: the theorems of `KernelOneCpu.lean` for a machine that reads each instruction from its own memory.

  In `OneCpu.lean` the code is given from outside, as a function from addresses to instructions.  `Decode.Step` has no such function: what is executed is what the bytes at rip mean, in the memory that everything else uses too.
  So something new has to be shown: that nobody changes these bytes, neither compiled code, nor `user`, `putc`, `getc` and `rest`, nor a program, nor an interrupt (`Mid.keeps`).  For each step of the kernel the two machines then do the same (`Decode.go_same`).

    Part 1  runs of this machine, up to the end (`RunsB`), and what is said of them (`WorksB`)
    Part 2  the bytes of the code stay
    Part 3  main theorems for compiled kernels: `bytes_works`, `bytes_called`
    Part 4  bytes for a list of instructions, checked by decoding them (`agree`), and a memory with them
    Part 5  the code doesn't depend on the contents of static data

  For the running kernel in the finished file see `KernelBytes.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelLinked
import Decode
open MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Memory
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry.UserCode (ULay entry)
open Trap.Entry.Port (PLay Call onWire)
open OneCpu (Proc XCode XOp Go)
open Decode (Step Has fetch enc right le)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. Runs of the machine that executes bytes -/
open Classical in
/-- **A run of the machine that executes the bytes in its memory**, up to the moment when the kernel has come to its end; and how often `user` has been entered in it.  (Behind the end the processor goes on with the start-up code, about which nothing is said) -/
inductive RunsB [End] (u : ULay) (x : Proc) : Nat → Proc → Prop
  | nil : RunsB u x 0 x
  | snoc {n y z} : RunsB u x n y → ¬ Ended y → Step u y (some z) → RunsB u x (n + if y.prog = none ∧ y.ip = W (u.int.loc entry) then 1 else 0) z
/-- from here this machine gets to a state with `Q`: on every path, after finitely many steps, and nothing fails on the way -/
inductive LeadsB (u : ULay) (Q : Proc → Prop) : Proc → Prop
  | here {b} : Q b → LeadsB u Q b
  | step {b} : ¬ Step u b none → (∃ b', Step u b (some b')) → (∀ b', Step u b (some b') → LeadsB u Q b') → LeadsB u Q b
theorem LeadsB.imp {u : ULay} {Q Q' : Proc → Prop} {b : Proc} (h : LeadsB u Q b) (i : ∀ b, Q b → Q' b) : LeadsB u Q' b := by
  induction h with
  | here q => exact .here (i _ q)
  | step n e _ ih => exact .step n e ih
/-- **What is proved of this machine**: word for word what `Works` in `KernelBoots.lean` says of the other one -/
def WorksB [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (b0 : Proc) : Prop := ∀ n b, RunsB u b0 n b → n < 2 ^ 64 →
  (Ended b ∨ ¬ Step u b none ∧ ∃ b', Step u b (some b')) ∧ LeadsB u (fun b' => b'.prog.isSome ∨ Ended b' ∨ Waits y b') b ∧
  (∀ f, b.prog = some f → ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Visible X u b m ∧ b.port.wire = b0.port.wire ++ (w.map Prod.snd).filterMap onWire) ∧
  (Ended b → (b.st.g 0).setWidth 32 = 0 ∧ ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ (∀ q, ¬ live 0 m.h q) ∧ nfree 0 m.h = 256 ∧ b.port.wire = b0.port.wire ++ (w.map Prod.snd).filterMap onWire)
/-- if the two machines find the same instruction in every state on the way, both get there -/
theorem along_bytes {u : ULay} {code : XCode} {I R Q : Proc → Prop} {b : Proc} (h : Along I u code Q b) (r : R b) (ag : ∀ b, I b → R b → b.prog = none → ∀ x, code b.ip = some x → fetch b b.ip = some x)
    (kp : ∀ b b', I b → R b → Go u code b (some b') → R b') : LeadsB u Q b := by
  induction h with
  | here q => exact .here q
  | @step b j n e _ ih =>
    have eq : b.prog = none → code b.ip = fetch b b.ip := fun p => by
      cases c : code b.ip with
      | none => exact absurd (.mk (Trap.Entry.Port.Own.refl _) (.lost p c)) n
      | some x => exact (ag b j r p x c).symm
    obtain ⟨b', e⟩ := e
    exact .step (fun g => n (Decode.go_same (fun p => (eq p).symm) g)) ⟨b', Decode.go_same eq e⟩ fun b' g => have g := Decode.go_same (fun p => (eq p).symm) g; ih b' g (kp _ _ j r g)

/-! ## Part 2. The bytes of the code stay -/
/-- **Bytes that nobody writes**: not compiled code; and they aren't in the kernel's structure, not the 96 bytes for interrupts, not the word `ksp`, and not in the stack -/
structure Rom (u : ULay) (wr : Word → Bool) (K : Word → Prop) : Prop where
  wr : ∀ x, K x → wr x = false
  kv : ∀ x, K x → x.toNat < u.int.kv ∨ u.int.kv + 8 * 131463 ≤ x.toNat
  int : ∀ x, K x → x.toNat < u.int.top - 96 ∨ u.int.top ≤ x.toNat
  ksp : ∀ x, K x → x.toNat < u.ksp ∨ u.ksp + 8 ≤ x.toNat
  own : ∀ x, K x → x.toNat < u.lo ∨ u.hi ≤ x.toNat
section
variable [End] {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word}
  {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 b : Proc} {K : Word → Prop}
theorem inside_keeps {m1 l o s0 mem1 c} (P : OneCpu.Placed u code) (Rm : Rom u wr K) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) {b'} (g : Go u code b (some b')) : ∀ x, K x → b'.st.mem x = b.st.mem x := fun x k => by
  have Cd := (OneCpu.call_known I.hist).1
  have h1 := Cd.lo; have h2 := Cd.hi
  have o : OneCpu.Out u (s0.g 7) x := ⟨Rm.kv x k, Rm.int x k, Rm.ksp x k, by have := Rm.own x k; omega⟩
  rcases I.go P g with ⟨_, _, I'⟩ | ⟨_, _, B⟩
  · exact (I'.stay x o).trans (I.stay x o).symm
  · exact (B.stay x o).trans (I.stay x o).symm
/-- **No step changes the code**, whoever makes it -/
theorem Mid.keeps (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) (Rm : Rom u wr K) (M : Mid X img u y N top rd wr sb C cc gate b0 b) {b'} (g : Go u code b (some b')) :
    ∀ x, K x → b'.st.mem x = b.st.mem x := by
  have io : ∀ {s0 w} {k : Call} {mem1 c}, Trap.Entry.Port.Roomy u (s0.g 7) → s0.cr3 = Trap.Entry.kcr3 → s0.X = X → OneCpu.Doing y u 0 s0 w k mem1 b c → ∀ x, K x → b'.st.mem x = b.st.mem x := fun {s0 w k mem1 c} on_ cr eX D x kx => by
    have q : x.toNat + 48 < s0.g 7 ∨ s0.g 7 ≤ x.toNat := by have := Rm.own x kx; have := on_.2; omega
    obtain ⟨_, _, ⟨_, _, D'⟩ | ⟨_, _, D'⟩⟩ := D.go A.io (eX ▸ A.tab) cr on_ g
    all_goals exact (D'.mem x q).trans (D.mem x q).symm
  cases M with
  | user K' big I => exact inside_keeps A.user_ Rm I g
  | io K' big on_ D => exact io on_ K'.calm.cr3 rfl D
  | kern K' big =>
    rcases K'.next Ck hi A big with (z | h | h | h | h) | h
    · exact absurd g (ended_stops A.stop ⟨K'.calm.prog, z⟩)
    · obtain ⟨_, I, _⟩ := K'.enter Ck hi A big h
      exact inside_keeps A.user_ Rm I g
    · obtain ⟨D, on_⟩ := K'.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
      exact io on_ K'.calm.cr3 rfl D
    · obtain ⟨D, on_⟩ := K'.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
      exact io on_ K'.calm.cr3 rfl D
    · obtain ⟨D, on_⟩ := K'.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact io on_ K'.calm.cr3 rfl D
    · exact fun x k => OneCpu.step_rom ((K'.ran A h).2.2 b' g).2 (Rm.wr x k)
omit [End] in
/-- the kernel can read all of its gigabyte, through the page tables that are in use -/
theorem Mid.free (T : KTab X) (M : Mid X img u y N top rd wr sb C cc gate b0 b) : OneCpu.Free b := by
  cases M with
  | kern K _ => exact K.calm.free
  | user _ _ I => exact fun a h h' acc => OneCpu.at_of I.sees h h' acc
  | io K _ _ D => exact (D.calm T K.calm.cr3).free

/-! ## Part 3. Main theorems -/
/-- **The bytes `K` of the memory `m` are the code**: whenever they are there, and the kernel can read its memory, the bytes at the address of an instruction mean this instruction -/
def Reads (code : XCode) (K : Word → Prop) (m : Word → BitVec 8) : Prop := ∀ b : Proc, OneCpu.Free b → (∀ x, K x → b.st.mem x = m x) → ∀ a x, code a = some x → fetch b a = some x
/-- **The kernel as bytes, from the first instruction of compiled code on, for ever** -/
theorem bytes_works {m : Word → BitVec 8} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) (Rm : Rom u wr K) (F : Reads code K m) (s0 : ∀ x, K x → b0.st.mem x = m x) : WorksB X img u y b0 := by
  have ag : ∀ b, Mid X img u y N top rd wr sb C cc gate b0 b → (∀ x, K x → b.st.mem x = m x) → b.prog = none → ∀ x, code b.ip = some x → fetch b b.ip = some x := fun b M s _ x c => F b (M.free A.tab) s _ x c
  have eq : ∀ b, Mid X img u y N top rd wr sb C cc gate b0 b → (∀ x, K x → b.st.mem x = m x) → ¬ Go u code b none → b.prog = none → code b.ip = fetch b b.ip := fun b M s n p => by
    cases c : code b.ip with
    | none => exact absurd (.mk (Trap.Entry.Port.Own.refl _) (.lost p c)) n
    | some x => exact (ag b M s p x c).symm
  have key : ∀ {n b}, RunsB u b0 n b → n ≤ 2 ^ 64 → Runs u code b0 n b ∧ ∀ x, K x → b.st.mem x = m x := fun {n b} R => by
    induction R with
    | nil => exact fun _ => ⟨.nil, s0⟩
    | @snoc n y z _ ne g ih =>
      intro big
      obtain ⟨R, s⟩ := ih (by omega)
      have St := R.inv Ck hi A (by omega)
      have M := St.mid (by omega)
      rcases St.all Ck hi A big with E | ⟨nn, _, _⟩
      · exact absurd E ne
      · have g := Decode.go_same (fun p => (eq _ M s nn p).symm) g
        exact ⟨.snoc R g, fun x k => (M.keeps Ck hi A Rm g x k).trans (s x k)⟩
  intro n b R big
  obtain ⟨R, s⟩ := key R (Nat.le_of_lt big)
  have M := (R.inv Ck hi A (Nat.le_of_lt big)).mid (Nat.le_of_lt big)
  obtain ⟨w1, _, w3, w4⟩ := Ck.works hi ⟨top, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, A⟩ n b R big
  refine ⟨w1.imp id fun ⟨n, b', g⟩ => ⟨fun g' => n (Decode.go_same (fun p => (eq _ M s n p).symm) g'), b', Decode.go_same (eq _ M s n) g⟩, ?_, w3, w4⟩
  exact along_bytes (R := fun b => ∀ x, K x → b.st.mem x = m x) (back_along Ck hi A R (Nat.le_of_lt big)) s ag fun b b' M s g x k => (M.keeps Ck hi A Rm g x k).trans (s x k)
/-- **... and from the last two instructions of the start-up code on**, if the bytes in `b` are the code -/
theorem bytes_called {a a1 : Word} (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (Q : WaitsAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 a a1 b) (Rm : Rom u wr K) (F : Reads code K b.st.mem) :
    LeadsB u (fun b0 => WorksB X img u y b0 ∧ b0.port.wire = b.port.wire) b :=
  (along_bytes (R := fun _ => True) (called_at Q) trivial (fun b' U _ _ x c => F b' U.1.free (fun x k => U.2 x (Rm.wr x k)) _ x c) fun _ _ _ _ _ => trivial).imp fun _ ⟨A, w, U⟩ => ⟨bytes_works Ck hi A Rm F fun x k => U.2 x (Rm.wr x k), w⟩
end

/-! ## Part 4. The bytes of a list of instructions -/
/-- all instructions of the kernel: address, instruction, address of the next one -/
def Spots.items (S : Spots) {N : Nat} (ok : S.Fine N) (p : X86.Asm.program) : List (Word × XOp × Word) := (S.whole ok p).flatMap Linked.items
/-- `Linked.items`, adding up the lengths on the way: a form that is faster to compute -/
def runOf (a : Nat) : List Nat → List XOp → List (Word × XOp × Word)
  | _, [] => []
  | n :: ns, o :: l => (W a, o, W (a + n)) :: runOf (a + n) ns l
  | [], o :: l => (W a, o, W a) :: runOf a [] l
theorem run_from (a : Nat) : ∀ (l : List XOp) (pre ns : List Nat), (l.zipIdx pre.length).map (fun x => (W (a + ((pre ++ ns).take x.2).sum), x.1, W (a + ((pre ++ ns).take (x.2 + 1)).sum))) = runOf (a + pre.sum) ns l
  | [], _, ns => by unfold runOf; rfl
  | o :: l, pre, [] => by
    have h := run_from a l (pre ++ [0]) []
    simp only [List.append_nil, List.length_append, List.length_singleton, List.sum_append, List.sum_singleton, Nat.add_zero] at h
    unfold runOf
    rw [List.zipIdx_cons, List.map_cons, ← h, List.append_nil, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_succ _)]
    refine congrArg _ (List.map_congr_left fun x m => ?_)
    have g : pre.length + 1 ≤ x.2 := (List.mem_zipIdx (x := x.1) (i := x.2) m).1
    rw [List.take_of_length_le (l := pre) (by omega), List.take_of_length_le (l := pre) (by omega), List.take_of_length_le (l := pre ++ [0]) (by simp; omega), List.take_of_length_le (l := pre ++ [0]) (by simp; omega)]
    simp
  | o :: l, pre, n :: ns => by
    have h := run_from a l (pre ++ [n]) ns
    rw [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton, List.append_assoc, List.singleton_append, ← Nat.add_assoc] at h
    unfold runOf
    rw [List.zipIdx_cons, List.map_cons, ← h]
    refine congrArg (· :: _) ?_
    dsimp only
    rw [List.take_left' rfl, List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]
    simp [Nat.add_assoc]
theorem items_run (x : Linked.Place × List XOp) : Linked.items x = runOf x.1.1 x.1.2 x.2 := run_from x.1.1 x.2 [] x.1.2
/-- all instructions, in the faster form -/
def Spots.quick (S : Spots) {N : Nat} (ok : S.Fine N) (p : X86.Asm.program) : List (Word × XOp × Word) := (S.whole ok p).flatMap fun x => runOf x.1.1 x.1.2 x.2
theorem quick_is (S : Spots) {N : Nat} (ok : S.Fine N) (p : X86.Asm.program) : S.quick ok p = S.items ok p := by unfold Spots.quick Spots.items; congr 1; funext x; exact (items_run x).symm
/-- their bytes as the assembler in `Decode.lean` makes them, each with its address; and the constants of 64 bits `cs` that some instructions read from memory.  Nothing is proved about this function, only about its results (`agree`) -/
def textOf (cs : List (Nat × Nat)) (l : List (Word × XOp × Word)) : List (Nat × List Nat) := l.map (fun e => (e.1.toNat, enc cs e.1.toNat e.2.2.toNat e.2.1)) ++ cs.map fun c => (c.1, le 8 c.2)
/-- the memory `m` contains all these bytes -/
def Holds (l : List (Nat × List Nat)) (m : Word → BitVec 8) : Prop := ∀ x ∈ l, Has m x.1 x.2
/-- **The check**: the bytes `t` are these instructions, one after the other, and then the constants `cs` -/
def agree (cs : List (Nat × Nat)) : List (Word × XOp × Word) → List (Nat × List Nat) → Bool
  | [], t => decide (t = cs.map fun c => (c.1, le 8 c.2)) && cs.all fun c => decide (c.2 < 2 ^ 64)
  | e :: l, b :: t => bif right cs b.2 (W b.1) e.2.1 e.2.2 && decide (e.1 = W b.1) then agree cs l t else false
  | _ :: _, [] => false
theorem agree_at {cs : List (Nat × Nat)} : ∀ {l : List (Word × XOp × Word)} {t : List (Nat × List Nat)}, agree cs l t = true → (∀ e ∈ l, ∃ b ∈ t, right cs b.2 (W b.1) e.2.1 e.2.2 = true ∧ e.1 = W b.1) ∧ ∀ c ∈ cs, (c.1, le 8 c.2) ∈ t ∧ c.2 < 2 ^ 64
  | [], t, h => by
    unfold agree at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(fun _ m => by cases m), fun c m => ⟨h.1 ▸ List.mem_map.2 ⟨c, m, rfl⟩, of_decide_eq_true (List.all_eq_true.1 h.2 c m)⟩⟩
  | e :: l, b :: t, h => by
    unfold agree at h
    cases q : right cs b.2 (W b.1) e.2.1 e.2.2 && decide (e.1 = W b.1) with
    | false => rw [q] at h; cases h
    | true =>
      rw [q] at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at q
      obtain ⟨h1, h2⟩ := agree_at (show agree cs l t = true from h)
      refine ⟨fun x m => ?_, fun c m => ⟨List.mem_cons_of_mem _ (h2 c m).1, (h2 c m).2⟩⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨b, List.mem_cons_self, q⟩
      · obtain ⟨b', m', r⟩ := h1 x m; exact ⟨b', List.mem_cons_of_mem _ m', r⟩
  | _ :: _, [], h => by cases h
/-- the addresses from `r0` to `r1` -/
def Between (r0 r1 : Nat) (x : Word) : Prop := r0 ≤ x.toNat ∧ x.toNat < r1
theorem le_len : ∀ n v, (le n v).length = n | 0, _ => rfl | n + 1, v => by unfold Decode.le; rw [List.length_cons, le_len]
theorem le_at : ∀ (n v j : Nat), j < n → (le n v)[j]? = some (v / 256 ^ j % 256)
  | n + 1, v, 0, _ => by unfold Decode.le; simp
  | n + 1, v, j + 1, h => by unfold Decode.le; rw [List.getElem?_cons_succ, le_at n _ j (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
theorem has_same {m m' : Word → BitVec 8} {r0 r1 a : Nat} {l : List Nat} (h : Has m a l) (s : ∀ x, Between r0 r1 x → m' x = m x) (h0 : r0 ≤ a) (h1 : a + l.length ≤ r1) (h2 : r1 ≤ 2 ^ 64) : Has m' a l := fun j x e => by
  have := (List.getElem?_eq_some_iff.1 e).1
  rw [s _ (by unfold Between; rw [W_nat (by omega)]; omega)]; exact h j x e
/-- **If the memory contains the bytes, the machine that executes bytes finds the code** -/
theorem reads_of {cs : List (Nat × Nat)} {r0 r1 : Nat} {l : List (Linked.Place × List XOp)} {t : List (Nat × List Nat)} {m : Word → BitVec 8} (B : agree cs (l.flatMap Linked.items) t = true) (R : (t.all fun e => decide (r0 ≤ e.1) && decide (e.1 + e.2.length ≤ r1)) = true)
    (H : Holds t m) (h0 : KV ≤ r0) (h1 : r1 ≤ KV + 2 ^ 30) : Reads (Linked.codeOf l) (Between r0 r1) m := fun b V s a x c => by
  have kv := OneCpu.kv_num
  obtain ⟨A1, A2⟩ := agree_at B
  have rg : ∀ e ∈ t, r0 ≤ e.1 ∧ e.1 + e.2.length ≤ r1 := fun e m => by simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.1 R e m
  unfold Linked.codeOf at c
  cases f : (l.flatMap Linked.items).find? fun e => e.1 == a with
  | none => rw [f] at c; cases c
  | some e =>
    rw [f] at c; cases c
    obtain rfl : e.1 = a := by simpa using List.find?_some f
    obtain ⟨z, mz, q1, q2⟩ := A1 e (List.mem_of_find?_eq_some f)
    obtain ⟨g1, g2⟩ := rg z mz
    rw [q2]
    refine Decode.fetch_right q1 (has_same (H z mz) s g1 g2 (by omega)) fun k mk => ?_
    obtain ⟨n1, n2⟩ := A2 k mk
    obtain ⟨g3, g4⟩ := rg _ n1
    rw [le_len] at g4
    have hz := has_same (H _ n1) s g3 (by rw [le_len]; exact g4) (by omega)
    refine ⟨OneCpu.rdN_of 8 k.1 k.2 n2 fun j lj => BitVec.eq_of_toNat_eq ?_, V.read (by omega) (by omega)⟩
    rw [hz j _ (le_at 8 k.2 j lj), BitVec.toNat_ofNat]
/-- each piece ends before the next one begins -/
def chain : List (Nat × List Nat) → Bool
  | a :: b :: l => decide (a.1 + a.2.length ≤ b.1) && chain (b :: l)
  | [a] => decide (a.1 + a.2.length < 2 ^ 64)
  | [] => true
/-- a memory with other bytes at these places -/
def withBytes (l : List (Nat × List Nat)) (m : Word → BitVec 8) : Word → BitVec 8 := l.foldr (fun e m x => if e.1 ≤ x.toNat ∧ x.toNat < e.1 + e.2.length then BitVec.ofNat 8 (e.2.getD (x.toNat - e.1) 0) else m x) m
theorem with_low (m : Word → BitVec 8) : ∀ {l : List (Nat × List Nat)} {e : Nat × List Nat}, chain (e :: l) = true → e.1 + e.2.length < 2 ^ 64 ∧ ∀ z ∈ l, e.1 + e.2.length ≤ z.1
  | [], e, h => ⟨of_decide_eq_true h, fun _ m => by cases m⟩
  | z :: l, e, h => by
    unfold chain at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := with_low m h.2
    exact ⟨by omega, fun q mq => by rcases List.mem_cons.1 mq with rfl | mq; exact h.1; have := b q mq; omega⟩
theorem chain_tail {e : Nat × List Nat} {l : List (Nat × List Nat)} (h : chain (e :: l) = true) : chain l = true := by
  cases l with
  | nil => rfl
  | cons z l => unfold chain at h; rw [Bool.and_eq_true] at h; exact h.2
theorem chain_end (m : Word → BitVec 8) : ∀ {l : List (Nat × List Nat)}, chain l = true → ∀ z ∈ l, z.1 + z.2.length < 2 ^ 64
  | [], _, _, h => by cases h
  | e :: l, h, z, mz => by
    rcases List.mem_cons.1 mz with rfl | mz
    · exact (with_low m h).1
    · exact chain_end m (chain_tail h) z mz
/-- **There is such a memory**, and it is `m` everywhere else -/
theorem with_holds (m : Word → BitVec 8) : ∀ {l : List (Nat × List Nat)}, chain l = true → l.all (fun e => e.2.all fun v => decide (v < 256)) = true → Holds l (withBytes l m)
  | [], _, _ => fun _ h => by cases h
  | e :: l, h, s => fun z mz j v ev => by
    obtain ⟨a, b⟩ := with_low m h
    rw [List.all_cons, Bool.and_eq_true] at s
    have hl := chain_tail h
    have lj := (List.getElem?_eq_some_iff.1 ev).1
    show (if _ then _ else withBytes l m _ : BitVec 8).toNat = v
    rcases List.mem_cons.1 mz with rfl | mz
    · rw [W_nat (by omega), if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, ev, Option.getD_some, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (of_decide_eq_true (List.all_eq_true.1 s.1 v (List.mem_of_getElem? ev)))
    · have ih := with_holds m hl s.2 z mz j v ev
      have := b z mz
      have big := chain_end m hl z mz
      rw [W_nat (by omega), if_neg (by omega), ← W_nat (p := z.1 + j) (by omega)]
      rw [W_nat (p := z.1 + j) (by omega)]; exact ih
theorem with_far (m : Word → BitVec 8) {r0 r1 : Nat} {x : Word} (h : ¬ Between r0 r1 x) : ∀ {l : List (Nat × List Nat)}, (l.all fun e => decide (r0 ≤ e.1) && decide (e.1 + e.2.length ≤ r1)) = true → withBytes l m x = m x
  | [], _ => rfl
  | e :: l, s => by
    rw [List.all_cons, Bool.and_eq_true] at s
    have q := s.1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at q
    show (if _ then _ else withBytes l m x) = _
    rw [if_neg (by unfold Between at h; omega)]; exact with_far m h s.2

/-! ## Part 5. The code doesn't depend on the contents of static data

  The kernel's program contains the image of the first process, which is any image.  Lean's kernel computes fast only with closed terms; so the check is run for the program with an image of zeros, and carried over. -/
section
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib
/-- a definition without the contents of a variable -/
def bare1 (d : AST.ident × AST.globdef X86.Asm.fundef Unit) : AST.ident × AST.globdef X86.Asm.fundef Unit := (d.1, match d.2 with | .Gvar v => .Gvar { v with gvar_init := [] } | g => g)
def bare (p : X86.Asm.program) : X86.Asm.program := { p with prog_defs := p.prog_defs.map bare1 }
def bareR : Errors.res X86.Asm.program → Errors.res X86.Asm.program | .OK p => .OK (bare p) | .Error e => .Error e
theorem bare_env : ∀ (l : List (AST.ident × AST.globdef X86.Asm.fundef Unit)) (g g' : Lower.AGe), g'.genv_next = g.genv_next → (∀ id, Genv.find_symbol g' id = Genv.find_symbol g id) → (∀ b f, Genv.find_def g' b = some (.Gfun f) ↔ Genv.find_def g b = some (.Gfun f)) →
    (∀ id, Genv.find_symbol (Genv.add_globals g' (l.map bare1)) id = Genv.find_symbol (Genv.add_globals g l) id) ∧ ∀ b f, Genv.find_def (Genv.add_globals g' (l.map bare1)) b = some (.Gfun f) ↔ Genv.find_def (Genv.add_globals g l) b = some (.Gfun f)
  | [], _, _, _, h2, h3 => ⟨h2, h3⟩
  | d :: l, g, g', h1, h2, h3 => by
    refine bare_env l (Genv.add_global g d) (Genv.add_global g' (bare1 d)) (congrArg CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.succ h1) (fun id => ?_) fun b f => ?_
    · show Maps.PTree.get id (Maps.PTree.set d.1 g'.genv_next g'.genv_symb) = Maps.PTree.get id (Maps.PTree.set d.1 g.genv_next g.genv_symb)
      by_cases e : id = d.1
      · subst e; rw [Maps.PTree.gss, Maps.PTree.gss, h1]
      · rw [Maps.PTree.gso _ _ e, Maps.PTree.gso _ _ e]; exact h2 id
    · show Maps.PTree.get b (Maps.PTree.set g'.genv_next (bare1 d).2 g'.genv_defs) = _ ↔ Maps.PTree.get b (Maps.PTree.set g.genv_next d.2 g.genv_defs) = _
      rw [h1]
      by_cases e : b = g.genv_next
      · subst e
        rw [Maps.PTree.gss, Maps.PTree.gss]
        unfold bare1
        cases d.2 with
        | Gfun f' => exact Iff.rfl
        | Gvar v => constructor <;> (intro h; cases h)
      · rw [Maps.PTree.gso _ _ e, Maps.PTree.gso _ _ e]; exact h3 b f
theorem bare_finds (p : X86.Asm.program) : (∀ id, Genv.find_symbol (Ge (bare p)) id = Genv.find_symbol (Ge p) id) ∧ ∀ b, Genv.find_funct_ptr (Ge (bare p)) b = Genv.find_funct_ptr (Ge p) b := by
  obtain ⟨a, b⟩ := bare_env p.prog_defs (Genv.empty_genv X86.Asm.fundef Unit p.prog_public) (Genv.empty_genv X86.Asm.fundef Unit p.prog_public) rfl (fun _ => rfl) fun _ _ => Iff.rfl
  refine ⟨a, fun x => Option.ext fun f => ?_⟩
  exact (Genv.find_funct_ptr_iff _ _ _ _ _).trans ((b x f).trans (Genv.find_funct_ptr_iff _ _ _ _ _).symm)
/-- two programs with the same names and functions have the same code -/
theorem whole_same (S : Spots) {N : Nat} (ok : S.Fine N) {p q : X86.Asm.program} (h1 : ∀ id, Genv.find_symbol (Ge p) id = Genv.find_symbol (Ge q) id) (h2 : ∀ b, Genv.find_funct_ptr (Ge p) b = Genv.find_funct_ptr (Ge q) b) (h3 : p.prog_main = q.prog_main) : S.whole ok p = S.whole ok q := by
  have m : mainB p = mainB q := by unfold mainB; rw [h1, h3]
  have bo : Loads.body p = Loads.body q := funext fun b => by unfold Loads.body; rw [h2]
  have be : ∀ sb, Loads.before p sb = Loads.before q sb := fun sb => funext fun b => funext fun k => by unfold Loads.before; rw [bo]
  have c : ∀ sb base off, Loads.C p sb base off = Loads.C q sb base off := fun sb base off => funext fun b => funext fun o => by unfold Loads.C; rw [be]
  have s : ∀ a, Loads.sym p a = Loads.sym q a := fun a => funext fun id => by unfold Loads.sym; rw [h1]
  have e : ∀ sb base off, Loads.ent p sb base off = Loads.ent q sb base off := fun sb base off => funext fun id => by unfold Loads.ent; rw [h1, c]
  have la : ∀ sb base off, Loads.lab p sb base off = Loads.lab q sb base off := fun sb base off => funext fun b => funext fun l => by unfold Loads.lab; rw [bo, c]
  have f : ∀ sb base off a, Loads.flat p sb base off a = Loads.flat q sb base off a := fun sb base off a => funext fun b => by unfold Loads.flat; rw [bo]; congr 1; funext i; unfold Loads.ops; rw [e, s, la]
  unfold Spots.whole
  rw [m, f]
theorem items_bare (S : Spots) {N : Nat} (ok : S.Fine N) {p q : X86.Asm.program} (h : bare p = bare q) : S.items ok p = S.items ok q := by
  have g : ∀ p, S.whole ok (bare p) = S.whole ok p := fun p => whole_same S ok (bare_finds p).1 (bare_finds p).2 rfl
  unfold Spots.items
  rw [← g p, ← g q, h]
end
end KernelRuns
#print axioms KernelRuns.bytes_works
#print axioms KernelRuns.bytes_called
#print axioms KernelRuns.reads_of
#print axioms KernelRuns.with_holds
