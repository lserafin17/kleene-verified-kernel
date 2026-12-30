-- SPDX-License-Identifier: Apache-2.0
/-
  The two halves of the kernel meet.  `KernelMain.lean`: the kernel as one C program, which calls an external function `user`; what programs in user mode do is up to a `World`, and all that is
  asked of it is `Lawful`.  `UserCode.lean`: the machine code of `user`, on a model of the processor.

  Main theorems: `user_world`: whatever a run of the machine does, up to 2^64 calls of `user`, there is a lawful world that does the same in each of them;
  `user_call`: seen from the C program, each of them is a call of the external function in this world, in CompCert's sense; `user_story`: what the machine shows at these calls is a `Story`;
  `rounds_talk`, `rounds_said` and `told_said` about input and output: what is written and read in the rounds is what the programs ask for; `saidIn` computes from the rounds the characters among it, and it is what the C program writes.
-/
import KernelMain
import UserCode
open FailKAT
namespace MIR.Cl.KernelMain
open MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Cl.TrapC
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay Phase Round Rounds Hist handed reached_fits reached_regs)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- the words of the kernel's structure, as the C program has them -/
def wd (h : Heap Val) : Nat → Integers.int64 := fun i => L (num h i)
/-- a heap that consists of 131,463 words of 64 bits and the image -/
def Whole (img : Nat → Nat) (h : Heap Val) : Prop := (∀ i, i < 131463 → ∃ n : Nat, h (.ptr i) = some (.int n) ∧ n < 2 ^ 64) ∧ ∀ x, (∀ i, i < 131463 → x ≠ .ptr i) → h x = Trap.image 0 img x
theorem Whole.num_lt {img h} (W : Whole img h) {i} (l : i < 131463) : num h i < 2 ^ 64 := by
  obtain ⟨n, e, hn⟩ := W.1 i l; unfold num; rw [e]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Int.toNat_natCast _)) hn
/-- **nothing is lost** when the memory is seen as words -/
theorem Whole.shown {img h} (W : Whole img h) : h = shown img (wd h) := funext fun x => by
  cases x with
  | ptr a =>
    by_cases l : a < 131463
    · obtain ⟨n, e, hn⟩ := W.1 a l
      unfold KernelMain.shown arr wd num; dsimp only
      rw [if_pos (by omega), Nat.sub_zero, e]
      exact congrArg (fun k : Nat => some (Val.int k)) ((u64n_L (show ((n : Int).toNat) < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.le_of_eq (Int.toNat_natCast _)) hn)).trans (Int.toNat_natCast _)).symm
    · rw [W.2 _ fun i li e => l (by injection e with e; omega)]; exact (arr_ne (by omega)).symm
  | _ => exact W.2 _ fun _ _ => nofun
section
variable {X : X86.PMem} {img : Nat → Nat} {s : Trap.Mach}
theorem reached_whole (R : Trap.Reached 0 X (Trap.image 0 img) s) : Whole img s.h :=
  ⟨fun i l => by have := reached_fits R i l; rwa [Nat.zero_add] at this, (reached_cells R).2.2⟩
theorem stored_whole (R : Trap.Reached 0 X (Trap.image 0 img) s) : Whole img (Trap.storeRegs 0 s.r s.h) := by
  refine ⟨fun i l => ?_, fun x n => ?_⟩
  · by_cases c : 0 + 131141 ≤ i ∧ i < 0 + 131141 + 18
    · exact ⟨s.r (i - (0 + 131141)), if_pos c, reached_regs R _ (by omega)⟩
    · obtain ⟨n, e, hn⟩ := (reached_whole R).1 i l
      exact ⟨n, (if_neg c : _).trans e, hn⟩
  · rw [← (reached_whole R).2 x n]
    cases x with
    | ptr a => exact arr_ne (by have : ¬ a < 131463 := fun l => n a l rfl; omega)
    | _ => rfl
theorem reached_c (R : Trap.Reached 0 X (Trap.image 0 img) s) : s.c < 2 ^ 64 := by
  obtain ⟨S, K, I, _⟩ := R.inv
  rw [I.top]; unfold St.cr3; split
  · decide
  · have := Trap.root_le I.sys.good.1 (I.cur_live (by have := I.ok.cur; omega)); omega
/-- the state in which `user` is called is one that an event can show -/
theorem handed_shown {h c} (R : Trap.Reached 0 X (Trap.image 0 img) (handed 0 X h c)) : handed 0 X h c = machOf X img (wd h) (L c) := by
  have e := (reached_whole R).shown
  have hc : u64n (L c) = c := u64n_L (reached_c R)
  show (⟨X, h, Trap.loadRegs 0 h, c⟩ : Trap.Mach) = ⟨X, shown img (wd h), Trap.loadRegs 0 (shown img (wd h)), u64n (L c)⟩
  rw [hc, ← show h = shown img (wd h) from e]
/-- what is known about each round -/
structure Good (X : X86.PMem) (img : Nat → Nat) (R : Round) (s1 : Trap.Mach) : Prop where
  ok : R.ok 0 X s1
  call : Trap.Reached 0 X (Trap.image 0 img) (handed 0 X R.h R.c)
  after : Trap.Reached 0 X (Trap.image 0 img) s1
theorem rounds_good {l o s'} (O : Rounds 0 X s l o s') (R0 : Trap.Reached 0 X (Trap.image 0 img) s) : ∀ R ∈ l, ∃ s1, Good X img R s1 := by
  induction O with
  | nil => exact fun _ h => by cases h
  | snoc O ok T st ih =>
    intro R h
    rcases List.mem_append.1 h with h | h
    · exact ih R h
    · cases List.mem_singleton.1 h
      obtain ⟨_, L⟩ := O.life R0
      have R1 := reached_life R0 L
      obtain ⟨_, L', _⟩ := ok.2.1
      exact ⟨_, ok, R1, reached_life R1 L'⟩
end

/-! ## The world -/
section
variable {X : X86.PMem} {img : Nat → Nat}
/-- the world whose calls number 0, 1, 2, ... do what the rounds in the list did.  The number is the event value `r`: what the kernel doesn't know.  Everything else in it is a world in which programs do nothing. -/
noncomputable def worldFrom (X : X86.PMem) (img : Nat → Nat) (rs : List Round) : World := fun ws c r =>
  open Classical in
  if h : ∃ (i : Nat) (R : Round), rs[i]? = some R ∧ r = .EVlong (L i) ∧ ws = wordsOf 131463 (wd R.h) ∧ c = L R.c then (wd h.choose_spec.choose.h', L h.choose_spec.choose.why)
  else worldOf X img (fun _ _ => ([], 1)) ws c r
theorem worldFrom_does {rs : List Round} (n : rs.length ≤ 2 ^ 64) {i : Nat} {R : Round} (e : rs[i]? = some R) :
    worldFrom X img rs (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L i)) = (wd R.h', L R.why) := by
  have h : ∃ (i' : Nat) (R' : Round), rs[i']? = some R' ∧ eventval.EVlong (L i) = .EVlong (L i') ∧ wordsOf 131463 (wd R.h) = wordsOf 131463 (wd R'.h) ∧ L R.c = L R'.c := ⟨i, R, e, rfl, rfl, rfl⟩
  unfold worldFrom
  rw [dif_pos h]
  obtain ⟨a, b, _⟩ := h.choose_spec.choose_spec
  have li : i < rs.length := (List.getElem?_eq_some_iff.1 e).1
  have lj : h.choose < rs.length := (List.getElem?_eq_some_iff.1 a).1
  injection b with b
  have b := congrArg u64n b
  rw [u64n_L (by omega), u64n_L (by omega)] at b
  have : h.choose_spec.choose = R := by
    have a' := (congrArg (fun j : Nat => rs[j]?) b).symm.trans e
    exact Option.some.inj (a.symm.trans a')
  rw [this]
theorem worldFrom_lawful (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {rs : List Round} (g : ∀ R ∈ rs, ∃ s1, Good X img R s1) : Lawful X img (worldFrom X img rs) := by
  intro w c r nz
  by_cases h : ∃ (i : Nat) (R : Round), rs[i]? = some R ∧ r = .EVlong (L i) ∧ wordsOf 131463 w = wordsOf 131463 (wd R.h) ∧ c = L R.c
  · have eU : worldFrom X img rs (wordsOf 131463 w) c r = (wd h.choose_spec.choose.h', L h.choose_spec.choose.why) := dif_pos h
    rw [eU]
    obtain ⟨a, _, b, d⟩ := h.choose_spec.choose_spec
    generalize h.choose_spec.choose = R at a b d
    obtain ⟨s1, G⟩ := g R (List.mem_of_getElem? a)
    have em : machOf X img w c = handed 0 X R.h R.c := by
      rw [handed_shown G.call, d]
      have : shown img w = shown img (wd R.h) := arr_congr fun i l => by
        rw [wordsOf_inj b i l]
      unfold machOf; rw [this]
    obtain ⟨_, ⟨as, l, u⟩, e, _⟩ := G.ok
    refine ⟨as, s1, em ▸ l, u, fun i li => ?_⟩
    have W := stored_whole G.after
    show u64n (L (num R.h' i)) = _
    rw [e]; exact u64n_L (W.num_lt li)
  · have eU : worldFrom X img rs (wordsOf 131463 w) c r = worldOf X img (fun _ _ => ([], 1)) (wordsOf 131463 w) c r := dif_neg h
    rw [eU]
    exact worldOf_lawful X img hi _ w c r nz
/-- the event of a call: all that is in the kernel's memory, CR3, and the number of the call -/
def callEvent (i : Nat) (R : Round) : event := handover userName 131463 (wd R.h) (L R.c) (.EVlong (L i))
/-- the events of rounds that are numbered from `n` on -/
def events : Nat → List Round → List event | _, [] => [] | n, R :: l => callEvent n R :: events (n + 1) l
theorem events_snoc : ∀ (l : List Round) n R, events n (l ++ [R]) = events n l ++ [callEvent (n + l.length) R]
  | [], n, R => rfl
  | a :: l, n, R => by
    show callEvent n a :: events (n + 1) (l ++ [R]) = callEvent n a :: (events (n + 1) l ++ _)
    rw [events_snoc l, show n + 1 + l.length = n + (a :: l).length by rw [List.length_cons]; omega]
end

/-- **in the world `U` the calls number 0, 1, 2, ... do what the rounds `l` did**: from the same memory and with the same `c`, they leave the same memory and give the same answer -/
def Does (U : World) (l : List Round) : Prop := ∀ (i : Nat) (R : Round), l[i]? = some R → U (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L i)) = (wd R.h', L R.why)
theorem Does.front {U l R} (D : Does U (l ++ [R])) : Does U l := fun i Q e => D i Q (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e)
theorem Does.last {U l R} (D : Does U (l ++ [R])) : U (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L l.length)) = (wd R.h', L R.why) := D _ _ (by simp)

/-! ## Main theorems -/
section
variable {u : ULay} {X : X86.PMem} {img : Nat → Nat} {pc : Nat} {m0 : Trap.Mach} {l : List Round} {o : List Trap.Io} {ph : Phase}
theorem hist_begins {H0} (H : Hist u 0 X H0 pc m0 l o ph) : pc + 65536 ≤ 2 ^ 47 ∧ Trap.Boots 0 X H0 pc m0 := by
  induction H with
  | start B => exact ⟨B.room, B.boots⟩
  | go _ _ ih => exact ih
theorem hist_rounds {H0} (H : Hist u 0 X H0 pc m0 l o ph) : ∃ s, Rounds 0 X m0 l o s := by
  cases ph with
  | code s0 s => exact ⟨_, Trap.Entry.UserCode.history H⟩
  | back s0 s => exact ⟨_, (Trap.Entry.UserCode.history_back H).2.2.1⟩
  | done h => obtain ⟨m, _, _, O⟩ := Trap.Entry.UserCode.history_done H; exact ⟨m, O⟩
theorem hist_good (H : Hist u 0 X (Trap.image 0 img) pc m0 l o ph) : ∀ R ∈ l ++ ph.round, ∃ s1, Good X img R s1 := by
  obtain ⟨hp, B⟩ := hist_begins H
  have R0 := (Trap.boot_runs B hp).1
  intro R h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, O⟩ := hist_rounds H; exact rounds_good O R0 R h
  · cases ph with
    | back s0 s =>
      cases List.mem_singleton.1 h
      obtain ⟨_, _, O, s1, ok⟩ := Trap.Entry.UserCode.history_back H
      obtain ⟨_, L⟩ := O.life R0
      have R1 := reached_life R0 L
      obtain ⟨_, L', _⟩ := ok.2.1
      exact ⟨s1, ok, R1, reached_life R1 L'⟩
    | code => cases h
    | done => cases h
/-- **Whatever the machine does is what a lawful world does.**  The machine has run in any way, in which `user` has returned up to 2^64 times (`l`, and once more if it has just returned).
    Then there is a lawful world, so that `kernel_asm` speaks about it, in which the calls of `user` do the same.  And nothing is lost by looking at the memory as words. -/
theorem user_world (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Hist u 0 X (Trap.image 0 img) pc m0 l o ph) (n : (l ++ ph.round).length ≤ 2 ^ 64) :
    (∃ U, Lawful X img U ∧ Does U (l ++ ph.round)) ∧ ∀ R ∈ l ++ ph.round, R.h = shown img (wd R.h) ∧ R.h' = shown img (wd R.h') ∧ u64n (L R.c) = R.c ∧ R.c ≠ 0 ∧ u64n (L R.why) = R.why :=
  have g := hist_good H
  ⟨⟨worldFrom X img (l ++ ph.round), worldFrom_lawful hi g, fun i R e => worldFrom_does n e⟩, fun R h => by
    obtain ⟨s1, G⟩ := g R h
    have w := G.ok.2.2.2
    exact ⟨(reached_whole G.call).shown, by rw [G.ok.2.2.1]; exact (stored_whole G.after).shown, u64n_L (reached_c G.call), G.ok.1, u64n_L (by omega)⟩⟩
/-- **And in CompCert's sense it is a call of the external function `user`.**  If the C program calls it with a memory that contains the words of this round, then the function may return the answer that
    the machine code gives, with a memory that contains the words that it leaves; nothing else in the C program's memory has changed; and the event shows what was handed over. -/
theorem user_call {U : World} {i : Nat} {R : Round} (e : U (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L i)) = (wd R.h', L R.why)) {ge : Senv.t} {m : mem} {b : block} {ofs : Integers.ptrofs}
    (W : Words m b (Integers.Ptrofs.unsigned ofs) 131463 (wd R.h)) :
    ∃ m', ((outer U).external.sem userName userSg) ge [.Vptr b ofs, .Vlong (L R.c)] m [callEvent i R] (.Vlong (L R.why)) m' ∧ Words m' b (Integers.Ptrofs.unsigned ofs) 131463 (wd R.h') ∧
      ∀ ch b' z, (b' ≠ b ∨ intOfZ z + intOfZ (Memdata.size_chunk ch) ≤ intOfZ (Integers.Ptrofs.unsigned ofs) ∨ intOfZ (Integers.Ptrofs.unsigned ofs) + 8 * 131463 ≤ intOfZ z) →
        Mem.load ch m' b' z = Mem.load ch m b' z := by
  obtain ⟨m', p⟩ := puts_some (w := wd R.h') fun i l => (W i l).2
  have S := UserSem.intro (nm := userName) (n := 131463) (U := U) (ge := ge) b ofs (L R.c) m (wd R.h) (.EVlong (L i)) m' rfl trivial W (by rw [e]; exact p)
  rw [e] at S
  exact ⟨m', .inl ⟨⟨rfl, rfl⟩, S⟩, fun i l => ⟨puts_get p i l, puts_access p (W i l).2⟩, fun ch b' z h => puts_other p h⟩
theorem rounds_story {U s s'} (R0 : Trap.Reached 0 X (Trap.image 0 img) s) (O : Rounds 0 X s l o s') (D : Does U l) : Story X img U s (events 0 l) o s' := by
  induction O with
  | nil => exact .nil _
  | @snoc l o R s1 o1 r1 s' O ok T st ih =>
    obtain ⟨_, L⟩ := O.life R0
    have R1 := reached_life R0 L
    rw [events_snoc, Nat.zero_add]
    obtain ⟨nz, ⟨as, L', u⟩, eh, hw⟩ := ok
    have e := handed_shown R1
    refine Story.app (ih D.front) ?_
    have d := D.last
    have hy : u64n (U (wordsOf 131463 (wd R.h)) (Cl.L R.c) (.EVlong (Cl.L l.length))).2 = R.why := by rw [d]; exact u64n_L (by omega)
    rw [e, ← List.append_nil o1]
    refine .cons (by rw [u64n_L (show R.c < 2 ^ 64 from reached_c R1)]; exact nz) (e ▸ L') u (fun i li => ?_) (by rw [hy]; exact T) (by rw [hy]; exact st) (.nil _)
    rw [d]
    show u64n (Cl.L (num R.h' i)) = _
    rw [eh]; exact u64n_L ((stored_whole (reached_life R1 L')).num_lt li)
/-- **What the machine shows is a history of the running system**, as `kernel_asm` says it of the assembly program, in this world: the events of the rounds that are over, and then the state in which
    `user` is called, or in which no program can run any more. -/
theorem user_story {U} (H : Hist u 0 X (Trap.image 0 img) pc m0 l o ph) (D : Does U l) : ∃ s, Story X img U m0 (events 0 l) o s ∧
    match ph with | .code s0 _ | .back s0 _ => s = machOf X img (wd s0.h) (L (s0.g 4)) | .done h => s.c = 0 ∧ s.h = h := by
  obtain ⟨hp, B⟩ := hist_begins H
  have R0 := (Trap.boot_runs B hp).1
  have key : ∀ {h c}, Rounds 0 X m0 l o (handed 0 X h c) → ∃ s, Story X img U m0 (events 0 l) o s ∧ s = machOf X img (wd h) (L c) := fun O =>
    let ⟨_, L⟩ := O.life R0; ⟨_, rounds_story R0 O D, handed_shown (reached_life R0 L)⟩
  cases ph with
  | code s0 s => exact key (Trap.Entry.UserCode.history H)
  | back s0 s => exact key (Trap.Entry.UserCode.history_back H).2.2.1
  | done h => obtain ⟨m, z, e, O⟩ := Trap.Entry.UserCode.history_done H; exact ⟨m, rounds_story R0 O D, z, e⟩
/-! ## The console -/
/-- the registers that the code of `user` has stored in the kernel's structure -/
def frameOf (h : Heap Val) : Nat → Nat := fun i => num h (131141 + i)
/-- **the characters that the rounds `l` ask for**: each time that `user` returns because of system call 7 -/
def saidIn (l : List Round) : List Nat := l.flatMap fun R => Trap.said R.why (frameOf R.h')
theorem saidIn_snoc (l : List Round) (R) : saidIn (l ++ [R]) = saidIn l ++ Trap.said R.why (frameOf R.h') := by
  unfold saidIn; rw [List.flatMap_append]; exact congrArg _ (List.append_nil _)
theorem said_congr {why : Nat} {r r' : Nat → Nat} (h : ∀ i, i < 18 → r i = r' i) : Trap.said why r = Trap.said why r' := by
  unfold Trap.said; rw [(Trap.asked_congr h).2]
theorem stored_reg {r : Nat → Nat} {h : Heap Val} {i} (l : i < 18) : num (Trap.storeRegs 0 r h) (131141 + i) = r i := by
  unfold num Trap.storeRegs
  rw [show (131141 + i : Nat) = 0 + 131141 + i by omega, arr_get l]; exact Int.toNat_natCast _
theorem round_reg {R : Round} {s1 : Trap.Mach} (ok : R.ok 0 X s1) : ∀ i, i < 18 → frameOf R.h' i = s1.r i := fun i l => by unfold frameOf; rw [ok.2.2.1]; exact stored_reg l
theorem round_alone {R : Round} {s1 : Trap.Mach} (ok : R.ok 0 X s1) : Trap.Alone 0 R.h' ↔ Trap.Alone 0 s1.h := by rw [ok.2.2.1]; exact Trap.alone_store
/-- how often the rounds `l` ask for something, to write, to read, or to sleep when all others do -/
def talkIn (l : List Round) : Nat := l.countP fun R => decide (Trap.bidden 0 R.h' R.why (frameOf R.h') ≠ 256)
theorem talkIn_app (l l' : List Round) : talkIn (l ++ l') = talkIn l + talkIn l' := List.countP_append
theorem talkIn_one (R : Round) : talkIn [R] = if Trap.bidden 0 R.h' R.why (frameOf R.h') = 256 then 0 else 1 := by
  unfold talkIn; rw [List.countP_singleton]
  by_cases h : Trap.bidden 0 R.h' R.why (frameOf R.h') = 256
  · rw [if_pos h, decide_eq_false (fun n => n h)]; rfl
  · rw [if_neg h, decide_eq_true h]; rfl
/-- what is written or read in a round: as many things as it asks for, and the character that it asks to be written -/
theorem talks_log {h h' : Heap Val} {why : Nat} {r r1 r' : Nat → Nat} {o1} (T : Trap.Talks 0 h why r o1 r1) (A : Trap.Alone 0 h' ↔ Trap.Alone 0 h) (e : ∀ i, i < 18 → r' i = r i) : Trap.outs o1 = Trap.said why r' ∧ o1.length = if Trap.bidden 0 h' why r' = 256 then 0 else 1 := by
  refine ⟨T.outs.trans (said_congr e).symm, ?_⟩
  have d : (Trap.Dozes why r' ∧ Trap.Alone 0 h') ↔ (Trap.Dozes why r ∧ Trap.Alone 0 h) := by
    unfold Trap.Dozes; rw [e 0 (by decide), e 16 (by decide), A]
  have b : Trap.bidden 0 h' why r' = Trap.bidden 0 h why r := by
    unfold Trap.bidden
    rw [(Trap.asked_congr e).2]
    by_cases g : Trap.Dozes why r ∧ Trap.Alone 0 h
    · rw [if_pos g, if_pos (d.2 g)]
    · rw [if_neg g, if_neg (mt d.1 g)]
  rw [b]
  cases T with
  | quiet h n => unfold Trap.bidden; rw [if_neg n, if_pos h]; rfl
  | out h =>
    unfold Trap.bidden
    split
    · rfl
    · rw [if_neg (by omega)]; rfl
  | inp h => rw [Trap.bidden_asks.2 h]; rfl
  | rest h n => rw [Trap.bidden_rest.2 ⟨h, n⟩]; rfl
/-- **What is written and read in a history of the running system is what programs have asked for**, in the sense of `Trap.Talk`: each thing with the number of the process -/
theorem rounds_talk {s s'} (O : Rounds 0 X s l o s') : ∃ w, Trap.Talk 0 s s' w ∧ w.map Prod.snd = o := by
  induction O with
  | nil => exact ⟨[], .nil, rfl⟩
  | snoc O ok T st ih =>
    obtain ⟨w, h, e⟩ := ih
    obtain ⟨_, ⟨bs, L', u⟩, _, _⟩ := id ok
    exact ⟨_, h.app (round_talk L' u T st), by rw [List.map_append, map_snd, e]⟩
/-- the characters among it are what the rounds ask for -/
theorem rounds_said {s s'} (O : Rounds 0 X s l o s') : Trap.outs o = saidIn l ∧ o.length = talkIn l := by
  induction O with
  | nil => exact ⟨rfl, rfl⟩
  | snoc O ok T st ih =>
    have ⟨a, b⟩ := talks_log T (round_alone ok) (round_reg ok)
    exact ⟨by rw [outs_app, ih.1, a, saidIn_snoc], by rw [List.length_append, ih.2, b, talkIn_app, talkIn_one]⟩
/-- **`saidIn` is what programs have asked for**, in the sense of `Trap.Prints` -/
theorem rounds_prints {s s'} (R0 : Trap.Reached 0 X (Trap.image 0 img) s) (O : Rounds 0 X s l o s') : ∃ as w, Trap.Prints 0 s as s' w ∧ w.map Prod.snd = saidIn l := by
  obtain ⟨w, T, e⟩ := rounds_talk O
  obtain ⟨as, P⟩ := T.prints R0
  exact ⟨as, _, P, by rw [Trap.outsQ_snd, e]; exact (rounds_said O).1⟩
/-- **... and what the C program writes**, in a world in which `user` does what it did in these rounds, numbered from `n` on -/
theorem story_said {U s s'} {t : List event} {o : List Trap.Io} (h : Story X img U s t o s') : ∀ {n} {l : List Round}, (∀ i R, l[i]? = some R → U (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L (n + i : Nat))) = (wd R.h', L R.why)) →
    (∀ R ∈ l, ∃ s1, Good X img R s1) → t = events n l → Trap.outs o = saidIn l ∧ o.length = talkIn l := by
  induction h with
  | nil =>
    intro n l _ _ e
    cases l with
    | nil => exact ⟨rfl, rfl⟩
    | cons => cases e
  | @cons w c r as s1 o1 r1 s2 t o s' a L1 u lv T d h ih =>
    intro n l D g e
    cases l with
    | nil => cases e
    | cons R l =>
      obtain ⟨e1, e2⟩ := List.cons.inj e
      unfold callEvent at e1
      obtain ⟨a1, rfl, rfl⟩ := handover_inj e1
      have DR := D 0 R rfl
      have DR : U (wordsOf 131463 w) (L R.c) (.EVlong (L n)) = (wd R.h', L R.why) := a1.symm ▸ DR
      obtain ⟨g1, G⟩ := g R (.head _)
      have W := stored_whole G.after
      rw [← show R.h' = _ from G.ok.2.2.1] at W
      have hw : R.why < 4 := G.ok.2.2.2
      have q1 : ∀ i, i < 18 → frameOf R.h' i = s1.r i := fun i li => by
        have li' : 131141 + i < 131463 := by omega
        exact (((lv _ li').trans (stored_reg li)).symm.trans ((congrArg (fun q : (Nat → Integers.int64) × Integers.int64 => u64n (q.1 (131141 + i))) DR).trans (u64n_L (W.num_lt li')))).symm
      rw [DR, show u64n (Cl.L (R.why : Int)) = R.why from u64n_L (by omega)] at T
      have q2 : Trap.Alone 0 R.h' ↔ Trap.Alone 0 s1.h := (Trap.alone_congr fun i i1 i2 => by
        have li' : i < 131463 := by omega
        exact ((lv i li').symm.trans ((congrArg (fun q : (Nat → Integers.int64) × Integers.int64 => u64n (q.1 i)) DR).trans (u64n_L (W.num_lt li')))).symm).trans Trap.alone_store
      have ⟨b1, b2⟩ := talks_log T q2 q1
      have ⟨c1, c2⟩ := ih (n := n + 1) (l := l) (fun i Q q => by rw [show n + 1 + i = n + (i + 1) by omega]; exact D (i + 1) Q q) (fun Q q => g Q (.tail _ q)) e2
      exact ⟨by rw [outs_app, b1, c1]; rfl, by rw [List.length_append, b2, c2, show R :: l = [R] ++ l from rfl, talkIn_app, talkIn_one]⟩
theorem told_said {U s s'} {t : List event} (h : Told X img U s t s') {n} {l : List Round} (D : ∀ i R, l[i]? = some R → U (wordsOf 131463 (wd R.h)) (L R.c) (.EVlong (L (n + i : Nat))) = (wd R.h', L R.why))
    (g : ∀ R ∈ l, ∃ s1, Good X img R s1) (e : calls t = events n l) : chars t = saidIn l := (story_said h.story D g e).1
end
#print axioms user_world
#print axioms user_call
#print axioms user_story
#print axioms rounds_prints
#print axioms rounds_talk
#print axioms told_said
end MIR.Cl.KernelMain
