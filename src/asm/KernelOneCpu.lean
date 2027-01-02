-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The whole kernel on one processor with one memory of bytes, from its start, for ever.

  `OneCpu.lean` has the machine: registers of 64 bits, one memory of bytes with the page tables in it, CR3, programs in user mode, interrupts at any time, and a serial port.  There, one call of `user`, `putc`, `getc` or `rest` is treated.  `KernelCpu.lean` has the compiled kernel on such a memory, for ever, with each of these calls as one step.
  Here both are one run of the machine of `OneCpu.lean`, instruction by instruction: it begins with the first instruction of compiled code (`Booted`), and everything after that is a step of this machine.

    Part 1  the start                                  Part 4  one step
    Part 2  compiled code between two calls (`Kern`)   Part 5  main theorems
    Part 3  the calls and the returns

  Main theorems, for up to 2^64 calls of `user`, whatever programs do and whatever the port does: `never_fails` (no step fails, and there is always a next one, until the kernel has ended), `program_runs` (whenever a program runs, what the bytes show is a state of the running system of `Trap.lean`, with a history from `boot` on; and what has gone over the wire is what programs have asked for),
  `at_the_end` (it ends only when no process is left, with 0 in eax), `comes_back` (from everywhere, a program runs again after finitely many steps, or the kernel ends, or the kernel waits for the port, in `putc` or, while all programs sleep, in `rest`).
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import CallFacts
import KernelUser
import WholeAsm
import OneCpu
open MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Common.Behaviors (program_behaves)
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu)
open Trap.Entry.UserCode (ULay Kept Round Hist Called Begins entry)
open Trap.Entry.Port (PLay Call onWire Uart)
open OneCpu (Proc XCode Go Act)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
abbrev userF : AST.external_function := .EF_external userName userSg
abbrev putF : AST.external_function := .EF_external putName putSg
abbrev getF : AST.external_function := .EF_external getName getSg
abbrev restF : AST.external_function := .EF_external restName restSg

/-! ## Part 1. The start -/
/-- **The kernel is loaded and about to begin**, in the state `b`.  `ready`: compiled code, its data and its stack of `N` bytes below `top` are in memory, and rsp points to the address `stop`, to which the kernel returns at its end (`Ready` in `PlainWorld.lean`; for the start-up code that calls it, this is the address of the next instruction); `X`: what the kernel's own page tables contain, which are in frames 4092 to 4094 and in use;
    the instructions of compiled code, of `user`, `putc`, `getc` and `rest` are in the machine's code, and compiled code calls these four where they are; it may use only the kernel's gigabyte, and neither the kernel's own page tables nor the bytes that belong to `user` (`rights`, `own`);
    its stack is the part of the layout that `user` expects; and the global variable with the kernel's structure is where `user` has it -/
structure BootedAt [End] (X : X86.PMem) (u : ULay) (y : PLay) (code : XCode) (p : X86.Asm.program) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (m0 : mem) (adr0 : Values.block → Word) (b : Proc) : Prop where
  ready : Ready rd wr p sb top N sym ent C cc gate m0 adr0 b.st
  ip : b.ip = C sb Ptrofs.zero
  prog : b.prog = none
  df : b.df = false
  cr3 : b.cr3.toNat = Trap.Entry.kcr3
  tab : KTab X
  tables : OneCpu.Tables X b.st.mem
  rights : OneCpu.Rights rd wr cc
  carries : OneCpu.Carries code cc
  user_ : OneCpu.Placed u code
  io : OneCpu.PlacedIo u y code
  gates : ∀ a ef, gate a = some ef → (ef = userF → a = W (u.int.loc entry)) ∧ (ef = putF → a = W (y.loc (Call.put 0).start)) ∧ (ef = getF → a = W (y.loc Call.get.start)) ∧ (ef = restF → a = W (y.loc Call.rest.start))
  own : ∀ a, OneCpu.ownBytes u a = true → rd a = false
  low : u.lo + N ≤ top
  high : top ≤ u.hi
  al : top % 8 = 0
  heart_ : ∀ b, Genv.find_symbol (Ge p) heart = some b → adr0 b = W u.int.kv
  stop : code End.stop = none
  idt : b.idtr = u.mainT
/-- the same, wherever things are -/
def Booted [End] (X : X86.PMem) (u : ULay) (y : PLay) (code : XCode) (p : X86.Asm.program) (N : Nat) (b : Proc) : Prop := ∃ top rd wr sb sym ent C cc gate m0 adr0, BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b
/-- the kernel has come to its end: compiled code has returned to the address that was on the stack at the start -/
def Ended [End] (b : Proc) : Prop := b.prog = none ∧ b.ip = stop
open Classical in
/-- **A run**, and how often `user` has been entered in it -/
inductive Runs (u : ULay) (code : XCode) (x : Proc) : Nat → Proc → Prop
  | nil : Runs u code x 0 x
  | snoc {n y z} : Runs u code x n y → Go u code y (some z) → Runs u code x (n + if y.prog = none ∧ y.ip = W (u.int.loc entry) then 1 else 0) z

/-! ## Part 2. Compiled code between two calls -/
section
variable {img : Nat → Nat} {X : X86.PMem} {U : World} {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {u : ULay} {y : PLay} {code : XCode}
/-- what has been shown is something that can be seen at some moment -/
theorem sofar_of (K : Checks cf N img p) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {beh} (b : program_behaves (X86.Asm.semantics cf (outer U) p) beh) {t} (q : Seen beh t) : ∃ m0, Trap.Boots 0 X (Trap.image 0 img) pc m0 ∧ Sofar X img U m0 t := by
  obtain ⟨_, _, _, _, G⟩ := K.compiled
  obtain ⟨m0, B, k⟩ := kernel_asm G law hi (by decide) b
  refine ⟨m0, B, ?_⟩
  rcases k with ⟨t1, s, rfl, S, _⟩ | ⟨T, rfl, S⟩
  · obtain ⟨t2, e⟩ := q; exact S.start e
  · obtain ⟨n, rfl⟩ := q; exact S n
/-- the history goes on with the next call, as in `call_first` and `call_next` in `WholeAsm.lean` -/
theorem next_hist (T : KTab X) {l : List Round} {o : List Trap.Io} {m1 w w' c s0} (B : Trap.Boots 0 X (Trap.image 0 img) pc m1) (S : Story X img U m1 (events 0 l) o (machOf X img w' c)) (ew : wordsOf 131479 w' = wordsOf 131479 w) (nz : u64n c ≠ 0) (D : Does U l)
    (J : l = [] ∨ ∃ m0 l' oa ob s0 s, l = l' ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩] ∧ o = oa ++ ob ∧ Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s0 s))
    (Cd : Called u s0) (eX : s0.X = X) (eh : s0.h = shown img w) (ec : s0.g 4 = u64n c) : ∃ m0, Hist u 0 X (Trap.image 0 img) pc m0 l o (.code s0 s0) ∧ ∃ m, Trap.Entry.UserCode.Ready' 0 X (Trap.image 0 img) m ∧ s0.h = m.h ∧ s0.g 4 = m.c ∧ m.c ≠ 0 := by
  rcases J with rfl | ⟨m0, l', oa, ob, s1, s, rfl, rfl, H⟩
  · generalize em : machOf X img w' c = m2 at S
    cases S
    have Bg : Begins u 0 X (Trap.image 0 img) pc m1 s0 := ⟨T, by decide, B, Cd, eX, by rw [eh, ← em]; exact (mach_congr (X := X) c ew).1.symm, by rw [ec, ← em]; rfl⟩
    exact ⟨m1, .start Bg, m1, Bg.ready.1, Bg.h, Bg.c, Bg.ready.2⟩
  · have g := hist_good H
    rw [events_snoc] at S
    obtain ⟨w1, c1, q1, a1, t1, oc, od, r1, e1, S0, L1, le, Tk, tr, eo⟩ := Story.last1 (e := callEvent _ _) S
    obtain ⟨rfl, rfl⟩ := same_split eo (hist_len H) (story_said S0 (n := 0) D.front.said (fun R h => g R (List.mem_append.2 (.inl h))) rfl).2
    obtain ⟨kept, eX', r2, T2, _, _, _, R, e, h1⟩ := last_round D H e1 L1 le Tk tr
    have eh' := eh.trans ((mach_congr (X := X) c ew).1.symm.trans h1)
    refine ⟨m0, H.go (.next kept T2 R e nz Cd (eX.trans eX'.symm) eh' ec), ?_⟩
    cases H.leads with
    | here Q =>
      obtain ⟨_, _, _, _, s2, m, F, u1, ok⟩ := Q
      obtain ⟨r', T', m', st, R', h1, h2⟩ := Trap.Entry.UserCode.trap_ready F u1 ok.2.2.1 (by have h : s.g 0 < 4 := ok.2.2.2; omega : s.g 0 < 2 ^ 64) T2 R e
      exact ⟨m', R', eh'.trans h1.symm, ec.trans h2.symm, by rw [h2]; exact nz⟩
/-- **From the call the code of `user` gets to a program**, and nowhere else: what `call_leads` in `UserCode.lean` shows, said more exactly -/
theorem entry_leads {s : Cpu} {H0} (KT : KTab X) (C : Called u s) (eX : s.X = X) {m} (R : Trap.Entry.UserCode.Ready' 0 X H0 m) (eh : s.h = m.h) (ec : s.g 4 = m.c) (z : m.c ≠ 0) :
    Trap.Entry.UserCode.Lead u 0 (fun ph => ∃ s', ph = .code s s' ∧ s'.mode = .user) (.code s s) := by
  obtain ⟨S, K, I, F⟩ := R.inv
  have H : Trap.Entry.Has18 0 s.h K.frame := eh ▸ Trap.Entry.has18 I.sys
  have rr : ∀ i, i < 18 → m.r i = K.frame i := fun i hi => by rw [R.r, ← eh]; exact Trap.Entry.has_num H hi
  have hc : m.c < 2 ^ 40 := by
    rw [I.top]; unfold St.cr3; split
    · decide
    · have := Trap.root_le I.sys.good.1 (I.cur_live (by have := I.ok.cur; omega)); omega
  refine Trap.Entry.UserCode.leave_run C (eX ▸ KT) (ec ▸ z) (fun a l acc => ?_) H (ec ▸ hc) (rr 16 (by decide) ▸ R.low z) (rr 17 (by decide) ▸ R.leg z) fun s' e1 e2 md ec' er' sv => ⟨s', rfl, md⟩
  rw [Nat.mul_div_cancel _ (by decide), eh, eX, ec, ← R.mem]; exact I.mapped (R.mem ▸ KT) z l acc
variable {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 : Proc}
/-- what the machine of `KernelCpu.lean` does in the world `U`, from the start on -/
abbrev Way1 (u : ULay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (U : World) (t : List event) (b : Proc) : Prop :=
  CRun rd wr cc gate (AtCall (W u.int.kv) top N (KOut (OneCpu.ownBytes u) U)) (b0.st, C sb Ptrofs.zero) t (b.st, b.ip)
/-- **Compiled code runs, or has just called something.**  `l` are the calls of `user` that are over, `o` what has been written and read, `t` what compiled code has shown: in every world in which the calls of `user` do what they did, the machine of `KernelCpu.lean` gets here -/
structure Kern (X : X86.PMem) (img : Nat → Nat) (u : ULay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (n : Nat) (l : List Round) (o : List Trap.Io) (t : List event) (b : Proc) : Prop where
  calm : OneCpu.Calm b
  df : b.df = false
  tables : OneCpu.Tables X b.st.mem
  calls_ : calls t = events 0 l
  ios_ : ios t = o
  runs : ∀ U, Does U l → Way1 u N top rd wr sb C cc gate b0 U t b
  hist : l = [] ∨ ∃ m0 l' oa ob s0 s, l = l' ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩] ∧ o = oa ++ ob ∧ Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s0 s)
  count : l.length ≤ n
  wire : b.port.wire = b0.port.wire ++ o.filterMap onWire
  idt : b.idtr = u.mainT
/-- the kernel's structure as the other models have it -/
abbrev heap (img : Nat → Nat) (u : ULay) (b : Proc) : FailKAT.Heap MIR.Val := shown img (got b.st.mem (W u.int.kv))
/-- **Where the machine can be**, when `user` has been entered at most `n` times: compiled code runs; or `user` or a program runs, after a call that compiled code has made in the state `b1`; or `putc`, `getc` or `rest` runs, after such a call -/
inductive Stage (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (n : Nat) (b : Proc) : Prop
  | kern {l o t} : Kern X img u N top rd wr sb C cc gate b0 n l o t b → Stage X img u y N top rd wr sb C cc gate b0 n b
  | user {l o t b1 n1 m1 s0 c} : Kern X img u N top rd wr sb C cc gate b0 n1 l o t b1 → n1 + 1 ≤ n → gate b1.ip = some userF → OneCpu.Same u 0 b1 s0 → OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b c → b.port.wire = b1.port.wire →
      Stage X img u y N top rd wr sb C cc gate b0 n b
  | io {l o t b1 md c} {k : Call} : Kern X img u N top rd wr sb C cc gate b0 n l o t b1 → (gate b1.ip = some putF ∧ (∃ c, k = .put c) ∨ gate b1.ip = some getF ∧ k = .get ∨ gate b1.ip = some restF ∧ k = .rest) → Trap.Entry.Port.Roomy u (b1.st.g 7).toNat →
      OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c → Stage X img u y N top rd wr sb C cc gate b0 n b
variable {n : Nat} {l : List Round} {o : List Trap.Io} {t : List event} {b : Proc}
theorem Kern.goods (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) : ∀ R ∈ l, ∃ s1, Good X img R s1 := by
  rcases K.hist with rfl | ⟨m0, l', oa, ob, s0, s, rfl, rfl, H⟩
  · exact fun _ h => by cases h
  · exact hist_good H
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include Ck hi A
/-- there is a world for all calls so far; there the machine of `KernelCpu.lean` goes on from here to the next call, or to the end -/
theorem Kern.world (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (big : n ≤ 2 ^ 64) : ∃ U, Lawful X img U ∧ Does U l ∧ Way1 u N top rd wr sb C cc gate b0 U t b ∧ Speaks rd wr cc gate (AtCall (W u.int.kv) top N (KOut (OneCpu.ownBytes u) U)) (b.st, b.ip) := by
  have law := worldFrom_lawful (X := X) hi K.goods
  have D : Does (worldFrom X img l) l := fun i R e => worldFrom_does (Nat.le_trans K.count big) e
  exact ⟨_, law, D, K.runs _ D, Ck.calls A.ready A.own law hi A.heart_ (K.runs _ D)⟩
omit Ck hi in
/-- where an external function is, it is called -/
theorem gate_called {O : Outside} {s a ef} (h : gate a = some ef) (S : Speaks rd wr cc gate O (s, a)) : ∃ t s', O ef s t s' := by
  cases S with
  | here h' =>
    rcases h' with z | ⟨ef', e, q⟩
    · have z : a = stop := z; subst z; cases h.symm.trans A.ready.gates.stop.2
    · cases h.symm.trans e; exact q
  | step k _ => obtain ⟨_, k⟩ := k; cases k with | go c _ => cases c.symm.trans (A.ready.gates.no_code _ _ h)
/-- **What is true when something is called** -/
theorem Kern.handed (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (big : n ≤ 2 ^ 64) {ef} (h : gate b.ip = some ef) : Handed (W u.int.kv) top N ef b.st := by
  obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
  obtain ⟨_, _, q⟩ := gate_called A h S
  exact q.2
end

/-! ## Part 3. The calls and the returns -/
theorem u64n_w64 (x : Word) : u64n (w64 x) = x.toNat := u64n_L x.isLt
theorem heap_num {i : Nat} (l : i < 131479) : num (heap img u b) i = OneCpu.wd b.st.mem (u.int.kv + 8 * i) := by
  refine (num_shown l).trans ?_
  unfold got
  rw [u64n_w64, W_add, ← rd8_nat]
/-- **The state of the other models that these bytes show** -/
theorem Kern.same (T : OneCpu.Tables X b.st.mem) (md : Trap.Entry.Mode) : OneCpu.Same u 0 b (OneCpu.shown b X (heap img u b) md) := OneCpu.same_shown (fun i l => by rw [Nat.zero_add]; exact (heap_num l).symm) T md
/-- rsp is in the caller's part of the stack -/
theorem Handed.room [End] (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0) {ef e s} (h : Handed (W u.int.kv) top N ef s) (q : need ef = (e : Nat)) : u.lo + e ≤ (s.g rsp).toNat + 8 ∧ (s.g rsp).toNat + 8 ≤ u.hi ∧ (s.g rsp).toNat % 8 = 0 := by
  have h1 := h.low; have h2 := h.high; have h3 := h.al; have h4 := A.low; have h5 := A.high; have h6 := A.al
  omega
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include Ck hi A
/-- **`user` is called**: in the model of `UserCode.lean` this is the next call in the history -/
theorem Kern.enter (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (big : n ≤ 2 ^ 64) (h : gate b.ip = some userF) : ∃ m1, OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o (OneCpu.shown b X (heap img u b) (.kern entry)) b.st.mem b (OneCpu.shown b X (heap img u b) (.kern entry)) ∧
    Trap.Entry.UserCode.Lead u 0 (fun ph => ∃ s', ph = .code (OneCpu.shown b X (heap img u b) (.kern entry)) s' ∧ s'.mode = .user) (.code (OneCpu.shown b X (heap img u b) (.kern entry)) (OneCpu.shown b X (heap img u b) (.kern entry))) := by
  obtain ⟨U, law, D, g, S⟩ := K.world Ck hi A big
  obtain ⟨t1, s', q, H⟩ := gate_called A h S
  obtain ⟨r1, r2, r3⟩ := H.room A need_user
  have Cd : Called u (OneCpu.shown b X (heap img u b) (.kern entry)) := ⟨rfl, r3, by show u.lo + 88 ≤ (b.st.g 7).toNat; have r1 : u.lo + 96 ≤ (b.st.g 7).toNat + 8 := r1; omega, r2, K.calm.cr3⟩
  rcases q.which with ⟨_, k, rfl, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · rw [H.rdi rfl] at q
    have g' := CRun.imp (fun _ _ _ _ x => x.1) (g.snoc (.world h ⟨q, H⟩))
    obtain ⟨⟨beh, b1, q1⟩, _⟩ := Ck.on_cpu A.ready A.own law hi g'
    obtain ⟨m1, B, Sf⟩ := sofar_of Ck law hi b1 q1
    obtain ⟨w', Td, ew, nz⟩ := Sofar.call (t := t) Sf
    have St := Td.story
    rw [K.calls_, K.ios_] at St
    obtain ⟨m2, H2, m3, R3, e1, e2, z⟩ := next_hist (u := u) A.tab B St ew nz D K.hist Cd rfl rfl (u64n_w64 _).symm
    exact ⟨m2, .start H2 (Kern.same K.tables _) rfl K.calm.prog ((A.gates _ _ h).1 rfl) rfl K.idt, entry_leads A.tab Cd rfl R3 e1 e2 z⟩
  · injection e with _ e; exact absurd e (user_put ▸ id)
  · injection e with _ e; exact absurd e (user_get ▸ id)
  · injection e with _ e; exact absurd e (user_rest ▸ id)
omit [End] Ck hi A in
/-- **`user` returns**: on numbers that is a step of `KOut`, in every world that does what has happened, and it goes on at the address that `call` has pushed -/
theorem back_out {m1 s0 c b1 k} (B : OneCpu.Back u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b c) (S : OneCpu.Same u 0 b1 s0) (rdi : b1.st.g 5 = W u.int.kv) (does : U (wordsOf words (wd s0.h)) (L (s0.g 4)) (.EVlong k) = (wd c.h, L (c.g 0))) :
    KOut (OneCpu.ownBytes u) U userF b1.st [handover userName words (got b1.st.mem (b1.st.g 5)) (w64 (b1.st.g 4)) (.EVlong k)] b.st ∧ b.ip = Lower.rd8 b1.st.mem (b1.st.g rsp) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := B.caller S
  have G := OneCpu.geo u
  have ek : (W u.int.kv).toNat = u.int.kv := W_nat (by have := G.kv; have := OneCpu.kv_num; omega)
  have fit : (b1.st.g 5).toNat + 8 * words < 2 ^ 64 := by rw [rdi, ek]; have := G.kv; have := OneCpu.kv_num; unfold words; omega
  have ew : wordsOf words (got b1.st.mem (b1.st.g 5)) = wordsOf words (wd s0.h) := wordsOf_congr fun i li => by
    have := S.words i li
    rw [Nat.zero_add] at this
    show L _ = L _
    rw [rdi, W_add]; exact congrArg (fun n : Nat => L n) ((rd8_nat _ _).symm.trans this)
  have e4 : w64 (b1.st.g 4) = L (s0.g 4) := by rw [w64_L]; exact congrArg (fun n : Nat => L n) (S.regs 4)
  refine ⟨.user ⟨c3, fun r m => c5 r (by revert m; revert r; decide), fun x ox st => ?_⟩ ?_, c4⟩
  · rw [ew, e4, does]
    refine wrs_is fit (fun i li => bl_L ?_) fun q => B.rest S (a := b1.st.g 5) (by rw [rdi, ek]) x ox q st
    have := B.same.words i li
    rw [Nat.zero_add] at this
    rw [rdi, W_add, ← rd8_nat]; exact this
  · rw [ew, e4, does]; exact bl_L (B.same.regs 0)
/-- ... and compiled code goes on, with one more call that is over -/
theorem Kern.returned {b1 m1 s0 c} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some userF) (B : OneCpu.Back u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b c) (S : OneCpu.Same u 0 b1 s0) (w : b.port.wire = b1.port.wire) :
    Kern X img u N top rd wr sb C cc gate b0 (n + 1) (l ++ [⟨s0.h, s0.g 4, c.h, c.g 0⟩]) o (t ++ [handover userName words (got b1.st.mem (b1.st.g 5)) (w64 (b1.st.g 4)) (.EVlong (L l.length))]) b := by
  have H := K.handed Ck hi A big h
  obtain ⟨c1, c2, _⟩ := B.caller S
  have ew : wordsOf words (got b1.st.mem (b1.st.g 5)) = wordsOf words (wd s0.h) := wordsOf_congr fun i li => by
    have := S.words i li
    rw [Nat.zero_add] at this
    show L _ = L _
    rw [H.rdi rfl, W_add]; exact congrArg (fun n : Nat => L n) ((rd8_nat _ _).symm.trans this)
  have e4 : w64 (b1.st.g 4) = L (s0.g 4) := by rw [w64_L]; exact congrArg (fun n : Nat => L n) (S.regs 4)
  refine ⟨c1, c2, B.tables, ?_, ?_, fun U D => ?_, .inr ⟨m1, l, o, [], s0, c, rfl, (List.append_nil _).symm, B.hist⟩, by rw [List.length_append]; exact Nat.succ_le_succ K.count, w.trans K.wire, B.idt⟩
  · rw [calls_app, show calls [handover userName words _ _ _] = _ from calls_cons, K.calls_, events_snoc, Nat.zero_add]
    have : handover userName words (got b1.st.mem (b1.st.g 5)) (w64 (b1.st.g 4)) (.EVlong (L l.length)) = callEvent l.length ⟨s0.h, s0.g 4, c.h, c.g 0⟩ := by unfold callEvent handover; rw [ew, e4]; rfl
    exact congrArg (fun q => events 0 l ++ [q]) this
  · rw [ios_app, show ios [handover userName words _ _ _] = _ from ios_cons, K.ios_]; exact List.append_nil _
  · obtain ⟨k, e⟩ := back_out (U := U) (k := L l.length) B S (H.rdi rfl) D.last
    have := (K.runs U D.front).snoc (.world h ⟨k, H⟩)
    unfold Way1; rw [e]; exact this
/-- **`putc` or `getc` is called** -/
theorem Kern.enter_io (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (big : n ≤ 2 ^ 64) {k : Call} (h : gate b.ip = some putF ∧ k.start = (Call.put 0).start ∨ gate b.ip = some getF ∧ k = .get ∨ gate b.ip = some restF ∧ k = .rest) :
    OneCpu.Doing y u 0 (OneCpu.shown b X (heap img u b) (.kern k.start)) b.port.wire k b.st.mem b (OneCpu.shown b X (heap img u b) (.kern k.start)) ∧ Trap.Entry.Port.Roomy u (b.st.g 7).toNat := by
  have H : u.lo + 416 ≤ (b.st.g 7).toNat + 8 ∧ (b.st.g 7).toNat + 8 ≤ u.hi ∧ (b.st.g 7).toNat % 8 = 0 := by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact (K.handed Ck hi A big h).room A need_put
    · exact (K.handed Ck hi A big h).room A need_get
    · exact (K.handed Ck hi A big h).room A need_rest
  refine ⟨.start rfl (Kern.same K.tables _) K.calm.prog ?_ rfl rfl K.idt, OneCpu.on_iff.2 ?_, by omega, by omega⟩
  · rcases h with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    · rw [e]; exact (A.gates _ _ h).2.1 rfl
    · rw [e]; exact (A.gates _ _ h).2.2.1 rfl
    · rw [e]; exact (A.gates _ _ h).2.2.2 rfl
  · have := u.own_in; omega
/-- **... and has returned** -/
theorem Kern.answered {b1 md c} {k : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c) (h : gate b1.ip = some putF ∧ (∃ c, k = .put c) ∨ gate b1.ip = some getF ∧ k = .get ∨ gate b1.ip = some restF ∧ k = .rest) :
    ∃ e x, (x = .rest ↔ k = .rest) ∧ Kern X img u N top rd wr sb C cc gate b0 n l (o ++ [x]) (t ++ [e]) b := by
  have S : OneCpu.Same u 0 b1 (OneCpu.shown b1 X (heap img u b1) md) := Kern.same K.tables md
  have R : ∀ own, Returns own 416 b1.st b1.st.mem b.st := fun own => by
    refine ⟨BitVec.eq_of_toNat_eq ?_, fun r m => BitVec.eq_of_toNat_eq ?_, fun a _ q => D.mem a (by show a.toNat + 48 < (b1.st.g 7).toNat ∨ (b1.st.g 7).toNat ≤ a.toNat; have q : a.toNat + 416 < (b1.st.g 7).toNat + 8 ∨ (b1.st.g 7).toNat + 8 ≤ a.toNat := q; omega)⟩
    · have h1 : (b.st.g 7).toNat = c.g 7 := D.same.regs 7
      have h2 : c.g 7 = (b1.st.g 7).toNat + 8 := D.done.sp
      have := (b.st.g 7).isLt
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
      show (b.st.g 7).toNat = ((b1.st.g 7).toNat + 8) % 2 ^ 64
      omega
    · have q : r.val ≠ 0 ∧ r.val ≠ 3 ∧ r.val ≠ 7 := by revert m; revert r; decide
      exact (D.same.regs r).trans ((D.done.regs r.val q.1 q.2.1 q.2.2).trans (S.regs r).symm)
  have ra : b.ip = Lower.rd8 b1.st.mem (b1.st.g rsp) := BitVec.eq_of_toNat_eq (by
    rw [← rd8_nat, D.ip, D.done.ip]
    refine (S.stack (b1.st.g 7).toNat on_.1).symm.trans ?_
    exact congrArg (rdN b1.st.mem 8) (OneCpu.W_to _))
  have calm := D.calm A.tab K.calm.cr3
  have df : b.df = false := D.df.trans (D.done.df.trans K.df)
  have tb : OneCpu.Tables X b.st.mem := fun q h1 h2 => (D.same.ktab q h1 h2).trans (congrFun D.done.X q)
  have wi := D.done.wire
  have g0 : (b.st.g 0).toNat = c.g 0 := D.same.regs 0
  have J : ∀ x, (l = [] ∨ ∃ m0 l' oa ob s0 s, l = l' ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩] ∧ o ++ [x] = oa ++ ob ∧ Hist u 0 X (Trap.image 0 img) pc m0 l' oa (.back s0 s)) := fun x => by
    rcases K.hist with e | ⟨m0, l', oa, ob, s0, s, e, rfl, H⟩
    · exact .inl e
    · exact .inr ⟨m0, l', oa, ob ++ [x], s0, s, e, List.append_assoc _ _ _, H⟩
  rcases h with ⟨h, ch, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · refine ⟨putE (b1.st.g 5).toNat (.EVint Int.zero), .out (b1.st.g 5).toNat, ⟨nofun, nofun⟩, calm, df, tb, ?_, ?_, fun U Do => ?_, J _, K.count, ?_, D.idt⟩
    · rw [calls_app, show calls [putE _ _] = [] from List.filter_cons_of_neg (by rw [isCall_putE]; nofun), List.append_nil]; exact K.calls_
    · rw [ios_app, K.ios_, show ios [putE _ _] = [.out (u64n (L ((b1.st.g 5).toNat : Nat)))] from List.filterMap_cons_some ioOf_putE, u64n_L (b1.st.g 5).isLt]
    · have := (K.runs U Do).snoc (.world h ⟨.putc (k := Int.zero) (R _), K.handed Ck hi A big h⟩)
      unfold Way1; rw [ra]; exact this
    · rw [wi, K.wire, List.filterMap_append, List.append_assoc]; rfl
  · refine ⟨getE (.EVlong (w64 (b.st.g 0))), .inp (b.st.g 0).toNat, ⟨nofun, nofun⟩, calm, df, tb, ?_, ?_, fun U Do => ?_, J _, K.count, ?_, D.idt⟩
    · rw [calls_app, show calls [getE _] = [] from List.filter_cons_of_neg (by rw [isCall_getE]; nofun), List.append_nil]; exact K.calls_
    · rw [ios_app, K.ios_, show ios [getE _] = [.inp (u64n (w64 (b.st.g 0)))] from List.filterMap_cons_some ioOf_getE, u64n_w64]
    · have := (K.runs U Do).snoc (.world h ⟨.getc (k := w64 (b.st.g 0)) (R _) (bl_L rfl), K.handed Ck hi A big h⟩)
      unfold Way1; rw [ra]; exact this
    · rw [wi, K.wire, List.filterMap_append, List.append_assoc, g0]; rfl
  · refine ⟨restE (.EVint Int.zero), .rest, ⟨fun _ => rfl, fun _ => rfl⟩, calm, df, tb, ?_, ?_, fun U Do => ?_, J _, K.count, ?_, D.idt⟩
    · rw [calls_app, show calls [restE _] = [] from List.filter_cons_of_neg (by rw [isCall_restE]; nofun), List.append_nil]; exact K.calls_
    · rw [ios_app, K.ios_, show ios [restE _] = [.rest] from List.filterMap_cons_some ioOf_restE]
    · have := (K.runs U Do).snoc (.world h ⟨.rest (k := Int.zero) (R _), K.handed Ck hi A big h⟩)
      unfold Way1; rw [ra]; exact this
    · rw [wi, K.wire, List.filterMap_append, List.append_assoc]; rfl
/-- while something else is called, it isn't more than programs have asked for -/
theorem Kern.due (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (big : n ≤ 2 ^ 64) : o.length ≤ talkIn l := by
  obtain ⟨U, law, D, g, _⟩ := K.world Ck hi A big
  obtain ⟨⟨beh, b1, q1⟩, _⟩ := Ck.on_cpu A.ready A.own law hi (CRun.imp (fun _ _ _ _ x => x.1) g)
  obtain ⟨m1, B, Sf⟩ := sofar_of Ck law hi b1 q1
  obtain ⟨c, _, e, _⟩ := sofar_said Sf D K.goods K.calls_
  rw [K.ios_] at e; omega
/-- compiled code is at the end, at a call, or has a next instruction -/
theorem Kern.next (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (big : n ≤ 2 ^ 64) : (b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF) ∨ ∃ z, Machine.Step rd wr cc (b.st, b.ip) z := by
  obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
  cases S with
  | step k _ => exact .inr k
  | here h =>
    refine .inl ?_
    rcases h with h | ⟨ef, h, _, _, q⟩
    · exact .inl h
    · rcases q.1.which with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
omit Ck hi in
/-- **An instruction of compiled code** -/
theorem Kern.ran (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (h : ∃ z, Machine.Step rd wr cc (b.st, b.ip) z) : (∃ b', Go u code b (some b')) ∧ ¬ Go u code b none ∧ ∀ b', Go u code b (some b') → Kern X img u N top rd wr sb C cc gate b0 n l o t b' ∧ Machine.Step rd wr cc (b.st, b.ip) (b'.st, b'.ip) := by
  obtain ⟨a, k⟩ := OneCpu.compiled_go (u := u) A.rights A.carries K.calm h
  refine ⟨a, fun g => (by obtain ⟨_, e, _⟩ := k _ g; cases e), fun b' g => ?_⟩
  obtain ⟨_, e, st, c, d, _, w, it⟩ := k _ g
  cases e
  refine ⟨⟨c, d.trans K.df, K.tables.step A.rights st, K.calls_, K.ios_, fun U D => ?_, K.hist, K.count, w.wire.trans K.wire, it.trans K.idt⟩, st⟩
  have := (K.runs U D).snoc (.instr st)
  rw [show Events.Eapp t Events.E0 = t from List.append_nil t] at this; exact this
end

/-! ## Part 4. One step -/
theorem exec_port {s s' : Proc} {any m o} (h : s.exec any m o = some s') : s'.port = s.port := by
  cases o with
  | op o => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | cld => cases h; rfl
  | cr3 r => unfold Proc.exec at h; dsimp only at h; split at h <;> cases h; rfl
  | iretq => unfold Proc.exec Proc.iret at h; dsimp only at h; split at h <;> cases h; rfl
  | lidt t => cases h; rfl
  | _ => cases h
/-- `user` and programs send nothing and fetch nothing -/
theorem inside_wire {m1 s0 c mem1} (P : OneCpu.Placed u code) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) {b'} (g : Go u code b (some b')) : b'.port.wire = b.port.wire := by
  obtain ⟨w, g⟩ := g
  rename_i d
  refine Eq.trans (congrArg Uart.wire ?_) w.wire
  have no : ∀ {x n}, b.prog = none → code b.ip = some (x, n) → x.io = false := fun {x n} h co => by
    have Th := I.there; have Ps := I.pos
    unfold OneCpu.There at Th
    split at Th <;> rename_i md
    · rw [md] at Ps; dsimp only at Ps
      obtain ⟨o, eo, co'⟩ := P _ _ (List.getElem?_eq_getElem (by rw [OneCpu.ucode_len]; exact Ps.lt))
      rw [Th.2.1, co'] at co; cases co; exact OneCpu.tr_io eo
    · obtain ⟨f, e, _⟩ := Th; cases h.symm.trans e
    · cases Th
  generalize eb : some b' = ob at g
  cases g with
  | plain any h co _ => exact exec_port eb.symm
  | status h co => cases no h co
  | fetch h co => cases no h co
  | send h co => cases no h co
  | arm h co => cases no h co
  | wait _ _ _ h co => cases no h co
  | comp => cases eb; rfl
  | write => cases eb; rfl
  | event => cases eb; rfl
  | _ => cases eb
theorem Kern.more {n'} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b) (h : n ≤ n') : Kern X img u N top rd wr sb C cc gate b0 n' l o t b := { K with count := Nat.le_trans K.count h }
theorem Stage.more {n'} (I : Stage X img u y N top rd wr sb C cc gate b0 n b) (h : n ≤ n') : Stage X img u y N top rd wr sb C cc gate b0 n' b := by
  cases I with
  | kern K => exact .kern (K.more h)
  | user K a b c d e => exact .user K (Nat.le_trans a h) b c d e
  | io K a b c => exact .io (K.more h) a b c
/-- at the end there is no next step -/
theorem ended_stops [End] (st : code stop = none) (E : Ended b) {b'} : ¬ Go u code b (some b') := fun ⟨_, g⟩ => by
  obtain ⟨e1, e2⟩ := E
  have co : code b.ip = none := by rw [e2]; exact st
  generalize eb : some b' = ob at g
  cases g with
  | plain _ _ c => cases co.symm.trans c
  | status _ c => cases co.symm.trans c
  | fetch _ c => cases co.symm.trans c
  | send _ c => cases co.symm.trans c
  | arm _ c => cases co.symm.trans c
  | wait _ _ _ _ c => cases co.symm.trans c
  | comp h => cases e1.symm.trans h
  | write h => cases e1.symm.trans h
  | event h => cases e1.symm.trans h
  | _ => cases eb
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include Ck hi A
theorem user_all {b1 n1 m1 s0 c} (K : Kern X img u N top rd wr sb C cc gate b0 n1 l o t b1) (a : n1 + 1 ≤ n) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some userF) (S : OneCpu.Same u 0 b1 s0) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b c) (w : b.port.wire = b1.port.wire) :
    ¬ Go u code b none ∧ (∃ b', Go u code b (some b')) ∧ ∀ b', Go u code b (some b') → Stage X img u y N top rd wr sb C cc gate b0 n b' := by
  obtain ⟨s1, s2⟩ := I.safe A.user_
  refine ⟨s1, s2, fun b' g => ?_⟩
  have w' := (inside_wire A.user_ I g).trans w
  rcases I.go A.user_ g with ⟨c', _, I'⟩ | ⟨c', _, B⟩
  · exact .user K a h S I' w'
  · exact .kern ((K.returned Ck hi A (by omega) h B S w').more a)
theorem io_all {b1 md c} {k : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (h : gate b1.ip = some putF ∧ (∃ c, k = .put c) ∨ gate b1.ip = some getF ∧ k = .get ∨ gate b1.ip = some restF ∧ k = .rest) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c) : ¬ Go u code b none ∧ (∃ b', Go u code b (some b')) ∧ ∀ b', Go u code b (some b') → Stage X img u y N top rd wr sb C cc gate b0 n b' := by
  obtain ⟨s1, s2⟩ := D.safe A.io A.tab K.calm.cr3 on_
  refine ⟨s1, s2, fun b' g => ?_⟩
  obtain ⟨_, _, h'⟩ := D.go A.io A.tab K.calm.cr3 on_ g
  rcases h' with ⟨c', _, D'⟩ | ⟨c', _, D'⟩
  · exact .io K h on_ D'
  · obtain ⟨_, _, _, K'⟩ := K.answered Ck hi A big on_ D' h
    exact .kern K'
open Classical in
/-- **One step of the machine**: none fails, there is one unless this is the end, and it leads to such a state again -/
theorem Stage.all (I : Stage X img u y N top rd wr sb C cc gate b0 n b) (big : n + (if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) ≤ 2 ^ 64) : Ended b ∨ ¬ Go u code b none ∧ (∃ b', Go u code b (some b')) ∧ ∀ b', Go u code b (some b') →
    Stage X img u y N top rd wr sb C cc gate b0 (n + if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0) b' := by
  have big' : n ≤ 2 ^ 64 := by omega
  cases I with
  | kern K =>
    rcases K.next Ck hi A big' with (z | h | h | h | h) | h
    · exact .inl ⟨K.calm.prog, z⟩
    · obtain ⟨m1, I, _⟩ := K.enter Ck hi A big' h
      have q : b.prog = none ∧ b.ip = W (u.int.loc entry) := ⟨K.calm.prog, (A.gates _ _ h).1 rfl⟩
      rw [if_pos q] at big ⊢
      exact .inr (user_all Ck hi A K (Nat.le_refl _) big h (Kern.same K.tables _) I rfl)
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .put 0) (.inl ⟨h, rfl⟩)
      obtain ⟨a, b, c⟩ := io_all Ck hi A K big' (.inl ⟨h, _, rfl⟩) on_ D
      exact .inr ⟨a, b, fun b' g => (c b' g).more (Nat.le_add_right _ _)⟩
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .get) (.inr (.inl ⟨h, rfl⟩))
      obtain ⟨a, b, c⟩ := io_all Ck hi A K big' (.inr (.inl ⟨h, rfl⟩)) on_ D
      exact .inr ⟨a, b, fun b' g => (c b' g).more (Nat.le_add_right _ _)⟩
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big' (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      obtain ⟨a, b, c⟩ := io_all Ck hi A K big' (.inr (.inr ⟨h, rfl⟩)) on_ D
      exact .inr ⟨a, b, fun b' g => (c b' g).more (Nat.le_add_right _ _)⟩
    · obtain ⟨a, b, c⟩ := K.ran A h
      exact .inr ⟨b, a, fun b' g => (Stage.kern (c b' g).1).more (Nat.le_add_right _ _)⟩
  | user K a h S I w =>
    obtain ⟨a, b, c⟩ := user_all Ck hi A K a big' h S I w
    exact .inr ⟨a, b, fun b' g => (c b' g).more (Nat.le_add_right _ _)⟩
  | io K h on_ D =>
    obtain ⟨a, b, c⟩ := io_all Ck hi A K big' h on_ D
    exact .inr ⟨a, b, fun b' g => (c b' g).more (Nat.le_add_right _ _)⟩
omit Ck hi in
theorem Stage.start : Stage X img u y N top rd wr sb C cc gate b0 0 b0 := by
  have T : KTab (OneCpu.tabs b0.st.mem) := by
    have key : ∀ k, 2095104 ≤ k → k < 2096640 → OneCpu.tabs b0.st.mem k = X k := fun k h1 h2 => by
      unfold OneCpu.tabs; rw [if_pos (by omega)]; exact A.tables k h1 h2
    exact ⟨(key _ (by omega) (by omega)).trans A.tab.top, (key _ (by omega) (by omega)).trans A.tab.l3, fun i hi => (key _ (by omega) (by omega)).trans (A.tab.l2 i hi), fun i hi n => (key _ (by omega) (by omega)).trans (A.tab.no3 i hi n), fun i hi n => (key _ (by omega) (by omega)).trans (A.tab.no4 i hi n)⟩
  refine .kern (l := []) (o := []) (t := []) ⟨⟨A.prog, A.cr3, T⟩, A.df, A.tables, rfl, rfl, fun U _ => ?_, .inl rfl, Nat.le_refl _, (List.append_nil _).symm, A.idt⟩
  unfold Way1; rw [A.ip]; exact .nil
/-- **all that a run gets to** -/
theorem Runs.inv (R : Runs u code b0 n b) (big : n ≤ 2 ^ 64) : Stage X img u y N top rd wr sb C cc gate b0 n b := by
  induction R with
  | nil => exact Stage.start A
  | snoc _ g ih =>
    rcases (ih (by omega)).all Ck hi A big with E | ⟨_, _, k⟩
    · exact absurd g (ended_stops A.stop E)
    · exact k _ g
end

/-! ## Part 5. Main theorems -/
/-- **The machine shows the state `m` of `Trap.lean`** while a program runs: the words of the kernel's structure, all frames of the programs among them, are those of `m`; the registers, the address of the next instruction and rflags are the program's; CR3 names the top table of its address space; and the page tables, as bytes of this memory, lead every address where they lead in `m`, to the same word (`walks`, `reads`) -/
structure Visible (X : X86.PMem) (u : ULay) (b : Proc) (m : Trap.Mach) : Prop where
  rest_ : m.X = X
  words : ∀ i, i < 131479 → OneCpu.wd b.st.mem (u.int.kv + 8 * i) = num m.h i
  regs : ∀ r : Reg, (b.st.g r).toNat = m.r r.val
  ip : b.ip.toNat = m.r 16
  flags : ∀ f, b.prog = some f → f.toNat = m.r 17
  cr3 : b.cr3.toNat = m.c * 4096
  walks : ∀ va acc, X86.user (OneCpu.tabs b.st.mem) (b.cr3.toNat / 4096) va acc = X86.user (machine X 0 m.h) m.c va acc
  reads : ∀ va acc, X86.uread (OneCpu.tabs b.st.mem) (b.cr3.toNat / 4096) va acc = X86.uread (machine X 0 m.h) m.c va acc
/-- so what the running program finds at an address is what `Trap.lean` says (`Trap.sees`), and the theorems there about isolation, given pages and the image are about these bytes -/
theorem Visible.sees {X u b m} (V : Visible X u b m) {q} (r : Trap.Running 0 m q) (va acc) : X86.uread (OneCpu.tabs b.st.mem) (b.cr3.toNat / 4096) va acc = Trap.sees 0 m q va acc := by
  rw [V.reads, r.2]; show _ = X86.uread (machine m.X 0 m.h) _ va acc; rw [V.rest_]
/-- **The kernel waits for the port**: `putc` has been called, and the port hasn't sent the last character yet; or `rest` has been called, because all programs sleep, nothing has come in, and the processor is about to halt until an interrupt comes (`sti; hlt`, instruction 28) -/
def Waits (y : PLay) (b : Proc) : Prop := b.prog = none ∧ (b.port.free = false ∧ (∃ q, q < 8 ∧ b.ip = W (y.loc q)) ∨ b.port.got = none ∧ b.ip = W (y.loc 28))
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64)
include Ck hi
/-- **Nothing goes wrong, from the first instruction on, for ever.**  The machine has made any number of steps: instructions of compiled code, of `user`, `putc`, `getc` and `rest`, and of programs, which do whatever the processor allows; interrupts at any time; and the port does what it likes.
    Then the kernel has come to its end, or no step can fail, and there is a next one.  (`n`: how often `user` has been entered, up to 2^64) -/
theorem never_fails (B : Booted X u y code p N b0) (R : Runs u code b0 n b) (big : n < 2 ^ 64) : Ended b ∨ ¬ Go u code b none ∧ ∃ b', Go u code b (some b') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, A⟩ := B
  rcases (R.inv Ck hi A (by omega)).all Ck hi A (by split <;> omega) with h | ⟨h1, h2, _⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩
/-- **Whenever a program runs**, what the bytes show is a state `m` of the running system of `Trap.lean`: it is reached from a state that `boot` leaves by a history in which programs do what the processor allows, `trap` answers, and `w` is written and read, each with the number of the process that has asked for it.  So all theorems there hold for this machine.
    And over the wire has gone exactly that: the low byte of each character that a program asked to write, and each character that a program has got, in this order -/
theorem program_runs (B : Booted X u y code p N b0) (R : Runs u code b0 n b) (big : n ≤ 2 ^ 64) {f} (h : b.prog = some f) :
    ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Visible X u b m ∧ b.port.wire = b0.port.wire ++ (w.map Prod.snd).filterMap onWire := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, A⟩ := B
  cases R.inv Ck hi A big with
  | kern K => cases h.symm.trans K.calm.prog
  | io _ _ _ D => cases h.symm.trans D.prog
  | @user l o t b1 n1 m1 s0 c K a g S I w =>
    have Th := I.there
    unfold OneCpu.There at Th
    split at Th <;> rename_i md
    · cases h.symm.trans Th.1
    · obtain ⟨f', e, tf, ti⟩ := Th
      cases h.symm.trans e
      cases I.hist.leads with
      | step m' => rw [md] at m'; cases m'
      | here Q =>
        obtain ⟨_, _, _, O, m, a1, F, L, U⟩ := Q
        obtain ⟨w1, T, e1⟩ := rounds_talk O
        have Sh := F.shows
        have hc : c.cr3 / 4096 = m.c := by have := Sh.c; rw [if_neg (by rw [md]; nofun)] at this; omega
        have wk : ∀ va acc, X86.user (OneCpu.tabs b.st.mem) (b.cr3.toNat / 4096) va acc = X86.user (machine X 0 m.h) m.c va acc := fun va acc => by
          rw [OneCpu.user_same I.same F md va acc, hc, I.X, Sh.h]
        refine ⟨m1, m, w1, (hist_begins I.hist).2, ?_, F.reached, ⟨Sh.X.trans I.X, fun i li => ?_, fun r => ?_, ?_, fun f'' h'' => ?_, ?_, ?_, fun va acc => ?_⟩, ?_⟩
        · have := T.app (talk_user L U); rwa [List.append_nil] at this
        · have := I.same.words i li; rw [Nat.zero_add] at this; rw [this, Sh.h]
        · rw [I.same.regs r, Sh.r md _ (by omega)]; unfold Cpu.reg; rw [if_pos r.isLt]
        · rw [ti, Sh.r md _ (by decide)]; rfl
        · cases h.symm.trans h''; rw [tf, Sh.r md _ (by decide)]; rfl
        · have := Sh.c; rw [if_neg (by rw [md]; nofun)] at this; rw [I.same.cr3, this]
        · exact wk
        · unfold X86.uread
          rw [wk]
          cases e : X86.user (machine X 0 m.h) m.c va acc with
          | none => rfl
          | some pa =>
            have := OneCpu.user_in F md (va := va) (a := acc) (by rw [hc, I.X, ← Sh.h]; exact e)
            refine congrArg some ((I.same.tabs_in (k := pa / 8) (by omega)).trans ?_)
            rw [I.X, Sh.h]
        · rw [w, K.wire, e1]
    · cases Th
/-- **At the end** no process is left, and all memory has come back; eax contains 0; and everything that programs have asked for has been written and read -/
theorem at_the_end (B : Booted X u y code p N b0) (R : Runs u code b0 n b) (big : n ≤ 2 ^ 64) (E : Ended b) :
    (b.st.g 0).setWidth 32 = 0 ∧ ∃ m1 m w, Trap.Boots 0 X (Trap.image 0 img) pc m1 ∧ Trap.Talk 0 m1 m w ∧ (∀ q, ¬ live 0 m.h q) ∧ nfree 0 m.h = 256 ∧ b.port.wire = b0.port.wire ++ (w.map Prod.snd).filterMap onWire := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, A⟩ := B
  cases R.inv Ck hi A big with
  | user _ _ _ _ I => exact absurd (I.safe A.user_).2.choose_spec (ended_stops A.stop E)
  | io K _ on_ D => exact absurd (D.safe A.io A.tab K.calm.cr3 on_).2.choose_spec (ended_stops A.stop E)
  | kern K =>
    obtain ⟨U, law, D, g, _⟩ := K.world Ck hi A big
    obtain ⟨_, k⟩ := Ck.on_cpu A.ready A.own law hi (CRun.imp (fun _ _ _ _ x => x.1) g)
    obtain ⟨b1, ax⟩ := k E.2
    obtain ⟨_, _, _, _, G⟩ := Ck.compiled
    obtain ⟨_, m1, m, B, T, z, nf⟩ := kernel_asm_exit G law hi (by decide) b1
    obtain ⟨w, T, e⟩ := T.talk
    exact ⟨ax, m1, m, w, B, T, z, nf, by rw [e, K.ios_]; exact K.wire⟩
end

/-! ### It always comes back to the programs -/
/-- `OneCpu.Leads`, and every state on the way has `I` -/
inductive Along (I : Proc → Prop) (u : ULay) (code : XCode) (Q : Proc → Prop) : Proc → Prop
  | here {b : Proc} : Q b → Along I u code Q b
  | step {b : Proc} : I b → ¬ Go u code b none → (∃ b', Go u code b (some b')) → (∀ b', Go u code b (some b') → Along I u code Q b') → Along I u code Q b
theorem Along.leads {I Q : Proc → Prop} (h : Along I u code Q b) : OneCpu.Leads u code Q b := by
  induction h with
  | here q => exact .here q
  | step _ n e _ ih => exact .step n e ih
theorem Along.bind {I Q Q' : Proc → Prop} (h : Along I u code Q b) (i : ∀ b, Q b → Along I u code Q' b) : Along I u code Q' b := by
  induction h with
  | here q => exact i _ q
  | step j n e _ ih => exact .step j n e ih
theorem Along.imp {I Q Q' : Proc → Prop} (h : Along I u code Q b) (i : ∀ b, Q b → Q' b) : Along I u code Q' b := h.bind fun b q => .here (i b q)
/-- if `J` stays true until `Q` holds -/
theorem along_of {I J Q : Proc → Prop} (h : OneCpu.Leads u code Q b) (j : J b) (i : ∀ b, J b → I b) (k : ∀ b b', J b → Go u code b (some b') → J b' ∨ Q b') : Along I u code Q b := by
  induction h with
  | here q => exact .here q
  | step n e _ ih => exact .step (i _ j) n e fun b' g => (k _ b' j g).elim (ih b' g) .here
/-- `Inside.leads`, and nothing is sent or fetched meanwhile -/
theorem inside_leads {J : Proc → Prop} {m1 s0 c mem1} (P : OneCpu.Placed u code) {Q : Trap.Entry.UserCode.Phase → Prop} (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c) (L : Trap.Entry.UserCode.Lead u 0 Q (.code s0 c))
    (j : ∀ b' c', OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c' → J b') : Along J u code (fun b' => b'.port.wire = b.port.wire ∧ ((∃ c', Q (.code s0 c') ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c') ∨ ∃ c', Q (.back s0 c') ∧ OneCpu.Back u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c')) b := by
  generalize e : Trap.Entry.UserCode.Phase.code s0 c = ph at L
  induction L generalizing b c with
  | here q => subst e; exact .here ⟨rfl, .inl ⟨c, q, I⟩⟩
  | step _ _ _ k ih =>
    cases e
    refine .step (j _ _ I) (I.safe P).1 (I.safe P).2 fun b' g => ?_
    have w := inside_wire P I g
    rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, B⟩
    · exact (ih _ g I' rfl).imp fun _ h => ⟨h.1.trans w, h.2⟩
    · cases k _ g with
      | here q => exact .here ⟨w, .inr ⟨c', q, B⟩⟩
/-- **Where the machine is on its way back to a program**: as `Stage`, but `user` may have been entered once more -/
inductive Mid (X : X86.PMem) (img : Nat → Nat) (u : ULay) (y : PLay) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (b0 : Proc) (b : Proc) : Prop
  | kern {n : Nat} {l : List Round} {o : List Trap.Io} {t : List event} : Kern X img u N top rd wr sb C cc gate b0 n l o t b → n ≤ 2 ^ 64 → Mid X img u y N top rd wr sb C cc gate b0 b
  | user {n : Nat} {l : List Round} {o : List Trap.Io} {t : List event} {b1 : Proc} {m1 s0 c} : Kern X img u N top rd wr sb C cc gate b0 n l o t b1 → n ≤ 2 ^ 64 → OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 b1.st.mem b c → Mid X img u y N top rd wr sb C cc gate b0 b
  | io {n : Nat} {l : List Round} {o : List Trap.Io} {t : List event} {b1 : Proc} {md c} {k : Call} : Kern X img u N top rd wr sb C cc gate b0 n l o t b1 → n ≤ 2 ^ 64 → Trap.Entry.Port.Roomy u (b1.st.g 7).toNat →
      OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c → Mid X img u y N top rd wr sb C cc gate b0 b
theorem Stage.mid (I : Stage X img u y N top rd wr sb C cc gate b0 n b) (big : n ≤ 2 ^ 64) : Mid X img u y N top rd wr sb C cc gate b0 b := by
  cases I with
  | kern K => exact .kern K big
  | user K a _ _ I _ => exact .user K (by omega) I
  | io K _ on_ D => exact .io K big on_ D
section
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64)
include Ck hi
section
variable (A : BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b0)
include A
omit Ck hi in
/-- `io_returns`, on the way -/
theorem io_along {b1 b md c} {k : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c) (f : k.ready b.port) :
    Along (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c') b :=
  along_of (J := fun b => ∃ c, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b c) (OneCpu.io_returns A.io A.tab K.calm.cr3 on_ D f) ⟨c, D⟩ (fun _ ⟨_, D⟩ => .io K big on_ D) fun b b' ⟨_, D⟩ g => by
    obtain ⟨_, _, ⟨c', _, D'⟩ | ⟨c', _, D'⟩⟩ := D.go A.io A.tab K.calm.cr3 on_ g
    · exact .inl ⟨c', D'⟩
    · exact .inr ⟨c', D'⟩
omit Ck hi in
/-- `io_halts`, on the way -/
theorem rest_along {b1 b md c} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b c) :
    Along (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => (∃ c', OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b' c' ∧ c'.mode = .kern 28) ∨ ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b' c') b :=
  along_of (J := fun b => ∃ c, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b c) (OneCpu.io_halts A.io A.tab K.calm.cr3 on_ D) ⟨c, D⟩ (fun _ ⟨_, D⟩ => .io K big on_ D) fun b b' ⟨_, D⟩ g => by
    obtain ⟨_, _, ⟨c', _, D'⟩ | ⟨c', _, D'⟩⟩ := D.go A.io A.tab K.calm.cr3 on_ g
    · exact .inl ⟨c', D'⟩
    · exact .inr (.inr ⟨c', D'⟩)
omit Ck hi in
/-- so the processor halts with nothing typed, or `rest` returns -/
theorem rest_ends {Q : Proc → Prop} {b1 b md c} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (big : n ≤ 2 ^ 64) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat)
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b c) (h1 : ∀ b, Waits y b → Q b)
    (h2 : ∀ b c, OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b c → Along (Mid X img u y N top rd wr sb C cc gate b0) u code Q b) : Along (Mid X img u y N top rd wr sb C cc gate b0) u code Q b := by
  refine (rest_along A K big on_ D).bind fun b' q => ?_
  rcases q with ⟨c', D', md'⟩ | ⟨c', D'⟩
  · cases fr : b'.port.got with
    | none => exact .here (h1 _ ⟨D'.prog, .inr ⟨fr, D'.ip 28 md'⟩⟩)
    | some ch => exact (io_along A K big on_ D' (show b'.port.got.isSome = true by rw [fr]; rfl)).bind fun b' ⟨c', D'⟩ => h2 b' c' D'
  · exact h2 _ _ D'
/-- what compiled code gets to: the next call, or the end -/
theorem Kern.to_call {Q : Proc → Prop} (big : n ≤ 2 ^ 64) (i : ∀ b, Kern X img u N top rd wr sb C cc gate b0 n l o t b → (b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF) → Along (Mid X img u y N top rd wr sb C cc gate b0) u code Q b)
    {P : Machine.St × Word → Prop} {z} (L : Lower.Leads rd wr cc P z) : (∀ z, P z → ¬ ∃ z', Machine.Step rd wr cc z z') → ∀ {b}, (b.st, b.ip) = z → Kern X img u N top rd wr sb C cc gate b0 n l o t b → Along (Mid X img u y N top rd wr sb C cc gate b0) u code Q b := by
  intro no
  induction L with
  | here q =>
    intro b e K
    subst e
    rcases K.next Ck hi A big with h | h
    · exact i b K h
    · exact absurd h (no _ q)
  | step h _ ih =>
    intro b e K
    subst e
    obtain ⟨a, n, k⟩ := K.ran A h
    exact .step (.kern K big) n a fun b' g => ih _ (k b' g).2 rfl (k b' g).1
theorem Kern.comes_back : ∀ (d : Nat) {l o t b}, talkIn l ≤ o.length + d → Kern X img u N top rd wr sb C cc gate b0 n l o t b → n ≤ 2 ^ 64 → Along (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome ∨ Ended b' ∨ Waits y b') b := by
  intro d
  induction d with
  | zero | succ d ih =>
    intro l o t b le K big
    obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
    refine Kern.to_call Ck hi A big (fun b K h => ?_) S (fun z h ⟨z', q⟩ => ?_) rfl K
    · rcases h with h | h | h | h | h
      · exact .here (.inr (.inl ⟨K.calm.prog, h⟩))
      · obtain ⟨m1, I, L⟩ := K.enter Ck hi A big h
        refine (inside_leads A.user_ I L fun _ _ I => .user K big I).imp fun b' q => ?_
        obtain ⟨_, ⟨c', ⟨s', e, md⟩, I'⟩ | ⟨c', ⟨s', e, _⟩, _⟩⟩ := q
        · cases e
          have Th := I'.there
          unfold OneCpu.There at Th; rw [md] at Th
          obtain ⟨f, e, _⟩ := Th
          exact .inl (by rw [e]; rfl)
        · cases e
      · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
        cases fr : b.port.free with
        | false => exact .here (.inr (.inr ⟨K.calm.prog, .inl ⟨fr, 0, by decide, (A.gates _ _ h).2.1 rfl⟩⟩))
        | true =>
          refine (io_along A K big on_ D fr).bind fun b' q => ?_
          obtain ⟨c', D'⟩ := q
          obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' (.inl ⟨h, _, rfl⟩)
          have := K'.due Ck hi A big
          rw [List.length_append, List.length_singleton] at this
          first
            | exact ih (by rw [List.length_append, List.length_singleton]; omega) K' big
            | omega
      · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
        refine (io_along A K big on_ D trivial).bind fun b' q => ?_
        obtain ⟨c', D'⟩ := q
        obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' (.inr (.inl ⟨h, rfl⟩))
        have := K'.due Ck hi A big
        rw [List.length_append, List.length_singleton] at this
        first
          | exact ih (by rw [List.length_append, List.length_singleton]; omega) K' big
          | omega
      · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
        refine rest_ends A K big on_ D (fun _ w => .inr (.inr w)) fun b' c' D' => ?_
        obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' (.inr (.inr ⟨h, rfl⟩))
        have := K'.due Ck hi A big
        rw [List.length_append, List.length_singleton] at this
        first
          | exact ih (by rw [List.length_append, List.length_singleton]; omega) K' big
          | omega
    · cases q with
      | go c _ =>
        rcases h with h | ⟨ef, h, _⟩
        · have h : _ = stop := h
          subst h; cases c.symm.trans A.ready.gates.stop.1
        · cases c.symm.trans (A.ready.gates.no_code _ _ h)
/-- `comes_back`, with what is true on the way -/
theorem back_along (R : Runs u code b0 n b) (big : n ≤ 2 ^ 64) : Along (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome ∨ Ended b' ∨ Waits y b') b := by
  cases R.inv Ck hi A big with
  | @kern l _ _ K => exact Kern.comes_back Ck hi A (talkIn l) (Nat.le_add_left _ _) K big
  | @user l o t b1 n1 m1 s0 c K a h S I w =>
    refine (inside_leads A.user_ I (Trap.Entry.UserCode.user_ends I.hist) fun _ _ I => .user K (by omega) I).bind fun b' q => ?_
    obtain ⟨w', ⟨c', q, I'⟩ | ⟨c', _, B'⟩⟩ := q
    · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
      · cases e
        have Th := I'.there
        unfold OneCpu.There at Th; rw [md] at Th
        obtain ⟨f, e, _⟩ := Th
        exact .here (.inl (by rw [e]; rfl))
      · cases e
    · have K' := (K.returned Ck hi A (by omega) h B' S (w'.trans w)).more a
      exact Kern.comes_back Ck hi A _ (Nat.le_add_left _ _) K' big
  | @io l o t b1 md c k K h on_ D =>
    have go : k.ready b.port → Along (Mid X img u y N top rd wr sb C cc gate b0) u code (fun b' => b'.prog.isSome ∨ Ended b' ∨ Waits y b') b := fun f => by
      refine (io_along A K big on_ D f).bind fun b' q => ?_
      obtain ⟨c', D'⟩ := q
      obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
      exact Kern.comes_back Ck hi A _ (Nat.le_add_left _ _) K' big
    rcases h with ⟨h, ch, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · cases fr : b.port.free with
      | true => exact go fr
      | false =>
        obtain ⟨q, md, Pq⟩ := D.busy.pos
        refine .here (.inr (.inr ⟨D.prog, .inl ⟨fr, q, ?_, D.ip q md⟩⟩))
        unfold Trap.Entry.Port.Pos at Pq
        split at Pq <;> first | decide | contradiction
    · exact go trivial
    · refine rest_ends A K big on_ D (fun _ w => .inr (.inr w)) fun b' c' D' => ?_
      obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' (.inr (.inr ⟨h, rfl⟩))
      exact Kern.comes_back Ck hi A _ (Nat.le_add_left _ _) K' big
end
/-- **A program always runs again**: from everywhere, whatever happens, after finitely many steps a program runs, or the kernel has come to its end, or it waits for the port (`Waits`): `putc`, because the port hasn't sent the last character, or `rest`, because all programs sleep and nothing has come in; then the processor halts, again and again after each interrupt.  So neither compiled code nor the code of `user` and `getc` runs for ever -/
theorem comes_back (B : Booted X u y code p N b0) (R : Runs u code b0 n b) (big : n ≤ 2 ^ 64) : OneCpu.Leads u code (fun b' => b'.prog.isSome ∨ Ended b' ∨ Waits y b') b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, A⟩ := B
  exact (back_along Ck hi A R big).leads
end
end
end KernelRuns
#print axioms KernelRuns.never_fails
#print axioms KernelRuns.program_runs
#print axioms KernelRuns.at_the_end
#print axioms KernelRuns.comes_back
