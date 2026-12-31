-- SPDX-License-Identifier: Apache-2.0
/-
  What the kernel is for one program: a machine of its own.

  `Trap.lean` and everything on top of it say that a program may do anything that the processor lets it do.  That is right for programs that nobody knows.  Here is the other side: a program whose instructions are known.
  It has 16 registers, flags, an address, and a memory of bytes, of which it may read, write or execute some (`View`).  Each step is an instruction of `Machine.lean`, read from this memory (`View.next`), or a call of the kernel, `int 128`, with one of four services: 1 (a page of zeros), 7 (write a character), 8 (read one), 10 (sleep).
  There are no page tables here, no interrupts, no other programs and no kernel.  What is written and read is a list of events.  `Fine` says that a state isn't at the end of what this file describes; a program that is always in such states never does anything that is forbidden, or unknown here.

  The second half connects this with the real machine (`TlbBytes.lean`): `look` is the view that a program has in a state of it, through the page tables, and `Did` says that the processor has executed one instruction for the program.
  `asm/Obeys.lean` proves, for the kernel in the finished file, that a program which runs on it finds exactly this machine.

    Part 0  what `trap` has done for an interrupted program (`user_after`), and when it is the only one (`Sole`)
    Part 1  the machine (`View`, `Step`, `Steps`)            Part 4  that the real machine can do it (`does`)
    Part 2  the view of a program on the real machine        Part 5  the same view in words (`look_words`); the wire; pages
    Part 3  what an instruction does to memory (`exec_mem`)  Part 6  programs that are known, byte by byte (`Code.next`)

  Main theorems: did_look (an instruction on the real machine is one here), does (every instruction here is possible there), always (an invariant of a program holds for ever).
  Trusted, for programs that are run: `look`, `Leads`, `Did`, `View.next` and `View.calls`, on top of `Machine.lean`, `Decode.lean` and `TlbBytes.lean`.  `testing/boot/solo.py trace` compares `View.next`, `Machine.exec` and `Step` with programs on the kernel in QEMU, step by step.
-/
import TlbBytes
import Served
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
/-! ## Part 0. What `trap` has done for an interrupted program, and whether there are others -/
namespace MIR.Calls.Paging.Process.Trap
open MIR X86
section
variable {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {s s' : Mach} {q : Nat}
/-- there is no process but `q` -/
def Sole (p : Nat) (s : Mach) (q : Nat) : Prop := ∀ x, live p s.h x → x = q
/-- **It stays the only one**, as long as it doesn't start another one -/
theorem Sole.step (h : Sole p s q) (R : Reached p X H0 s) {a} (H : Step p s a s') (n : a = .trap 0 → s.r 0 ≠ 0) : Sole p s' q := fun x l =>
  Classical.byContradiction fun ne => by
    obtain ⟨_, e, _, z, _⟩ := born R (fun l => ne (h x l)) H l
    exact n e z
/-- the first program is the only one -/
theorem boot_sole {pc} (B : Boots p X H0 pc s) (hp : pc + 65536 ≤ 2 ^ 47) (l : live p s.h q) : Sole p s q := by
  obtain ⟨S, K, i, _, _, Y, _, _, _, _, ⟨_, _, _, st, _⟩, _⟩ := B.booted hp
  have e : ∀ q, live p s.h q → q = i := fun q l => ((st q).1 (Y.live.1 l)).resolve_left fun l => l.2 rfl
  exact fun x l' => (e x l').trans (e q l).symm
end
end MIR.Calls.Paging.Process.Trap
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io} {Q : Nat → Prop}
/-- **From an interrupt on**, whatever its reason: later some program runs.  Then the kernel has first written or read what the program asked for, `o1`, and `trap` has run once; and since then every process in `Q`, none of which has run, has done nothing.  (`user_called` for any event, and with what is written and read.)  If one of them is the only process, nothing else has been written or read, and it still is -/
theorem user_after {s0 s s1 m e o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1) (P : Along u p (Idles p Q) (.code s0 s1) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ o1 r1 m1 m' w, Talks p m.h e.why m.r o1 r1 ∧ Trap.Step p { m with r := r1 } (.trap e.why) m1 ∧ Fine p X H0 s' m' ∧ (∀ q, Q q → Away p q m1 m') ∧ o' = o1 ++ w ∧ ∀ q, Q q → Sole p m1 q → w = [] ∧ Sole p m' q := by
  have md := i.isUser
  have L : Lead u p (Carries p X H0 (fun w m' => ∃ o1 r1 m1 w', Talks p m.h e.why m.r o1 r1 ∧ Trap.Step p { m with r := r1 } (.trap e.why) m1 ∧ (∀ q, Q q → Away p q m1 m') ∧ w = o1 ++ w' ∧ ∀ q, Q q → Sole p m1 q → w' = [] ∧ Sole p m' q) []) (.code s0 s1) := event_carries H F i fun o1 r' m1 T st =>
    ⟨o1, r', m1, [], T, st, fun _ _ => .nil, by simp, fun _ _ h => ⟨rfl, h⟩⟩
  obtain ⟨m', F', o1, r1, m1, w, T, st, A, e, so⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨o1, r1, m1, w', T, st1, A, e, so⟩ => by
    -- while a program runs, there is another one
    have no : ∀ q, Q q → ¬ Sole p m1 q := fun q h S => by
      obtain ⟨x, r⟩ := some_runs F2.reached (F2.user.1 us.isUser)
      exact n q h (F2.whose us.isUser ((so q h S).2 x r.1 ▸ r))
    have k := keeps_idle (m1 := m1) s2 m2 d s3 w F2 us n A
    exact ⟨fun m' b st h => ⟨o1, r1, m1, w', T, st1, k.1 m' b st h, e, fun q h S => absurd S (no q h)⟩, fun e' ed o2 r' m' T' st => ⟨o1, r1, m1, w' ++ o2, T, st1, k.2 e' ed o2 r' m' T' st, by rw [e, List.append_assoc], fun q h S => absurd S (no q h)⟩⟩) u'
  exact ⟨o1, r1, m1, m', w, T, st, F', A, e, so⟩
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode

namespace Solo
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry (legal)
open MIR.Calls.Paging.Process.Trap.Entry.Port (Own)
open MIR.Calls.Paging.Process.Trap.Entry.Tlb (Uses)
open X86 (Acc PMem userO)
open MIR.Calls (upd)
open MIR.Calls.Paging.Process.Trap (sees)
open MIR.Calls.Paging (KV)
open OneCpu (W Proc tabs)
open Decode (Ins Bytes decode)
open TlbBytes (TFull TStep now root)

/-! ## Part 1. The machine of one program -/
/-- **What a program has**: registers, flags and memory, as in `Machine.lean`; the address of its next instruction; and which bytes it may read, write and execute.  What is said about the contents of a byte that it can't read doesn't matter; it is 0 -/
structure View where
  st : St
  ip : Word
  rd : Word → Bool
  wr : Word → Bool
  ex : Word → Bool
/-- the bytes of the next instruction, as far as they may be executed; the processor takes at most 15 -/
def View.bytes (s : View) : Bytes := fun j => if j < 15 ∧ s.ex (s.ip + W j) = true then some (s.st.mem (s.ip + W j)).toNat else none
/-- a constant of 64 bits in memory -/
def View.quad (s : View) (a : Machine.Addr) : Option Word := if may s.rd 8 (a.at s.st) then some (W (rdN s.st.mem 8 (a.at s.st))) else none
/-- as `Decode.resolve`; instructions that only a kernel may use aren't there -/
def View.resolve (s : View) : Ins → Option Op
  | .x (.op o) => some o
  | .bin o d a => (s.quad a).map fun v => .bini o .q d v
  | .cmp d a => (s.quad a).map fun v => .cmpi .q d v
  | .test d a => (s.quad a).map fun v => .testi .q d v
  | _ => none
/-- **The next instruction**, read from memory, and the address behind it -/
def View.next (s : View) : Option (Op × Word) := (decode s.bytes s.ip).bind fun r => (s.resolve r.1).map fun o => (o, s.ip + W r.2)
/-- the next instruction is `int 128`: the bytes cd 80 -/
def View.calls (s : View) : Prop := s.bytes 0 = some 0xcd ∧ s.bytes 1 = some 0x80
instance (s : View) : Decidable s.calls := inferInstanceAs (Decidable (_ ∧ _))
/-- the kernel has answered: `a` is in rax, and the program goes on behind `int 128` -/
def View.back (s : View) (a : Word) : View := { s with st := s.st.put 0 a, ip := s.ip + 2 }
/-- a new page at the number `p`, full of zeros, to write (`w`) or to execute -/
def View.page (s : View) (p : Nat) (w : Bool) : View where
  st := { s.st with mem := fun a => if a.toNat / 4096 = p then 0 else s.st.mem a }
  ip := s.ip
  rd := fun a => if a.toNat / 4096 = p then true else s.rd a
  wr := fun a => if a.toNat / 4096 = p then w else s.wr a
  ex := fun a => if a.toNat / 4096 = p then !w else s.ex a
/-- **One step**, and what is written and read in it.  (rax is register 0, rdi 5, rsi 4) -/
inductive Step (s : View) : List Io → View → Prop
  /-- an instruction; `any`: what the processor leaves in the flags where nothing is said about them -/
  | op {any o n st ip} : s.next = some (o, n) → exec ⟨s.rd, s.wr, any⟩ n o s.st = some (st, ip) → Step s [] { s with st := st, ip := ip }
  /-- 7: the low byte of rdi is written -/
  | out : s.calls → s.st.g 0 = 7 → Step s [.out ((s.st.g 5).toNat % 256)] (s.back 0)
  /-- 8: an answer from outside, in rdi: a character that has been typed, or a number that isn't one (256 or more) -/
  | inp (x : Word) : s.calls → s.st.g 0 = 8 → Step s [.inp x.toNat] { s.back 0 with st := (s.back 0).st.put 5 x }
  /-- 10: some time later -/
  | sleep {a : Word} : s.calls → s.st.g 0 = 10 → a.toNat ≤ 1 → Step s [] (s.back a)
  /-- 1: a page at the address in rdi, where nothing was before -/
  | page : s.calls → s.st.g 0 = 1 → (s.st.g 5).toNat < 2 ^ 47 → (∀ a : Word, a.toNat / 4096 = (s.st.g 5).toNat / 4096 → s.rd a = false) → Step s [] ((s.back 0).page ((s.st.g 5).toNat / 4096) (s.st.g 4 != 0))
  /-- ... or not -/
  | full {a : Word} : s.calls → s.st.g 0 = 1 → a ≠ 0 → a.toNat < 100 → Step s [] (s.back a)
/-- any number of steps -/
inductive Steps (s : View) : List Io → View → Prop
  | nil : Steps s [] s
  | snoc {l s1 e s2} : Steps s l s1 → Step s1 e s2 → Steps s (l ++ e) s2
theorem Steps.trans {a b c : View} {l l' : List Io} (h : Steps a l b) (g : Steps b l' c) : Steps a (l ++ l') c := by
  induction g with
  | nil => rw [List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc]; exact .snoc ih s
/-- one event at most in a step -/
theorem Step.one {s s' : View} {e : List Io} (h : Step s e s') : e = [] ∨ ∃ x, e = [x] := by cases h <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
/-- **Whatever has been written and read at an earlier moment** is also written and read on some steps; `f`: what one sees of an event -/
theorem Steps.cut {f : Io → Option Io} {s s' : View} {es : List Io} (h : Steps s es s') : ∀ {v : List Io}, v <+: es.filterMap f → ∃ es' s1, Steps s es' s1 ∧ es'.filterMap f = v := by
  induction h with
  | nil => intro v p; exact ⟨[], s, .nil, (List.prefix_nil.1 p).symm⟩
  | @snoc l s1 e s2 P g ih =>
    intro v p
    have whole : ∀ {v}, v = (l ++ e).filterMap f → ∃ es' s1, Steps s es' s1 ∧ es'.filterMap f = v := fun h => ⟨_, _, P.snoc g, h.symm⟩
    rcases g.one with rfl | ⟨x, rfl⟩
    · rw [List.append_nil] at p; exact ih p
    · cases c : f x with
      | none => rw [List.filterMap_append, List.filterMap_cons_none c, List.filterMap_nil, List.append_nil] at p; exact ih p
      | some b =>
        have e : (l ++ [x]).filterMap f = l.filterMap f ++ [b] := by rw [List.filterMap_append, List.filterMap_cons_some c]; rfl
        rw [e] at p
        rcases List.prefix_concat_iff.1 p with h | h
        · exact whole (h.trans e.symm)
        · exact ih h
/-- **The program can go on**, and only as this file says: it is in the lower half of the addresses; and its next instruction is one that is known and may be executed, with its accesses to memory; or it is a call of one of the four services -/
def View.Fine (s : View) : Prop := s.ip.toNat < 2 ^ 47 ∧
  ((∃ o n, s.next = some (o, n) ∧ ∀ any, (exec ⟨s.rd, s.wr, any⟩ n o s.st).isSome) ∨ s.calls ∧ (s.ip + 2).toNat < 2 ^ 47 ∧ (s.st.g 0 = 1 ∨ s.st.g 0 = 7 ∨ s.st.g 0 = 8 ∨ s.st.g 0 = 10))
/-- it always can -/
def Safe (s : View) : Prop := ∀ l s', Steps s l s' → s'.Fine
/-- **An invariant** of the program and of what it has written and read so far -/
theorem always {s0 : View} {I : List Io → View → Prop} (i : I [] s0) (k : ∀ l s e s', I l s → Step s e s' → I (l ++ e) s') : ∀ {l s}, Steps s0 l s → I l s := fun h => by
  induction h with
  | nil => exact i
  | snoc _ g ih => exact k _ _ _ _ ih g

/-! ## Part 2. The view that a program has on the real machine -/
/-- the flags among the bits of rflags -/
def flagsOf (f : Word) : Flags := ⟨f.toNat.testBit 6, f.toNat.testBit 0, f.toNat.testBit 7, f.toNat.testBit 11⟩
/-- where a program gets with an address and a kind of access: a byte of the physical memory, or nowhere -/
abbrev Map := Word → Acc → Option Nat
/-- **Where the processor may lead the program that runs**: for each address and each kind of access by the page tables, with entries as they are or have been since CR3 was last written -/
def Leads (t : TFull) (T : Map) : Prop := ∀ va a, ∃ M, Uses t.old M ∧ T va a = userO M (root t.x.p) va.toNat a
/-- by the page tables as they are now -/
def tables (b : Proc) : Map := fun va a => X86.user (now b) (root b) va.toNat a
/-- **The view of the program that runs**, when the processor leads it as `T` says.  The kernel has the physical memory at `KV` -/
def look (T : Map) (b : Proc) : View where
  st := ⟨b.st.g, flagsOf (b.prog.getD 0), fun va => match T va .read with | some pa => b.st.mem (W (KV + pa)) | none => 0⟩
  ip := b.ip
  rd := fun va => (T va .read).isSome
  wr := fun va => (T va .write).isSome
  ex := fun va => (T va .exec).isSome
/-- **The processor has executed an instruction for the program**, which leaves it the registers, flags and memory `s` and the address `ip`: what the program has in its memory is what `s` says, and nothing else in the machine has changed.  Flags that `Machine.lean` doesn't know may be anything that a program can have -/
structure Did (T : Map) (b : Proc) (s : St) (ip : Word) (b' : Proc) : Prop where
  rest : ∃ f m d, b' = { b with st := ⟨s.g, b.st.fl, m⟩, ip := ip, prog := some f, port := d } ∧ legal f.toNat = true ∧ flagsOf f = s.fl ∧ Own b.port d
  own : ∀ va pa, T va .read = some pa → b'.st.mem (W (KV + pa)) = s.mem va
  other : ∀ x, (∀ va pa, T va .read = some pa → x ≠ W (KV + pa)) → b'.st.mem x = b.st.mem x

/-! ## Part 3. What an instruction does to memory -/
/-- **An instruction changes at most eight bytes**, one after the other, and only where the program may write -/
theorem exec_mem {E : Env} {n : Word} {o : Op} {s s' : St} {ip : Word} (h : exec E n o s = some (s', ip)) : ∃ k a v, k ≤ 8 ∧ may E.wr k a = true ∧ s'.mem = wrN s.mem k a v := by
  have no : ∀ {x : St × Word}, x.1.mem = s.mem → some x = some (s', ip) → ∃ k a v, k ≤ 8 ∧ may E.wr k a = true ∧ s'.mem = wrN s.mem k a v := fun {x} e h => by
    cases h; exact ⟨0, 0, 0, by decide, rfl, by rw [e]; funext x; exact (if_neg (Nat.not_lt_zero _)).symm⟩
  cases o <;> dsimp only [exec] at h
  case load => split at h; exact no rfl h; cases h
  case store z a r =>
    split at h
    · rename_i c; cases h; exact ⟨z.bytes, _, _, by cases z <;> decide, c, rfl⟩
    · cases h
  case div => split at h; exact no rfl h; cases h
  case cmov => split at h <;> exact no rfl h
  case call => split at h; (rename_i c; cases h; exact ⟨8, _, _, Nat.le_refl _, c, rfl⟩); cases h
  case ret => split at h; exact no rfl h; cases h
  case push => split at h; (rename_i c; cases h; exact ⟨8, _, _, Nat.le_refl _, c, rfl⟩); cases h
  case pushi => split at h; (rename_i c; cases h; exact ⟨8, _, _, Nat.le_refl _, c, rfl⟩); cases h
  case pushm =>
    split at h
    · split at h; (rename_i c; cases h; exact ⟨8, _, _, Nat.le_refl _, c, rfl⟩); cases h
    · cases h
  case pop => split at h; exact no rfl h; cases h
  case popm =>
    split at h
    · rename_i c; cases h; exact ⟨8, _, _, Nat.le_refl _, c.2, rfl⟩
    · cases h
  all_goals exact no rfl h
theorem may_at {p : Word → Bool} : ∀ {n : Nat} {a : Word}, may p n a = true → ∀ j, j < n → p (a + W j) = true
  | n + 1, a, h, j, l => by
    unfold may at h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => rw [show a + W 0 = a from BitVec.add_zero a]; exact h.1
    | succ j => have := may_at h.2 j (Nat.lt_of_succ_lt_succ l); rwa [BitVec.add_assoc, BitVec.add_comm 1, show W j + 1 = W (j + 1) from OneCpu.W_add j 1] at this
/-- a byte that changes is one that the program may write -/
theorem exec_where {E : Env} {n : Word} {o : Op} {s s' : St} {ip : Word} (h : exec E n o s = some (s', ip)) {x : Word} (ne : s'.mem x ≠ s.mem x) : E.wr x = true := by
  obtain ⟨k, a, v, l, w, e⟩ := exec_mem h
  rw [e] at ne
  unfold wrN at ne
  split at ne
  · rename_i c
    have := may_at w _ c
    rwa [show a + W (x - a).toNat = x by rw [OneCpu.W_to, BitVec.add_comm]; exact BitVec.sub_add_cancel x a] at this
  · exact absurd rfl ne
/-- **An instruction that the processor has executed is one of the program's own machine**, if the page tables lead the program to the same places afterwards, and it can read whatever it can write -/
theorem did_look {T : Map} {b b' : Proc} {s : St} {ip n : Word} {o : Op} {any : Flags} (D : Did T b s ip b') (wr : ∀ va, (T va .write).isSome → (T va .read).isSome) (h : exec ⟨(look T b).rd, (look T b).wr, any⟩ n o (look T b).st = some (s, ip)) :
    look T b' = { look T b with st := s, ip := ip } := by
  obtain ⟨f, m, d, rfl, _, fl, _⟩ := D.rest
  unfold look
  refine congrArg (fun s : St => View.mk s ip _ _ _) ?_
  have em : ∀ {fl fl' : Flags} {k k' : Word → BitVec 8}, fl = fl' → k = k' → St.mk s.g fl k = St.mk s.g fl' k' := fun a b => by rw [a, b]
  refine em fl (funext fun va => ?_)
  cases e : T va .read with
  | some pa => exact D.own va pa e
  | none =>
    refine Classical.byContradiction fun ne => ?_
    have := wr va (exec_where h (x := va) (by unfold look; dsimp only; rw [e]; exact fun q => ne q.symm))
    rw [e] at this; cases this

/-! ## Part 4. The real machine can do it -/
/-- what is true of the page tables of a program: where it may write or execute it may also read, it is the same byte, in the gigabyte that there is, and at the same place in its page; and no byte is at two addresses -/
structure Fit (T : Map) : Prop where
  low : ∀ {va a pa}, T va a = some pa → pa < 2 ^ 30 ∧ pa % 4096 = va.toNat % 4096
  read : ∀ {va a pa}, T va a = some pa → T va .read = some pa
  inj : ∀ {va va' pa}, T va .read = some pa → T va' .read = some pa → va = va'
/-- from `t` to `t'` by steps in which the program that runs does something; nobody interrupts it -/
inductive Within (t : TFull) : TFull → Prop
  | nil : t.x.p.prog.isSome → Within t t
  | snoc {y z} : Within t y → TStep y (some z) → z.x.p.prog.isSome → z.x.p.cr3 = y.x.p.cr3 → Within t z
theorem Within.prog {t t' : TFull} (h : Within t t') : t'.x.p.prog.isSome := by cases h <;> assumption
theorem Within.cr3 {t t' : TFull} (h : Within t t') : t'.x.p.cr3 = t.x.p.cr3 := by
  induction h with
  | nil => rfl
  | snoc _ _ _ e ih => exact e.trans ih
theorem Within.trans {a b c : TFull} (h : Within a b) (g : Within b c) : Within a c := by
  induction g with
  | nil => exact h
  | snoc _ s p e ih => exact .snoc ih s p e
theorem place_ne {pa pa' : Nat} (h : pa < 2 ^ 30) (h' : pa' < 2 ^ 30) (n : pa ≠ pa') : W (KV + pa) ≠ W (KV + pa') := fun e => by
  have k := OneCpu.kv_num
  have := congrArg BitVec.toNat e
  rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this
  omega
/-- **The program writes some bytes**, one after the other, where its page tables lead it -/
theorem store {T : Map} (F : Fit T) (a : Word) (f : Word → BitVec 8) (k : Nat) : ∀ {t : TFull}, t.x.p.prog.isSome → (∀ t1, Within t t1 → tables t1.x.p = T) → (∀ j, j < k → (T (a + W j) .write).isSome) →
    ∃ t' m, Within t t' ∧ t'.x.p = { t.x.p with st := { t.x.p.st with mem := m } } ∧ (∀ j pa, j < k → T (a + W j) .read = some pa → m (W (KV + pa)) = f (a + W j)) ∧
      ∀ x, (∀ j pa, j < k → T (a + W j) .read = some pa → x ≠ W (KV + pa)) → m x = t.x.p.st.mem x := by
  induction k with
  | zero => exact fun {t} h _ _ => ⟨t, t.x.p.st.mem, .nil h, rfl, fun _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    intro t h K w
    obtain ⟨t1, m1, P, e, a1, a2⟩ := ih h K fun j l => w j (Nat.lt_succ_of_lt l)
    obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 P.prog
    obtain ⟨pa, ep⟩ := Option.isSome_iff_exists.1 (w k (Nat.lt_succ_self k))
    have er := F.read ep
    have lo := (F.low ep).1
    have q : X86.user (tabs t1.x.p.st.mem) (t1.x.p.cr3.toNat / 4096) (a + W k).toNat .write = some pa := (congrFun (congrFun (K t1 P) (a + W k)) .write).trans ep
    have s : TStep t1 _ := .step (.mk (d := t1.x.p.port) (Own.refl _) (.write (x := t1.x.uart t1.x.p.port) (f := g) (va := a + W k) (b := f (a + W k)) eg))
    refine ⟨_, fun x => if x = W (KV + pa) then f (a + W k) else m1 x, .snoc P s P.prog rfl, ?_, fun j pa' l e' => ?_, fun x n => ?_⟩
    · have pk : OneCpu.poke t1.x.p.st.mem (t1.x.p.cr3.toNat / 4096) (a + W k) (f (a + W k)) = fun x => if x = W (KV + pa) then f (a + W k) else m1 x := by
        unfold OneCpu.poke; rw [q]; dsimp only; rw [if_pos lo, show t1.x.p.st.mem = m1 by rw [e]]
      show { t1.x.p with st := { t1.x.p.st with mem := OneCpu.poke t1.x.p.st.mem (t1.x.p.cr3.toNat / 4096) (a + W k) (f (a + W k)) } } = _
      rw [pk, e]
    · dsimp only
      by_cases c : pa' = pa
      · subst c
        have := F.inj e' er
        rw [if_pos rfl, this]
      · rw [if_neg (place_ne (F.low e').1 lo c)]
        refine a1 j pa' (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) fun e => c ?_) e'
        subst e; exact Option.some.inj (e'.symm.trans er)
    · dsimp only
      rw [if_neg (n k pa (Nat.lt_succ_self k) er)]
      exact a2 x fun j pa' l e' => n j pa' (Nat.lt_succ_of_lt l) e'
/-- there are rflags that a program may have with any of the four flags -/
theorem has_flags : ∀ fl : Flags, ∃ f : Word, legal f.toNat = true ∧ flagsOf f = fl := by
  have : ∀ z c s o : Bool, legal (W (514 + (if c then 1 else 0) + (if z then 64 else 0) + (if s then 128 else 0) + if o then 2048 else 0)).toNat = true ∧
      flagsOf (W (514 + (if c then 1 else 0) + (if z then 64 else 0) + (if s then 128 else 0) + if o then 2048 else 0)) = ⟨z, c, s, o⟩ := by decide
  exact fun ⟨z, c, s, o⟩ => ⟨_, this z c s o⟩
/-- `does`, and the port does nothing on its own meanwhile -/
theorem does_ {t : TFull} {T : Map} (F : Fit T) (h : t.x.p.prog.isSome) (K : ∀ t1, Within t t1 → tables t1.x.p = T) {o : Op} {n ip : Word} {any : Flags} {s : St} (e : exec ⟨(look T t.x.p).rd, (look T t.x.p).wr, any⟩ n o (look T t.x.p).st = some (s, ip)) :
    ∃ t', Within t t' ∧ Did T t.x.p s ip t'.x.p ∧ t'.x.p.port = t.x.p.port := by
  obtain ⟨k, a, v, le, w, em⟩ := exec_mem e
  obtain ⟨t1, m, P, e1, a1, a2⟩ := store F a s.mem k h K (may_at w)
  obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 P.prog
  obtain ⟨f', lf, ff⟩ := has_flags s.fl
  have st : TStep t1 _ := .step (.mk (d := t1.x.p.port) (Own.refl _) (.comp (x := t1.x.uart t1.x.p.port) (f := g) (g := s.g) (ip := ip) (f' := f') eg lf))
  refine ⟨_, .snoc P st rfl rfl, ⟨⟨f', m, t1.x.p.port, ?_, lf, ff, by rw [e1]; exact Own.refl _⟩, fun va pa q => ?_, fun x n => ?_⟩, by show t1.x.p.port = _; rw [e1]⟩
  · show { t1.x.p with st := { t1.x.p.st with g := s.g }, ip := ip, prog := some f' } = _
    rw [e1]
  · show t1.x.p.st.mem (W (KV + pa)) = _
    rw [e1]
    show m (W (KV + pa)) = _
    by_cases c : (va - a).toNat < k
    · have ev : a + W (va - a).toNat = va := by rw [OneCpu.W_to, BitVec.add_comm]; exact BitVec.sub_add_cancel va a
      have := a1 _ pa c (by rw [ev]; exact q)
      rwa [ev] at this
    · rw [a2 _ fun j pa' l q' x => c ?_, em]
      · show _ = if (va - a).toNat < k then _ else _
        rw [if_neg c]
        show _ = match T va .read with | some pa => t.x.p.st.mem (W (KV + pa)) | none => 0
        rw [q]
      · have : pa = pa' := Classical.byContradiction fun c => place_ne (F.low q).1 (F.low q').1 c x
        subst this
        have := F.inj q q'
        rw [this, BitVec.add_comm, BitVec.add_sub_cancel, OneCpu.W_nat (by omega)]; exact l
  · show t1.x.p.st.mem x = _
    rw [e1]
    exact a2 x fun j pa _ q => n _ pa q
/-- **Every instruction of the program's own machine is one that the real machine can execute for it**: so `Did` describes something that happens -/
theorem does {t : TFull} {T : Map} (F : Fit T) (h : t.x.p.prog.isSome) (K : ∀ t1, Within t t1 → tables t1.x.p = T) {o : Op} {n ip : Word} {any : Flags} {s : St} (e : exec ⟨(look T t.x.p).rd, (look T t.x.p).wr, any⟩ n o (look T t.x.p).st = some (s, ip)) :
    ∃ t', Within t t' ∧ Did T t.x.p s ip t'.x.p := by
  obtain ⟨t', a, b, _⟩ := does_ F h K e; exact ⟨t', a, b⟩

/-! ## Part 5. In words; the wire; pages -/
/-- the bytes of a number that is in memory -/
theorem rdN_byte {m : Word → BitVec 8} : ∀ {n a j : Nat}, j < n → BitVec.ofNat 8 (rdN m n (W a) / 256 ^ j) = m (W (a + j))
  | n + 1, a, 0, _ => by
    unfold rdN
    rw [Nat.pow_zero, Nat.div_one]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (m (W a)).isLt)
  | n + 1, a, j + 1, l => by
    have ih := rdN_byte (m := m) (n := n) (a := a + 1) (j := j) (Nat.lt_of_succ_lt_succ l)
    unfold rdN
    have := (m (W a)).isLt
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul, show W a + 1 = W (a + 1) from OneCpu.W_add a 1, show ((m (W a)).toNat + 256 * rdN m n (W (a + 1))) / 256 = rdN m n (W (a + 1)) by omega, ih, show a + 1 + j = a + (j + 1) by omega]
/-- the byte at `va`, from the word that the page tables lead to -/
def byteOf (v : Option Nat) (va : Word) : BitVec 8 := match v with | some v => BitVec.ofNat 8 (v / 256 ^ (va.toNat % 8)) | none => 0
/-- **What a program sees depends only on what `X86.uread` says for each address and each kind of access**, and on its registers.  That is how the theorems about the kernel speak about it -/
theorem look_words {b : Proc} (F : Fit (tables b)) : look (tables b) b = ⟨⟨b.st.g, flagsOf (b.prog.getD 0), fun va => byteOf (X86.uread (now b) (root b) va.toNat .read) va⟩, b.ip,
    fun va => (X86.uread (now b) (root b) va.toNat .read).isSome, fun va => (X86.uread (now b) (root b) va.toNat .write).isSome, fun va => (X86.uread (now b) (root b) va.toNat .exec).isSome⟩ := by
  have r : ∀ va a, (X86.uread (now b) (root b) va a).isSome = (X86.user (now b) (root b) va a).isSome := fun va a => by unfold X86.uread; exact Option.isSome_map
  unfold look
  rw [show (fun va : Word => (tables b va .read).isSome) = fun va : Word => (X86.uread (now b) (root b) va.toNat .read).isSome from funext fun va => (r _ _).symm,
    show (fun va : Word => (tables b va .write).isSome) = fun va : Word => (X86.uread (now b) (root b) va.toNat .write).isSome from funext fun va => (r _ _).symm,
    show (fun va : Word => (tables b va .exec).isSome) = fun va : Word => (X86.uread (now b) (root b) va.toNat .exec).isSome from funext fun va => (r _ _).symm]
  refine congrArg (fun m => View.mk ⟨b.st.g, flagsOf (b.prog.getD 0), m⟩ b.ip _ _ _) (funext fun va => ?_)
  unfold X86.uread byteOf
  cases e : tables b va .read with
  | none => rw [show X86.user (now b) (root b) va.toNat .read = none from e]; rfl
  | some pa =>
    obtain ⟨l, al⟩ := F.low e
    rw [show X86.user (now b) (root b) va.toNat .read = some pa from e]
    have k := OneCpu.kv_num
    show b.st.mem (W (KV + pa)) = BitVec.ofNat 8 (tabs b.st.mem (pa / 8) / 256 ^ (va.toNat % 8))
    unfold tabs
    rw [if_pos (by omega), rdN_byte (m := b.st.mem) (a := KV + 8 * (pa / 8)) (n := 8) (j := va.toNat % 8) (Nat.mod_lt _ (by decide)), show KV + 8 * (pa / 8) + va.toNat % 8 = KV + pa by omega]

/-- the view of a process with the registers `r` (16: the address, 17: the flags), which finds the words `S` -/
def viewOf (r : Nat → Nat) (S : Nat → Acc → Option Nat) : View :=
  ⟨⟨fun i => W (r i.val), flagsOf (W (r 17)), fun va => byteOf (S va.toNat .read) va⟩, W (r 16), fun va => (S va.toNat .read).isSome, fun va => (S va.toNat .write).isSome, fun va => (S va.toNat .exec).isSome⟩
theorem viewOf_congr {r r' : Nat → Nat} {S S' : Nat → Acc → Option Nat} (h : ∀ i, i < 18 → r i = r' i) (g : ∀ va a, S va a = S' va a) : viewOf r S = viewOf r' S' := by
  have : S = S' := funext fun va => funext fun a => g va a
  subst this
  unfold viewOf
  rw [h 16 (by decide), h 17 (by decide), show (fun i : Reg => W (r i.val)) = fun i : Reg => W (r' i.val) from funext fun i => by rw [h i.val (by omega)]]
/-- the 16 pages of the image `img`, 64-bit words, at 0x400000, to read and to execute; every other access faults -/
def imageAt (img : Nat → Nat) (va : Nat) (a : Acc) : Option Nat :=
  if 4194304 / 4096 ≤ va / 4096 ∧ va / 4096 < 4194304 / 4096 + 16 ∧ a ≠ .write then some (img ((va / 4096 - 4194304 / 4096) * 512 + va % 4096 / 8)) else none
/-- **The first program's view**, when it begins: 0 in all registers, the address 0x400000, no flags, and its image -/
def first (img : Nat → Nat) : View := viewOf (MIR.Calls.Paging.Process.Trap.fresh 4194304) (imageAt img)

/-- **The wire of the serial port only grows** -/
theorem wire_grows {t t' : TFull} (g : TStep t (some t')) : ∃ w, t'.x.p.port.wire = t.x.p.port.wire ++ w := by
  have same : ∀ {x x' : MIR.Calls.Paging.Process.Trap.Entry.Port.Uart}, Own x x' → ∃ w, x'.wire = x.wire ++ w := fun h => ⟨[], by rw [h.wire, List.append_nil]⟩
  generalize eo : some t' = o at g
  cases g with
  | @step y g =>
    cases eo
    generalize ey : some y = o at g
    obtain ⟨ow, g⟩ := g
    rename_i d
    show ∃ w, y.p.port.wire = _
    cases g with
    | @run p0 u _ _ _ g =>
      cases ey
      show ∃ w, p0.port.wire = _
      generalize ep : some p0 = o at g
      cases g with
      | @plain i k any q co _ =>
        have : p0.port = d := by
          cases i with
          | op i => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ep.symm; rfl
          | cld => cases ep; rfl
          | lidt a => cases ep; rfl
          | cr3 r =>
            have e : some p0 = (if _ then _ else _) := ep
            split at e <;> cases e; rfl
          | iretq =>
            have e : some p0 = (if _ then _ else _) := ep
            split at e <;> cases e; rfl
          | _ => cases ep
        rw [this]; exact same ow
      | fetch => cases ep; exact ⟨_, congrArg (· ++ _) ow.wire⟩
      | send => cases ep; exact ⟨_, congrArg (· ++ _) ow.wire⟩
      | wait f cs ss q co =>
        have e : some p0 = (if _ then _ else _) := ep
        split at e <;> cases e
        exact same ow
      | _ => cases ep <;> exact same ow
    | @sys i n _ _ =>
      have : y.p.port = d := by
        cases i with
        | lgdt a => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ey.symm; rfl
        | ltr r =>
          have e : some y = (if _ then _ else _) := ey
          split at e
          · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e.symm
            obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
            split at e <;> cases e; rfl
          · cases e
        | seg k r =>
          have e : some y = (if _ then _ else _) := ey
          split at e <;> cases e; rfl
        | out p =>
          obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 ey.symm
          unfold StartUp.Full.port at e
          show z.p.port = d
          split at e
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
          split at e
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
          split at e
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
          split at e
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
          split at e <;> cases e; rfl
      rw [this]; exact same ow
    | comp => cases ey; exact same ow
    | write => cases ey; exact same ow
    | wait f cs ss _ _ _ =>
      obtain ⟨p0, e, rfl⟩ := Option.map_eq_some_iff.1 ey.symm
      unfold StartUp.Full.nest at e
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      · cases e; exact same ow
      · cases e
    | event =>
      obtain ⟨p0, e, rfl⟩ := Option.map_eq_some_iff.1 ey.symm
      unfold StartUp.Full.enter at e
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      · cases e; exact same ow
      · cases e
    | _ => cases ey
  | write ow => cases eo; exact same ow
  | _ => cases eo
/-- where a program may write or execute, it may read, and it is the same byte -/
theorem user_read {M : X86.PMem} {r va : Nat} {a : X86.Acc} {pa : Nat} (h : X86.user M r va a = some pa) : X86.user M r va .read = some pa := by
  unfold X86.user at h ⊢
  split at h
  · rename_i c; rw [if_pos c]
    cases e : X86.walk M 4 r va with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some] at h ⊢
      split at h
      · rename_i c; rw [if_pos ⟨c.1, nofun, nofun⟩]; exact h
      · cases h
  · cases h
theorem user_canon {M : X86.PMem} {r va : Nat} {a : X86.Acc} {pa : Nat} (h : X86.user M r va a = some pa) : X86.canon va := by
  unfold X86.user at h
  split at h
  · assumption
  · cases h
section
variable {m : MIR.Calls.Paging.Process.Trap.Mach} {q : Nat}
/-- whether a walk finds something, and with which rights, is the same for all addresses of a page -/
theorem walk_page {M : X86.PMem} {va va' : Nat} (h : va / 4096 = va' / 4096) : ∀ l t, (X86.walk M l t va).map (fun r => (r.w, r.u, r.x)) = (X86.walk M l t va').map fun r => (r.w, r.u, r.x)
  | 0, _ => rfl
  | l + 1, t => by
    have e : X86.ix va l = X86.ix va' l := by
      unfold X86.ix
      rw [Nat.pow_add, show 2 ^ 12 = 4096 from rfl, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
    have ih := walk_page (M := M) h l (X86.frame (M (t * 512 + X86.ix va' l)))
    unfold X86.walk
    dsimp only
    rw [e]
    split
    · rfl
    split
    · split <;> rfl
    · rw [Option.map_map, Option.map_map]
      cases a : X86.walk M l (X86.frame (M (t * 512 + X86.ix va' l))) va <;> cases b : X86.walk M l (X86.frame (M (t * 512 + X86.ix va' l))) va' <;> rw [a, b] at ih <;> simp_all
/-- so a page is there for all of its addresses, or for none -/
theorem user_page {M : PMem} {r va va' : Nat} (h : va / 4096 = va' / 4096) (a : Acc) (z : X86.user M r va a = none) : X86.user M r va' a = none := by
  have w := walk_page (M := M) h 4 r
  have c : X86.canon va ↔ X86.canon va' := by unfold X86.canon; omega
  unfold X86.user at z ⊢
  by_cases cv : X86.canon va
  · rw [if_pos cv] at z; rw [if_pos (c.1 cv)]
    cases x : X86.walk M 4 r va' with
    | none => rfl
    | some r' =>
      cases y : X86.walk M 4 r va with
      | none => rw [x, y] at w; cases w
      | some r =>
        rw [x, y] at w
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at w
        rw [y] at z
        simp only [Option.bind_some] at z ⊢
        rw [← w.1, ← w.2.1, ← w.2.2]
        split at z
        · cases z
        · rename_i n; rw [if_neg n]
  · rw [if_neg fun h => cv (c.2 h)]
theorem sees_page {va va' : Nat} (h : va / 4096 = va' / 4096) (a : Acc) (z : sees 0 m q va a = none) : sees 0 m q va' a = none :=
  Option.map_eq_none_iff.2 (user_page h a (Option.map_eq_none_iff.1 z))
end
theorem view_put {r : Nat → Nat} {S : Nat → X86.Acc → Option Nat} {i : Reg} {x : Nat} : ({ viewOf r S with st := (viewOf r S).st.put i (W x) } : View) = viewOf (upd r i.val x) S := by
  unfold viewOf St.put
  have : ∀ j, 16 ≤ j → upd r i.val x j = r j := fun j h => if_neg (by omega)
  rw [this 16 (by decide), this 17 (by decide)]
  refine congrArg (fun g => View.mk ⟨g, _, _⟩ _ _ _ _) (funext fun j => ?_)
  show (if j = i then (W x).setWidth 64 else W (r j.val)) = W (if j.val = i.val then x else r j.val)
  by_cases h : j = i
  · rw [if_pos h, if_pos (congrArg _ h), BitVec.setWidth_eq]
  · rw [if_neg h, if_neg fun e => h (Fin.ext e)]
/-- a page of zeros, in both ways to speak about memory -/
theorem view_page {r : Nat → Nat} {S S' : Nat → X86.Acc → Option Nat} {g : Nat} {w : Bool} (h : ∀ va a, S' va a = if va / 4096 = g then (if a = .write ∧ w = false ∨ a = .exec ∧ w = true then none else some 0) else S va a) :
    (viewOf r S).page g w = viewOf r S' := by
  have mk : ∀ {g fl m m' ip rd rd' wr wr' ex ex'}, m = m' → rd = rd' → wr = wr' → ex = ex' → View.mk ⟨g, fl, m⟩ ip rd wr ex = View.mk ⟨g, fl, m'⟩ ip rd' wr' ex' := fun a b c d => by subst a b c d; rfl
  refine mk (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_) <;> unfold viewOf <;> dsimp only <;> rw [h] <;> split
  · rw [if_neg (by simp)]; unfold byteOf; simp
  · rfl
  · simp
  · rfl
  · cases w <;> simp
  · rfl
  · cases w <;> simp
  · rfl

/-! ## Part 6. Programs that are known, byte by byte -/
/-- from the address `a` on there are the bytes `l`, and they may be executed -/
def Code (s : View) (a : Nat) (l : List Nat) : Prop := ∀ j x, l[j]? = some x → s.ex (W (a + j)) = true ∧ (s.st.mem (W (a + j))).toNat = x
section
variable {s : View} {a k : Nat} {l : List Nat}
theorem Code.bytes (C : Code s a l) (h : s.ip = W (a + k)) {j x : Nat} (lt : j < 15) (e : l[k + j]? = some x) : s.bytes j = some x := by
  have := C (k + j) x e
  unfold View.bytes
  rw [h, OneCpu.W_add, Nat.add_assoc, if_pos ⟨lt, this.1⟩, this.2]
/-- **The next instruction**, by computation, from the bytes behind the `k`-th one -/
theorem Code.next (C : Code s a l) (h : s.ip = W (a + k)) {o : Op} {n : Nat} (d : decode (fun j => if j < 15 then l[k + j]? else none) (W (a + k)) = some (.x (.op o), n)) : s.next = some (o, W (a + k + n)) := by
  unfold View.next
  rw [h, Decode.decode_more d fun j x e => ?_]
  · rw [← OneCpu.W_add (a + k) n]; rfl
  · split at e
    · exact C.bytes h (by assumption) e
    · cases e
theorem Code.calls (C : Code s a l) (h : s.ip = W (a + k)) (e0 : l[k]? = some 0xcd) (e1 : l[k + 1]? = some 0x80) : s.calls := ⟨C.bytes h (by decide) e0, C.bytes h (by decide) e1⟩
theorem Code.no_call (C : Code s a l) (h : s.ip = W (a + k)) {x : Nat} (e0 : l[k]? = some x) (n : x ≠ 0xcd) : ¬ s.calls := fun c => n (Option.some.inj ((C.bytes h (j := 0) (by decide) e0).symm.trans c.1))
end
/-- `int 128` is no instruction of `Machine.lean` -/
theorem View.calls_next {s : View} (c : s.calls) : s.next = none := by
  unfold View.next decode
  rw [c.1]
  simp [Decode.hasRM, Decode.plain, c.1]
/-- what one step can be, if the next instruction is known -/
theorem Step.known {s s' : View} {es : List Io} {o : Op} {n : Word} (g : Step s es s') (h : s.next = some (o, n)) : es = [] ∧ ∃ any st ip, exec ⟨s.rd, s.wr, any⟩ n o s.st = some (st, ip) ∧ s' = { s with st := st, ip := ip } := by
  have nc : ¬ s.calls := fun c => by rw [View.calls_next c] at h; cases h
  cases g with
  | op e x => rw [h] at e; cases e; exact ⟨rfl, _, _, _, x, rfl⟩
  | out c => exact absurd c nc
  | inp _ c => exact absurd c nc
  | sleep c => exact absurd c nc
  | page c => exact absurd c nc
  | full c => exact absurd c nc
end Solo
#print axioms Solo.did_look
#print axioms Solo.does
#print axioms Solo.look_words
