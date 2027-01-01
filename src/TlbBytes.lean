-- SPDX-License-Identifier: Apache-2.0
/-
  Remembered translations, for the machine that executes the bytes in its memory.

  A processor doesn't walk through the page tables at every access.  It remembers translations (TLB) and parts of walks, and it may walk ahead of time.  So an access may follow entries that are no longer in memory.  `Tlb.lean` has that for the older models, in which the kernel's memory consists of parts.
  Here it is added to the machine of `StartUp.lean`, in which everything is bytes of one memory: code, data, stacks, page tables, and the tables for interrupts.

  As in `Tlb.lean`, the processor may use, at each of the four levels of a walk, **any contents that the entry has had since CR3 was last written**, in any combination.  That covers whatever it can have remembered since then.
  Assumed: writing CR3 makes it forget everything.  That needs CR4.PGE = 0 and CR4.PCIDE = 0, which `Early.front_runs` proves for the kernel's start-up code (`State.long`: CR4 is 0x300020).  There is one processor.

    Part 1  the machine (`TFull`, `TStep`)
    Part 2  when old entries lead where the tables lead now (`Held`)
    Part 3  a step of `user`, or of a program, keeps it so
    Part 4  then the machine does what that of `StartUp.lean` does (`tstep_is`); the start-up code
    Part 5  examples

  Main theorems: tstep_is (every step is one of `StartUp.Step`), Held.current (every access leads where the tables in memory say, and the kernel has no other rights than they give it), Current.locked (no step of the kernel changes its code), inside_held, along_leads; and Held.only (the kernel gets to its own gigabyte and nowhere else, at whatever address), boots_leads.  `asm/TlbRuns.lean` uses them for the whole kernel.
  Trusted: Part 1, on top of `StartUp.lean`.
-/
import StartUp
import Tlb
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace TlbBytes
open FailKAT (Heap)
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap (Io Mach cpuWrite storeRegs)
open MIR.Calls.Paging.Process.Trap.Entry (Cpu kcr3 Fine UStep)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay ucode uexec CStep Hist Phase Lead Stable Round)
open MIR.Calls.Paging.Process.Trap.Entry.Port (Own Uart)
open MIR.Calls.Paging.Process.Trap.Entry.Tlb (Past Uses SameTabs)
open Machine (Word Reg)
open OneCpu (W Proc XOp XCode Act Go tabs Placed Inside Back Calm)
open Decode (fetch)
open StartUp (Full Step)

/-! ## Part 1. The machine -/
/-- the physical memory in this moment, as page walks see it -/
abbrev now (b : Proc) : PMem := tabs b.st.mem
/-- the frame of the top table that CR3 names -/
abbrev root (b : Proc) : Nat := b.cr3.toNat / 4096
/-- **The state**: that of `StartUp.lean`, and the memory at all moments since CR3 was last written -/
structure TFull where
  x : Full
  old : Past
/-- the next instruction writes CR3 -/
def Loads (b : Proc) : Prop := b.prog = none ∧ ∃ r n, fetch b b.ip = some (.cr3 r, n)
/-- **The past after a step** that leaves the memory `m`: one more moment; and if the instruction has written CR3 (`L`), nothing but this moment -/
def past (L : Prop) (O : Past) (m : PMem) : Past := fun M => M = m ∨ ¬ L ∧ O M
/-- **Old entries don't lead the kernel astray**: every combination of old entries leads it to every byte of its gigabyte, as the page tables in memory do, with the rights that `kmay` says and no others.
    That is asked for all addresses at once: those of the next instruction, of its operands, of the stack, and of the tables that the processor reads at an interrupt -/
def Right (b : Proc) (O : Past) : Prop := ∀ M, Uses O M → ∀ a, a < 2 ^ 30 → ∀ acc, kernO M (root b) (KV + a) acc = if kmay a acc then some a else none
/-- the memory after a program has tried to write the byte `b` at `va`, if the processor uses the entries of `M` -/
def pokeO (M : Nat → PMem) (m : Word → BitVec 8) (root : Nat) (va : Word) (b : BitVec 8) : Word → BitVec 8 :=
  match userO M root va.toNat .write with | some pa => if pa < 2 ^ 30 then fun x => if x = W (KV + pa) then b else m x else m | none => m
/-- **A step of the machine**, for a processor that remembers.  `none` is what must never happen -/
inductive TStep (t : TFull) : Option TFull → Prop
  -- a step of `StartUp.lean`, with the page tables as they are now
  | step {y} : Step t.x (some y) → TStep t (some ⟨y, past (Loads t.x.p) t.old (now y.p)⟩)
  | fail : Step t.x none → TStep t none
  -- the kernel, or the processor on its way into the kernel, could follow an old entry to another place, or fault, or do more than it may
  | stale : ¬ Right t.x.p t.old → TStep t none
  -- a program writes a byte, wherever old entries lead it.  (What it reads is anything, in `StartUp.lean` already)
  | write {f d va v M} : Own t.x.p.port d → t.x.p.prog = some f → Uses t.old M →
      TStep t (some ⟨(t.x.uart d).with { (t.x.uart d).p with st := { t.x.p.st with mem := pokeO M t.x.p.st.mem (root t.x.p) va v } }, past (Loads t.x.p) t.old (tabs (pokeO M t.x.p.st.mem (root t.x.p) va v))⟩)
/-- on every path the machine gets to a state with `Q`, after finitely many steps, and nothing fails on the way -/
inductive TLeads (Q : TFull → Prop) : TFull → Prop
  | here {t} : Q t → TLeads Q t
  | step {t} : ¬ TStep t none → (∃ y, TStep t (some y)) → (∀ y, TStep t (some y) → TLeads Q y) → TLeads Q t
theorem TLeads.bind {Q Q' : TFull → Prop} {t : TFull} (h : TLeads Q t) (i : ∀ t, Q t → TLeads Q' t) : TLeads Q' t := by
  induction h with
  | here q => exact i _ q
  | step n e _ ih => exact .step n e ih
theorem TLeads.imp {Q Q' : TFull → Prop} {t : TFull} (h : TLeads Q t) (i : ∀ t, Q t → Q' t) : TLeads Q' t := h.bind fun t q => .here (i t q)
/-- **Whatever the processor remembers is current**: it may use the page tables as they are now; and whatever old entries it uses, the kernel gets where the page tables in memory lead it, and so does a program that runs, for every address and every kind of access -/
structure Current (t : TFull) : Prop where
  now_ : t.old (now t.x.p)
  /-- in memory too, the page tables give the kernel these rights and no others -/
  rights : OneCpu.Free t.x.p
  kern : Right t.x.p t.old
  user : t.x.p.prog.isSome → ∀ M, Uses t.old M → ∀ va a, userO M (root t.x.p) va a = user (now t.x.p) (root t.x.p) va a

/-- **The page tables protect the kernel's code**, whatever the processor remembers: no step of the kernel changes a byte of the first two megabytes, whatever the next instruction is.  An instruction that tries it makes the machine fail -/
theorem Current.locked {t t' : TFull} (C : Current t) (k : t.x.p.prog = none) (g : TStep t (some t')) {a : Word} (h : KV ≤ a.toNat) (h' : a.toNat < KV + 2097152) : t'.x.p.st.mem a = t.x.p.st.mem a := by
  generalize e : some t' = o at g
  cases g with
  | step g => cases e; exact StartUp.code_locked C.rights k g h h'
  | write _ q => cases k.symm.trans q
  | _ => cases e

/-! ## Part 2. When old entries lead where the tables lead now -/
/-- **The kernel finds itself**, wherever the four entries come from, if the kernel's own tables and its entry in the top table were there at all these moments -/
theorem kern_old {M : Nat → PMem} {r a : Nat} (U : ∀ l, KTab (M l) ∧ M l (r * 512 + 511) = kent) (h : a < 2 ^ 30) (acc) : kernO M r (KV + a) acc = if kmay a acc then some a else none := by
  have i3 : ix (KV + a) 3 = 511 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega
  have i2 : ix (KV + a) 2 = 510 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 2) = 1073741824 from rfl]; omega
  have i1 : ix (KV + a) 1 = a / 2097152 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
  have hi : a / 2097152 < 512 := by omega
  have T := (U 0).1
  have k := walkO_eq (M := M) (N := M 0) (va := KV + a) (P := fun l f => l = 4 ∧ f = r ∨ l = 3 ∧ f = 4094 ∨ l = 2 ∧ f = 4093) (fun l f P => by
    have T' := (U l).1
    rcases P with ⟨el, rfl⟩ | ⟨el, rfl⟩ | ⟨el, rfl⟩
    · obtain rfl : l = 3 := by omega
      rw [i3, (U 3).2, (U 0).2]
      exact ⟨rfl, fun _ _ => .inr (.inl ⟨rfl, by decide⟩)⟩
    · obtain rfl : l = 2 := by omega
      rw [i2, T'.l3, T.l3]
      exact ⟨rfl, fun _ _ => .inr (.inr ⟨rfl, by decide⟩)⟩
    · obtain rfl : l = 1 := by omega
      rw [i1, T'.l2 _ hi, T.l2 _ hi]
      refine ⟨rfl, fun _ n => absurd ⟨by decide, ?_⟩ n⟩
      exact kpage_large hi) 4 r (.inl ⟨rfl, rfl⟩)
  have K := kern_iff T (U 0).2 h acc
  unfold kern at K
  unfold kernO; rw [k]; exact K
/-- **... and nothing else in the last 512 GB** -/
theorem last_old {M : Nat → PMem} {r va : Nat} (U : ∀ l, KTab (M l) ∧ M l (r * 512 + 511) = kent) (h : ix va 3 = 511) (acc) : kernO M r va acc = reach va acc := by
  by_cases c : KV ≤ va ∧ va < KV + 2 ^ 30
  · have := kern_old U (a := va - KV) (by omega) acc
    rw [show KV + (va - KV) = va by omega] at this
    rw [this, reach_of c]
  · rw [reach_not c]
    unfold kernO
    split
    · rename_i cn
      have i2 : ix va 2 ≠ 510 := by
        unfold ix at h ⊢; unfold canon at cn; unfold KV at c
        rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl] at h; rw [show 2 ^ (12 + 9 * 2) = 1073741824 from rfl]
        omega
      rw [walkO_succ, h, (U 3).2]
      simp only [show kent.testBit 0 = true by decide, show kent.testBit 7 = false by decide, show frame kent = 4094 by decide]
      rw [walkO_succ, (U 2).1.no3 _ (ix_lt _ _) i2]
      rfl
    · rfl
/-- with the kernel's own page tables, if their first entry was 0 at all these moments: nothing anywhere but its gigabyte -/
theorem own_old {M : Nat → PMem} {va : Nat} (U : ∀ l, KTab (M l)) (z : NoLow (M 3)) (acc) : kernO M 4092 va acc = reach va acc := by
  by_cases h : ix va 3 = 511
  · exact last_old (fun l => ⟨U l, (U l).top⟩) h acc
  · rw [reach_low h]
    unfold kernO
    split
    · have e : M 3 (4092 * 512 + ix va 3) = 0 := by
        have := ix_lt va 3
        by_cases q : ix va 3 = 0
        · rw [q]; exact z
        · exact (U 3).no4 _ (by omega) q
      rw [walkO_succ, e]; rfl
    · rfl
/-- the kernel's 256 frames contain `m` -/
def Shows (m : Nat → Nat) (M : PMem) : Prop := ∀ k, k < 131072 → M (2097152 + k) = m k
theorem Shows.phys {m : Nat → Nat} {M : PMem} (h : Shows m M) : M = phys M m := funext fun k => by
  unfold Paging.phys
  split
  · rename_i c; rw [← h _ (by omega), show 2097152 + (k - 2097152) = k by omega]
  · rfl
/-- **If no table has changed**, a walk with old entries is one with those of now, outside of the last 512 GB -/
theorem walk_old {own : Nat → Option Role} {m : Nat → Nat} {r va : Nat} {N : PMem} {M : Nat → PMem} (G : Good own m) (S : Space own r) (hn : Shows m N) (U : ∀ l, ∃ m', Shows m' (M l) ∧ SameTabs own m m') (k : ix va 3 ≠ 511) :
    walkO M 4 (r + 4096) va = walk N 4 (r + 4096) va := by
  obtain ⟨hr, w, o⟩ := S
  have rd : ∀ {m : Nat → Nat} {M : PMem}, Shows m M → ∀ t i : Nat, t < 256 → i < 512 → M ((t + 4096) * 512 + i) = m (t * 512 + i) := fun h t i ht hi => by
    rw [show (t + 4096) * 512 + i = 2097152 + (t * 512 + i) by omega]; exact h _ (by omega)
  refine walkO_eq (N := N) (P := fun l f => l = 0 ∨ ∃ t R, f = t + 4096 ∧ t < 256 ∧ own t = some R ∧ R.l = l) (fun l f P => ?_) 4 _ (.inr ⟨r, _, rfl, hr, o, rfl⟩)
  rcases P with P | ⟨t, R, rfl, ht, ho, hl⟩
  · cases P
  have hi := ix_lt va l
  obtain ⟨m', e, s⟩ := U l
  refine ⟨by rw [rd e _ _ ht hi, rd hn _ _ ht hi, s t R _ ht ho (by omega) hi], fun b0 _ => ?_⟩
  rw [rd hn _ _ ht hi] at b0 ⊢
  rcases G.down t R l _ ht ho hl hi (fun e => by subst e; exact k) with d | ⟨g, w', hg, og, d⟩
  · rw [d] at b0; cases b0
  · rw [d, (ent_facts hg).2.2.2.2.2.2.2.2.1]
    exact .inr ⟨g, _, rfl, hg, og, rfl⟩
/-- in the address space of a program too, the kernel gets to its gigabyte and nowhere else, whatever old entries it uses: the pages of the program are closed to it -/
theorem space_old {own : Nat → Option Role} {m : Nat → Nat} {r va : Nat} {N : PMem} {M : Nat → PMem} (G : Good own m) (S : Space own r) (hn : Shows m N) (U : ∀ l, ∃ m', Shows m' (M l) ∧ SameTabs own m m')
    (T : ∀ l, KTab (M l) ∧ M l ((r + 4096) * 512 + 511) = kent) (acc) : kernO M (r + 4096) va acc = reach va acc := by
  by_cases h : ix va 3 = 511
  · exact last_old T h acc
  · rw [reach_low h]
    unfold kernO
    split
    · rw [walk_old G S hn U h, hn.phys]
      obtain ⟨hr, w, o⟩ := S
      rcases walk_good G N va 4 r r 0 w hr o (by decide) (fun _ => h) with e | ⟨g, w', _, _, e⟩
      · rw [e]; rfl
      · rw [e]; exact if_neg fun q => absurd q.1 nofun
    · rfl
/-- **If no table has changed**, old entries lead a program where the tables lead it now (as `Tlb.same_user`, but memory outside of the frames may have changed) -/
theorem user_old {own : Nat → Option Role} {m : Nat → Nat} {r : Nat} {N : PMem} {M : Nat → PMem} (G : Good own m) (S : Space own r) (hn : Shows m N) (U : ∀ l, ∃ m', Shows m' (M l) ∧ SameTabs own m m') (va a) :
    userO M (r + 4096) va a = user N (r + 4096) va a := by
  obtain ⟨hr, w, o⟩ := S
  have rd : ∀ {m : Nat → Nat} {M : PMem}, Shows m M → ∀ t i : Nat, t < 256 → i < 512 → M ((t + 4096) * 512 + i) = m (t * 512 + i) := fun h t i ht hi => by
    rw [show (t + 4096) * 512 + i = 2097152 + (t * 512 + i) by omega]; exact h _ (by omega)
  by_cases k : ix va 3 = 511
  · obtain ⟨m', e, s⟩ := U 3
    have r3 : M 3 ((r + 4096) * 512 + ix va 3) = kent := by
      rw [k, rd e _ _ hr (by decide), s r _ 511 hr o (show 4 ≠ 0 by decide) (by decide)]; exact G.kernel r _ hr o rfl
    rw [hn.phys, high_none hr (G.kernel r _ hr o rfl) k]
    unfold userO
    rw [walkO_succ, r3]
    simp only [show kent.testBit 0 = true by decide, show kent.testBit 7 = false by decide, show kent.testBit 2 = false by decide]
    split
    · cases walkO M 3 (frame kent) va <;> simp
    · rfl
  · unfold userO user
    rw [walk_old G ⟨hr, w, o⟩ hn U k]
/-- **Nothing harmful is remembered.**  `kern`: at every moment since CR3 was written, the kernel's own tables and its entry in the top table that CR3 names were there.
    `user`: CR3 names the kernel's own top table; or it names that of an address space, and no table of any address space has changed since -/
structure Held (b : Proc) (O : Past) : Prop where
  kern : ∀ M, O M → KTab M ∧ M (root b * 512 + 511) = kent
  user : b.cr3.toNat = kcr3 ∨ ∃ own m r, Good own m ∧ Space own r ∧ root b = r + 4096 ∧ Shows m (now b) ∧ ∀ M, O M → ∃ m', Shows m' M ∧ SameTabs own m m'
section
variable {b b' : Proc} {O : Past} {L : Prop}
/-- the page tables in memory are among the entries that the processor may use, and give the same rights -/
theorem Held.free (H : Held b O) (n : O (now b)) : OneCpu.Free b := fun _ h h' acc => OneCpu.at_of (fun _ l acc => kern_iff (H.kern _ n).1 (H.kern _ n).2 l acc) h h' acc
theorem Held.right (H : Held b O) : Right b O := fun M U a h acc => kern_old (fun l => H.kern _ (U l)) h acc
/-- **The kernel gets to its gigabyte and nowhere else**, at whatever address it tries and whatever old entries it uses, if the first entry of its own top table was 0 at all the moments that the processor remembers -/
theorem Held.only (H : Held b O) (Z : ∀ M, O M → NoLow M) {M : Nat → PMem} (U : Uses O M) (va acc) : kernO M (root b) va acc = reach va acc := by
  rcases H.user with e | ⟨own, m, r, G, S, e, Sh, K⟩
  · rw [show root b = 4092 by show b.cr3.toNat / 4096 = _; rw [e]; decide]
    exact own_old (fun l => (H.kern _ (U l)).1) (Z _ (U 3)) acc
  · have T := fun l => H.kern _ (U l)
    rw [e] at T ⊢; exact space_old G S Sh (fun l => K _ (U l)) T acc
theorem Held.users (H : Held b O) (n : b.cr3.toNat ≠ kcr3) {M : Nat → PMem} (U : Uses O M) (va a) : userO M (root b) va a = X86.user (now b) (root b) va a := by
  rcases H.user with e | ⟨own, m, r, G, S, e, Sh, K⟩
  · exact absurd e n
  · rw [e]; exact user_old G S Sh (fun l => K _ (U l)) va a
theorem root_own (h : b.cr3.toNat = kcr3) : root b = 4092 := by show b.cr3.toNat / 4096 = _; rw [h]; decide
/-- with the kernel's own page tables in use, only these matter -/
theorem calm_held (cr : b'.cr3.toNat = kcr3) (T : KTab (now b')) (K : ∀ M, O M → KTab M) : Held b' (past L O (now b')) :=
  ⟨fun M h => by
    have t : KTab M := by rcases h with rfl | ⟨_, h⟩; exact T; exact K M h
    exact ⟨t, by rw [root_own cr]; exact t.top⟩, .inl cr⟩
end

/-! ## Part 3. A step of `user`, or of a program -/
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {io : List Io} {s0 c c' : Cpu} {b b' : Proc} {mem0 : Word → BitVec 8} {code : XCode} {O : Past} {L : Prop}
/-- the registers are not stored in the frames -/
theorem stored_out {r : Nat → Nat} {h : Heap Val} {q : Nat} (c : q < 131072) : num (storeRegs p r h) (p + 4 + q) = num h (p + 4 + q) := by
  unfold num; rw [show storeRegs p r h (.ptr (p + 4 + q)) = h (.ptr (p + 4 + q)) from arr_ne (.inl (by omega))]
theorem machine_stored {r : Nat → Nat} {h : Heap Val} {Y : PMem} : machine Y p (storeRegs p r h) = machine Y p h := funext fun k => by
  by_cases c : 2097152 ≤ k ∧ k < 2097152 + 131072
  · obtain ⟨q, e⟩ : ∃ q, q = k - 2097152 := ⟨_, rfl⟩
    have l : q < 131072 := by omega
    rw [machine_in c, machine_in c, ← e]; exact stored_out l
  · rw [machine_out c, machine_out c]
/-- the page tables in the state `c` are those of address spaces, one of which has the top table `t` -/
def Spaces (p : Nat) (c : Cpu) (t : Nat) : Prop := ∃ own m r, machine c.X p c.h = phys c.X m ∧ Good own m ∧ Space own r ∧ t = r + 4096
/-- **So it is all the time during a call of `user`**, for the top table with which it was called -/
theorem lead_spaces (H : Lead u p (Stable u p X H0 pc m0 l io) (.code s0 c)) : Spaces p c (s0.g 4) := by
  generalize e : Phase.code s0 c = ph at H
  have fine : ∀ {s : Cpu} {m : Mach}, Fine p X H0 s m → s.mode = .user → Spaces p s m.c := fun {s m} F md => by
    obtain ⟨own, m1, r, e1, G, S, e2⟩ := F.tabs md
    have q := (OneCpu.Fine.root F md).2
    exact ⟨own, m1, r, by rw [F.eX]; exact F.eX ▸ e1, G, S, by omega⟩
  induction H generalizing c with
  | here Q =>
    subst e
    obtain ⟨_, _, md, _, m, as, F, Li, U⟩ := Q
    have := fine F md
    rwa [Trap.Entry.UserCode.life_c Li U] at this
  | @step _ c2 _ md ex _ k ih =>
    injection e with e1 e2
    subst e1 e2
    obtain ⟨ph', g⟩ := ex
    have g' := g
    generalize eo : some ph' = q at g'
    cases g' with
    | one m' hi _ =>
      obtain ⟨s', e, rfl⟩ := Option.map_eq_some_iff.1 eo.symm
      have ⟨eX, em, _⟩ := Trap.Entry.Tlb.uexec_mem (fun j e => Trap.Entry.Tlb.ucode_tame _ _ (e ▸ hi)) e
      obtain ⟨own, m, r, e1, G, S, e2⟩ := ih _ g rfl
      exact ⟨own, m, r, by have em : machine s'.X p s'.h = machine c.X p c.h := em; rw [← em, e1, eX], G, S, e2⟩
    | ret m' hi =>
      obtain ⟨s', e, rfl⟩ := Option.map_eq_some_iff.1 eo.symm
      have ⟨eX, em, _⟩ := Trap.Entry.Tlb.uexec_mem (fun j e => by cases e) e
      have em : machine s'.X p s'.h = machine c.X p c.h := em
      cases k _ g with
      | here Q =>
        obtain ⟨_, _, eX', _, s1, m, F, md1, ok⟩ := Q
        obtain ⟨_, ⟨as, Li, U⟩, eh, _⟩ := ok
        obtain ⟨own, m1, r, e1, G, S, e2⟩ := fine F md1
        rw [Trap.Entry.UserCode.life_c Li U] at e2
        have eh : s'.h = storeRegs p m.r m.h := eh
        refine ⟨own, m1, r, ?_, G, S, e2⟩
        rw [← em, eh, machine_stored, F.shows.h, ← eX, eX', ← F.eX]; exact e1
    | user us => exact absurd (md.symm.trans us.isUser) nofun
    | _ => cases eo
/-- the page tables on bytes show those of the other model -/
theorem shows_of (S : OneCpu.Same u p b c) {m : Nat → Nat} (h : ∀ k, k < 131072 → machine c.X p c.h (2097152 + k) = m k) : Shows m (now b) := fun k hk => (S.tabs_in (by omega)).trans (h k hk)
/-- **No step changes a table** while a program or the code of `user` runs -/
theorem tables_keep {own : Nat → Option Role} {m : Nat → Nat} {r : Nat} (S : OneCpu.Same u p b c) (G : Good own m) (Sp : Space own r) (er : root b = r + 4096) (Sh : Shows m (now b)) (g : CStep u p (.code s0 c) [] (some (.code s0 c'))) :
    ∃ m1, Good own m1 ∧ SameTabs own m m1 ∧ ∀ k, k < 131072 → machine c'.X p c'.h (2097152 + k) = m1 k := by
  have now_ : ∀ k, k < 131072 → machine c.X p c.h (2097152 + k) = m k := fun k hk => (S.tabs_in (by omega)).symm.trans (Sh k hk)
  have same : machine c'.X p c'.h = machine c.X p c.h → ∃ m1, Good own m1 ∧ SameTabs own m m1 ∧ ∀ k, k < 131072 → machine c'.X p c'.h (2097152 + k) = m1 k := fun e => ⟨m, G, fun _ _ _ _ _ _ _ => rfl, by rw [e]; exact now_⟩
  generalize eo : some (Phase.code s0 c') = q at g
  cases g with
  | one md hi _ =>
    obtain ⟨s', e, e'⟩ := Option.map_eq_some_iff.1 eo.symm
    cases e'
    exact same (Trap.Entry.Tlb.uexec_mem (fun j e => Trap.Entry.Tlb.ucode_tame _ _ (e ▸ hi)) e).2.1
  | ret => obtain ⟨_, _, e'⟩ := Option.map_eq_some_iff.1 eo.symm; cases e'
  | user us =>
    cases eo
    cases us with
    | comp => exact same rfl
    | event => exact same rfl
    | @write va v md hv =>
      have e : c.mem p = phys c.X m := funext fun k => by
        by_cases q : 2097152 ≤ k ∧ k < 2097152 + 131072
        · unfold Paging.phys; rw [if_pos q, ← now_ _ (by omega), show 2097152 + (k - 2097152) = k by omega]
        · unfold Paging.phys Trap.Entry.Cpu.mem; rw [if_neg q, machine_out q]
      have cr : c.cr3 / 4096 = r + 4096 := by rw [← S.cr3]; exact er
      obtain ⟨m', e', G', _, k⟩ := G.confined (X := c.X) [⟨r, va, v⟩] m fun x h => by rw [List.mem_singleton.1 h]; exact ⟨Sp, hv⟩
      have em : (Trap.Entry.Tlb.store p c (X86.user (c.mem p) (c.cr3 / 4096) va .write) v).mem p = phys c.X m' := by
        rw [Trap.Entry.Tlb.store_mem, e, cr, ← e']; show _ = uwrite (phys c.X m) (r + 4096) va v; unfold uwrite; rfl
      rw [Trap.Entry.Tlb.store_cpu] at em
      exact ⟨m', G', fun t R i ht ho hl hi => k t R i ht ho hi (.inl hl), fun k hk => (congrFun em _).trans (phys_in hk)⟩
  | _ => cases eo
/-- only an instruction that writes CR3 changes it -/
theorem cr3_same (n : b.prog = none → ∀ r k, code b.ip ≠ some (.cr3 r, k)) (g : Act u code b (some b')) : b'.cr3 = b.cr3 := by
  generalize e : some b' = o at g
  cases g with
  | @plain i k any q co _ =>
    cases i with
    | op i => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e.symm; rfl
    | cld => cases e; rfl
    | cr3 r => exact absurd co (n q r k)
    | iretq =>
      have e : some b' = (if _ then _ else _) := e
      split at e
      · cases e; rfl
      · cases e
    | lidt t => cases e; rfl
    | _ => cases e
  | wait => have e : some b' = (if _ then _ else _) := e; split at e <;> cases e; rfl
  | _ => cases e <;> rfl
/-- **A step of `user`, of a program, or into the kernel**: nothing harmful is remembered afterwards -/
theorem inside_held (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b c) (H : Held b O) (hL : ¬ L → b.prog = none → ∀ r k, code b.ip ≠ some (.cr3 r, k)) (g : Act u code b (some b')) : Held b' (past L O (now b')) := by
  have T := (OneCpu.call_known I.hist).2.1
  obtain ⟨_, e, h⟩ := I.act P g
  cases e
  rcases h with ⟨c', g1, I'⟩ | ⟨c', _, B⟩
  · have T' : KTab (now b') := I'.same.tables (I'.X ▸ T)
    have Ro := I'.root
    have ro : b'.cr3.toNat = kcr3 ∨ b'.cr3.toNat = s0.g 4 * 4096 := by
      rw [I'.same.cr3]
      have := I'.pos
      split at this
      · rw [this.cr3]; split; exact .inr rfl; exact .inl rfl
      · exact .inr this
    rcases ro with cr | cr
    · exact calm_held cr T' fun M h => (H.kern M h).1
    have rt : root b' = s0.g 4 := by show b'.cr3.toNat / 4096 = _; rw [cr]; exact Nat.mul_div_cancel _ (by decide)
    have r1 := Ro.1
    refine ⟨fun M h => ?_, .inr ?_⟩
    · rcases h with rfl | ⟨nl, h⟩
      · exact ⟨T', by rw [rt]; exact (I'.same.tabs_in (by have := Ro.2.1; omega)).trans Ro.2.2⟩
      · obtain ⟨t, k⟩ := H.kern M h
        have := cr3_same (hL nl) g
        exact ⟨t, by show M (b'.cr3.toNat / 4096 * 512 + 511) = _; rw [this]; exact k⟩
    · by_cases l : L
      · obtain ⟨own, m, r, e1, G, S, e2⟩ := lead_spaces I'.hist.leads
        have Sh := shows_of I'.same fun k hk => (congrFun e1 _).trans (phys_in hk)
        refine ⟨own, m, r, G, S, rt.trans e2, Sh, fun M h => ?_⟩
        rcases h with rfl | ⟨n, _⟩
        · exact ⟨m, Sh, fun _ _ _ _ _ _ _ => rfl⟩
        · exact absurd l n
      · have cs := cr3_same (hL l) g
        rcases H.user with e | ⟨own, m, r, G, S, er, Sh, K⟩
        · rw [← cs, cr] at e; have : kcr3 = 4092 * 4096 := rfl; omega
        · obtain ⟨m1, G1, t1, s1⟩ := tables_keep I.same G S er Sh g1
          have Sh1 := shows_of I'.same s1
          refine ⟨own, m1, r, G1, S, by show b'.cr3.toNat / 4096 = _; rw [cs]; exact er, Sh1, fun M h => ?_⟩
          rcases h with rfl | ⟨_, h⟩
          · exact ⟨m1, Sh1, fun _ _ _ _ _ _ _ => rfl⟩
          · obtain ⟨m', s', t'⟩ := K M h
            exact ⟨m', s', fun t R i ht ho hl hi => (t' t R i ht ho hl hi).trans (t1 t R i ht ho hl hi).symm⟩
  · exact calm_held B.cr3 (B.same.tables ((Trap.Entry.UserCode.history_back B.hist).2.1 ▸ T)) fun M h => (H.kern M h).1
/-- while a program runs, CR3 doesn't name the kernel's own top table -/
theorem Inside.runs (I : Inside u p X H0 pc m0 l io s0 mem0 b c) (h : b.prog.isSome) : b.cr3.toNat ≠ kcr3 := by
  have Th := I.there; have Ps := I.pos; have r1 := I.root.1
  unfold OneCpu.There at Th
  split at Th <;> rename_i md
  · rw [Th.1] at h; cases h
  · rw [md] at Ps
    have Ps : c.cr3 = s0.g 4 * 4096 := Ps
    have : kcr3 = 4092 * 4096 := rfl
    rw [I.same.cr3]; omega
  · cases Th
end

/-! ## Part 4. This machine and that of `StartUp.lean` -/
section
variable {t : TFull} {o : Option TFull}
/-- the state after a step to `y` -/
abbrev TFull.to (t : TFull) (y : Full) : TFull := ⟨y, past (Loads t.x.p) t.old (now y.p)⟩
/-- **If nothing harmful is remembered, every step is one of `StartUp.Step`** -/
theorem tstep_is (H : Held t.x.p t.old) (U : t.x.p.prog.isSome → t.x.p.cr3.toNat ≠ kcr3) (g : TStep t o) : ∃ o', Step t.x o' ∧ o = o'.map t.to := by
  cases g with
  | step g => exact ⟨_, g, rfl⟩
  | fail g => exact ⟨none, g, rfl⟩
  | stale n => exact absurd H.right n
  | @write f d va v M w q us =>
    have e : pokeO M t.x.p.st.mem (root t.x.p) va v = OneCpu.poke t.x.p.st.mem (root t.x.p) va v := by
      have h := H.users (U (by rw [q]; rfl)) us va.toNat .write
      unfold pokeO OneCpu.poke
      rw [h]
      cases X86.user (tabs t.x.p.st.mem) (root t.x.p) va.toNat .write <;> rfl
    rw [e]
    exact ⟨_, .mk w (.write (x := t.x.uart d) (f := f) (va := va) (b := v) q), rfl⟩
theorem step_t {y : Full} (g : Step t.x (some y)) : TStep t (some (t.to y)) := .step g
theorem Held.current (H : Held t.x.p t.old) (U : t.x.p.prog.isSome → t.x.p.cr3.toNat ≠ kcr3) (n : t.old (now t.x.p)) : Current t := ⟨n, H.free n, H.right, fun p M u va a => H.users (U p) u va a⟩
/-- **The start-up code on this machine**: as long as the kernel's own page tables are in use, and in memory, nothing harmful is remembered; and what holds of the page tables all the time holds of all that is remembered -/
theorem along_leads {I : PMem → Prop} {Q : Full → Prop} {x : Full} (A : StartUp.Along I Q x) (k : ∀ y, Q y → Calm y.p ∧ I (now y.p)) : ∀ {O : Past}, Held x.p O → O (now x.p) → (∀ M, O M → I M) →
    TLeads (fun t => Q t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p) ∧ ∀ M, t.old M → I M) ⟨x, O⟩ := by
  induction A with
  | here q => exact fun H n i => .here ⟨q, H, n, i⟩
  | @step x C v n e a ih =>
    intro O H nw i
    have U : x.p.prog.isSome → x.p.cr3.toNat ≠ kcr3 := fun h => by rw [C.prog] at h; cases h
    refine .step (fun g => ?_) (e.elim fun y g => ⟨_, .step g⟩) fun y g => ?_
    · obtain ⟨o', g', q⟩ := tstep_is (t := ⟨x, O⟩) H U g
      cases o' with
      | none => exact n g'
      | some _ => cases q
    · obtain ⟨o', g', q⟩ := tstep_is (t := ⟨x, O⟩) H U g
      cases o' with
      | none => cases q
      | some y =>
        cases q
        have C' : Calm y.p ∧ I (now y.p) := by
          cases a y g' with
          | here q => exact k y q
          | step c v => exact ⟨c, v⟩
        exact ih y g' (calm_held C'.1.cr3 C'.1.tab fun M h => (H.kern M h).1) (.inl rfl) fun M h => by
          rcases h with rfl | ⟨_, h⟩
          · exact C'.2
          · exact i M h
/-- if the next instruction writes CR3, it doesn't matter what was before -/
theorem goes_leads {I : PMem → Prop} {Q : Full → Prop} {x : Full} (A : StartUp.Goes I Q x) (k : ∀ y, Q y → Calm y.p ∧ I (now y.p)) (L : Loads x.p) {O : Past} (H : Held x.p O) :
    TLeads (fun t => Q t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p) ∧ ∀ M, t.old M → I M) ⟨x, O⟩ := by
  have U : x.p.prog.isSome → x.p.cr3.toNat ≠ kcr3 := fun h => by rw [A.calm.prog] at h; cases h
  refine .step (fun g => ?_) (A.on.elim fun y g => ⟨_, .step g⟩) fun y g => ?_
  · obtain ⟨o', g', q⟩ := tstep_is (t := ⟨x, O⟩) H U g
    cases o' with
    | none => exact A.safe g'
    | some _ => cases q
  · obtain ⟨o', g', q⟩ := tstep_is (t := ⟨x, O⟩) H U g
    cases o' with
    | none => cases q
    | some y =>
      cases q
      have C' : Calm y.p ∧ I (now y.p) := by
        cases A.next y g' with
        | here q => exact k y q
        | step c v => exact ⟨c, v⟩
      exact along_leads (A.next y g') k (calm_held C'.1.cr3 C'.1.tab fun M h => (H.kern M h).1) (.inl rfl) fun M h => by
        rcases h with rfl | ⟨n, _⟩
        · exact C'.2
        · exact absurd L n
/-- **All of the start-up code**: when it is done, the processor has forgotten the page tables that mapped low addresses, with which the first instructions ran -/
theorem boots_leads {A : StartUp.Book} {loc : Nat → Nat} {bt : List (List Nat)} {x : Full} (F : A.Fine) (C : StartUp.agree1 A bt = true) (hl : ∀ i, loc i < 2 ^ 64) (B : StartUp.Begins A loc bt x) {O : Past} (H : Held x.p O) (n : O (now x.p)) :
    TLeads (fun t => StartUp.Done A loc x t.x ∧ Held t.x.p t.old ∧ t.old (now t.x.p) ∧ ∀ M, t.old M → NoLow M) ⟨x, O⟩ :=
  (along_leads (StartUp.boots_twice F C hl B) (fun y q => ⟨q.2.calm, trivial⟩) H n fun _ _ => trivial).bind fun ⟨y, O'⟩ ⟨⟨L, G⟩, H', _, _⟩ =>
    goes_leads G (fun y D => ⟨⟨D.prog, D.cr3, D.tab⟩, by show NoLow (tabs y.p.st.mem); rw [D.mem]; exact StartUp.shut_after F⟩) L H'
end

/-! ## Part 5. Examples -/
/-- **An entry from the past can be harmful**: if at some moment that the processor remembers the top table that is in use now didn't have the kernel's entry, the kernel can be led astray.  So a kernel that builds the top table of a new process and loads CR3 would fail on a processor that doesn't forget then -/
theorem not_right {b : Proc} {O : Past} {M : PMem} (h : O M) (z : M (root b * 512 + 511) = 0) : ¬ Right b O := fun R => by
  have := R (fun _ => M) (fun _ => h) 0 (by decide) .read
  unfold kernO at this
  rw [walkO_succ, show ix (KV + 0) 3 = 511 by decide, z] at this
  simp [kmay] at this
/-- so `stale` is a failure that this machine can have, and a theorem that no step fails speaks about the past too: here the processor remembers a moment in which memory was empty -/
example {x : Full} : TStep ⟨x, fun M => M = now x.p ∨ M = fun _ => 0⟩ none := .stale (not_right (.inr rfl) rfl)
/-- **Why CR3 has to be written after unmapping**, on bytes: the page tables in memory (`m3` in Tlb.lean) let the first program write nothing at 8.  A processor that remembers the tables as they were before the page was taken away lets it write into the page of another program -/
example {mem : Word → BitVec 8} (h : tabs mem = phys (fun _ => 0) Trap.Entry.Tlb.m3) (b : BitVec 8) :
    OneCpu.poke mem 4096 (W 8) b = mem ∧ pokeO (fun _ => phys (fun _ => 0) m2) mem 4096 (W 8) b (W (KV + 16793608)) = b := by
  have e1 : X86.user (phys (fun _ => 0) Trap.Entry.Tlb.m3) 4096 (W 8).toNat .write = none := by decide +kernel
  have e2 : userO (fun _ => phys (fun _ => 0) m2) 4096 (W 8).toNat .write = some 16793608 := by decide +kernel
  unfold OneCpu.poke pokeO
  rw [h, e1, e2]
  exact ⟨rfl, by dsimp only; rw [if_pos (by decide), if_pos rfl]⟩
end TlbBytes
#print axioms TlbBytes.tstep_is
#print axioms TlbBytes.inside_held
#print axioms TlbBytes.along_leads
#print axioms TlbBytes.Held.current
#print axioms TlbBytes.Held.only
#print axioms TlbBytes.boots_leads
#print axioms TlbBytes.Current.locked
