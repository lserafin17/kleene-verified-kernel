-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The start-up code calls the kernel: the last two instructions of `start.s`, `lea own_top(%rip), %rsp` and `call` of the kernel's start function, on the machine of `OneCpu.lean`.

  `KernelOneCpu.lean` begins with the first instruction of compiled code, in a state in which the uppermost word of the stack is the address where the kernel ends (`Booted`).  Here this state is made: `called` says that from a state in which the kernel is in memory and these two instructions come next (`Waits`), whatever is in the registers and on the stack, the machine gets to `Booted`,
  and the address on the stack is that of the instruction behind the `call`.  So by `kernel_called` everything that is proved about the running kernel holds from here on, and where it says that the kernel has ended, the processor is back in the start-up code, with 0 in eax.
  For this the kernel's start function has to leave the real return address alone, which it does since its frame has 24 bytes, no multiple of 16 (`Fair` in `PlainCalls.lean`).

  `kernel_waits`: for every image there is such a state, with an address behind the `call` that isn't 0.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelBoots
open MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry.UserCode (ULay ulay0 entry)
open Trap.Entry.Port (PLay Call play0 onWire)
open OneCpu (Proc XCode Go)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace KernelRuns
section
variable {rd wr : Word → Bool} {code : XCode} {cc : Machine.Code} {u : ULay} {X : X86.PMem}
/-- compiled code can run, and no byte that it may not write differs from `m` -/
abbrev Untouched (wr : Word → Bool) (m : Word → BitVec 8) (b : Proc) : Prop := OneCpu.Calm b ∧ ∀ x, wr x = false → b.st.mem x = m x
/-- what is proved of the model in `Machine.lean` holds on the machine of `OneCpu.lean`, for code of the kernel -/
theorem lift {m : Word → BitVec 8} (F : OneCpu.Rights rd wr cc) (Ca : OneCpu.Carries code cc) {P : Machine.St × Word → Prop} {z} (L : Lower.Leads rd wr cc P z) : ∀ {b : Proc}, (b.st, b.ip) = z → Untouched wr m b → OneCpu.Tables X b.st.mem →
    Along (Untouched wr m) u code (fun b' => P (b'.st, b'.ip) ∧ Untouched wr m b' ∧ OneCpu.Tables X b'.st.mem ∧ b'.df = b.df ∧ b'.port.wire = b.port.wire ∧ b'.idtr = b.idtr) b := by
  induction L with
  | here q => intro b e C T; subst e; exact .here ⟨q, C, T, rfl, rfl, rfl⟩
  | step h _ ih =>
    intro b e C T
    subst e
    obtain ⟨a, k⟩ := OneCpu.compiled_go (u := u) F Ca C.1 h
    refine .step C (fun g => by obtain ⟨_, e, _⟩ := k _ g; cases e) a fun b' g => ?_
    obtain ⟨_, e, st, c, d, _, w, it⟩ := k _ g
    cases e
    exact (ih _ st rfl ⟨c, fun x w0 => (OneCpu.step_rom st w0).trans (C.2 x w0)⟩ (T.step F st)).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1.trans d, q.2.2.2.2.1.trans w.wire, q.2.2.2.2.2.trans it⟩
end
/-- the two instructions, at `a` and `a1`; behind them is `back` -/
def two (top : Nat) (fn a a1 back : Word) : Machine.Code := fun x => if x = a then some (.lea .q rsp ⟨none, none, W top⟩, a1) else if x = a1 then some (.call fn, back) else none
/-- **The kernel is in memory, and the start-up code is about to call it**, at the address `a`.
    As `BootedAt` in `KernelOneCpu.lean`, but nothing is said about rsp and the stack.  `lea`, `call`: the next two instructions; `stop`, the address where the kernel ends, is that of the instruction behind them, about which nothing is known but that it isn't one of the kernel's (`stop_`).
    `memory`: the static data of compiled code are where `adr0` says, outside of the stack -/
structure WaitsAt [End] (X : X86.PMem) (u : ULay) (y : PLay) (code : XCode) (p : X86.Asm.program) (N top : Nat) (rd wr : Word → Bool) (sb : Values.block) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (cc : Machine.Code) (gate : Word → Option AST.external_function) (m0 : mem) (adr0 : Values.block → Word) (a a1 : Word) (b : Proc) : Prop where
  main : Genv.find_symbol (Ge p) p.prog_main = some sb
  mem0 : Genv.init_mem p = some m0
  loaded : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Loaded rd wr p sb top N sym ent C cc adr
  memory : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Inv rd wr adr top N [] m0 ∧ Same adr m0 b.st.mem
  gates_ : Gates (Ge p) C cc gate
  ip : b.ip = a
  lea : code a = some (.op (.lea .q rsp ⟨none, none, W top⟩), a1)
  call : code a1 = some (.op (.call (C sb Ptrofs.zero)), End.stop)
  near : (KV ≤ a.toNat ∧ a.toNat + 16 ≤ KV + 2097152) ∧ KV ≤ a1.toNat ∧ a1.toNat + 16 ≤ KV + 2097152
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
  stop_ : code End.stop = none
  idt : b.idtr = u.mainT
/-- the same, wherever things are -/
def Waits_ [End] (X : X86.PMem) (u : ULay) (y : PLay) (code : XCode) (p : X86.Asm.program) (N : Nat) (b : Proc) : Prop := ∃ top rd wr sb sym ent C cc gate m0 adr0 a a1, WaitsAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 a a1 b
section
variable [End] {X : X86.PMem} {u : ULay} {y : PLay} {code : XCode} {p : X86.Asm.program} {N : Nat} {b : Proc}
/-- **After the `call` compiled code begins**: from every state in which the start-up code is about to call the kernel, the machine gets to a state as `Booted` asks for it, on every path, and nothing fails on the way.  With all addresses; and compiled code finds each byte that it may not write as it was -/
theorem called_at {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code} {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {a a1 : Word}
    (Q : WaitsAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 a a1 b) : Along (Untouched wr b.st.mem) u code (fun b' => BootedAt X u y code p N top rd wr sb sym ent C cc gate m0 adr0 b' ∧ b'.port.wire = b.port.wire ∧ Untouched wr b.st.mem b') b := by
  have Zn := (Q.loaded adr0 fun _ _ => rfl).zone
  have lo := Zn.low; have hi := Zn.high
  have ne : a1 ≠ a := fun e => by
    have h := Q.call
    rw [e, Q.lea] at h; cases h
  have T : KTab (OneCpu.tabs b.st.mem) := by
    have key : ∀ k, 2095104 ≤ k → k < 2096640 → OneCpu.tabs b.st.mem k = X k := fun k h1 h2 => by
      unfold OneCpu.tabs; rw [if_pos (by omega)]; exact Q.tables k h1 h2
    exact ⟨(key _ (by omega) (by omega)).trans Q.tab.top, (key _ (by omega) (by omega)).trans Q.tab.l3, fun i hi => (key _ (by omega) (by omega)).trans (Q.tab.l2 i hi), fun i hi n => (key _ (by omega) (by omega)).trans (Q.tab.no3 i hi n), fun i hi n => (key _ (by omega) (by omega)).trans (Q.tab.no4 i hi n)⟩
  have F : OneCpu.Rights rd wr (two top (C sb Ptrofs.zero) a a1 stop) := ⟨Q.rights.rd, Q.rights.wr, fun x h => by
    unfold two at h
    by_cases e : x = a
    · subst e; exact Q.near.1
    · by_cases e' : x = a1
      · subst e'; exact Q.near.2
      · rw [if_neg e, if_neg e'] at h; exact absurd rfl h⟩
  have Ca : OneCpu.Carries code (two top (C sb Ptrofs.zero) a a1 stop) := fun x o n h => by
    unfold two at h
    by_cases e : x = a
    · subst e; rw [if_pos rfl] at h; cases h; exact Q.lea
    · by_cases e' : x = a1
      · subst e'; rw [if_neg e, if_pos rfl] at h; cases h; exact Q.call
      · rw [if_neg e, if_neg e'] at h; cases h
  have a8 : W top - 8 = W (top - 8) := by have : W (top - 8) + 8 = W top := (W_add (top - 8) 8).trans (by congr 1; omega); rw [← this, BitVec.add_sub_cancel]
  have L : Lower.Leads rd wr (two top (C sb Ptrofs.zero) a a1 stop) (fun z => z.2 = C sb Ptrofs.zero ∧ z.1.g rsp = W (top - 8) ∧ z.1.mem = wrN b.st.mem 8 (W (top - 8)) (stop : Word).toNat) (b.st, a) := by
    refine i_lea (if_pos rfl) fun s1 g1 _ _ q1 => ?_
    have g1 : s1.g rsp = W top := by rw [g1]; simp [Addr.at]
    refine i_call (by unfold two; rw [if_neg ne, if_pos rfl]) (by rw [g1, a8]; exact (Zn.may (by omega) (by omega)).2) fun s2 g2 _ _ q2 => .here ⟨rfl, ?_, ?_⟩
    · rw [g2, g1, a8]
    · rw [q2, q1, g1, a8]
  refine (lift (u := u) (X := X) F Ca L (b := b) (by rw [Q.ip]) ⟨⟨Q.prog, Q.cr3, T⟩, fun _ _ => rfl⟩ Q.tables).imp fun b' ⟨⟨e1, e2, e3⟩, c, t, d, w, it⟩ => ⟨⟨⟨Q.main, Q.mem0, Q.loaded, fun adr e => ?_, Q.gates_, ?_, ?_⟩, e1, c.1.prog, d.trans Q.df, c.1.cr3, Q.tab, t, Q.rights, Q.carries, Q.user_, Q.io, Q.gates, Q.own, Q.low, Q.high, Q.al, Q.heart_, Q.stop_, it.trans Q.idt⟩, w, c⟩
  · obtain ⟨I, S⟩ := Q.memory adr e
    exact ⟨I, by rw [show b'.st.mem = _ from e3]; exact S.beside I.map (by omega) (fresh I (q := top - 8) (by omega) (by show ((top - 8 : Nat) : _root_.Int) + 8 ≤ top - 0; omega))⟩
  · rw [show b'.st.g rsp = _ from e2, W_nat (by omega)]
  · rw [show b'.st.g rsp = _ from e2, show b'.st.mem = _ from e3]; exact rd8_same (by omega) _
theorem called (Q : Waits_ X u y code p N b) : OneCpu.Leads u code (fun b' => Booted X u y code p N b' ∧ b'.port.wire = b.port.wire) b := by
  obtain ⟨top, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, a, a1, Q⟩ := Q
  exact (called_at Q).leads.imp fun _ q => ⟨⟨top, rd, wr, sb, sym, ent, C, cc, gate, m0, adr0, q.1⟩, q.2.1⟩
/-- **The running kernel, from the `call` of the start-up code on**: the machine gets to a state from which all holds that `kernel_works` says; there, `Ended` means that the kernel has returned to the instruction behind the `call` -/
theorem kernel_called {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (Q : Waits_ X u y code (kernelAsm img) 496 b) : OneCpu.Leads u code (fun b0 => Works X img u y code b0 ∧ b0.port.wire = b.port.wire) b :=
  (called Q).imp fun _ q => ⟨kernel_works hi q.1, q.2⟩
theorem Opt.kernel_called {img : Nat → Nat} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (Q : Waits_ X u y code (Opt.kernelAsm img) 464 b) : OneCpu.Leads u code (fun b0 => Works X img u y code b0 ∧ b0.port.wire = b.port.wire) b :=
  (called Q).imp fun _ q => ⟨Opt.kernel_works hi q.1, q.2⟩
end

/-! ## There is such a state -/
/-- where the start-up code is, in this example: `lea` has 7 bytes and `call` 5 -/
def at1 : Nat := KV + 1835008
theorem can_wait {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} (e : End) (ee : e.stop = W (at1 + 12)) (fa : Fair p) (Ck : Checks cf N img p) (ld : Loads.loadable p = true) (sm : small p = true) (hN : N ≤ 4096) :
    ∃ code b, Waits_ X2 ulay0 play0 code p N b ∧ b.port = ⟨true, none, []⟩ := by
  obtain ⟨sb, hs⟩ := Loads.main_there ld
  have k := OneCpu.kv_num
  have n0 : (W at1).toNat = at1 := W_nat (by unfold at1; omega)
  have n1 : (W (at1 + 7)).toNat = at1 + 7 := W_nat (by unfold at1; omega)
  have n2 : (W (at1 + 12)).toNat = at1 + 12 := W_nat (by unfold at1; omega)
  have d1 : W (at1 + 7) ≠ W at1 := fun h => by have := congrArg BitVec.toNat h; omega
  have d2 : W (at1 + 12) ≠ W at1 := fun h => by have := congrArg BitVec.toNat h; omega
  have d3 : W (at1 + 12) ≠ W (at1 + 7) := fun h => by have := congrArg BitVec.toNat h; omega
  let ex : XCode := fun a => (two ulay0.hi (W (baseK p sb)) (W at1) (W (at1 + 7)) e.stop a).map fun x => (.op x.1, x.2)
  obtain ⟨code, b, rd, wr, sb', sym, ent, C, cc, gate, m0, adr0, A, pt, ip, ce⟩ := can_boot (ex := ex) (fun a h => by
    have : a = W at1 ∨ a = W (at1 + 7) := by
      by_cases h1 : a = W at1
      · exact .inl h1
      · by_cases h2 : a = W (at1 + 7)
        · exact .inr h2
        · exact absurd (by show Option.map _ (two _ _ _ _ _ a) = none; unfold two; rw [if_neg h1, if_neg h2]; rfl) h
    have : KV + 1581056 ≤ a.toNat := by
      rcases this with rfl | rfl
      · rw [n0]; unfold at1; omega
      · rw [n1]; unfold at1; omega
    exact ⟨code0_no (.inr this), .inr (by omega)⟩) (by show Option.map _ (two _ _ _ _ _ e.stop) = none; unfold two; rw [ee, if_neg d2, if_neg d3]; rfl)
    (code0_no (.inr (by rw [ee, n2]; unfold at1; omega))) (.inr (by rw [ee, n2]; unfold at1; omega)) fa Ck ld sm hN
  obtain rfl : sb' = sb := Option.some.inj (A.ready.main.symm.trans hs)
  have C0 : C sb' Ptrofs.zero = W (baseK p sb') := A.ip.symm.trans ip
  refine ⟨code, { b with ip := W at1 }, ⟨_, rd, wr, sb', sym, ent, C, cc, gate, m0, adr0, W at1, W (at1 + 7), ⟨A.ready.main, A.ready.mem0, A.ready.loaded, A.ready.memory, A.ready.gates, rfl, ce _ _ (by show Option.map _ (two _ _ _ _ _ (W at1)) = _; unfold two; rw [if_pos rfl]; rfl), ?_,
    ⟨⟨by rw [n0]; unfold at1; omega, by rw [n0]; unfold at1; omega⟩, by rw [n1]; unfold at1; omega, by rw [n1]; unfold at1; omega⟩, A.prog, A.df, A.cr3, A.tab, A.tables, A.rights, A.carries, A.user_, A.io, A.gates, A.own, A.low, A.high, A.al, A.heart_, A.stop, A.idt⟩⟩, pt⟩
  rw [C0]; exact ce _ _ (by show Option.map _ (two _ _ _ _ _ (W (at1 + 7))) = _; unfold two; rw [if_neg d1, if_pos rfl]; rfl)
/-- **For every image there is a state in which the start-up code is about to call the kernel**, and the address behind the `call` isn't 0 -/
theorem kernel_waits (img : Nat → Nat) : ∃ (_ : End) (code : XCode) (b : Proc), stop ≠ 0 ∧ Waits_ X2 ulay0 play0 code (kernelAsm img) 496 b ∧ b.port = ⟨true, none, []⟩ :=
  let ⟨code, b, h⟩ := can_wait ⟨W (at1 + 12)⟩ rfl (@kernel_fair ⟨W (at1 + 12)⟩ img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (smallR img) (asm_is img)) (by decide)
  ⟨⟨W (at1 + 12)⟩, code, b, by decide, h⟩
theorem Opt.kernel_waits (img : Nat → Nat) : ∃ (_ : End) (code : XCode) (b : Proc), stop ≠ 0 ∧ Waits_ X2 ulay0 play0 code (Opt.kernelAsm img) 464 b ∧ b.port = ⟨true, none, []⟩ :=
  let ⟨code, b, h⟩ := can_wait ⟨W (at1 + 12)⟩ rfl (@Opt.kernel_fair ⟨W (at1 + 12)⟩ img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.smallR img) (Opt.asm_is img)) (by decide)
  ⟨⟨W (at1 + 12)⟩, code, b, by decide, h⟩
end KernelRuns
#print axioms KernelRuns.called
#print axioms KernelRuns.kernel_called
#print axioms KernelRuns.Opt.kernel_called
#print axioms KernelRuns.kernel_waits
#print axioms KernelRuns.Opt.kernel_waits
