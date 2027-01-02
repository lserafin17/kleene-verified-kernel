-- SPDX-License-Identifier: Apache-2.0
/-
  User mode as a function call.  `KernelMain.lean` (in clight/) makes the kernel one closed C program, which hands over to the programs in user mode
  by calling the external function `why = user(&kernel, c)`.  Here is the machine code of `user`, 79 instructions, and the proof that it does what is assumed there.
  Most instructions are those of `Entry.lean`, in another order: first the way out, with the caller's registers kept on the caller's stack, then the way in.

    Part 1  the code, as a list; testing/Stub.lean prints it for the assembler
    Part 2  what the new instructions do; where the stacks are; the rules of the call (`Called`, `Kept`)
    Part 3  the whole machine: the code of `user` and programs, one instruction at a time, and in between the compiled kernel, one call of `trap` at a time
    Part 4  the code, one instruction after the other
    Part 5  what holds for the whole machine
    Part 6  examples

  Main theorems: user_never_fails (no fault, and the caller finds its registers, its stack, the direction flag and the page tables as it must),
  user_returns (after an interrupt, `user` always returns), history (what the caller sees is a history of the running system of Trap.lean: in each round
  a program does what the processor lets it do, the registers are stored in the kernel's structure, and a character is written or read if the program asks for that), user_is_reached (while a program runs, all of Trap.lean applies).
  clight/UserWorld.lean draws the conclusion: every such history is one of a `Lawful` world.
  Trusted: Part 2, on top of Part 2 of Entry.lean; compared with QEMU instruction by instruction (testing/UserTrace.lean).
-/
import Entry
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86

/-! ## Part 1. The machine code -/
/-- the instructions of Entry.lean and six more: store a register on the stack, copy a register, store rsp in a word `KSP` of static memory and load it, and return -/
inductive UInstr | old (i : Instr) | pushr (r : Nat) | mov (d r : Nat) | stsp | ldsp | ret
  deriving DecidableEq, Repr
/-- **The code.**  0 to 38 are the instructions 0 to 38 of `code`, the way in, up to the kernel's own page tables; then the reason goes to rax, and the caller's registers come back.
    `user` itself begins at 48: it keeps the six registers that belong to the caller, remembers where, and takes the way out, instructions 43 to 65 of `code`. -/
def ucode : List UInstr := (code.take 39).map .old ++
  [.mov 0 4, .ldsp, .old (.pop 15), .old (.pop 14), .old (.pop 13), .old (.pop 12), .old (.pop 6), .old (.pop 1), .ret,
   .pushr 1, .pushr 6, .pushr 12, .pushr 13, .pushr 14, .pushr 15, .stsp, .mov 0 4] ++ ((code.drop 43).take 23).map .old
/-- where `user` begins -/
abbrev entry : Nat := 48
/-- the registers that a function has to give back, by the calling convention, besides rsp: rbx, rbp, r12 to r15 -/
abbrev callee : List Nat := [1, 6, 12, 13, 14, 15]

/-! ## Part 2. The processor, and the rules of the call -/
/-- Where things are.  `int`: as in Entry.lean; its `top` is the stack that the processor takes at an interrupt, of which 96 bytes are used.  The caller has another stack, from `lo` to `hi`.
    `ksp` is a word of static memory.  All of that lies in one stretch of the kernel's memory, `all`, and doesn't overlap.
    `main`, `idle`: address and last byte of the two interrupt tables, the usual one and the one for waiting, all of whose entries that are used lead to `wake`; only `OneCpu.lean` and what comes after it use these three. -/
structure ULay where
  int : Lay
  all : Lay
  kv : all.kv = int.kv
  ksp : Nat
  lo : Nat
  hi : Nat
  main : Nat × Nat
  idle : Nat × Nat
  wake : Nat
  int_in : all.top - all.room ≤ int.top - 96 ∧ int.top ≤ all.top
  own_in : all.top - all.room ≤ lo ∧ hi ≤ all.top
  ksp_in : all.on ksp = true
  int_own : int.top ≤ lo ∨ hi ≤ int.top - 96
  int_ksp : int.top ≤ ksp ∨ ksp + 8 ≤ int.top - 96
  own_ksp : ksp + 8 ≤ lo ∨ hi ≤ ksp
/-- **What an instruction does**; `none` is a fault.  Whatever is on a stack can be reached by the page tables, as in `exec`.  After `ret`, `ip` is where the caller goes on. -/
def uexec (u : ULay) (p pc : Nat) (s : Cpu) : UInstr → Option Cpu
  | .old i => exec u.all p pc s i
  | .pushr r => (pushv u.all p s (s.g r)).map (goto · (pc + 1))
  | .mov d r => some { s with g := upd s.g d (s.g r), mode := .kern (pc + 1) }
  | .stsp => if s.at p u.ksp .write then some { s with stk := upd s.stk u.ksp (s.g 7), mode := .kern (pc + 1) } else none
  | .ldsp => if s.at p u.ksp .read then some { s with g := upd s.g 7 (s.stk u.ksp), mode := .kern (pc + 1) } else none
  | .ret => if u.all.on (s.g 7) ∧ s.at p (s.g 7) .read then some { s with ip := s.stk (s.g 7), g := upd s.g 7 (s.g 7 + 8) } else none
/-- **The call**: the caller has put `c` into rsi and the address where it goes on onto its stack, on which 88 more bytes are free.  The kernel's own page tables are in use. -/
structure Called (u : ULay) (s : Cpu) : Prop where
  mode : s.mode = .kern entry
  al : s.g 7 % 8 = 0
  lo : u.lo + 88 ≤ s.g 7
  hi : s.g 7 + 8 ≤ u.hi
  cr3 : s.cr3 = kcr3
/-- **What the caller relies on** when it goes on in state `s`, after a call in state `s0`: it goes on at the right address, with its own stack pointer and the registers that belong to it, all that is on its stack is
    as before, the direction flag and AC are clear, and it finds the kernel's memory at every moment, whatever it writes to it. -/
structure Kept (u : ULay) (p : Nat) (s0 s : Cpu) : Prop where
  ip : s.ip = s0.stk (s0.g 7)
  sp : s.g 7 = s0.g 7 + 8
  regs : ∀ r ∈ callee, s.g r = s0.g r
  stk : ∀ a, s0.g 7 ≤ a → a + 8 ≤ u.hi → s.stk a = s0.stk a
  df : s.df = false
  sees : ∀ h, Sees p s.X h s.cr3

/-! ## Part 3. Steps of the whole machine -/
/-- Where the machine is.  `code s0 s`: `user` was called in state `s0`, and now its code or a program runs, in state `s`.  `back s0 s`: `user` has returned, and the compiled kernel goes on.
    `done h`: the kernel has come to its end. -/
inductive Phase | code (s0 s : Cpu) | back (s0 s : Cpu) | done (h : Heap Val)
/-- what the compiled kernel does when it goes on: it calls `trap` with the answer of `user`, in Core MIR, when the registers of the program that are stored are `r` -/
abbrev again (p : Nat) (s : Cpu) (r : Nat → Nat) : Cfg := enter prog "trap" (some 0) (storeRegs p r s.h) (argL [.ptr p, .int (s.g 0)]) []
/-- the kernel writes or reads for the program whose registers are stored, if it asks for that (`Talks`); `r` are its registers then -/
abbrev Hears (p : Nat) (s : Cpu) (o : List Io) (r : Nat → Nat) : Prop := Talks p s.h (s.g 0) (loadRegs p s.h) o r
/-- **A step**, with what is written or read in it.  `none` is a fault or something else that must never happen.  What the compiled kernel does between two calls of `user` is one step: a character is written or read, if the program asks for
    that, and then `trap`, as `kernel_asm` in asm/KernelAsm.lean says, and then the next call, from anywhere on its stack and with anything in the other registers, or the end if the answer is 0.  But this is so only if it finds what it
    relies on (`Kept`). -/
inductive CStep (u : ULay) (p : Nat) : Phase → List Io → Option Phase → Prop
  | one {s0 s pc i} : s.mode = .kern pc → ucode[pc]? = some i → i ≠ .ret → CStep u p (.code s0 s) [] ((uexec u p pc s i).map (.code s0))
  | ret {s0 s pc} : s.mode = .kern pc → ucode[pc]? = some .ret → CStep u p (.code s0 s) [] ((uexec u p pc s .ret).map (.back s0))
  | lost {s0 s pc} : s.mode = .kern pc → ucode[pc]? = none → CStep u p (.code s0 s) [] none
  -- the instruction itself can't be fetched
  | blind {s0 s pc} : s.mode = .kern pc → ¬ (∀ b, b < 16 → s.at p (u.int.loc pc + b) .exec = true) → CStep u p (.code s0 s) [] none
  | user {s0 s a s'} : UStep u.int p s a s' → CStep u p (.code s0 s) [] (some (.code s0 s'))
  -- a program runs, and the processor couldn't enter the kernel
  | unmapped {s0 s} : s.mode = .user → ¬ Sees p s.X s.h s.cr3 → CStep u p (.code s0 s) [] none
  | broken {s0 s} : ¬ Kept u p s0 s → CStep u p (.back s0 s) [] none
  | endless {s0 s o r} : Hears p s o r → ¬ Halts prog (again p s r) → CStep u p (.back s0 s) o none
  | fail {s0 s w c o r} : Hears p s o r → Runs prog (again p s r) w c → c = .ub ∨ c = .panic → CStep u p (.back s0 s) o none
  | odd {s0 s w h' l o r} : Hears p s o r → Runs prog (again p s r) w (.done h' l) → (∀ a : Nat, l 0 ≠ .int a) → CStep u p (.back s0 s) o none
  | next {s0 s w h' l s1 o r} {a : Nat} : Kept u p s0 s → Hears p s o r → Runs prog (again p s r) w (.done h' l) → l 0 = .int a → a ≠ 0 →
      Called u s1 → s1.X = s.X → s1.h = h' → s1.g 4 = a → CStep u p (.back s0 s) o (some (.code s1 s1))
  | stop {s0 s w h' l o r} : Kept u p s0 s → Hears p s o r → Runs prog (again p s r) w (.done h' l) → l 0 = .int 0 → CStep u p (.back s0 s) o (some (.done h'))
/-- one round, as the caller sees it: the memory when it calls `user`, `c`, the memory when `user` returns, and the answer -/
structure Round where
  h : Heap Val
  c : Nat
  h' : Heap Val
  why : Nat
/-- the round that is over when the compiled kernel makes a step -/
def Phase.round : Phase → List Round
  | .back s0 s => [⟨s0.h, s0.g 4, s.h, s.g 0⟩]
  | _ => []
/-- the first call of `user`, after `boot`: the kernel's own tables are in place, and memory and `c` are what `boot` leaves -/
structure Begins (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (pc : Nat) (m : Mach) (s : Cpu) : Prop where
  tab : KTab X
  room : pc + 65536 ≤ 2 ^ 47
  boots : Boots p X H0 pc m
  called : Called u s
  X : s.X = X
  h : s.h = m.h
  c : s.g 4 = m.c
/-- **what the machine can reach**, with all rounds that are over, and all that has been written and read -/
inductive Hist (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (pc : Nat) (m : Mach) : List Round → List Io → Phase → Prop
  | start {s} : Begins u p X H0 pc m s → Hist u p X H0 pc m [] [] (.code s s)
  | go {l o ph o1 ph'} : Hist u p X H0 pc m l o ph → CStep u p ph o1 (some ph') → Hist u p X H0 pc m (l ++ ph.round) (o ++ o1) ph'

/-- the state of the machine of Trap.lean when `user` is called with `c` and the memory `h`: the registers are those in `frame` -/
def handed (p : Nat) (X : PMem) (h : Heap Val) (c : Nat) : Mach := ⟨X, h, loadRegs p h, c⟩
/-- the running program computes and writes, any number of times, until it is interrupted -/
def ByUser (as : List Act) : Prop := ∀ a ∈ as, ∀ why, a ≠ .trap why
/-- **What `user` should do**, seen by its caller: from what is handed over, a program gets to `s1` by steps of Trap.lean, and its registers are stored in the kernel's structure -/
def Round.ok (p : Nat) (X : PMem) (r : Round) (s1 : Mach) : Prop := r.c ≠ 0 ∧ (∃ as, Life p (handed p X r.h r.c) as s1 ∧ ByUser as) ∧ r.h' = storeRegs p s1.r s1.h ∧ r.why < 4
/-- **a history of the running system**, from `s` to `s'`: in each round a program does something, a character is written or read, if it asks for that, and then `trap` runs -/
inductive Rounds (p : Nat) (X : PMem) : Mach → List Round → List Io → Mach → Prop
  | nil {s} : Rounds p X s [] [] s
  | snoc {s l o r s1 o1 r1 s'} : Rounds p X s l o (handed p X r.h r.c) → r.ok p X s1 → Talks p s1.h r.why s1.r o1 r1 → Trap.Step p { s1 with r := r1 } (.trap r.why) s' → Rounds p X s (l ++ [r]) (o ++ o1) s'

/-- From `ph` the code of `user` gets to a phase with `Q`: on every path, after finitely many steps, and nothing bad happens on the way. -/
inductive Lead (u : ULay) (p : Nat) (Q : Phase → Prop) : Phase → Prop
  | here {ph} : Q ph → Lead u p Q ph
  | step {s0 s pc} : s.mode = .kern pc → (∃ ph', CStep u p (.code s0 s) [] (some ph')) → ¬ CStep u p (.code s0 s) [] none →
      (∀ ph', CStep u p (.code s0 s) [] (some ph') → Lead u p Q ph') → Lead u p Q (.code s0 s)

/-! ## Part 4. Every instruction -/
section
variable {u : ULay} {p : Nat} {Q : Phase → Prop} {s0 : Cpu}
theorem Lead.imp {Q' : Phase → Prop} {ph} (h : Lead u p Q ph) (i : ∀ ph, Q ph → Q' ph) : Lead u p Q' ph := by
  induction h with
  | here q => exact .here (i _ q)
  | step m e n _ ih => exact .step m e n ih
theorem Lead.det {s pc i ph'} (V : Sees p s.X s.h s.cr3) (m : s.mode = .kern pc) (c : ucode[pc]? = some i)
    (e : ∀ o, (i ≠ .ret → o = (uexec u p pc s i).map (Phase.code s0)) → (i = .ret → o = (uexec u p pc s .ret).map (Phase.back s0)) → o = some ph')
    (l : Lead u p Q ph') : Lead u p Q (.code s0 s) := by
  have w : ∀ o, CStep u p (.code s0 s) [] o → o = some ph' := fun o k => by
    cases k with
    | one m' c' n => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact e _ (fun _ => rfl) fun h => absurd h n
    | ret m' c' => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact e _ (fun h => absurd rfl h) fun _ => rfl
    | lost m' c' => rw [m] at m'; cases m'; rw [c] at c'; cases c'
    | blind m' n => exact absurd (V.fetch _) n
    | user k => have h := k.isUser; rw [m] at h; cases h
    | unmapped m' => rw [m] at m'; cases m'
  refine .step m ?_ (fun k => ?_) fun t k => ?_
  · by_cases r : i = .ret
    · have := e _ (fun h => absurd r h) fun _ => rfl
      exact ⟨ph', this ▸ CStep.ret m (r ▸ c)⟩
    · have := e _ (fun _ => rfl) fun h => absurd h r
      exact ⟨ph', this ▸ CStep.one m c r⟩
  · cases w _ k
  · cases w _ k; exact l
theorem Lead.one {s pc i} (V : Sees p s.X s.h s.cr3) (m : s.mode = .kern pc) (c : ucode[pc]? = some i) (b : i ≠ .ret)
    (h : ∃ s', uexec u p pc s i = some s' ∧ Lead u p Q (.code s0 s')) : Lead u p Q (.code s0 s) := by
  obtain ⟨s', e, l⟩ := h
  exact .det V m c (fun o h _ => by rw [h b, e]; rfl) l
/-- 96 bytes at `b` are part of the kernel's memory for stacks -/
def Room (u : ULay) (b : Nat) : Prop := ∀ k, k % 8 = 0 → k + 8 ≤ 96 → u.all.on (b + k) = true
theorem ULay.room_int (u : ULay) {b} (h : u.int.top = b + 96) : Room u b := fun k a l => by
  have := u.int.align; have := u.int_in
  unfold Lay.on; rw [decide_eq_true_eq]; omega
theorem Called.room {s : Cpu} (C : Called u s) {b} (h : s.g 7 = b + 88) : Room u b := fun k a l => by
  have := C.al; have := C.lo; have := C.hi; have := u.own_in
  unfold Lay.on; rw [decide_eq_true_eq]; omega
end

section
variable {u : ULay} {p : Nat} {Q : Phase → Prop} {s0 : Cpu} {b : Nat} (T : Room u b)
  {X : PMem} {h : Heap Val} {g stk f : Nat → Nat} {ip fl cr3 pc : Nat} {df zf : Bool}
/-! what each instruction does while the 18 words of `frame` are there and rsp is `b + k`; as in Entry.lean -/
theorem i_st {i r} (c : ucode[pc]? = some (.old (.st (fr i) r))) (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f)
    (L : Sees p X (hset h (p + fr i) (.int (Int.ofNat (g r)))) cr3 → Has18 p (hset h (p + fr i) (.int (Int.ofNat (g r)))) (upd f i (g r)) → Lead u p Q (.code s0 ⟨X, hset h (p + fr i) (.int (Int.ofNat (g r))), g, ip, fl, df, zf, cr3, stk, .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) :=
  .one V rfl c nofun ⟨_, if_pos ⟨by show (word p h (fr i)).isSome = true; rw [H i hi]; rfl, Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (u.all.fr_in hi).1 (u.all.fr_in hi).2⟩, L V.set (has_set H _ _ hi)⟩
theorem i_ld {i r} (c : ucode[pc]? = some (.old (.ld r (fr i)))) (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f)
    (L : Lead u p Q (.code s0 ⟨X, h, upd g r (f i), ip, fl, df, zf, cr3, stk, .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) :=
  .one V rfl c nofun ⟨_, (congrArg (Option.map _) (i_rd (y := u.all) hi V H) : _), L⟩
include T in
theorem i_pop {r k} (c : ucode[pc]? = some (.old (.pop r))) (V : Sees p X h cr3) (g7 : g 7 = b + k) (hr : r ≠ 7) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + (k + 8) → g' r = stk (b + k) → (∀ i, i ≠ 7 → i ≠ r → g' i = g i) → Lead u p Q (.code s0 ⟨X, h, g', ip, fl, df, zf, cr3, stk, .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) :=
  have o : u.all.on (g 7) = true := by rw [g7]; exact T k a l
  .one V rfl c nofun ⟨_, if_pos ⟨o, Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (Lay.on_in o).1 (Lay.on_in o).2⟩,
    L _ (by rw [upd_ne _ _ hr.symm, upd_same]; show g 7 + 8 = _; omega) (by rw [upd_same]; show stk (g 7) = _; rw [g7]) fun i h7 h => by rw [upd_ne _ _ h, upd_ne _ _ h7]⟩
include T in
theorem i_pushv {k n v} {i : UInstr} (c : ucode[pc]? = some i) (hi : i ≠ .ret) (V : Sees p X h cr3) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (e : uexec u p pc ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ i = (pushv u.all p ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ v).map (goto · (pc + 1)))
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Lead u p Q (.code s0 ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) v, .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) := by
  have q : g 7 - 8 = b + k := by omega
  have o : u.all.on (g 7 - 8) = true := by rw [q]; exact T k a l
  refine .one V rfl c hi ⟨_, e.trans (congrArg (Option.map _) (if_pos ⟨o, Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (Lay.on_in o).1 (Lay.on_in o).2⟩)), ?_⟩
  have := L (upd g 7 (b + k)) (upd_same _ _ _) fun i h => upd_ne _ _ h
  show Lead u p Q (.code s0 ⟨X, h, upd g 7 (g 7 - 8), ip, fl, df, zf, cr3, upd stk (g 7 - 8) v, .kern (pc + 1)⟩)
  rw [q]; exact this
include T in
theorem i_push {k n v} (c : ucode[pc]? = some (.old (.push v))) (V : Sees p X h cr3) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Lead u p Q (.code s0 ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) v, .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) := i_pushv T c nofun V g7 hn a l rfl L
include T in
theorem i_pushr {k n r} (c : ucode[pc]? = some (.pushr r)) (V : Sees p X h cr3) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Lead u p Q (.code s0 ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) (g r), .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) := i_pushv T c nofun V g7 hn a l rfl L
include T in
theorem i_pushm {k n i} (c : ucode[pc]? = some (.old (.pushm (fr i)))) (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Lead u p Q (.code s0 ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) (f i), .kern (pc + 1)⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) :=
  i_pushv T c nofun V g7 hn a l (congrArg (Option.map _) (congrArg (Option.bind · _) (i_rd (y := u.all) hi V H) : _)) L
include T in
/-- **instructions 11 to 38**: the registers are stored, the kernel's own page tables are in use, and rsi has the reason -/
theorem common_run {why : Nat} (KT : KTab X) (V : Sees p X h cr3) (H : Has18 p h f) (g7 : g 7 = b + 40) (r : Nat → Nat) (hr : ∀ i, i < 16 → i ≠ 7 → r i = g i)
    (s0' : stk (b + 40) = why) (s2 : stk (b + 56) = r 16) (s4 : stk (b + 72) = r 17) (s5 : stk (b + 80) = r 7)
    (L : ∀ g' : Nat → Nat, g' 4 = why → Lead u p Q (.code s0 ⟨X, storeRegs p r h, g', ip, fl, false, zf, kcr3, stk, .kern 39⟩)) :
    Lead u p Q (.code s0 ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern 11⟩) := by
  iterate 15 refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V g7 (by decide) (by decide) (by decide) fun g1 a1 b1 c1 => ?_
  refine i_pop T rfl V a1 (by decide) (by decide) (by decide) fun g2 a2 b2 c2 => ?_
  refine i_pop T rfl V a2 (by decide) (by decide) (by decide) fun g3 a3 b3 c3 => ?_
  refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V a3 (by decide) (by decide) (by decide) fun g4 a4 b4 c4 => ?_
  refine i_pop T rfl V a4 (by decide) (by decide) (by decide) fun g5 a5 b5 c5 => ?_
  refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V a5 (by decide) (by decide) (by decide) fun g6 a6 b6 c6 => ?_
  refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V a6 (by decide) (by decide) (by decide) fun g7 a7 b7 c7 => ?_
  refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
  refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
  refine .one V rfl rfl nofun ⟨_, if_pos (by show upd g7 0 kcr3 0 % 4096 = 0 ∧ upd g7 0 kcr3 0 < 2 ^ 52; rw [upd_same]; exact ⟨rfl, (by decide : 16760832 < 4503599627370496)⟩), ?_⟩
  have L := L (upd g7 0 kcr3) (by
    rw [upd_ne _ _ (by decide), c7 _ (by decide) (by decide), c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), c4 _ (by decide) (by decide),
      c3 _ (by decide) (by decide), c2 _ (by decide) (by decide), b1, s0'])
  rw [store_all] at L
  simp only [List.foldl] at L
  rw [b3, s2, b5, s4, b6, s5]
  rw [hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 8, hr 9, hr 10, hr 11, hr 12, hr 13, hr 14, hr 15] at L
  · exact L
  all_goals decide
end
section
variable {u : ULay} {p : Nat} {Q : Phase → Prop} {s0 : Cpu} {b : Nat}
/-- **The way in**: from the interruption to instruction 39.  Only the processor's own stack has been used. -/
theorem enter_run (T : u.int.top = b + 96) {s : Cpu} {e : Event} {cs ss err f} (o : e.ok) (KT : KTab s.X) (V : Sees p s.X s.h s.cr3) (H : Has18 p s.h f)
    (L : ∀ g stk zf, g 4 = e.why → (∀ a, a < b ∨ b + 96 ≤ a → stk a = s.stk a) →
      Lead u p Q (.code s0 ⟨s.X, storeRegs p s.reg s.h, g, s.ip, s.fl, false, zf, kcr3, stk, .kern 39⟩)) : Lead u p Q (.code s0 (deliver u.int s e cs ss err)) := by
  have O := u.room_int T
  have r : ∀ {g : Nat → Nat}, (∀ i, i ≠ 7 → g i = s.g i) → ∀ i, i < 16 → i ≠ 7 → s.reg i = g i := fun h i hi h7 => by
    rw [h i h7]; exact if_pos hi
  have r7 : s.reg 7 = s.g 7 := rfl
  have r16 : s.reg 16 = s.ip := rfl
  have r17 : s.reg 17 = s.fl := rfl
  unfold deliver
  rw [T, show b + 96 - 8 = b + 88 from rfl, show b + 96 - 16 = b + 80 from rfl, show b + 96 - 24 = b + 72 from rfl, show b + 96 - 32 = b + 64 from rfl,
    show b + 96 - 40 = b + 56 from rfl, show b + 96 - 48 = b + 48 from rfl]
  have far : ∀ {a : Nat}, (a < b ∨ b + 96 ≤ a) → a ≠ b + 40 ∧ a ≠ b + 48 ∧ a ≠ b + 56 ∧ a ≠ b + 64 ∧ a ≠ b + 72 ∧ a ≠ b + 80 ∧ a ≠ b + 88 := fun h => by omega
  rcases e.entry o with ⟨h2, h⟩ | ⟨h2, h1, w⟩
  · dsimp only
    rw [h2]
    simp only [Bool.false_eq_true, if_false]
    rcases h with ⟨h1, w⟩ | ⟨h1, w⟩ | ⟨h1, w⟩ | ⟨h1, w⟩ <;> rw [h1] <;> rw [w] at L
    · refine i_push O (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push O (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
      refine common_run O KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 => L g' _ _ x1 fun a h => ?_
      rotate_right
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := far h; simp [upd_at, f1, f2, f3, f4, f5, f6, f7]
      all_goals simp [upd_at, r7, r16, r17]
    · refine i_push O (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push O (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
      refine common_run O KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 => L g' _ _ x1 fun a h => ?_
      rotate_right
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := far h; simp [upd_at, f1, f2, f3, f4, f5, f6, f7]
      all_goals simp [upd_at, r7, r16, r17]
    · refine i_push O (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push O (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine common_run O KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 => L g' _ _ x1 fun a h => ?_
      rotate_right
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := far h; simp [upd_at, f1, f2, f3, f4, f5, f6, f7]
      all_goals simp [upd_at, r7, r16, r17]
    · refine i_push O (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push O (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
      refine common_run O KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 => L g' _ _ x1 fun a h => ?_
      rotate_right
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := far h; simp [upd_at, f1, f2, f3, f4, f5, f6, f7]
      all_goals simp [upd_at, r7, r16, r17]
  · dsimp only
    rw [h2, h1]; rw [w] at L
    simp only [if_true]
    refine i_push O (n := 48) (k := 40) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g2 a2 b2 => ?_
    refine common_run O KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 => L g' _ _ x1 fun a h => ?_
    rotate_right
    · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := far h; simp [upd_at, f1, f2, f3, f4, f5, f6, f7]
    all_goals simp [upd_at, r7, r16, r17]
/-- **What waits on the caller's stack while a program runs**: the caller's six registers, below the address where it goes on, and `KSP` says where -/
structure Saved (u : ULay) (s0 : Cpu) (stk : Nat → Nat) : Prop where
  ksp : stk u.ksp + 48 = s0.g 7
  r15 : stk (stk u.ksp) = s0.g 15
  r14 : stk (stk u.ksp + 8) = s0.g 14
  r13 : stk (stk u.ksp + 16) = s0.g 13
  r12 : stk (stk u.ksp + 24) = s0.g 12
  rbp : stk (stk u.ksp + 32) = s0.g 6
  rbx : stk (stk u.ksp + 40) = s0.g 1
  above : ∀ a, s0.g 7 ≤ a → a + 8 ≤ u.hi → stk a = s0.stk a
/-- the processor's own stack is somewhere else -/
theorem Saved.int (C : Called u s0) {stk stk' : Nat → Nat} (S : Saved u s0 stk) (T : u.int.top = b + 96) (e : ∀ a, a < b ∨ b + 96 ≤ a → stk' a = stk a) : Saved u s0 stk' := by
  have a1 := u.int_own; have a2 := u.int_ksp; have c1 := C.lo; have c2 := C.hi; have k := S.ksp
  have ek : stk' u.ksp = stk u.ksp := e _ (by omega)
  have w : ∀ {d}, d ≤ 40 → stk' (stk u.ksp + d) = stk (stk u.ksp + d) := fun h => e _ (by omega)
  refine ⟨by rw [ek]; exact k, ?_, ?_, ?_, ?_, ?_, ?_, fun a h1 h2 => (e a (by omega)).trans (S.above a h1 h2)⟩ <;> rw [ek]
  · exact (w (d := 0) (by decide)).trans S.r15
  · exact (w (by decide)).trans S.r14
  · exact (w (by decide)).trans S.r13
  · exact (w (by decide)).trans S.r12
  · exact (w (by decide)).trans S.rbp
  · exact (w (by decide)).trans S.rbx
/-- **Instructions 39 to 47**: back to the caller, which finds everything as it left it -/
theorem return_run (C : Called u s0) {X : PMem} {h : Heap Val} {g stk : Nat → Nat} {ip fl : Nat} {zf : Bool} (KT : KTab X) (S : Saved u s0 stk)
    (L : ∀ s, s.X = X → s.h = h → s.g 0 = g 4 → Kept u p s0 s → Q (.back s0 s)) : Lead u p Q (.code s0 ⟨X, h, g, ip, fl, false, zf, kcr3, stk, .kern 39⟩) := by
  have V : Sees p X h kcr3 := own_sees KT _
  obtain ⟨b, e⟩ : ∃ b, s0.g 7 = b + 88 := ⟨s0.g 7 - 88, by have := C.lo; omega⟩
  have O := C.room e
  have k : stk u.ksp = b + 40 := by have := S.ksp; omega
  have s15 := S.r15; have s14 := S.r14; have s13 := S.r13; have s12 := S.r12; have s6 := S.rbp; have s1 := S.rbx
  rw [k] at s15 s14 s13 s12 s6 s1
  refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
  refine .one V rfl rfl nofun ⟨_, if_pos (Sees.at (s := ⟨X, h, upd g 0 (g 4), ip, fl, false, zf, kcr3, stk, .kern 40⟩) V _ (Lay.on_in u.ksp_in).1 (Lay.on_in u.ksp_in).2), ?_⟩
  show Lead u p Q (.code s0 ⟨X, h, upd (upd g 0 (g 4)) 7 (stk u.ksp), ip, fl, false, zf, kcr3, stk, .kern 41⟩)
  refine i_pop O (k := 40) rfl V (by rw [upd_same]; exact k) (by decide) (by decide) (by decide) fun g1 a1 b1 c1 => ?_
  refine i_pop O rfl V a1 (by decide) (by decide) (by decide) fun g2 a2 b2 c2 => ?_
  refine i_pop O rfl V a2 (by decide) (by decide) (by decide) fun g3 a3 b3 c3 => ?_
  refine i_pop O rfl V a3 (by decide) (by decide) (by decide) fun g4 a4 b4 c4 => ?_
  refine i_pop O rfl V a4 (by decide) (by decide) (by decide) fun g5 a5 b5 c5 => ?_
  refine i_pop O rfl V a5 (by decide) (by decide) (by decide) fun g6 a6 b6 c6 => ?_
  have o : u.all.on (g6 7) = true := by rw [a6]; exact O _ (by decide) (by decide)
  refine .det (ph' := .back s0 { X := X, h := h, g := upd g6 7 (g6 7 + 8), ip := stk (g6 7), fl := fl, df := false, zf := zf, cr3 := kcr3, stk := stk, mode := .kern 47 }) V rfl rfl
    (fun o' _ h' => by rw [h' rfl]; exact congrArg (Option.map _) (if_pos ⟨o, Sees.at (s := ⟨X, h, g6, ip, fl, false, zf, kcr3, stk, .kern 47⟩) V _ (Lay.on_in o).1 (Lay.on_in o).2⟩)) (.here (L _ rfl rfl ?_ ⟨?_, ?_, ?_, S.above, rfl, own_sees KT⟩))
  · show upd g6 7 (g6 7 + 8) 0 = _
    rw [upd_ne _ _ (by decide), c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), c4 _ (by decide) (by decide), c3 _ (by decide) (by decide), c2 _ (by decide) (by decide),
      c1 _ (by decide) (by decide), upd_ne _ _ (by decide), upd_same]
  · show stk (g6 7) = _
    rw [a6, show b + (40 + 8 + 8 + 8 + 8 + 8 + 8) = s0.g 7 by omega]; exact S.above _ (Nat.le_refl _) C.hi
  · show upd g6 7 (g6 7 + 8) 7 = _; rw [upd_same, a6]; omega
  · intro r hr
    show upd g6 7 (g6 7 + 8) r = _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [upd_ne _ _ (by decide)]
    · rw [b6]; exact s1
    · rw [c6 _ (by decide) (by decide), b5]; exact s6
    · rw [c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), b4]; exact s12
    · rw [c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), c4 _ (by decide) (by decide), b3]; exact s13
    · rw [c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), c4 _ (by decide) (by decide), c3 _ (by decide) (by decide), b2]; exact s14
    · rw [c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), c4 _ (by decide) (by decide), c3 _ (by decide) (by decide), c2 _ (by decide) (by decide), b1]; exact s15
/-- what the way out has written onto the caller's stack -/
theorem saved_stk {s : Cpu} (e : s.g 7 = b + 88) (kb : u.ksp < b ∨ b + 96 ≤ u.ksp) (ab : ∀ a, s.g 7 ≤ a → a + 8 ≤ u.hi → a ≠ u.ksp ∧ b + 88 ≤ a) {v0 v1 v2 v3 v4 : Nat} :
    Saved u s (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd s.stk (b + 80) (s.g 1)) (b + 72) (s.g 6)) (b + 64) (s.g 12)) (b + 56) (s.g 13)) (b + 48) (s.g 14)) (b + 40) (s.g 15)) u.ksp (b + 40))
      (b + 32) v0) (b + 24) v1) (b + 16) v2) (b + 8) v3) (b + 0) v4) := by
  have S : ∀ T : Nat → Nat, T u.ksp = b + 40 → T (b + 40) = s.g 15 → T (b + 48) = s.g 14 → T (b + 56) = s.g 13 → T (b + 64) = s.g 12 → T (b + 72) = s.g 6 → T (b + 80) = s.g 1 →
      (∀ a, b + 88 ≤ a → a ≠ u.ksp → T a = s.stk a) → Saved u s T := fun T k h1 h2 h3 h4 h5 h6 h =>
    ⟨by rw [k, e], by rw [k]; exact h1, by rw [k]; exact h2, by rw [k]; exact h3, by rw [k]; exact h4, by rw [k]; exact h5, by rw [k]; exact h6, fun a a1 a2 => h a (ab a a1 a2).2 (ab a a1 a2).1⟩
  refine S _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun a h1 h2 => ?_
  all_goals simp only [upd_at]
  all_goals repeat rw [if_neg (by omega)]
  all_goals first | exact if_pos trivial | rfl
/-- **The way out**: from the call to the program that `c` names, instructions 48 to 78 -/
theorem leave_run {s : Cpu} (C : Called u s) {f : Nat → Nat} (KT : KTab s.X) (z : s.g 4 ≠ 0) (V' : Sees p s.X s.h (s.g 4 * 4096)) (H : Has18 p s.h f) (hc : s.g 4 < 2 ^ 40)
    (low : f 16 < 2 ^ 47) (leg : legal (f 17) = true)
    (L : ∀ s' : Cpu, s'.X = s.X → s'.h = s.h → s'.mode = .user → s'.cr3 = s.g 4 * 4096 → (∀ i, i < 18 → s'.reg i = f i) → Saved u s s'.stk → Q (.code s s')) :
    Lead u p Q (.code s s) := by
  obtain ⟨b, e⟩ : ∃ b, s.g 7 = b + 88 := ⟨s.g 7 - 88, by have := C.lo; omega⟩
  have O := C.room e
  have V0 := C.cr3
  have md := C.mode
  have kb : u.ksp < b ∨ b + 96 ≤ u.ksp := by have := u.own_ksp; have := C.lo; have := C.hi; omega
  have ab : ∀ a, s.g 7 ≤ a → a + 8 ≤ u.hi → a ≠ u.ksp ∧ b + 88 ≤ a := fun a h1 h2 => by have := u.own_ksp; have := C.lo; omega
  generalize es : s = s0 at L ⊢
  -- `s0` keeps the state of the call
  have es' := es
  obtain ⟨X, h, g, ip, fl, df, zf, cr3, stk, md'⟩ := s
  dsimp only at *
  subst V0 md
  have V : Sees p X h kcr3 := own_sees KT _
  rw [← es]
  conv => arg 4; arg 1; rw [es]
  refine i_pushr O (n := 88) (k := 80) rfl V e rfl (by decide) (by decide) fun g1 a1 b1 => ?_
  refine i_pushr O (n := 80) (k := 72) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
  refine i_pushr O (n := 72) (k := 64) rfl V a2 rfl (by decide) (by decide) fun g3 a3 b3 => ?_
  refine i_pushr O (n := 64) (k := 56) rfl V a3 rfl (by decide) (by decide) fun g4 a4 b4 => ?_
  refine i_pushr O (n := 56) (k := 48) rfl V a4 rfl (by decide) (by decide) fun g5 a5 b5 => ?_
  refine i_pushr O (n := 48) (k := 40) rfl V a5 rfl (by decide) (by decide) fun g6 a6 b6 => ?_
  rw [b1 _ (by decide), b2 _ (by decide), b1 _ (by decide), b3 _ (by decide), b2 _ (by decide), b1 _ (by decide), b4 _ (by decide), b3 _ (by decide), b2 _ (by decide), b1 _ (by decide),
    b5 _ (by decide), b4 _ (by decide), b3 _ (by decide), b2 _ (by decide), b1 _ (by decide)]
  refine .one V rfl rfl nofun ⟨_, if_pos (Sees.at (s := ⟨X, h, g6, ip, fl, df, zf, kcr3, _, .kern 54⟩) V _ (Lay.on_in u.ksp_in).1 (Lay.on_in u.ksp_in).2), ?_⟩
  refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
  refine .one V rfl rfl nofun ⟨_, rfl, ?_⟩
  have g64 : g6 4 = g 4 := by rw [b6 _ (by decide), b5 _ (by decide), b4 _ (by decide), b3 _ (by decide), b2 _ (by decide), b1 _ (by decide)]
  have m : g 4 * 2 ^ 12 % 2 ^ 64 = g 4 * 4096 := Nat.mod_eq_of_lt (by omega)
  show Lead u p Q (.code s0 ⟨X, h, upd (upd g6 0 (g6 4)) 0 (upd g6 0 (g6 4) 0 * 2 ^ 12 % 2 ^ 64), ip, fl, df, zf, kcr3, upd _ u.ksp (g6 7), .kern 57⟩)
  rw [upd_same, g64, m, a6]
  have t : upd (upd g6 0 (g 4)) 0 (g 4 * 4096) 0 = g 4 * 4096 := upd_same _ _ _
  refine .one V rfl rfl nofun ⟨_, if_pos (show upd (upd g6 0 (g 4)) 0 (g 4 * 4096) 0 % 4096 = 0 ∧ upd (upd g6 0 (g 4)) 0 (g 4 * 4096) 0 < 2 ^ 52 by rw [t]; omega), ?_⟩
  show Lead u p Q (.code s0 ⟨X, h, upd (upd g6 0 (g 4)) 0 (g 4 * 4096), ip, fl, df, zf, upd (upd g6 0 (g 4)) 0 (g 4 * 4096) 0, _, .kern 58⟩)
  rw [t]
  have V := V'
  refine i_push O (n := 40) (k := 32) rfl V (by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact a6) rfl (by decide) (by decide) fun g1 a1 _ => ?_
  refine i_pushm O (n := 32) (k := 24) rfl (by decide) V H a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
  refine i_pushm O (n := 24) (k := 16) rfl (by decide) V H a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
  refine i_push O (n := 16) (k := 8) rfl V a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
  refine i_pushm O (n := 8) (k := 0) rfl (by decide) V H a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
  iterate 15 refine i_ld rfl (by decide) V H ?_
  have o1 := O 0 (by decide) (by decide)
  have o2 := O 32 (by decide) (by decide)
  have i1 := Lay.on_in o1
  have i2 := Lay.on_in o2
  refine .one V rfl rfl nofun ⟨_, if_pos (and_third ?_ (at_five ?_ ?_ ?_)), ?_⟩
  rotate_left
  · exact V
  · refine Nat.le_trans i1.1 (Nat.le_of_eq ?_)
    simp only [upd_at, reduceIte, Nat.reduceEqDiff, a1]
  · refine Nat.le_trans (Nat.le_of_eq (m := b + 0 + 40) ?_) ?_
    · simp only [upd_at, reduceIte, Nat.reduceEqDiff, a1]
    · have : u.all.on (b + 88) = true := O 88 (by decide) (by decide)
      have := Lay.on_in this; omega
  rotate_left
  · simp only [upd_at, reduceIte, Nat.reduceEqDiff, a1]
    simp only [Nat.add_zero] at o1 ⊢
    simp [Nat.add_assoc, o1, o2, low, leg]
  · subst es
    refine .here (L _ rfl rfl rfl rfl (fun i hi => ?_) ?_)
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Cpu.reg, upd_at, a1, Nat.add_assoc]
    · exact saved_stk e kb ab
end

/-! ## Part 5. What holds for the whole machine -/
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
theorem life_snoc_user {s s' s'' as a} (L : Life p s as s') (U : ByUser as) (h : Trap.Step p s' a s'') (n : ∀ why, a ≠ .trap why) : Life p s (as ++ [a]) s'' ∧ ByUser (as ++ [a]) :=
  ⟨Trap.Life.snoc L h, fun b hb => by rcases List.mem_append.1 hb with hb | hb; exact U b hb; rw [List.mem_singleton.1 hb]; exact n⟩
/-- the state that `user` leaves, or finds: all that `Trap.lean` and `Entry.lean` know about the kernel's memory, and an address and flags with which a program can go on -/
structure Ready' (p : Nat) (X : PMem) (H0 : Heap Val) (m : Mach) : Prop where
  mem : m.X = X
  r : m.r = loadRegs p m.h
  reached : Reached p X H0 m
  inv : ∃ S K, Inv p H0 m S K ∧ Flags K
  low : m.c ≠ 0 → m.r 16 < 2 ^ 47
  leg : m.c ≠ 0 → legal (m.r 17) = true
/-- **What is true whenever a program runs, `user` has returned, or the kernel has come to its end**, after the rounds `l` -/
def Stable (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (pc : Nat) (m0 : Mach) (l : List Round) (o : List Io) : Phase → Prop
  | .code s0 s => Called u s0 ∧ Saved u s0 s.stk ∧ s.mode = .user ∧ Rounds p X m0 l o (handed p X s0.h (s0.g 4)) ∧
      ∃ m as, Fine p X H0 s m ∧ Life p (handed p X s0.h (s0.g 4)) as m ∧ ByUser as
  | .back s0 s => Called u s0 ∧ Kept u p s0 s ∧ s.X = X ∧ Rounds p X m0 l o (handed p X s0.h (s0.g 4)) ∧
      ∃ s1 m, Fine p X H0 s1 m ∧ s1.mode = .user ∧ Round.ok p X ⟨s0.h, s0.g 4, s.h, s.g 0⟩ m
  | .done h => ∃ m, m.c = 0 ∧ m.h = h ∧ Rounds p X m0 l o m
/-- **a call of `user`** gets to the program that `c` names -/
theorem call_leads {s} (KT : KTab X) (C : Called u s) (eX : s.X = X) {m} (R : Ready' p X H0 m) (eh : s.h = m.h) (ec : s.g 4 = m.c) (z : m.c ≠ 0) (O : Rounds p X m0 l o m) :
    Lead u p (Stable u p X H0 pc m0 l o) (.code s s) := by
  obtain ⟨S, K, I, F⟩ := R.inv
  have em : handed p X s.h (s.g 4) = m := by
    unfold handed; rw [eh, ec, ← R.r, ← R.mem]
  have H : Has18 p s.h K.frame := eh ▸ has18 I.sys
  have rr : ∀ i, i < 18 → m.r i = K.frame i := fun i hi => by rw [R.r, ← eh]; exact has_num H hi
  have hc : m.c < 2 ^ 40 := by
    rw [I.top]; unfold St.cr3; split
    · decide
    · have := root_le I.sys.good.1 (I.cur_live (by have := I.ok.cur; omega)); omega
  refine leave_run C (eX ▸ KT) (ec ▸ z) (fun a l acc => ?_) H (ec ▸ hc) (rr 16 (by decide) ▸ R.low z) (rr 17 (by decide) ▸ R.leg z) fun s' e1 e2 md ec' er' sv => ?_
  · rw [Nat.mul_div_cancel _ (by decide), eh, eX, ec, ← R.mem]; exact I.mapped (R.mem ▸ KT) z l acc
  · refine ⟨C, sv, md, em ▸ O, m, [], ⟨KT, ⟨R.mem.trans (eX.symm.trans e1.symm), eh.symm.trans e2.symm, fun _ i hi => (rr i hi).trans (er' i hi).symm, by rw [if_neg (by rw [md]; nofun), ec', ec]⟩, R.reached,
      ⟨S, K, I, F⟩, fun _ => (congrArg _ ((er' 17 (by decide)).trans (rr 17 (by decide)).symm)).trans (R.leg z), ⟨by rw [md]; nofun, fun h => absurd h z⟩, by rw [md]; nofun⟩, em ▸ .nil, fun _ h => by cases h⟩
/-- **an interrupt** gets back to the caller of `user` -/
theorem event_leads {s0 s m as e cs ss err} (C : Called u s0) (S : Saved u s0 s.stk) (F : Fine p X H0 s m) (md : s.mode = .user) (ok : e.ok) (O : Rounds p X m0 l o (handed p X s0.h (s0.g 4)))
    (L : Life p (handed p X s0.h (s0.g 4)) as m) (U : ByUser as) (nz : s0.g 4 ≠ 0) :
    Lead u p (fun ph => Stable u p X H0 pc m0 l o ph ∧ ∃ s', ph = .back s0 s' ∧ s'.g 0 = e.why ∧ s'.h = storeRegs p s.reg s.h) (.code s0 (deliver u.int s e cs ss err)) := by
  obtain ⟨b, T⟩ := top_eq u.int
  obtain ⟨S', K, I, Fl⟩ := F.inv
  have H : Has18 p s.h K.frame := F.shows.h ▸ has18 I.sys
  have KT := F.eX ▸ F.tab
  refine enter_run T ok KT (F.sees md) H fun g stk zf g4 est => ?_
  refine return_run C KT (S.int C T est) fun s' e1 e2 e3 k => ?_
  have eh : storeRegs p s.reg s.h = storeRegs p m.r m.h := by rw [F.shows.h]; exact store_congr fun i hi => (F.shows.r md i hi).symm
  exact ⟨⟨C, k, e1.trans F.eX, O, s, m, F, md, nz, ⟨as, L, U⟩, e2.trans eh, by show s'.g 0 < 4; rw [e3, g4]; exact why_lt4 e⟩,
    s', rfl, e3.trans g4, e2⟩
/-- `trap` in between -/
theorem trap_ready0 {s m h' l w} {why a : Nat} (F : Fine p X H0 s m) (u' : s.mode = .user) (hw : why < 2 ^ 64)
    (R : Runs prog (enter prog "trap" (some 0) (storeRegs p m.r m.h) (argL [.ptr p, .int why]) []) w (.done h' l)) (e : l 0 = .int a) :
    ∃ m', Trap.Step p m (.trap why) m' ∧ Ready' p X H0 m' ∧ m'.h = h' ∧ m'.c = a := by
  have nz := F.user.1 u'
  obtain ⟨S, K, I, Fl⟩ := F.inv
  have st : Trap.Step p m (.trap _) ⟨m.X, h', loadRegs p h', a⟩ := .trap nz hw R e
  obtain ⟨S', K1, q, I', _, hc, D, P, G⟩ := I.trap st
  have O : KOk S { K with frame := m.r } := ⟨I.ok.ready, I.ok.alive, I.ok.cur, I.ok.run, I.regs, I.ok.regs, I.ok.low, I.ok.idle, I.ok.share, I.ok.word, I.ok.up, I.ok.tag⟩
  have f17 : legal (m.r 17) = true := by rw [F.shows.r u' 17 (by decide)]; exact F.leg u'
  have Fl1 := Handled.flags D O hc f17 Fl
  refine ⟨_, st, ⟨(machine_confined F.reached).1, rfl, Entry.Reached.snoc F.reached st, ⟨S', _, I', fun q' l z => by rw [resumed_regs]; rw [resumed_ready] at z; exact Fl1 q' l z⟩, returns_low F.reached st, fun z => ?_⟩, rfl, rfl⟩
  have hq : q < 16 := by have := I'.ok.cur; have := mt I'.halted.2 z; rw [resumed_cur] at *; omega
  have lv := I'.ok.ready q hq (by rw [resumed_ready]; exact P.able hq)
  have gg := G q lv 17 (by decide)
  rw [I'.regq lv (by decide), if_pos (resumed_cur _ _)] at gg
  rw [gg]; exact Fl1 q hq (P.able hq)
theorem Talks.congr {p why : Nat} {h h1 : Heap Val} {r r1 r' : Nat → Nat} {o} (A : Alone p h ↔ Alone p h1) (e : ∀ i, i < 18 → r i = r1 i) (T : Talks p h why r o r') : ∃ r1', Talks p h1 why r1 o r1' ∧ ∀ i, i < 18 → r' i = r1' i := by
  have ⟨a, b⟩ := asked_congr (why := why) e
  have d : Dozes why r ↔ Dozes why r1 := by unfold Dozes; rw [e 0 (by decide), e 16 (by decide)]
  cases T with
  | quiet h n => exact ⟨r1, .quiet (b ▸ h) (fun g => n ⟨d.2 g.1, A.2 g.2⟩), e⟩
  | out h => exact ⟨r1, b ▸ .out (b ▸ h), e⟩
  | inp h hx => exact ⟨_, .inp (a.1 h) hx, fun i l => by unfold upd; split; rfl; exact e i l⟩
  | rest h n => exact ⟨r1, .rest (d.1 h) (A.1 n), e⟩
/-- **What a program reads is, for the machine, something that it computes**: the state in which its registers are `r'` is as good as before -/
theorem _root_.MIR.Calls.Paging.Process.Trap.Entry.Fine.heard {s m} {why : Nat} {o1 r'} (F : Fine p X H0 s m) (u' : s.mode = .user) (T : Talks p m.h why m.r o1 r') : Fine p X H0 { s with g := r' } { m with r := r' } := by
  have st := T.step (p := p) (F.user.1 u') F.reached.regs
  obtain ⟨S, K, I, Fl⟩ := F.inv
  obtain ⟨S', I', _⟩ := I.user st nofun
  refine ⟨F.tab, ⟨F.shows.X, F.shows.h, fun _ i hi => ?_, F.shows.c⟩, Entry.Reached.snoc F.reached st, ⟨S', K, I', Fl⟩, F.leg, F.idle, F.mode⟩
  have e := F.shows.r u' i hi
  show r' i = Cpu.reg { s with g := r' } i
  unfold Cpu.reg at e ⊢; dsimp only
  split
  · rfl
  · rename_i c; rw [if_neg c] at e; rw [T.reg (by omega)]; exact e
/-- the registers that are stored when `user` has returned -/
theorem load_stored (p r h) : ∀ i, i < 18 → loadRegs p (storeRegs p r h) i = r i := fun i hi => by
  unfold loadRegs num storeRegs; rw [arr_get hi]; exact Int.toNat_natCast _
/-- **What the compiled kernel does with the answer of `user`** leads to a state from which `user` can be called: a character is written or read, if the program asks for that, and then `trap` runs -/
theorem trap_ready {s m h' l w} {sb : Cpu} {a : Nat} {o1 r} (F : Fine p X H0 s m) (u' : s.mode = .user) (eh : sb.h = storeRegs p m.r m.h) (hw : sb.g 0 < 2 ^ 64) (T : Hears p sb o1 r)
    (R : Runs prog (again p sb r) w (.done h' l)) (e : l 0 = .int a) :
    ∃ r', Talks p m.h (sb.g 0) m.r o1 r' ∧ ∃ m', Trap.Step p { m with r := r' } (.trap (sb.g 0)) m' ∧ Ready' p X H0 m' ∧ m'.h = h' ∧ m'.c = a := by
  obtain ⟨r', T', er⟩ := Talks.congr (r1 := m.r) (h1 := m.h) (by rw [eh]; exact alone_store) (fun i hi => by rw [eh]; exact load_stored p m.r m.h i hi) T
  unfold again at R
  rw [eh, store_twice, store_congr er] at R
  exact ⟨r', T', trap_ready0 (F.heard u' T') u' hw R e⟩
/-- the start -/
theorem Begins.ready {s} (B : Begins u p X H0 pc m0 s) : Ready' p X H0 m0 ∧ m0.c ≠ 0 := by
  obtain ⟨S, K, I, Fl⟩ := boots_flags B.boots B.room
  obtain ⟨Rc, q, r, _, fr, V⟩ := boot_runs B.boots B.room
  obtain ⟨_, _, _, _, _, _, _, eX, er, _⟩ := B.boots.booted B.room
  have := B.room
  refine ⟨⟨eX, er, Rc, ⟨S, K, I, Fl⟩, fun _ => by rw [fr 16 (by decide)]; show pc < _; omega, fun _ => by rw [fr 17 (by decide)]; show legal 514 = true; decide⟩, by rw [r.2]; exact Nat.succ_ne_zero _⟩
theorem life_app {a b c : Mach} {as bs} (L : Life p a as b) (M : Life p b bs c) : Life p a (as ++ bs) c := by
  induction L with
  | nil => exact M
  | cons h _ ih => exact .cons h (ih M)
theorem Reached.life {a b : Mach} {as} (R : Reached p X H0 a) (L : Life p a as b) : Reached p X H0 b := let ⟨pc, s0, _, hp, B, L0⟩ := R; ⟨pc, s0, _, hp, B, life_app L0 L⟩
theorem life_c {a b : Mach} {as} (L : Life p a as b) (U : ByUser as) : b.c = a.c := by
  induction L with
  | nil => rfl
  | cons h _ ih =>
    refine (ih fun a h => U a (.tail _ h)).trans ?_
    cases h with
    | comp => rfl
    | write => unfold cpuWrite; split; rfl; split <;> rfl
    | trap => exact absurd rfl (U _ (.head _) _)
/-- it is a life of the machine of Trap.lean -/
theorem Rounds.life {s l o s'} (R : Rounds p X s l o s') (R0 : Reached p X H0 s) : ∃ as, Life p s as s' := by
  induction R with
  | nil => exact ⟨[], .nil⟩
  | snoc _ ok T st ih =>
    obtain ⟨as, L⟩ := ih
    obtain ⟨nz, ⟨bs, L', U⟩, _⟩ := ok
    have k := life_app L L'
    have R1 := Reached.life R0 k
    exact ⟨_, Trap.Life.snoc (Trap.Life.snoc k (T.step ((life_c L' U).symm ▸ nz) R1.regs)) st⟩
/-- whatever is reached is stable, or the code of `user` is on its way there -/
theorem Hist.leads {ph} (H : Hist u p X H0 pc m0 l o ph) : Lead u p (Stable u p X H0 pc m0 l o) ph := by
  induction H with
  | start B => exact call_leads B.tab B.called B.X B.ready.1 B.h B.c B.ready.2 .nil
  | @go l o ph o1 ph' _ g ih =>
    cases ih with
    | step m e n k =>
      have z : o1 = [] := by
        generalize eo : some ph' = q at g
        cases g with
        | _ => rfl
      subst z; rw [List.append_nil]; exact (List.append_nil l).symm ▸ k _ g
    | here Q =>
      cases ph with
      | done => cases g
      | code s0 s =>
        obtain ⟨C, S, md, O, m, as, F, L, U⟩ := Q
        show Lead u p (Stable u p X H0 pc m0 (l ++ []) (o ++ o1)) _
        rw [List.append_nil]
        generalize e : some _ = q at g
        cases g with
        | one m' => rw [md] at m'; cases m'
        | ret m' => rw [md] at m'; cases m'
        | lost => cases e
        | blind => cases e
        | unmapped => cases e
        | user us =>
          cases e
          have q := F.quiet us
          have nz : s0.g 4 ≠ 0 := by have := F.user.1 md; rwa [life_c L U] at this
          rw [List.append_nil]
          cases us with
          | event _ ok => exact (event_leads C S F md ok O L U nz).imp fun _ h => h.1
          | _ =>
            obtain ⟨m', b, F', st, n⟩ := q nofun
            have ⟨L', U'⟩ := life_snoc_user L U st n
            exact .here ⟨C, S, md, O, m', _, F', L', U'⟩
      | back s0 s =>
        obtain ⟨C, k, eX, O, s1, m, F, u1, ok⟩ := Q
        have eh : s.h = storeRegs p m.r m.h := ok.2.2.1
        have hw : s.g 0 < 4 := ok.2.2.2
        cases g with
        | next _ T R e z C' e1 e2 e3 =>
          obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F u1 eh (by omega : s.g 0 < 2 ^ 64) T R e
          exact call_leads F.tab C' (e1.trans eX) R' (e2.trans h1.symm) (e3.trans h2.symm) (h2 ▸ z) (.snoc O ok T' st)
        | stop _ T R e =>
          obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F u1 eh (by omega : s.g 0 < 2 ^ 64) T R (a := 0) e
          exact .here ⟨m', h2, h1, .snoc O ok T' st⟩
/-- **Nothing goes wrong**, whatever programs do, whenever they are interrupted, and wherever on its stack the kernel calls `user`: the code never faults, the kernel can always be entered, and
    whenever `user` returns, the compiled kernel finds what it relies on: the address where it goes on, rsp, rbx, rbp, r12 to r15, its stack, a clear direction flag, and its memory (`Kept`). -/
theorem user_never_fails {ph o1} (H : Hist u p X H0 pc m0 l o ph) : ¬ CStep u p ph o1 none := fun g => by
  cases H.leads with
  | step m _ n _ =>
    have z : o1 = [] := by
      generalize eo : (none : Option Phase) = q at g
      cases g with
      | _ => rfl
    subst z; exact n g
  | here Q =>
    generalize e : none = q at g
    cases ph with
    | done => cases g
    | code s0 s =>
      obtain ⟨C, S, md, O, m, as, F, L, U⟩ := Q
      cases g with
      | one m' => rw [md] at m'; cases m'
      | ret m' => rw [md] at m'; cases m'
      | lost m' => rw [md] at m'; cases m'
      | blind m' => rw [md] at m'; cases m'
      | user => cases e
      | unmapped _ n => exact n (F.sees md)
    | back s0 s =>
      obtain ⟨C, k, eX, O, s1, m, F, u1, ok⟩ := Q
      have eh : s.h = storeRegs p m.r m.h := ok.2.2.1
      have hw : s.g 0 < 2 ^ 64 := by have : s.g 0 < 4 := ok.2.2.2; omega
      -- with the registers that the program has when `trap` runs
      have key : ∀ {o1 r}, Hears p s o1 r → ∃ m', Reached p X H0 m' ∧ m'.c ≠ 0 ∧ again p s r = enter prog "trap" (some 0) (storeRegs p m'.r m'.h) (argL [.ptr p, .int (s.g 0)]) [] := fun T => by
        obtain ⟨r', T', er⟩ := Talks.congr (r1 := m.r) (h1 := m.h) (by rw [eh]; exact alone_store) (fun i hi => by rw [eh]; exact load_stored p m.r m.h i hi) T
        have F' := F.heard u1 T'
        exact ⟨_, F'.reached, F'.user.1 u1, by unfold again; rw [eh, store_twice, store_congr er]⟩
      cases g with
      | broken n => exact n k
      | endless T n =>
        obtain ⟨m', R, nz, e⟩ := key T
        exact n (e ▸ (trap_ends R nz hw).1)
      | fail T R h =>
        obtain ⟨m', R', nz, e⟩ := key T
        rw [e] at R
        have q := trap_safe R' nz hw R
        exact h.elim q.1 q.2
      | odd T R h =>
        obtain ⟨m', R', nz, e⟩ := key T
        rw [e] at R
        obtain ⟨S, K, I, _⟩ := R'.inv
        obtain ⟨a, _, _, e, _⟩ := (I.call nz hw R).2.2 _ _ rfl
        exact h a e
      | next => cases e
      | stop => cases e
/-- on the way, the state of the call stays the same -/
theorem Lead.same {Q : Phase → Prop} {s0 s} (L : Lead u p Q (.code s0 s)) : Lead u p (fun ph => Q ph ∧ ∃ s', ph = .code s0 s' ∨ ph = .back s0 s') (.code s0 s) := by
  generalize e : Phase.code s0 s = ph at L
  induction L generalizing s with
  | here q => exact .here ⟨q, s, .inl e.symm⟩
  | step m ex n k ih =>
    cases e
    refine .step m ex n fun ph' g => ?_
    have g' := g
    generalize eo : some ph' = q at g'
    cases g' with
    | one =>
      obtain ⟨s', _, rfl⟩ := Option.map_eq_some_iff.1 eo.symm
      exact ih _ g rfl
    | ret =>
      obtain ⟨s', _, rfl⟩ := Option.map_eq_some_iff.1 eo.symm
      cases k _ g with
      | here q => exact .here ⟨q, s', .inr rfl⟩
    | user => cases eo; exact ih _ g rfl
    | _ => cases eo
theorem Lead.some {Q : Phase → Prop} {ph} (L : Lead u p Q ph) : ∃ ph, Q ph := by
  induction L with
  | here q => exact ⟨_, q⟩
  | step _ e _ _ ih => obtain ⟨_, e⟩ := e; exact ih _ e
/-- **The code always comes to an end**: after finitely many steps, on every path, a program runs, or `user` has returned. -/
theorem user_ends {s0 s} (H : Hist u p X H0 pc m0 l o (.code s0 s)) :
    Lead u p (fun ph => (∃ s', ph = .code s0 s' ∧ s'.mode = .user) ∨ ∃ s', ph = .back s0 s') (.code s0 s) :=
  H.leads.same.imp fun ph ⟨Q, s', e⟩ => by
    rcases e with rfl | rfl
    · exact .inl ⟨s', rfl, Q.2.2.1⟩
    · exact .inr ⟨s', rfl⟩
/-- **An interrupt ends the call.**  A program runs and is interrupted by `e`, in whatever way.  Then `user` returns, with the right reason: 0 for `int 128` and nothing else, 1 for a device, 2 for the rest.
    The program's registers are stored in the kernel's structure, and otherwise the memory is as the program left it; the caller finds what it relies on. -/
theorem user_returns {s0 s e s1} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) :
    Lead u p (fun ph => ∃ s', ph = .back s0 s' ∧ s'.g 0 = e.why ∧ s'.h = storeRegs p s.reg s.h ∧ s'.X = s.X ∧ Kept u p s0 s') (.code s0 s1) := by
  have md := i.isUser
  cases H.leads with
  | step m' => rw [md] at m'; cases m'
  | here Q =>
    obtain ⟨C, S, _, O, m, as, F, L, U⟩ := Q
    cases i with
    | event _ ok =>
      by_cases nz : s0.g 4 = 0
      · -- nobody is called with 0
        exfalso
        have : ∀ {a b : Mach} {as}, Life p a as b → a.c = 0 → as = [] := fun L z => by
          cases L with
          | nil => rfl
          | cons h => cases h <;> exact absurd z ‹_›
        obtain rfl := this L nz
        cases L
        exact F.user.1 md nz
      · exact (event_leads (H0 := H0) (pc := pc) C S F md ok O L U nz).imp fun ph ⟨Q, s', e, a, b⟩ => by
          subst e; exact ⟨s', rfl, a, b, Q.2.2.1.trans F.eX.symm, Q.2.1⟩
/-- **What the caller sees is a history of the running system** of Trap.lean.  First, whenever `user` has been called: -/
theorem history {s0 s} (H : Hist u p X H0 pc m0 l o (.code s0 s)) : Rounds p X m0 l o (handed p X s0.h (s0.g 4)) := by
  obtain ⟨ph, Q, s', e⟩ := H.leads.same.some
  rcases e with rfl | rfl
  · exact Q.2.2.2.1
  · exact Q.2.2.2.1
/-- and whenever it has returned: then, in this round too, a program has done only what the processor lets it do, and its registers are stored -/
theorem history_back {s0 s} (H : Hist u p X H0 pc m0 l o (.back s0 s)) : Kept u p s0 s ∧ s.X = X ∧ Rounds p X m0 l o (handed p X s0.h (s0.g 4)) ∧ ∃ s1, Round.ok p X ⟨s0.h, s0.g 4, s.h, s.g 0⟩ s1 := by
  cases H.leads with
  | here Q => obtain ⟨_, k, eX, O, _, m, _, _, ok⟩ := Q; exact ⟨k, eX, O, m, ok⟩
/-- and at the end: no program can run any more -/
theorem history_done {h} (H : Hist u p X H0 pc m0 l o (.done h)) : ∃ m, m.c = 0 ∧ m.h = h ∧ Rounds p X m0 l o m := by
  cases H.leads with
  | here Q => exact Q
/-- **While a program runs, the machine is one of Trap.lean**, so all theorems there apply; and the kernel is mapped -/
theorem user_is_reached {s0 s} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (md : s.mode = .user) : Sees p s.X s.h s.cr3 ∧ ∃ m, Shows s m ∧ Reached p X H0 m := by
  cases H.leads with
  | step m' => rw [md] at m'; cases m'
  | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨F.sees md, m, F.shows, F.reached⟩
end

/-! ### All words of the kernel's structure fit into 64 bits -/
section
variable {p : Nat} {X : PMem} {H0 : Heap Val} {m : Mach}
/-- the words about the processes are small -/
theorem reached_marks (R : Reached p X H0 m) : ∃ S K, Inv p H0 m S K ∧ ∀ q, q < 16 → K.ready q < 2 ^ 61 :=
  let ⟨S, K, I, _⟩ := R.inv; ⟨S, K, I, fun q l => (I.ok.word q l).1⟩
theorem arr_fit {a n : Nat} {f : Nat → Nat} {h : Heap Val} {i : Nat} (hf : ∀ j, j < n → f j < 2 ^ 64) (l : a ≤ i) (r : a + n ≤ i → ∃ k : Nat, h (.ptr i) = some (.int k) ∧ k < 2 ^ 64) :
    ∃ k : Nat, arr a n (fun j => (f j : Int)) h (.ptr i) = some (.int k) ∧ k < 2 ^ 64 := by
  by_cases c : i < a + n
  · exact ⟨f (i - a), if_pos ⟨l, c⟩, hf _ (by omega)⟩
  · rw [arr_ne (by omega)]; exact r (by omega)
set_option maxRecDepth 20000 in
/-- **Every word of the kernel's structure is a number of 64 bits**, in every state of the running system -/
theorem reached_fits (R : Reached p X H0 m) : ∀ i, i < 131479 → ∃ n : Nat, m.h (.ptr (p + i)) = some (.int n) ∧ n < 2 ^ 64 := fun i l => by
  obtain ⟨S, K, I, le⟩ := reached_marks R
  obtain ⟨h1, ⟨h2, ⟨T, b, rfl, P⟩, rfl⟩, j⟩ := (sys_iff I.clear).1 I.sys
  have j : Join (kcells p b S K) H0 m.h := j
  have lt := P.lt
  obtain ⟨b', eb, hb, _⟩ := P
  have rt : ∀ q, q < 16 → S.root q < 2 ^ 64 := fun q l => by
    by_cases z : S.root q = 0
    · rw [z]; decide
    · have := root_le T (q := q) ⟨l, z⟩; omega
  have fb : ∀ i, i < 4 → b i < 2 ^ 64 := fun i l => by
    have := congrFun eb (.ptr (p + i))
    unfold mem at this
    rw [arr_get l, arr_get l] at this
    injection this with this; injection this with this
    have e : b i = b' i := Int.ofNat.inj this
    rw [e]; exact hb i l
  have key : ∃ n : Nat, kcells p b S K (.ptr (p + i)) = some (.int n) ∧ n < 2 ^ 64 := by
    rw [kcells_eq]; unfold ext
    refine arr_fit fb (by omega) fun h => arr_fit lt (by omega) fun h => arr_fit rt (by omega) fun h => arr_fit (fun q l => by have := T.win q l; omega) (by omega) fun h =>
      arr_fit (fun q l => by have := T.win q l; omega) (by omega) fun h => ?_
    by_cases c : i = 131124
    · subst c; exact ⟨K.cur, pt_same _ _ _, by have := I.ok.cur; omega⟩
    · rw [pt_ne _ _ (by omega)]
      exact arr_fit (fun q l => by have := le q l; omega) (by omega) fun h => arr_fit I.ok.frame (by omega) fun h => arr_fit I.ok.regs (by omega) fun h =>
        arr_fit (fun q l => Nat.lt_of_le_of_lt (I.ok.share.most l) (by decide)) (by omega) fun h => arr_fit (fun q l => (I.ok.tag q l).1) (by omega) fun h => by omega
  obtain ⟨n, e, hn⟩ := key
  exact ⟨n, (j.left (by rw [e]; nofun)).2.trans e, hn⟩
/-- so are the registers -/
theorem reached_regs (R : Reached p X H0 m) : ∀ i, i < 18 → m.r i < 2 ^ 64 := by obtain ⟨S, K, I, _⟩ := reached_marks R; exact I.regs
end

/-! ## Part 6. Examples -/
/-- a layout: the processor's stack, `KSP` above it, and then the caller's stack -/
def ulay0 : ULay where
  int := lay0
  all := { lay0 with top := KV + 2162688 + 65552, room := 131088, low := by decide, high := by decide, align := by decide, fits := by decide, below := by decide }
  kv := rfl
  ksp := KV + 2162688
  lo := KV + 2162688 + 16
  hi := KV + 2162688 + 65552
  main := (KV + 2097152, 4095)
  idle := (KV + 2101248, 639)
  wake := KV + 1576960 + 16 * 29
  int_in := by decide
  own_in := by decide
  ksp_in := by decide
  int_own := by decide
  int_ksp := by decide
  own_ksp := by decide
/-- a call is possible, from any memory and with any `c` -/
theorem called0 (X : PMem) (h : Heap Val) (c : Nat) : ∃ s, Called ulay0 s ∧ s.X = X ∧ s.h = h ∧ s.g 4 = c :=
  ⟨⟨X, h, fun i => if i = 7 then KV + 2162688 + 65536 else c, 0, 0, false, false, kcr3, fun _ => 0, .kern entry⟩,
    ⟨rfl, (by decide : (KV + 2162688 + 65536) % 8 = 0), (by decide : KV + 2162688 + 16 + 88 ≤ KV + 2162688 + 65536), (by decide : KV + 2162688 + 65536 + 8 ≤ KV + 2162688 + 65552), rfl⟩, rfl, rfl, rfl⟩
/-- **The start is possible**, for every image: the hypotheses of the theorems can be met -/
example (p : Nat) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ m s, Begins ulay0 p X2 (image p img) 4194304 m s :=
  have ⟨Im, h0, j⟩ := image_only (p := p) h
  have ⟨_, ⟨m, B⟩, _⟩ := boot_safe (X := X2) j Im (pc := 4194304) (by decide)
  have ⟨s, C, e1, e2, e3⟩ := called0 X2 m.h m.c
  ⟨m, s, tab2, by decide, B, C, e1, e2, e3⟩
/-- **Why the caller has a stack of its own**: the processor writes over the top of the stack that it takes at an interrupt, whatever is there.  In Entry.lean that stack is empty while a program runs;
    here the caller's registers wait. -/
example (y : Lay) (s : Cpu) (e : Event) (cs ss err : Nat) : (deliver y s e cs ss err).stk (y.top - 8) = ss := by
  have := y.fits; have := y.below
  unfold deliver
  cases h : e.vec with
  | mk v b => cases b <;> simp only [upd_at, Bool.false_eq_true, if_false, if_true] <;> repeat rw [if_neg (by omega)]
/-- **Why the direction flag has to be cleared**: a caller that finds it set doesn't find what it relies on -/
example (u : ULay) (p : Nat) (s0 s : Cpu) (h : s.df = true) : ¬ Kept u p s0 s := fun k => by rw [k.df] at h; cases h

#print axioms user_never_fails
#print axioms user_ends
#print axioms user_returns
#print axioms history
#print axioms history_back
#print axioms history_done
#print axioms user_is_reached
#print axioms reached_fits
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
