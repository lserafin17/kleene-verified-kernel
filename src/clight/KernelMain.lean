-- SPDX-License-Identifier: Apache-2.0
/-
  The kernel as one closed program, which runs for ever:

      static struct Kernel K;                     // zeros, and the image at its end
      int start(void) {
        uint64_t c = boot(&K, pc);
        while (c) {
          uint64_t w = user(&K, c);
          uint64_t k = console(&K, w);
          if (k < 256) putc(k); else if (k == 257) { uint64_t x = getc(); hear(&K, x); } else if (k == 258) rest();
          c = trap(&K, w);
        }
        return 0;
      }

  `boot`, `console`, `hear` and `trap` are the verified functions, translated from Core MIR.  `putc` and `getc` are external: the one writes a character, the other answers with one, or with any other number of 64 bits, and each call is an event.  `rest` is external too: it returns when a character has come in, and changes nothing; the kernel calls it when all programs sleep.  And so is `user`: it loads the registers from
  `K.frame` and CR3 from `c`, lets the program in user mode run, and comes back at the next interrupt, with the registers stored
  in `K.frame`.  What programs do meanwhile is up to a `World` (UserCall.lean).  All that is asked of it is `Lawful`: programs do
  what the model of the processor in `Trap.lean` lets them do.

  Main theorems: `kernel_behaves`, and `kernel_prints` about the console: at any time, the characters written so far are those that programs have asked for with system call 7, in this order; at most the last one is still due;
  and `kernel_talks` about both directions: each answer of `getc` has gone to the program that asked for it with system call 8, and to nobody else.
  `kernel_behaves`: whatever this Clight program does, it is the running system of `Trap.lean`: each time it hands
  over to `user`, the memory and CR3 are a state of that system, one round after the previous one, and in between the programs do what the world says.  It never does anything
  undefined, never panics, never gets lost in an endless loop, and returns only when no program can run any more.
-/
import TrapClight
import UserCall
import IOCall
open FailKAT
namespace MIR.Cl.KernelMain
open MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Cl.TrapC
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ intOfZ_injective)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib (list_norepet)
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST (ident cc_default)
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior state_behaves)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The program -/
def ptrT : type := .Tpointer (cT Kernel.ty) noattr
def usT : type := cI usize
/-- the type of `user` in CompCert's terms -/
def userSg : AST.signature := signature_of_type [ptrT, usT] usT cc_default
def userName : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string := cstr "user"
/-- `user` is declared, not defined -/
def userD : Clight.fundef := .External (.EF_external userName userSg) [ptrT, usT] usT cc_default
def putName : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string := cstr "putc"
def putSg : AST.signature := signature_of_type [usT] .Tvoid cc_default
/-- `putc` is declared too -/
def putD : Clight.fundef := .External (.EF_external putName putSg) [usT] .Tvoid cc_default
def getName : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string := cstr "getc"
def getSg : AST.signature := signature_of_type [] usT cc_default
/-- and so is `getc` -/
def getD : Clight.fundef := .External (.EF_external getName getSg) [] usT cc_default
def restName : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string := cstr "rest"
def restSg : AST.signature := signature_of_type [] .Tvoid cc_default
/-- and `rest` -/
def restD : Clight.fundef := .External (.EF_external restName restSg) [] .Tvoid cc_default
/-- the numbers of the start function, of the kernel's structure, of `user`, of `putc`, of `getc` and of `rest` are the first that the other functions leave free -/
def kid (fs : List function) (i : Nat) : ident := fid (startN fs + i)
/-- the temporaries `c`, `w`, `k` and `x` -/
def tc : ident := pos 0
def tw : ident := pos 1
def tk : ident := pos 2
def tx : ident := pos 3
def kAddr (fs : List function) : expr := .Eaddrof (.Evar (kid fs 1) (cT Kernel.ty)) ptrT
def callS (r : ident) (f : ident) (a b : expr) : statement := .Scall (some r) (.Evar f (.Tfunction [ptrT, usT] usT cc_default)) [a, b]
/-- `hear(&K, x);` -/
def hearS (fs : List function) : statement := .Scall none (.Evar (fid 42) (.Tfunction [ptrT, usT] .Tvoid cc_default)) [kAddr fs, .Etempvar tx usT]
/-- `if (k == 258) rest();` -/
def waitS (fs : List function) : statement :=
  .Sifthenelse (cmp (cop .Ceq) (.Etempvar tk usT) (lit false 258)) (.Scall none (.Evar (kid fs 5) (.Tfunction [] .Tvoid cc_default)) []) .Sskip
/-- `if (k == 257) { x = getc(); hear(&K, x); } else ...` -/
def readS (fs : List function) : statement :=
  .Sifthenelse (cmp (cop .Ceq) (.Etempvar tk usT) (lit false 257)) (.Ssequence (.Scall (some tx) (.Evar (kid fs 4) (.Tfunction [] usT cc_default)) []) (hearS fs)) (waitS fs)
/-- `if (k < 256) putc(k); else ...` -/
def writeS (fs : List function) : statement :=
  .Sifthenelse (cmp (cop .Clt) (.Etempvar tk usT) (lit false 256)) (.Scall none (.Evar (kid fs 3) (.Tfunction [usT] .Tvoid cc_default)) [.Etempvar tk usT]) (readS fs)
def trapS (fs : List function) : statement := callS tc (fid 37) (kAddr fs) (.Etempvar tw usT)
def restS (fs : List function) : statement := .Ssequence (callS tk (fid 41) (kAddr fs) (.Etempvar tw usT)) (.Ssequence (writeS fs) (trapS fs))
def loopS (fs : List function) : statement :=
  .Sloop (.Sifthenelse (.Etempvar tc usT) (.Ssequence (callS tw (kid fs 2) (kAddr fs) (.Etempvar tc usT)) (restS fs)) .Sbreak) .Sskip
def endS : statement := .Sreturn (some (.Econst_int (I 0) cC))
/-- `start` -/
def startK (fs : List function) (pc : Nat) : function :=
  { fn_return := cC, fn_callconv := cc_default, fn_params := [], fn_vars := [], fn_temps := [(tc, usT), (tw, usT), (tk, usT), (tx, usT)],
    fn_body := .Ssequence (callS tc (fid 40) (kAddr fs) (.Econst_long (L pc) usT)) (.Ssequence (loopS fs) endS) }
/-- the kernel's structure: zeros, and the image `img` at its end -/
def kernelV (img : Nat → Nat) : AST.globvar type :=
  { gvar_info := .Tarray usT (zOfInt 139671) noattr,
    gvar_init := .Init_space (zOfInt 1051832) :: (List.range 8192).map fun i => .Init_int64 (L (img i)),
    gvar_readonly := false, gvar_volatile := false }
/-- **the whole program** -/
def progK (fs : List function) (img : Nat → Nat) (pc : Nat) : Clight.program :=
  { prog_defs := (kid fs 0, .Gfun (.Internal (startK fs pc))) :: (kid fs 1, .Gvar (kernelV img)) :: (kid fs 2, .Gfun userD) :: (kid fs 3, .Gfun putD) :: (kid fs 4, .Gfun getD) :: (kid fs 5, .Gfun restD) :: defsE 0 fs,
    prog_public := [kid fs 0], prog_main := kid fs 0,
    prog_types := [], prog_comp_env := _, prog_comp_env_eq := rfl }

/-! ## What the programs in user mode do -/
def u64n (x : Integers.int64) : Nat := (intOfZ (Integers.Int64.unsigned x)).toNat
theorem u64n_L {n : Nat} (h : n < 2 ^ 64) : u64n (L n) = n := by unfold u64n; rw [uL]; omega
theorem word_lt (x : Integers.int64) : 0 ≤ intOfZ (Integers.Int64.unsigned x) ∧ intOfZ (Integers.Int64.unsigned x) < 2 ^ 64 := by
  have r1 : (-1 : Int) < intOfZ x.intval := x.intrange.1
  have r2 : intOfZ x.intval < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.two_power_nat 64) := x.intrange.2
  rw [two_pow] at r2
  have h : intOfZ (Integers.Int64.unsigned x) = intOfZ x.intval := rfl
  omega
theorem u64n_lt (x) : u64n x < 2 ^ 64 := by have := word_lt x; unfold u64n; omega
theorem L_u64n (x : Integers.int64) : L (u64n x) = x := by
  refine word_ext ((u_repr 64 _).trans ?_)
  have h : intOfZ (Integers.WordCore.unsigned x) = intOfZ (Integers.Int64.unsigned x) := rfl
  have := word_lt x
  rw [h]; unfold u64n; omega
/-- the kernel's memory in Core MIR, when it contains the words `w` and the image -/
def shown (img : Nat → Nat) (w : Nat → Integers.int64) : Heap Val := arr 0 131479 (fun i => u64n (w i)) (Trap.image 0 img)
/-- **the state of the machine that an event shows**: the kernel's words `w`, the registers among them, and `c` in CR3.  `X` is the memory outside of the kernel's frames -/
def machOf (X : X86.PMem) (img : Nat → Nat) (w : Nat → Integers.int64) (c : Integers.int64) : Trap.Mach :=
  ⟨X, shown img w, Trap.loadRegs 0 (shown img w), u64n c⟩
/-- the running program computes and writes, any number of times, until it is interrupted -/
def ByUser (as : List Trap.Act) : Prop := ∀ a ∈ as, ∀ why, a ≠ .trap why
/-- **The programs are bound by the processor**: from the state that the kernel hands over, they get to `s1` by steps of `Trap.lean`, and
    the registers are stored in the kernel's structure, as the machine code in `Entry.lean` does it. -/
def Lawful (X : X86.PMem) (img : Nat → Nat) (U : World) : Prop := ∀ w c r, u64n c ≠ 0 →
  ∃ as s1, Trap.Life 0 (machOf X img w c) as s1 ∧ ByUser as ∧
    ∀ i, i < 131479 → u64n ((U (wordsOf 131479 w) c r).1 i) = num (Trap.storeRegs 0 s1.r s1.h) i
/-- **the external functions**: `user`; `putc`, a call of which shows the character and changes nothing; `getc`, a call of which shows the answer, which may be anything; and `rest`, a call of which shows only that it was made -/
def outer (U : World) : ExternalCalls.ExternalCalls where
  external := {
    sem := fun nm sg ge vs m t v m' => (nm = userName ∧ sg = userSg) ∧ UserSem userName 131479 U ge vs m t v m' ∨ (nm = putName ∧ sg = putSg) ∧ IOSem putName putSg ge vs m t v m' ∨ (nm = getName ∧ sg = getSg) ∧ IOSem getName getSg ge vs m t v m' ∨
      (nm = restName ∧ sg = restSg) ∧ IOSem restName restSg ge vs m t v m'
    properties := fun nm sg => by
      have no : ∀ {P : Prop}, ¬ P → ∀ q : Prop, (P ∧ q) = False := fun h q => eq_false fun x => h x.1
      have yes : ∀ {P : Prop}, P → ∀ q : Prop, (P ∧ q) = q := fun h q => propext ⟨And.right, fun x => ⟨h, x⟩⟩
      by_cases h : nm = userName ∧ sg = userSg
      · have n : ¬ (nm = putName ∧ sg = putSg) := fun g => absurd (congrArg AST.signature.sig_res (h.2.symm.trans g.2)) (by decide)
        have n2 : ¬ (nm = getName ∧ sg = getSg) := fun g => absurd (congrArg AST.signature.sig_args (h.2.symm.trans g.2)) (by decide)
        have n3 : ¬ (nm = restName ∧ sg = restSg) := fun g => absurd (congrArg AST.signature.sig_args (h.2.symm.trans g.2)) (by decide)
        simp only [yes h, no n, no n2, no n3, or_false]
        exact user_ok userName 131479 U sg (by rw [h.2]; rfl)
      · by_cases g : nm = putName ∧ sg = putSg
        · have n2 : ¬ (nm = getName ∧ sg = getSg) := fun k => absurd (congrArg AST.signature.sig_res (g.2.symm.trans k.2)) (by decide)
          have n3 : ¬ (nm = restName ∧ sg = restSg) := fun k => absurd (congrArg AST.signature.sig_args (g.2.symm.trans k.2)) (by decide)
          simp only [no h, yes g, no n2, no n3, false_or, or_false]; rw [g.2]; exact io_ok putName putSg
        · by_cases k : nm = getName ∧ sg = getSg
          · have n3 : ¬ (nm = restName ∧ sg = restSg) := fun l => absurd (congrArg AST.signature.sig_res (k.2.symm.trans l.2)) (by decide)
            simp only [no h, no g, yes k, no n3, false_or, or_false]; rw [k.2]; exact io_ok getName getSg
          · by_cases l : nm = restName ∧ sg = restSg
            · simp only [no h, no g, no k, yes l, false_or]; rw [l.2]; exact io_ok restName restSg
            · simp only [no h, no g, no k, no l, or_false]
              constructor <;> intros <;> exact False.elim ‹_› }
  inlineAssembly := {
    sem := fun _ _ _ _ _ _ _ _ => False
    properties := fun _ _ => by constructor <;> intros <;> exact False.elim ‹_› }
/-- `s1` is a state in which the program is interrupted, and the registers are stored: then the words are those that the world `U` leaves when it is called with `w`, `c` and `r` -/
def Leaves (U : World) (w : Nat → Integers.int64) (c : Integers.int64) (r : eventval) (s1 : Trap.Mach) : Prop :=
  ∀ i, i < 131479 → u64n ((U (wordsOf 131479 w) c r).1 i) = num (Trap.storeRegs 0 s1.r s1.h) i
/-- **a history of the running system**, as the calls of `user` show it (for all events see `Told` below), and what is written and read in it: in each round the kernel hands over (`handover`), the programs do something, which is what the world `U` says,
    the kernel writes or reads a character, if the running program asks for that, or rests, if it asks to sleep and all others do (`Talks`), and then `trap` runs, with the reason that `U` gives -/
inductive Story (X : X86.PMem) (img : Nat → Nat) (U : World) : Trap.Mach → List event → List Trap.Io → Trap.Mach → Prop
  | nil (s) : Story X img U s [] [] s
  | cons {w c r as s1 o1 r1 s2 t o s'} : u64n c ≠ 0 → Trap.Life 0 (machOf X img w c) as s1 → ByUser as → Leaves U w c r s1 → Trap.Talks 0 s1.h (u64n (U (wordsOf 131479 w) c r).2) s1.r o1 r1 →
      Trap.Step 0 { s1 with r := r1 } (.trap (u64n (U (wordsOf 131479 w) c r).2)) s2 → Story X img U s2 t o s' → Story X img U (machOf X img w c) (handover userName 131479 w c r :: t) (o1 ++ o) s'
/-- the event of a character that is written; `r` is what CompCert has for the answer of a function that returns nothing -/
def putE (c : Nat) (r : eventval) : event := .Event_syscall putName [.EVlong (L c)] r
/-- the event of a call of `getc`; `r` is its answer -/
def getE (r : eventval) : event := .Event_syscall getName [] r
/-- the event of a call of `rest` -/
def restE (r : eventval) : event := .Event_syscall restName [] r
/-- the number that an answer means.  (CompCert also allows the address of a global variable as an answer; that counts as 0.) -/
def answ : eventval → Nat | .EVlong k => u64n k | _ => 0
/-- the events that go with `o`, of which there is at most one -/
inductive Shown : List Trap.Io → List event → Prop
  | none : Shown [] []
  | out {c r} : c < 256 → eventval_type r = .Tint → Shown [.out c] [putE c r]
  | inp {r} : eventval_type r = .Tlong → Shown [.inp (answ r)] [getE r]
  | rest {r} : eventval_type r = .Tint → Shown [.rest] [restE r]
/-- **a history with all events**: in each round the kernel hands over, the programs do something, the kernel writes the character that the running program asks for, or gives it the answer of `getc`, if it asks for one of these, or calls `rest`, if all sleep, and then `trap` runs -/
inductive Told (X : X86.PMem) (img : Nat → Nat) (U : World) : Trap.Mach → List event → Trap.Mach → Prop
  | nil (s) : Told X img U s [] s
  | cons {w c r as s1 o1 r1 s2 ps t s'} : u64n c ≠ 0 → Trap.Life 0 (machOf X img w c) as s1 → ByUser as → Leaves U w c r s1 → Trap.Talks 0 s1.h (u64n (U (wordsOf 131479 w) c r).2) s1.r o1 r1 →
      Trap.Step 0 { s1 with r := r1 } (.trap (u64n (U (wordsOf 131479 w) c r).2)) s2 → Shown o1 ps → Told X img U s2 t s' → Told X img U (machOf X img w c) (handover userName 131479 w c r :: (ps ++ t)) s'
/-- **what can be seen at some moment**: such a history, or one after which programs have run and one of them has asked for something, the character `e` to be written or an answer, such as `e`, that is still due -/
inductive Sofar (X : X86.PMem) (img : Nat → Nat) (U : World) (s0 : Trap.Mach) : List event → Prop
  | told {t s} : Told X img U s0 t s → Sofar X img U s0 t
  | due {t w c r as s1 e r1 s2} : Told X img U s0 t (machOf X img w c) → u64n c ≠ 0 → Trap.Life 0 (machOf X img w c) as s1 → ByUser as → Leaves U w c r s1 → Trap.Talks 0 s1.h (u64n (U (wordsOf 131479 w) c r).2) s1.r [e] r1 →
      Trap.Step 0 { s1 with r := r1 } (.trap (u64n (U (wordsOf 131479 w) c r).2)) s2 → Sofar X img U s0 (t ++ [handover userName 131479 w c r])
/-- the calls of `user` among some events -/
def isCall : event → Bool | .Event_syscall nm _ _ => decide (nm = userName) | _ => false
def calls (t : List event) : List event := t.filter isCall
/-- what they write and read -/
def ioOf : event → Option Trap.Io
  | .Event_syscall nm [.EVlong c] _ => if nm = putName then some (.out (u64n c)) else none
  | .Event_syscall nm [] r => if nm = getName then some (.inp (answ r)) else if nm = restName then some .rest else none
  | _ => none
def ios (t : List event) : List Trap.Io := t.filterMap ioOf
/-- the characters that they write -/
def chars (t : List event) : List Nat := Trap.outs (ios t)

/-! ## The program's names -/
section
variable {fs : List function} {img : Nat → Nat} {pc : Nat}
theorem kid_ne {i j : Nat} (h : i ≠ j) : kid fs i ≠ kid fs j := fun e => by have := pos_inj e; omega
theorem kid_new {i x} (h : x ∈ (defsE 0 fs).map Prod.fst) : x ≠ kid fs i := fun e => by
  obtain ⟨j, a, b⟩ := defs_lt h; have := pos_inj (b.symm.trans e); omega
theorem k_norep : list_norepet ((progK fs img pc).prog_defs.map Prod.fst) := by
  refine .cons _ (fun h => ?_) (.cons _ (fun h => ?_) (.cons _ (fun h => ?_) (.cons _ (fun h => ?_) (.cons _ (fun h => ?_) (.cons _ (fun h => kid_new (i := 5) h rfl) defs_norep)))))
  · rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 0) (j := 1) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 0) (j := 2) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 0) (j := 3) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 0) (j := 4) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 0) (j := 5) (by decide) h
    · exact kid_new (i := 0) h rfl
  · rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 1) (j := 2) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 1) (j := 3) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 1) (j := 4) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 1) (j := 5) (by decide) h
    · exact kid_new (i := 1) h rfl
  · rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 2) (j := 3) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 2) (j := 4) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 2) (j := 5) (by decide) h
    · exact kid_new (i := 2) h rfl
  · rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 3) (j := 4) (by decide) h
    rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 3) (j := 5) (by decide) h
    · exact kid_new (i := 3) h rfl
  · rcases List.mem_cons.1 h with h | h
    · exact kid_ne (i := 4) (j := 5) (by decide) h
    · exact kid_new (i := 4) h rfl
theorem k_find {id d} (h : (id, d) ∈ (progK fs img pc).prog_defs) :
    ∃ b, Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv id = some b ∧
      Globalenvs.Genv.find_def (globalenv (progK fs img pc)).genv_genv b = some d := by
  have := AST.prog_defmap_norepet _ _ (program_of_program (progK fs img pc)) _ _ k_norep h
  exact (Globalenvs.Genv.find_def_symbol _ _ (program_of_program (progK fs img pc)) _ _).1 this
theorem k_linked (c : compile halt progT = some fs) : Linked halt (globalenv (progK fs img pc)) progT := by
  intro g sg h
  obtain ⟨j, G, a, b, rfl⟩ := sigsFrom_get h
  obtain ⟨cf, k1, k2⟩ := fnsE_get c a
  obtain ⟨bk, q1, q2⟩ := k_find (img := img) (pc := pc) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (defs_mem (i := 0) k1)))))))
  exact ⟨bk, cf, G, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2, b, rfl, rfl, k2⟩
/-- `boot`, `console`, `hear` and `trap` in the program -/
theorem k_fn (c : compile halt progT = some fs) {g : String} {F : TFn} {n : Nat} {R : type} (a : progT[n]? = some (g, F)) (l : progT.erase.lookup g = some F.fn)
    (p : F.params = [.ptr Kernel.ty, .int usize]) (r : cT F.ret = R) (nh : hidT F.ret = []) :
    ∃ cf bk, IsFn halt progT g F cf ∧ Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv (fid n) = some bk ∧
      Globalenvs.Genv.find_funct_ptr (globalenv (progK fs img pc)).genv_genv bk = some (.Internal cf) ∧ type_of_fundef (.Internal cf) = .Tfunction [ptrT, usT] R cc_default := by
  obtain ⟨cf, k1, k2⟩ := fnsE_get c a
  obtain ⟨bk, q1, q2⟩ := k_find (img := img) (pc := pc) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (defs_mem (i := 0) k1)))))))
  rw [Nat.zero_add] at q1
  refine ⟨cf, bk, ⟨l, k2⟩, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2, ?_⟩
  have Y := facts k2
  show type_of_function cf = _
  unfold type_of_function; rw [Y.params, hid_types, Y.ret, Y.cc, p, ← r, nh]; rfl
end

/-! ## The memory -/
abbrev o0 : Z := Integers.Ptrofs.unsigned Integers.Ptrofs.zero
theorem o0_val : intOfZ o0 = 0 := by decide
theorem place {a : Nat} (h : a < 139671) : Integers.Ptrofs.unsigned (eofs .bool Integers.Ptrofs.zero (8 * a)) = at8 o0 a := by
  refine intOfZ_injective ?_
  have := lo_eofs (T := .bool) (n := 1117368) (i := 8 * a) (by decide) (by omega)
  unfold lo at this; rw [this, at8_val, o0_val]
  show ((1 : Nat) : Int) * ((8 * a : Nat) : Int) = _; omega
section
variable {b : block} {h : Heap Val} {m : mem}
/-- all words can be written -/
def Free (m : mem) (b : block) : Prop := ∀ a, a < 139671 → Mem.valid_access m .Mint64 b (at8 o0 a) Writable
theorem MR_of (V : Free m b) (W : ∀ a v, h (.ptr a) = some v → a < 139671 ∧ ∃ w, v = .int (u64n w) ∧ Mem.load .Mint64 m b (at8 o0 a) = some (.Vlong w)) :
    MR (sMap b Kernel.ty) h m := fun a v e => by
  obtain ⟨l, w, rfl, L⟩ := W a v e
  refine ⟨b, _, _, kmap_get l, rfl, by rw [place l]; exact V a l, fun _ => ⟨.Vlong w, ?_, (in_u64 _).2 ?_, ?_⟩⟩
  · show Mem.load _ m b (Integers.Ptrofs.unsigned _) = _; rw [place l]; exact L
  · have := u64n_lt w; omega
  · show _ = val.Vlong (Cl.L (u64n w)); rw [L_u64n]
theorem MR_to (M : MR (sMap b Kernel.ty) h m) {a : Nat} {n : Nat} (e : h (.ptr a) = some (.int n)) :
    a < 139671 ∧ Mem.valid_access m .Mint64 b (at8 o0 a) Writable ∧ n < 2 ^ 64 ∧ Mem.load .Mint64 m b (at8 o0 a) = some (.Vlong (L n)) := by
  obtain ⟨b', o, T, k, _, va, V⟩ := M a _ e
  have l := kmap_some k
  rw [kmap_get l] at k; cases k
  obtain ⟨cv, L, V⟩ := V nofun
  rw [place l] at va
  have L : Mem.load _ m b (Integers.Ptrofs.unsigned _) = _ := L
  rw [place l] at L
  have i := (in_u64 _).1 V.1
  exact ⟨l, va, by omega, by rw [show CompCert4Lean.Common.Values.val.Vlong (Cl.L n) = cv from V.2.symm]; exact L⟩
end

/-! ### The memory at the start -/
section
variable {b : block} {m : mem}
theorem ints_load {F V : Type} {ge : Globalenvs.Genv.t F V} : ∀ (l : List Integers.int64) (p : Z), Globalenvs.Genv.load_store_init_data ge m b p (l.map .Init_int64) →
    ∀ i v, l[i]? = some v → Mem.load .Mint64 m b (at8 p i) = some (.Vlong v)
  | [], _, _, i, v, h => by simp at h
  | x :: l, p, H, i, v, h => by
    obtain ⟨H1, H2⟩ := H
    cases i with
    | zero =>
      have h : x = v := by simpa using h
      subst h
      rwa [show at8 p 0 = p from intOfZ_injective (by rw [at8_val]; omega)]
    | succ i =>
      have := ints_load l _ H2 i v (by simpa using h)
      have this : Mem.load .Mint64 m b (at8 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add p (zOfInt 8)) i) = _ := this
      rwa [show at8 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add p (zOfInt 8)) i = at8 p (i + 1) from intOfZ_injective (by rw [at8_val, at8_val, zadd, iz]; omega)] at this
theorem ints_size : ∀ (l : List Integers.int64), intOfZ (AST.init_data_list_size (l.map .Init_int64)) = 8 * (l.length : Int)
  | [] => rfl
  | x :: l => by
    refine (zadd _ _).trans ?_
    rw [ints_size l]; show (8 : Int) + _ = _; rw [List.length_cons]; omega
theorem ints_aligned : ∀ (l : List Integers.int64) (p : Z), 8 ∣ intOfZ p → Globalenvs.Genv.init_data_list_aligned p (l.map .Init_int64)
  | [], _, _ => trivial
  | x :: l, p, h => by
    refine ⟨?_, ints_aligned l _ ?_⟩
    · obtain ⟨k, e⟩ := h
      exact ⟨zOfInt k, intOfZ_injective (e.trans (((zmul _ _).trans (by rw [iz]; rfl)).symm))⟩
    · exact (zadd p (zOfInt 8)).symm ▸ Int.dvd_add h ⟨1, rfl⟩
/-- the words of the image -/
def imgL (img : Nat → Nat) : List Integers.int64 := (List.range 8192).map fun i => L (img i)
theorem imgL_len (img) : (imgL img).length = 8192 := by unfold imgL; rw [List.length_map, List.length_range]
theorem imgL_get (img) {i : Nat} (h : i < 8192) : (imgL img)[i]? = some (L (img i)) := by unfold imgL; rw [List.getElem?_map, List.getElem?_range h]; rfl
theorem kernelV_init (img) : (kernelV img).gvar_init = .Init_space (zOfInt 1051832) :: (imgL img).map .Init_int64 := by
  unfold imgL kernelV; rw [List.map_map]; rfl
theorem zeros_ints {F V : Type} {ge : Globalenvs.Genv.t F V} {p n : Z} {l : List Integers.int64} (h : Globalenvs.Genv.load_store_init_data ge m b p (.Init_space n :: l.map .Init_int64)) :
    Globalenvs.Genv.read_as_zero m b p n ∧ ∀ i v, l[i]? = some v → Mem.load .Mint64 m b (at8 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add p (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.max n (zOfInt 0))) i) = some (.Vlong v) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, fun i v e => ints_load l _ h2 i v e⟩
theorem size_cons (x : AST.init_data) (l) : intOfZ (AST.init_data_list_size (x :: l)) = intOfZ (AST.init_data_size x) + intOfZ (AST.init_data_list_size l) := zadd _ _
theorem space : AST.init_data_size (.Init_space (zOfInt 1051832)) = zOfInt 1051832 := by decide
theorem kernel_aligned (l : List Integers.int64) : Globalenvs.Genv.init_data_list_aligned (zOfInt 0) (.Init_space (zOfInt 1051832) :: l.map .Init_int64) := by
  refine ⟨⟨zOfInt 0, by decide⟩, ints_aligned l _ ?_⟩
  rw [space]; decide
/-- the memory before `boot`, in Core MIR -/
def start0 (img : Nat → Nat) : Heap Val := arr 0 131479 (fun _ => 0) (Trap.image 0 img)
theorem start0_join (img) : FailKAT.Join (Trap.zeros 0) (Trap.image 0 img) (start0 img) := fun x => by
  cases x with
  | ptr a =>
    by_cases c : a < 131479
    · refine Or.inr ⟨Trap.image_ne (by omega), ?_⟩
      unfold start0 Trap.zeros arr; simp only [Nat.zero_le, Nat.zero_add, c, true_and, if_true]
    · exact .inl ⟨arr_ne (by omega), arr_ne (by omega)⟩
  | _ => exact .inl ⟨rfl, rfl⟩
end
section
variable {fs : List function} {img : Nat → Nat} {pc : Nat} {b : block} {m0 : mem}
theorem start0_MR (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hm : Globalenvs.Genv.init_mem (program_of_program (progK fs img pc)) = some m0)
    (hd : Globalenvs.Genv.find_def (globalenv (progK fs img pc)).genv_genv b = some (.Gvar (kernelV img))) : MR (sMap b Kernel.ty) (start0 img) m0 := by
  obtain ⟨C1, _, C3, _⟩ := Globalenvs.Genv.init_mem_characterization_gen _ _ _ _ hm b _ hd
  have C3 := C3 rfl
  have C3 : Globalenvs.Genv.load_store_init_data _ m0 b (zOfInt 0) (kernelV img).gvar_init := C3
  rw [kernelV_init] at C3
  obtain ⟨Z0, IM⟩ := zeros_ints C3
  have sz : intOfZ (AST.init_data_list_size (kernelV img).gvar_init) = 1117368 := by
    rw [kernelV_init]
    rw [size_cons, ints_size, space, iz, imgL_len]; omega
  have al : ∀ a : Nat, CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.divide (Memdata.align_chunk .Mint64) (at8 o0 a) := fun a =>
    ⟨zOfInt a, intOfZ_injective (by rw [at8_val, o0_val, zmul, iz]; show (0 : Int) + 8 * (a : Int) = 8 * (a : Int); omega)⟩
  refine MR_of (fun a l => ⟨fun i hi => C1 i ⟨?_, ?_⟩, al a⟩) fun a v e => ?_
  · have h1 : intOfZ (at8 o0 a) ≤ intOfZ i := hi.1
    rw [at8_val, o0_val] at h1; show (0 : Int) ≤ intOfZ i; omega
  · have h2 : intOfZ i < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o0 a) (zOfInt 8)) := hi.2
    rw [zadd, at8_val, o0_val, iz] at h2; show intOfZ i < intOfZ (AST.init_data_list_size (kernelV img).gvar_init); rw [sz]; omega
  · by_cases c : a < 131479
    · have e : some (Val.int 0) = some v := by rw [← e]; unfold start0 arr; simp only [Nat.zero_le, Nat.zero_add, c, true_and, if_true]
      cases e
      refine ⟨by omega, L 0, rfl, ?_⟩
      refine (Z0 .Mint64 (at8 o0 a) ?_ ?_ (al a)).trans rfl
      · show (0 : Int) ≤ intOfZ _; rw [at8_val, o0_val]; omega
      · show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o0 a) (zOfInt 8)) ≤ intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (zOfInt 0) (zOfInt 1051832))
        rw [zadd, zadd, at8_val, o0_val, iz, iz, iz]; omega
    · have e : Trap.image 0 img (.ptr a) = some v := by rw [← e]; exact (arr_ne (by omega)).symm
      by_cases d : a < 139671
      · have e2 := arr_get (a := 0 + 131479) (n := 8192) (k := a - 131479) (f := fun i => (img i : Int)) (h := hempty) (by omega)
        rw [show 0 + 131479 + (a - 131479) = a by omega] at e2
        cases e2.symm.trans e
        have lt := hi (a - 131479) (by omega)
        refine ⟨d, L (img (a - 131479)), by rw [u64n_L lt], ?_⟩
        have := IM (a - 131479) (L (img (a - 131479))) (imgL_get img (by omega))
        rwa [show at8 _ (a - 131479) = at8 o0 a from intOfZ_injective (by
          rw [at8_val, at8_val, o0_val]
          refine (congrArg (· + 8 * ((a - 131479 : Nat) : Int)) (show intOfZ _ = 1051832 from ?_)).trans (by omega)
          decide)] at this
      · rw [show Trap.image 0 img (.ptr a) = none from arr_ne (by omega)] at e; cases e

/-! ### The memory of a reached state consists of words and the image -/
variable {X : X86.PMem} {s : Trap.Mach} {m : mem}
theorem arr_int {a n : Nat} {f : Nat → Nat} {h : Heap Val} {i : Nat} (l : a ≤ i) (r : a + n ≤ i → ∃ k : Nat, h (.ptr i) = some (.int k)) :
    ∃ k : Nat, arr a n (fun j => (f j : Int)) h (.ptr i) = some (.int k) := by
  by_cases c : i < a + n
  · exact ⟨f (i - a), if_pos ⟨l, c⟩⟩
  · rw [arr_ne (by omega)]; exact r (by omega)
theorem kernel_cell (b : Nat → Nat) (S : St) (K : Trap.Kt) {i : Nat} (l : i < 131479) : ∃ n : Nat, Trap.kcells 0 b S K (.ptr i) = some (.int n) := by
  rw [Trap.kcells_eq]; unfold Trap.ext
  refine arr_int (by omega) fun h => arr_int (by omega) fun h => arr_int (by omega) fun h => arr_int (by omega) fun h => arr_int (by omega) fun h => ?_
  by_cases c : i = 0 + 131124
  · subst c; exact ⟨K.cur, pt_same _ _ _⟩
  · rw [pt_ne _ _ c]
    exact arr_int (by omega) fun h => arr_int (by omega) fun h => arr_int (by omega) fun h => arr_int (by omega) fun h => arr_int (by omega) fun h => by omega
theorem reached_cells (R : Trap.Reached 0 X (Trap.image 0 img) s) : s.X = X ∧ (∀ i, i < 131479 → ∃ n : Nat, s.h (.ptr i) = some (.int n)) ∧
    ∀ x, (∀ i, i < 131479 → x ≠ .ptr i) → s.h x = Trap.image 0 img x := by
  obtain ⟨S, K, I, e⟩ := R.inv
  obtain ⟨h1, ⟨_, ⟨_, b, rfl, _⟩, rfl⟩, j⟩ := (Trap.sys_iff I.clear).1 I.sys
  have j : FailKAT.Join (Trap.kcells 0 b S K) (Trap.image 0 img) s.h := j
  refine ⟨e, fun i l => ?_, fun x n => ?_⟩
  · obtain ⟨n, c⟩ := kernel_cell b S K l
    rcases j (.ptr i) with ⟨a, _⟩ | ⟨_, a⟩
    · rw [c] at a; cases a
    · exact ⟨n, a.trans c⟩
  · rcases j x with ⟨_, j⟩ | ⟨h, j⟩
    · exact j
    · rw [j, h]
      cases x with
      | ptr a =>
        have : ¬ a < 131479 := fun l => n a l rfl
        rw [Trap.kcells_eq, arr_ne (by omega), arr_ne (by omega), arr_ne (by omega), arr_ne (by omega), arr_ne (by omega), Trap.ext_ne (.inr (by omega))]; rfl
      | _ => rfl
/-- a state of the running system that is in the memory is one that an event can show -/
theorem reached_shown (R : Trap.Reached 0 X (Trap.image 0 img) s) (hc : s.c < 2 ^ 64) (hr : s.r = Trap.loadRegs 0 s.h) (M : MR (sMap b Kernel.ty) s.h m) :
    ∃ w, s = machOf X img w (L s.c) ∧ Words m b o0 131479 w := by
  obtain ⟨eX, c1, c2⟩ := reached_cells R
  have c1' : ∀ i, i < 131479 → s.h (.ptr i) = some (.int (num s.h i : Nat)) := fun i l => by
    obtain ⟨n, e⟩ := c1 i l; unfold num; rw [e]; rfl
  refine ⟨fun i => L (num s.h i), ?_, fun i l => ?_⟩
  · have eh : s.h = shown img fun i => L (num s.h i) := funext fun x => by
      cases x with
      | ptr a =>
        by_cases l : a < 131479
        · rw [c1' a l]
          have lt := (MR_to M (c1' a l)).2.2.1
          unfold shown arr; dsimp only
          rw [if_pos (by omega), Nat.sub_zero, u64n_L lt]
        · rw [c2 _ fun i li e => l (by injection e with e; omega)]; exact (arr_ne (by omega)).symm
      | _ => exact c2 _ fun _ _ => nofun
    obtain ⟨X', h, r, c⟩ := s
    dsimp only at eX eh hr hc ⊢
    unfold machOf
    rw [← eh, u64n_L hc, eX, hr]
  · obtain ⟨_, a, _, d⟩ := MR_to M (c1' i l); exact ⟨d, a⟩
end

/-! ## One round -/
theorem life_app {p s as s1 bs s2} (h : Trap.Life p s as s1) (g : Trap.Life p s1 bs s2) : Trap.Life p s (as ++ bs) s2 := by
  induction h with
  | nil => exact g
  | cons m _ ih => exact .cons m (ih g)
theorem reached_life {p X H0 s as s1} (R : Trap.Reached p X H0 s) (l : Trap.Life p s as s1) : Trap.Reached p X H0 s1 := by
  obtain ⟨pc, s0, bs, h, B, l0⟩ := R; exact ⟨pc, s0, _, h, B, life_app l0 l⟩
/-- a program doesn't change CR3 -/
theorem user_cr3 {p s as s1} (l : Trap.Life p s as s1) (u : ByUser as) : s1.c = s.c := by
  induction l with
  | nil => rfl
  | @cons s a s' as s'' m _ ih =>
    refine (ih fun a h => u a (.tail _ h)).trans ?_
    cases m with
    | comp => rfl
    | write => unfold Trap.cpuWrite; split; rfl; split <;> rfl
    | trap => exact absurd rfl (u _ (.head _) _)
section
variable {X : X86.PMem} {img : Nat → Nat} {U : World} {b : block} {m : mem} {w : Nat → Integers.int64} {c : Integers.int64}
/-- **What `user` does to the memory** is what programs can do -/
theorem user_round (law : Lawful X img U) (nz : u64n c ≠ 0) (R : Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c)) (M : MR (sMap b Kernel.ty) (shown img w) m)
    (W : Words m b o0 131479 w) (r : eventval) : ∃ m' as s1, puts b o0 (U (wordsOf 131479 w) c r).1 131479 m = some m' ∧ Trap.Life 0 (machOf X img w c) as s1 ∧ ByUser as ∧
      Leaves U w c r s1 ∧ MR (sMap b Kernel.ty) (Trap.storeRegs 0 s1.r s1.h) m' := by
  obtain ⟨as, s1, l, u, e⟩ := law w c r nz
  obtain ⟨m', p⟩ := puts_some (w := (U (wordsOf 131479 w) c r).1) fun i l => (W i l).2
  obtain ⟨_, c1, c2⟩ := reached_cells (reached_life R l)
  refine ⟨m', as, s1, p, l, u, e, fun a v h => ?_⟩
  by_cases la : a < 131479
  · -- a word that programs may have changed
    have : ∃ n : Nat, v = .int n := by
      unfold Trap.storeRegs arr at h; dsimp only at h
      split at h
      · cases h; exact ⟨_, rfl⟩
      · obtain ⟨n, e⟩ := c1 a la; rw [e] at h; cases h; exact ⟨n, rfl⟩
    obtain ⟨n, rfl⟩ := this
    have en := e a la
    unfold num at en; rw [h] at en
    have en : u64n ((U (wordsOf 131479 w) c r).1 a) = n := en
    refine ⟨b, _, _, kmap_get (by omega), rfl, by rw [place (by omega)]; exact puts_access p (W a la).2, fun _ => ⟨.Vlong ((U (wordsOf 131479 w) c r).1 a), ?_, (in_u64 _).2 ?_, ?_⟩⟩
    · show Mem.load _ m' b (Integers.Ptrofs.unsigned _) = _; rw [place (by omega)]; exact puts_get p a la
    · have := u64n_lt ((U (wordsOf 131479 w) c r).1 a); omega
    · show _ = val.Vlong (Cl.L n); rw [← en, L_u64n]
  · -- the image, or nothing
    have h : Trap.image 0 img (.ptr a) = some v := by
      rw [← h, Trap.storeRegs, arr_ne (by omega)]; exact (c2 _ fun i li e => la (by injection e with e; omega)).symm
    obtain ⟨b', o, T, k, sc, va, V⟩ := M a v ((arr_ne (by omega)).trans h)
    have l := kmap_some k
    rw [kmap_get l] at k; cases k
    refine ⟨b, _, _, kmap_get l, rfl, puts_access p va, fun nu => ?_⟩
    obtain ⟨cv, L, V⟩ := V nu
    refine ⟨cv, ?_, V⟩
    have L : Mem.load _ m b (Integers.Ptrofs.unsigned _) = _ := L
    show Mem.load _ m' b (Integers.Ptrofs.unsigned _) = _
    rw [puts_other p (.inr (.inr ?_))]
    · exact L
    · rw [place l, at8_val]; omega
end

/-! ## The Clight program, step by step -/
section
variable {fs : List function} {img : Nat → Nat} {pc : Nat} {X : X86.PMem} {U : World} {b : block}
/-- where the program is when it is about to test `c` -/
def headS (fs : List function) (pc : Nat) (le : temp_env) (m : mem) : state := .State (startK fs pc) (loopS fs) (.Kseq endS .Kstop) empty_env le m
/-- the program is at the head of its loop, and the machine is in the state `s` -/
def Head (fs : List function) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (b : block) (s : Trap.Mach) (S : state) : Prop :=
  ∃ le m, S = headS fs pc le m ∧ PTree.get tc le = some (.Vlong (L s.c)) ∧ s.c < 2 ^ 64 ∧ s.r = Trap.loadRegs 0 s.h ∧ MR (sMap b Kernel.ty) s.h m ∧ Trap.Reached 0 X (Trap.image 0 img) s
/-- a call of one of the three functions -/
theorem call_step {xi : ExternalCalls.ExternalCalls} {r f : ident} {bf : block} {fd : Clight.fundef} {e2 : expr} {n : Nat} {k : cont} {le : temp_env} {m : mem}
    (hb : Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv (kid fs 1) = some b)
    (h1 : Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv f = some bf) (h2 : Globalenvs.Genv.find_funct_ptr (globalenv (progK fs img pc)).genv_genv bf = some fd)
    (ty : type_of_fundef fd = .Tfunction [ptrT, usT] usT cc_default) (hn : n < 2 ^ 64) (E : eval_expr (globalenv (progK fs img pc)) empty_env le m e2 (.Vlong (L n))) (t2 : typeof e2 = usT) :
    step2 xi (globalenv (progK fs img pc)) (.State (startK fs pc) (callS r f (kAddr fs) e2) k empty_env le m) E0
      (.Callstate fd [.Vptr b Integers.Ptrofs.zero, .Vlong (L n)] (.Kcall (some r) (startK fs pc) empty_env le k) m) := by
  refine .step_call _ _ _ _ _ _ _ _ [ptrT, usT] usT cc_default (.Vptr bf Integers.Ptrofs.zero) _ fd rfl ?_ ?_ ?_ ty
  · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) h1) (.deref_loc_reference rfl)
  · refine .cons _ _ _ _ _ _ _ (.eval_Eaddrof _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) hb)) rfl (.cons _ _ _ _ _ _ _ E ?_ .nil)
    rw [t2]; exact cast_id (t := usize) m rfl ((in_u64 _).2 (by omega))
  · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans h2
theorem test_c {n : Nat} (h : n < 2 ^ 64) (m : mem) : Cop.bool_val (.Vlong (L n)) usT m = some (decide (n ≠ 0)) := by
  show some (!(decide ((L n).intval = Integers.Int64.zero.intval))) = _
  have e : intOfZ (L n).intval = (n : Int) := (uL n).trans (by omega)
  have z : intOfZ Integers.Int64.zero.intval = 0 := by decide
  by_cases c : n = 0
  · subst c; rfl
  · rw [decide_eq_false (fun q => c (by rw [q, z] at e; omega)), decide_eq_true c]; rfl
theorem test_k (n : Nat) (m : mem) : Cop.bool_val (.Vint (I (bi (cmpZ .Clt (n : Int) 256)))) cC m = some (decide (n < 256)) := by
  have e : cmpZ .Clt (n : Int) 256 = decide (n < 256) := by
    have h : (n : Int) < 256 ↔ n < 256 := by omega
    unfold cmpZ; simp only [h]
  rw [e]
  cases decide (n < 256) <;> rfl
theorem get_set {i : ident} {v : val} {le : temp_env} : PTree.get i (set_opttemp (some i) v le) = some v := PTree.gss _ _ _
theorem get_ne {i j : ident} {v : val} {le : temp_env} (h : j ≠ i) : PTree.get j (set_opttemp (some i) v le) = PTree.get j le := PTree.gso _ _ h
theorem test_x (n : Nat) (m : mem) : Cop.bool_val (.Vint (I (bi (cmpZ .Ceq (n : Int) 257)))) cC m = some (decide (n = 257)) := by
  have e : cmpZ .Ceq (n : Int) 257 = decide (n = 257) := by
    have h : (n : Int) = 257 ↔ n = 257 := by omega
    unfold cmpZ; simp only [h]
  rw [e]
  cases decide (n = 257) <;> rfl
theorem test_r (n : Nat) (m : mem) : Cop.bool_val (.Vint (I (bi (cmpZ .Ceq (n : Int) 258)))) cC m = some (decide (n = 258)) := by
  have e : cmpZ .Ceq (n : Int) 258 = decide (n = 258) := by
    have h : (n : Int) = 258 ↔ n = 258 := by omega
    unfold cmpZ; simp only [h]
  rw [e]
  cases decide (n = 258) <;> rfl
theorem tw_tk : tw ≠ tk := by unfold tw tk; intro h; have := pos_inj h; omega
theorem tw_tx : tw ≠ tx := by unfold tw tx; intro h; have := pos_inj h; omega
theorem answ_lt (r) : answ r < 2 ^ 64 := by cases r <;> first | exact u64n_lt _ | exact (by decide : 0 < 2 ^ 64)
/-- the value that an answer of `getc` is for the program -/
theorem answ_val {r} (h : eventval_type r = .Tlong) : resV getSg.sig_res r = .Vlong (L (answ r)) := by
  cases r with
  | EVlong k => show val.Vlong k = .Vlong (L (u64n k)); rw [L_u64n]
  | EVptr_global => rfl
  | _ => cases h
/-- where the body of the loop goes on: at its head -/
def loopK (fs : List function) : cont :=
  .Kloop1 (.Sifthenelse (.Etempvar tc usT) (.Ssequence (callS tw (kid fs 2) (kAddr fs) (.Etempvar tc usT)) (restS fs)) .Sbreak) .Sskip (.Kseq endS .Kstop)
/-- the kernel is about to write or read in `S`, for a program that was interrupted in the state `s1` for the reason `why`; whatever the answer is, that is what `Talks` says, `trap` runs after it, and the kernel goes on to the head of the loop -/
def Puts (fs : List function) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (U : World) (b : block) (why : Nat) (s1 : Trap.Mach) (S : state) : Prop :=
  ∃ nm args r0, eventval_valid (Globalenvs.Genv.to_senv (globalenv (progK fs img pc)).genv_genv) r0 ∧ ∀ r, eventval_type r = eventval_type r0 → eventval_valid (Globalenvs.Genv.to_senv (globalenv (progK fs img pc)).genv_genv) r →
    ∃ S', step2 (outer U) (globalenv (progK fs img pc)) S [.Event_syscall nm args r] S' ∧ ∃ e r1 s2, Shown [e] [.Event_syscall nm args r] ∧ Trap.Talks 0 s1.h why s1.r [e] r1 ∧ Trap.Step 0 { s1 with r := r1 } (.trap why) s2 ∧
      ∃ n S2, Steps (outer U) (globalenv (progK fs img pc)) n S' S2 ∧ Head fs img pc X b s2 S2
/-- after `user` has returned, the kernel writes or reads what the program asks for, or rests, or nothing happens, `trap` runs, and then the program is at the head of the loop -/
def After (fs : List function) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (U : World) (b : block) (why : Nat) (s1 : Trap.Mach) (S : state) : Prop :=
  (∃ s2, Trap.Talks 0 s1.h why s1.r [] s1.r ∧ Trap.Step 0 s1 (.trap why) s2 ∧ ∃ n S2, Steps (outer U) (globalenv (progK fs img pc)) n S S2 ∧ Head fs img pc X b s2 S2) ∨
  ∃ n E, Steps (outer U) (globalenv (progK fs img pc)) n S E ∧ Puts fs img pc X U b why s1 E
/-- the kernel hands over in `S`: `s` is what the event shows; and whatever `user` returns, the program gets what it asks for, and the next round leads back to the head of the loop -/
def Hands (fs : List function) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (U : World) (b : block) (s : Trap.Mach) (S : state) : Prop :=
  u64n (L s.c) ≠ 0 ∧ ∃ w, s = machOf X img w (L s.c) ∧ ∀ r, eventval_type r = .Tlong → eventval_valid (Globalenvs.Genv.to_senv (globalenv (progK fs img pc)).genv_genv) r →
    ∃ S', step2 (outer U) (globalenv (progK fs img pc)) S [handover userName 131479 w (L s.c) r] S' ∧
      ∃ as s1, Trap.Life 0 s as s1 ∧ ByUser as ∧ Leaves U w (L s.c) r s1 ∧ After fs img pc X U b (u64n (U (wordsOf 131479 w) (L s.c) r).2) s1 S'
/-- **The end of a round**: `trap`, and back to the head of the loop -/
theorem round_ends (comp : compile halt progT = some fs) (hb : Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv (kid fs 1) = some b)
    {s1 : Trap.Mach} (R1 : Trap.Reached 0 X (Trap.image 0 img) s1) (nz : s1.c ≠ 0) {why : Nat} (hw : why < 2 ^ 64) {le : temp_env} {m : mem} (gw : PTree.get tw le = some (.Vlong (L why)))
    (M : MR (sMap b Kernel.ty) (Trap.storeRegs 0 s1.r s1.h) m) : ∃ s2, Trap.Step 0 s1 (.trap why) s2 ∧
      ∃ n S2, Steps (outer U) (globalenv (progK fs img pc)) n (.State (startK fs pc) .Sskip (.Kseq (trapS fs) (loopK fs)) empty_env le m) S2 ∧ Head fs img pc X b s2 S2 := by
  obtain ⟨cf, bt, It, t1, t2, tt⟩ := k_fn (img := img) (pc := pc) comp (R := usT) (g := "trap") (F := trapF) (n := 37) rfl rfl rfl rfl rfl
  obtain ⟨s2, st, lc2, hr2, n, m2, M2, tr⟩ := trap_clight (xi := outer U) (ge := globalenv (progK fs img pc)) (b := b) (m := m)
    (K0 := .Kcall (some tc) (startK fs pc) empty_env le (loopK fs)) rfl (k_linked comp) It R1 nz hw M
  exact ⟨s2, st, _, _, .step (.step_skip_seq _ _ _ _ _ _) (.step (call_step hb t1 t2 tt hw (.eval_Etempvar _ _ _ gw) rfl) (tr.trans (.step (.step_returnstate _ _ _ _ _ _ _)
    (.step (.step_skip_or_continue_loop1 _ _ _ _ _ _ _ _ (.inl rfl)) (.one (.step_skip_loop2 _ _ _ _ _ _ _)))))),
    _, m2, rfl, get_set, lc2, hr2, M2, reached_life R1 (.cons st .nil)⟩
/-- **From the head of the loop to the next hand-over** -/
theorem head_hands (comp : compile halt progT = some fs) (law : Lawful X img U)
    (hb : Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv (kid fs 1) = some b) {s S} (H : Head fs img pc X b s S) (nz : s.c ≠ 0) :
    ∃ k E, Steps (outer U) (globalenv (progK fs img pc)) k S E ∧ Hands fs img pc X U b s E := by
  obtain ⟨le, m, rfl, gc, lc, hr, M, R⟩ := H
  obtain ⟨w, es, W⟩ := reached_shown R lc hr M
  have uc : u64n (L s.c) = s.c := u64n_L lc
  obtain ⟨bu, u1, u2⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.tail _ (.head _)))
  have u2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 u2
  obtain ⟨bp, p1, p2⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.tail _ (.tail _ (.head _))))
  have p2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 p2
  obtain ⟨bq, y1, y2⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have y2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 y2
  obtain ⟨br, z1, z2⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have z2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 z2
  obtain ⟨ch', bh, Ih, h1, h2, th⟩ := k_fn (img := img) (pc := pc) comp (R := .Tvoid) (g := "hear") (F := hearF) (n := 42) rfl rfl rfl rfl rfl
  obtain ⟨cg, bg, Ig, g1, g2, tg⟩ := k_fn (img := img) (pc := pc) comp (R := usT) (g := "console") (F := consoleF) (n := 41) rfl rfl rfl rfl rfl
  refine ⟨_, _, .step (.step_loop _ _ _ _ _ _ _) (.step (.step_ifthenelse _ _ _ _ _ _ _ _ _ true (.eval_Etempvar _ _ _ gc) ?_) (.step (.step_seq _ _ _ _ _ _ _)
    (.one (call_step hb u1 u2 rfl lc (.eval_Etempvar _ _ _ gc) rfl)))), by rw [uc]; exact nz, w, es, fun r long valid => ?_⟩
  · exact (test_c lc m).trans (by rw [decide_eq_true nz])
  have R' := R
  rw [es] at R'
  have M' : MR (sMap b Kernel.ty) (shown img w) m := by have : s.h = shown img w := by rw [es]; rfl
                                                        rw [← this]; exact M
  obtain ⟨m1, as, s1, p, l, u, lv, M1⟩ := user_round law (by rw [uc]; exact nz) R' M' W r
  have R1 := reached_life R' l
  have c1 : s1.c = s.c := (user_cr3 l u).trans uc
  obtain ⟨why, ew⟩ : ∃ why, u64n (U (wordsOf 131479 w) (L s.c) r).2 = why := ⟨_, rfl⟩
  have hw : why < 2 ^ 64 := by rw [← ew]; exact u64n_lt _
  have eL : (U (wordsOf 131479 w) (L s.c) r).2 = L why := by rw [← ew, L_u64n]
  refine ⟨_, .step_external_function _ _ _ _ _ _ _ _ _ _ (.inl ⟨⟨rfl, rfl⟩, .intro b _ _ m w r m1 long valid W p⟩), ?_⟩
  rw [eL]
  -- back from `user`; then `console`
  let le1 := set_opttemp (some tw) (.Vlong (L why)) le
  obtain ⟨n1, m2, M2, cr⟩ := console_clight (xi := outer U) (ge := globalenv (progK fs img pc)) (b := b) (m := m1)
    (K0 := .Kcall (some tk) (startK fs pc) empty_env le1 (.Kseq (.Ssequence (writeS fs) (trapS fs)) (loopK fs))) rfl (k_linked comp) Ig R1 hw M1
  obtain ⟨ch, ec⟩ : ∃ ch, Trap.bidden 0 s1.h why s1.r = ch := ⟨_, rfl⟩
  rw [ec] at cr
  have lk : ch < 2 ^ 64 := by have := Trap.bidden_le 0 s1.h why s1.r; omega
  let le2 := set_opttemp (some tk) (.Vlong (L ch)) le1
  have gk : PTree.get tk le2 = some (.Vlong (L ch)) := get_set
  have gw : PTree.get tw le2 = some (.Vlong (L why)) := (get_ne tw_tk).trans get_set
  have nz1 : s1.c ≠ 0 := by rw [c1]; exact nz
  -- up to the test whether there is something to write
  have test : Steps (outer U) (globalenv (progK fs img pc)) _ (.Returnstate (.Vlong (L why)) (.Kcall (some tw) (startK fs pc) empty_env le (.Kseq (restS fs) (loopK fs))) m1)
      (.State (startK fs pc) (if decide (ch < 256) then _ else _) (.Kseq (trapS fs) (loopK fs)) empty_env le2 m2) :=
    .step (.step_returnstate _ _ _ _ _ _ _) (.step (.step_skip_seq _ _ _ _ _ _) (.step (.step_seq _ _ _ _ _ _ _)
      (.step (call_step hb g1 g2 tg hw (.eval_Etempvar _ _ _ get_set) rfl) (cr.trans (.step (.step_returnstate _ _ _ _ _ _ _) (.step (.step_skip_seq _ _ _ _ _ _) (.step (.step_seq _ _ _ _ _ _ _)
        (.one (.step_ifthenelse _ _ _ _ _ _ _ _ _ (decide (ch < 256)) (cmp_ok (c := .Clt) (sg := false) (x := ch) (y := 256) (.eval_Etempvar _ _ _ gk) (lit_ok _ _) rfl rfl (InL_f.2 (by omega)) (InL_f.2 (by omega))) ?_)))))))))
  · refine ⟨as, s1, es ▸ l, u, lv, ?_⟩
    rw [u64n_L hw]
    by_cases c : ch < 256
    · -- a character to be written
      obtain ⟨s2, st, n2, S2, fin, H2⟩ := round_ends (U := U) comp hb R1 nz1 hw gw M2
      rw [decide_eq_true c] at test
      refine .inr ⟨_, _, test.trans (.one (.step_call _ _ _ _ _ _ _ _ [usT] .Tvoid cc_default (.Vptr bp Integers.Ptrofs.zero) [.Vlong (L ch)] putD rfl ?_ ?_ ?_ rfl)), putName, [.EVlong (L ch)], .EVint (I 0), trivial, fun r2 ty2 v2 => ?_⟩
      · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) p1) (.deref_loc_reference rfl)
      · exact .cons _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ gk) (cast_id (t := usize) m2 rfl ((in_u64 _).2 (by omega))) .nil
      · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans p2
      · exact ⟨_, .step_external_function _ _ _ _ _ _ _ _ _ _ (.inr (.inl ⟨⟨rfl, rfl⟩, .intro _ m2 [.EVlong (L ch)] r2 (.evl_match_cons _ _ _ _ _ _ (.ev_match_long _) .evl_match_nil) ty2 v2⟩)),
          .out ch, s1.r, s2, .out c ty2, Trap.bidden_out ec c, st, _, S2, .step (.step_returnstate _ _ _ _ _ _ _) fin, H2⟩
    · rw [decide_eq_false c] at test
      -- the second test
      have test2 : Steps (outer U) (globalenv (progK fs img pc)) _ (.State (startK fs pc) (readS fs) (.Kseq (trapS fs) (loopK fs)) empty_env le2 m2) (.State (startK fs pc) (if decide (ch = 257) then _ else _) (.Kseq (trapS fs) (loopK fs)) empty_env le2 m2) :=
        .one (.step_ifthenelse _ _ _ _ _ _ _ _ _ (decide (ch = 257)) (cmp_ok (c := .Ceq) (sg := false) (x := ch) (y := 257) (.eval_Etempvar _ _ _ gk) (lit_ok _ _) rfl rfl (InL_f.2 (by omega)) (InL_f.2 (by omega))) (test_x ch m2))
      by_cases c' : ch = 257
      · -- the program gets an answer
        have A : Trap.Asks why s1.r := Trap.bidden_asks.1 (ec.trans c')
        rw [decide_eq_true c'] at test2
        refine .inr ⟨_, _, (test.trans test2).trans (.step (.step_seq _ _ _ _ _ _ _) (.one (.step_call _ _ _ _ _ _ _ _ [] usT cc_default (.Vptr bq Integers.Ptrofs.zero) [] getD rfl ?_ .nil ?_ rfl))), getName, [], .EVlong (L 0), trivial, fun r2 ty2 v2 => ?_⟩
        · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) y1) (.deref_loc_reference rfl)
        · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans y2
        · let le3 := set_opttemp (some tx) (.Vlong (L (answ r2))) le2
          have gw3 : PTree.get tw le3 = some (.Vlong (L why)) := (get_ne tw_tx).trans gw
          have T : Trap.Talks 0 s1.h why s1.r [.inp (answ r2)] _ := .inp A (answ_lt r2)
          obtain ⟨n3, cv, m3, M3, hr⟩ := hear_clight (xi := outer U) (ge := globalenv (progK fs img pc)) (b := b) (m := m2) (K0 := .Kcall none (startK fs pc) empty_env le3 (.Kseq (trapS fs) (loopK fs))) rfl (k_linked comp) Ih R1 (answ_lt r2) M2
          obtain ⟨s2, st, n2, S2, fin, H2⟩ := round_ends (U := U) comp hb (T.reached nz1 R1) nz1 hw gw3 M3
          have ex : IOSem getName getSg (Globalenvs.Genv.to_senv (globalenv (progK fs img pc)).genv_genv) [] m2 [getE r2] (.Vlong (L (answ r2))) m2 := answ_val ty2 ▸ .intro [] m2 [] r2 .evl_match_nil ty2 v2
          have hcall : step2 (outer U) (globalenv (progK fs img pc)) (.State (startK fs pc) (hearS fs) (.Kseq (trapS fs) (loopK fs)) empty_env le3 m2) E0 (.Callstate (.Internal ch') [.Vptr b Integers.Ptrofs.zero, .Vlong (L (answ r2))]
              (.Kcall none (startK fs pc) empty_env le3 (.Kseq (trapS fs) (loopK fs))) m2) := by
            refine .step_call _ _ _ _ _ _ _ _ [ptrT, usT] .Tvoid cc_default (.Vptr bh Integers.Ptrofs.zero) _ (.Internal ch') rfl ?_ ?_ ?_ th
            · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) h1) (.deref_loc_reference rfl)
            · exact .cons _ _ _ _ _ _ _ (.eval_Eaddrof _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) hb)) rfl (.cons _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ get_set) (cast_id (t := usize) m2 rfl ((in_u64 _).2 (by have := answ_lt r2; omega))) .nil)
            · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans h2
          exact ⟨_, .step_external_function _ _ _ _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨⟨rfl, rfl⟩, ex⟩))), .inp (answ r2), _, s2, .inp ty2, T, st, _, S2,
            .step (.step_returnstate _ _ _ _ _ _ _) (.step (.step_skip_seq _ _ _ _ _ _) (.step hcall (hr.trans (.step (.step_returnstate _ _ _ _ _ _ _) fin)))), H2⟩
      · obtain ⟨s2, st, n2, S2, fin, H2⟩ := round_ends (U := U) comp hb R1 nz1 hw gw M2
        rw [decide_eq_false c'] at test2
        -- the third test
        have test3 : Steps (outer U) (globalenv (progK fs img pc)) _ (.State (startK fs pc) (waitS fs) (.Kseq (trapS fs) (loopK fs)) empty_env le2 m2) (.State (startK fs pc) (if decide (ch = 258) then _ else _) (.Kseq (trapS fs) (loopK fs)) empty_env le2 m2) :=
          .one (.step_ifthenelse _ _ _ _ _ _ _ _ _ (decide (ch = 258)) (cmp_ok (c := .Ceq) (sg := false) (x := ch) (y := 258) (.eval_Etempvar _ _ _ gk) (lit_ok _ _) rfl rfl (InL_f.2 (by omega)) (InL_f.2 (by omega))) (test_r ch m2))
        by_cases c2 : ch = 258
        · -- the kernel rests
          have A := Trap.bidden_rest.1 (ec.trans c2)
          rw [decide_eq_true c2] at test3
          refine .inr ⟨_, _, ((test.trans test2).trans test3).trans (.one (.step_call _ _ _ _ _ _ _ _ [] .Tvoid cc_default (.Vptr br Integers.Ptrofs.zero) [] restD rfl ?_ .nil ?_ rfl)), restName, [], .EVint (I 0), trivial, fun r2 ty2 v2 => ?_⟩
          · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) z1) (.deref_loc_reference rfl)
          · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans z2
          · exact ⟨_, .step_external_function _ _ _ _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨⟨rfl, rfl⟩, .intro [] m2 [] r2 .evl_match_nil ty2 v2⟩))),
              .rest, s1.r, s2, .rest ty2, .rest A.1 A.2, st, _, S2, .step (.step_returnstate _ _ _ _ _ _ _) fin, H2⟩
        · rw [decide_eq_false c2] at test3
          exact .inl ⟨s2, Trap.bidden_quiet (by omega) (by omega) (by omega) ec, st, _, S2, ((test.trans test2).trans test3).trans fin, H2⟩
  · exact test_k ch m2
/-- nobody can run any more -/
theorem head_ends {xi : ExternalCalls.ExternalCalls} {s S} (H : Head fs img pc X b s S) (z : s.c = 0) : ∃ k m, Steps xi (globalenv (progK fs img pc)) k S (.Returnstate (.Vint (I 0)) .Kstop m) := by
  obtain ⟨le, m, rfl, gc, lc, _⟩ := H
  refine ⟨_, m, .step (.step_loop _ _ _ _ _ _ _) (.step (.step_ifthenelse _ _ _ _ _ _ _ _ _ false (.eval_Etempvar _ _ _ gc) ?_) (.step (.step_break_loop1 _ _ _ _ _ _ _)
    (.step (.step_skip_seq _ _ _ _ _ _) (.one (.step_return_1 _ _ _ _ _ _ _ _ _ (.const_int _ _) rfl rfl)))))⟩
  exact (test_c lc m).trans (by rw [z]; rfl)
/-- **The start** -/
theorem k_start (X : X86.PMem) (comp : compile halt progT = some fs) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    (hb : Globalenvs.Genv.find_symbol (globalenv (progK fs img pc)).genv_genv (kid fs 1) = some b) (hd : Globalenvs.Genv.find_def (globalenv (progK fs img pc)).genv_genv b = some (.Gvar (kernelV img))) :
    (∃ S, initial_state (progK fs img pc) S) ∧ ∀ {xi : ExternalCalls.ExternalCalls} S, initial_state (progK fs img pc) S → ∃ k S' s, Steps xi (globalenv (progK fs img pc)) k S S' ∧
      Trap.Boots 0 X (Trap.image 0 img) pc s ∧ Head fs img pc X b s S' := by
  obtain ⟨bs, q1, q2⟩ := k_find (fs := fs) (img := img) (pc := pc) (.head _)
  have q2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2
  refine ⟨?_, fun S0 h => ?_⟩
  · obtain ⟨m0, h0⟩ := Globalenvs.Genv.init_mem_exists _ _ (program_of_program (progK fs img pc)) (by
      intro id v h
      rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
        rw [kernelV_init]
        refine ⟨kernel_aligned _, fun i o h => ?_⟩
        rcases List.mem_cons.1 h with h | h
        · cases h
        · obtain ⟨_, _, h⟩ := List.mem_map.1 h; cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
      · have H : ∀ {hs : List (String × List type × type)} {i : Nat}, (id, AST.globdef.Gvar v) ∉ helpersE i hs := by
          intro hs; induction hs with
          | nil => intro i h; cases h
          | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
        have : ∀ {fs : List function} {i : Nat}, (id, AST.globdef.Gvar v) ∉ defsE i fs := by
          intro fs; induction fs with
          | nil => intro i h; exact H h
          | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
        exact absurd h this)
    exact ⟨_, .intro bs _ m0 h0 q1 q2 rfl⟩
  · obtain ⟨b', f, m0, h0, h1, h2, _⟩ := h
    cases q1.symm.trans h1
    cases q2.symm.trans h2
    have M0 := start0_MR hi h0 hd
    obtain ⟨cf, bt, It, t1, t2, tt⟩ := k_fn (img := img) (pc := pc) comp (R := usT) (g := "boot") (F := bootF) (n := 40) rfl rfl rfl rfl rfl
    obtain ⟨Im, _⟩ := Trap.image_only (p := 0) hi
    obtain ⟨le0, e0⟩ : ∃ le0 : temp_env, le0 = create_undef_temps (startK fs pc).fn_temps := ⟨_, rfl⟩
    obtain ⟨s, B, lc, hr, n, m1, M1, st⟩ := boot_clight (xi := _) (ge := globalenv (progK fs img pc)) (b := b) (m := m0) X
      (K0 := .Kcall (some tc) (startK fs pc) empty_env le0 (.Kseq (.Ssequence (loopS fs) endS) .Kstop)) rfl (k_linked comp) It Im (start0_join img) (pc := pc) (by omega) M0
    refine ⟨_, _, s, .step (.step_internal_function _ _ _ _ empty_env le0 m0 ⟨.nil _, .nil _, fun _ _ h => (by cases h), .nil _ _, by rw [e0]; rfl⟩)
      (.step (.step_seq _ _ _ _ _ _ _) (.step (call_step hb t1 t2 tt (by omega) (.const_long _ _) rfl) (st.trans (.step (.step_returnstate _ _ _ _ _ _ _)
        (.step (.step_skip_seq _ _ _ _ _ _) (.one (.step_seq _ _ _ _ _ _ _))))))), B, _, m1, rfl, get_set, lc, hr, M1, pc, s, [], hp, B, .nil⟩
end

/-! ## Histories -/
section
variable {X : X86.PMem} {img : Nat → Nat} {U : World} {s s' s'' : Trap.Mach} {t t' : List event} {o o' : List Trap.Io}
theorem Story.app (h : Story X img U s t o s') (g : Story X img U s' t' o' s'') : Story X img U s (t ++ t') (o ++ o') s'' := by
  induction h with
  | nil => exact g
  | cons a b c e k d _ ih => rw [List.append_assoc]; exact .cons a b c e k d (ih g)
/-- a round is a piece of the life of the machine of `Trap.lean` -/
theorem round_life {as s1 s2} {why : Nat} {o1 r1} (R : Trap.Reached 0 X (Trap.image 0 img) s) (nz : s.c ≠ 0) (l : Trap.Life 0 s as s1) (u : ByUser as) (T : Trap.Talks 0 s1.h why s1.r o1 r1) (d : Trap.Step 0 { s1 with r := r1 } (.trap why) s2) :
    ∃ bs, Trap.Life 0 s bs s2 := by
  have R1 := reached_life R l
  exact ⟨_, life_app l (.cons (T.step ((user_cr3 l u).symm ▸ nz) R1.regs) (.cons d .nil))⟩
/-- a history is a life of the machine of `Trap.lean`, and each event shows a state of it -/
theorem Story.shows (h : Story X img U s t o s') (R : Trap.Reached 0 X (Trap.image 0 img) s) : (∃ as, Trap.Life 0 s as s') ∧
    ∀ e ∈ t, ∃ w c r as, e = handover userName 131479 w c r ∧ u64n c ≠ 0 ∧ Trap.Life 0 s as (machOf X img w c) := by
  induction h with
  | nil => exact ⟨⟨[], .nil⟩, fun _ h => by cases h⟩
  | @cons w c r as s1 o1 r1 s2 t o s' a b u _ k d _ ih =>
    obtain ⟨as', b⟩ := round_life R a b u k d
    obtain ⟨⟨bs, l⟩, ih⟩ := ih (reached_life R b)
    refine ⟨⟨_, life_app b l⟩, fun e h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨w, c, r, [], rfl, a, .nil⟩
    · obtain ⟨w', c', r', bs', e, z, l'⟩ := ih e h
      exact ⟨w', c', r', _, e, z, life_app b l'⟩
/-- the histories with all events -/
theorem Told.app (h : Told X img U s t s') (g : Told X img U s' t' s'') : Told X img U s (t ++ t') s'' := by
  induction h with
  | nil => exact g
  | cons a b c e k d p _ ih => rw [List.cons_append, List.append_assoc]; exact .cons a b c e k d p (ih g)
theorem names : userName ≠ putName := by decide +kernel
theorem names_get : userName ≠ getName := by decide +kernel
theorem names_io : putName ≠ getName := by decide +kernel
theorem names_rest : userName ≠ restName := by decide +kernel
theorem names_put_rest : putName ≠ restName := by decide +kernel
theorem names_get_rest : getName ≠ restName := by decide +kernel
theorem isCall_handover {w c r} : isCall (handover userName 131479 w c r) = true := decide_eq_true rfl
theorem isCall_putE {k r} : isCall (putE k r) = false := decide_eq_false names.symm
theorem isCall_getE {r} : isCall (getE r) = false := decide_eq_false names_get.symm
theorem isCall_restE {r} : isCall (restE r) = false := decide_eq_false names_rest.symm
theorem ioOf_handover {w c r} : ioOf (handover userName 131479 w c r) = none := by
  unfold handover ioOf; generalize wordsOf _ _ = l
  cases l with
  | nil => exact if_neg names
  | cons => rfl
theorem ioOf_putE {k r} : ioOf (putE k r) = some (.out (u64n (L k))) := if_pos rfl
theorem ioOf_getE {r} : ioOf (getE r) = some (.inp (answ r)) := if_pos rfl
theorem ioOf_restE {r} : ioOf (restE r) = some .rest := (if_neg names_get_rest.symm).trans (if_pos rfl)
theorem Shown.calls {o ps} (h : Shown o ps) : calls ps = [] := by
  cases h with
  | none => rfl
  | out => exact List.filter_cons_of_neg (by rw [isCall_putE]; nofun)
  | inp => exact List.filter_cons_of_neg (by rw [isCall_getE]; nofun)
  | rest => exact List.filter_cons_of_neg (by rw [isCall_restE]; nofun)
theorem Shown.ios {o ps} (h : Shown o ps) : ios ps = o := by
  cases h with
  | none => rfl
  | out h => refine (List.filterMap_cons_some ioOf_putE).trans ?_; rw [u64n_L (by omega)]; rfl
  | inp => exact List.filterMap_cons_some ioOf_getE
  | rest => exact List.filterMap_cons_some ioOf_restE
/-- everything that a program can ask for can be shown -/
theorem shown_some {h : Heap Val} {why : Nat} {r r' o} (T : Trap.Talks 0 h why r o r') : ∃ ps, Shown o ps := by
  cases T with
  | quiet => exact ⟨[], .none⟩
  | out h => exact ⟨_, .out (r := .EVint (I 0)) h rfl⟩
  | @inp x _ h => exact ⟨[getE (.EVlong (L x))], by have := Shown.inp (r := .EVlong (L x)) rfl; rwa [show answ (.EVlong (L x)) = x from u64n_L h] at this⟩
  | rest => exact ⟨_, .rest (r := .EVint (I 0)) rfl⟩
theorem calls_app (t t' : List event) : calls (t ++ t') = calls t ++ calls t' := List.filter_append _ _
theorem ios_app (t t' : List event) : ios (t ++ t') = ios t ++ ios t' := List.filterMap_append
theorem outs_app (l l' : List Trap.Io) : Trap.outs (l ++ l') = Trap.outs l ++ Trap.outs l' := List.filterMap_append
theorem chars_app (t t' : List event) : chars (t ++ t') = chars t ++ chars t' := by unfold chars; rw [ios_app, outs_app]
theorem calls_cons {w c r} {t : List event} : calls (handover userName 131479 w c r :: t) = handover userName 131479 w c r :: calls t := List.filter_cons_of_pos isCall_handover
theorem ios_cons {w c r} {t : List event} : ios (handover userName 131479 w c r :: t) = ios t := List.filterMap_cons_none ioOf_handover
/-- **the calls of `user` in it are a history in the sense of `Story`** -/
theorem Told.story (h : Told X img U s t s') : Story X img U s (calls t) (ios t) s' := by
  induction h with
  | nil => exact .nil _
  | cons a b c e k d p _ ih => rw [calls_cons, calls_app, p.calls, ios_cons, ios_app, p.ios]; exact .cons a b c e k d ih
/-- every event is a call of `user`, or writes a character, or reads one, or the kernel rests -/
def Kind (e : event) : Prop := (∃ w c r, e = handover userName 131479 w c r) ∨ (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ ∃ r, e = restE r
theorem Told.kinds (h : Told X img U s t s') : ∀ e ∈ t, Kind e := by
  induction h with
  | nil => intro e h; cases h
  | cons _ _ _ _ _ _ p _ ih =>
    intro e h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨_, _, _, rfl⟩
    rcases List.mem_append.1 h with h | h
    · cases p with
      | none => cases h
      | out l => cases List.mem_singleton.1 h; exact .inr (.inl ⟨_, _, rfl, l⟩)
      | inp => cases List.mem_singleton.1 h; exact .inr (.inr (.inl ⟨_, rfl⟩))
      | rest => cases List.mem_singleton.1 h; exact .inr (.inr (.inr ⟨_, rfl⟩))
    · exact ih e h
theorem talk_user {as} (l : Trap.Life 0 s as s') (u : ByUser as) : Trap.Talk 0 s s' [] := by
  induction l with
  | nil => exact .nil
  | cons m _ ih => exact .user m (u _ (.head _)) (ih fun a h => u a (.tail _ h))
/-- a round, with what is written and read in it -/
theorem round_talk {as s1 s2} {why : Nat} {o1 r1} (l : Trap.Life 0 s as s1) (u : ByUser as) (T : Trap.Talks 0 s1.h why s1.r o1 r1) (d : Trap.Step 0 { s1 with r := r1 } (.trap why) s2) :
    Trap.Talk 0 s s2 (o1.map fun e => (Trap.who 0 s1, e)) := by
  have := (talk_user l u).app (.trap T d .nil)
  rwa [List.nil_append, List.append_nil] at this
theorem map_snd (q : Nat) (es : List Trap.Io) : (es.map fun e => (q, e)).map Prod.snd = es := by rw [List.map_map]; exact List.map_id _
/-- **what the events write and read is what programs have asked for**, in the sense of `Trap.Talk` -/
theorem Told.talk (h : Told X img U s t s') : ∃ l, Trap.Talk 0 s s' l ∧ l.map Prod.snd = ios t := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons _ l u _ k d p _ ih =>
    obtain ⟨o, h, e⟩ := ih
    exact ⟨_, (round_talk l u k d).app h, by rw [ios_cons, ios_app, p.ios, List.map_append, map_snd, e]⟩
/-- **At any moment** what has been written and read so far is what programs have asked for, in the same order; or all but the last, which is written or read next: the last event was a call of `user` -/
theorem Sofar.talk (h : Sofar X img U s t) : ∃ s' l, Trap.Talk 0 s s' l ∧
    (l.map Prod.snd = ios t ∨ ∃ t' w c r e, t = t' ++ [handover userName 131479 w c r] ∧ l.map Prod.snd = ios t ++ [e]) := by
  cases h with
  | told h => obtain ⟨l, h, e⟩ := h.talk; exact ⟨_, l, h, .inl e⟩
  | @due _ _ _ _ _ _ e _ _ h _ l u _ k d =>
    obtain ⟨o, h, e'⟩ := h.talk
    refine ⟨_, _, h.app (round_talk l u k d), .inr ⟨_, _, _, _, e, rfl, ?_⟩⟩
    rw [List.map_append, map_snd, ios_app, ← e', ios_cons]; exact congrArg (· ++ _) (List.append_nil _).symm
/-- the same for the characters that are written -/
theorem Sofar.prints (h : Sofar X img U s t) (R : Trap.Reached 0 X (Trap.image 0 img) s) : ∃ s' as o, Trap.Prints 0 s as s' o ∧
    (o.map Prod.snd = chars t ∨ ∃ t' w c r k, t = t' ++ [handover userName 131479 w c r] ∧ o.map Prod.snd = chars t ++ [k]) := by
  obtain ⟨s', l, T, h⟩ := h.talk
  obtain ⟨as, P⟩ := T.prints R
  refine ⟨s', as, _, P, ?_⟩
  rw [Trap.outsQ_snd]
  rcases h with e | ⟨t', w, c, r, e, et, h⟩
  · rw [e]; exact .inl rfl
  · rw [h, outs_app]
    cases e with
    | out k => exact .inr ⟨t', w, c, r, k, et, rfl⟩
    | _ => exact .inl (List.append_nil _)
theorem Sofar.story (h : Sofar X img U s t) : ∃ o s', Story X img U s (calls t) o s' := by
  cases h with
  | told h => exact ⟨_, _, h.story⟩
  | due h a l u e k d => rw [calls_app, calls_cons]; exact ⟨_, _, h.story.app (.cons a l u e k d (.nil _))⟩
theorem Sofar.kinds (h : Sofar X img U s t) : ∀ e ∈ t, Kind e := by
  cases h with
  | told h => exact h.kinds
  | due h =>
    intro e m
    rcases List.mem_append.1 m with m | m
    · exact h.kinds e m
    · cases List.mem_singleton.1 m; exact .inl ⟨_, _, _, rfl⟩
/-- a round in front -/
theorem Sofar.cons {w c r as s1 o1 r1 s2 ps} (a : u64n c ≠ 0) (l : Trap.Life 0 (machOf X img w c) as s1) (u : ByUser as) (e : Leaves U w c r s1) (k : Trap.Talks 0 s1.h (u64n (U (wordsOf 131479 w) c r).2) s1.r o1 r1)
    (d : Trap.Step 0 { s1 with r := r1 } (.trap (u64n (U (wordsOf 131479 w) c r).2)) s2) (p : Shown o1 ps) (h : Sofar X img U s2 t) :
    Sofar X img U (machOf X img w c) (handover userName 131479 w c r :: (ps ++ t)) := by
  cases h with
  | told h => exact .told (.cons a l u e k d p h)
  | due h a' l' u' e' k' d' => rw [← List.append_assoc, ← List.cons_append]; exact .due (.cons a l u e k d p h) a' l' u' e' k' d'
/-- the beginning of a history is what can be seen at some moment -/
theorem Told.start {t' : List event} (h : Told X img U s t s') : ∀ {t1}, t = t1 ++ t' → Sofar X img U s t1 := by
  induction h with
  | nil => intro t1 e; rw [(List.append_eq_nil_iff.1 e.symm).1]; exact .told (.nil _)
  | @cons w c r as s1 o1 r1 s2 ps t s' a l u lv k d p h ih =>
    intro t1 e
    cases t1 with
    | nil => exact .told (.nil _)
    | cons e1 t1 =>
      injection e with e1' e
      subst e1'
      rcases List.append_eq_append_iff.1 e with ⟨t2, rfl, e2⟩ | ⟨t2, e1, e2⟩
      · exact .cons a l u lv k d p (ih e2)
      · -- the cut is in front of the character, or behind it
        cases t2 with
        | nil => rw [List.append_nil] at e1; subst e1; rw [← List.append_nil ps]; exact .cons a l u lv k d p (.told (.nil _))
        | cons e3 t2 =>
          have key : ∀ e, ps = [e] → t1 = [] := fun e q => by
            cases t1 with
            | nil => rfl
            | cons _ t1 => rw [q] at e1; exact absurd (congrArg List.length e1) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          cases p with
          | none => exact absurd (congrArg List.length e1) (by simp)
          | out => rw [key _ rfl]; exact .due (.nil _) a l u lv k d
          | inp => rw [key _ rfl]; exact .due (.nil _) a l u lv k d
          | rest => rw [key _ rfl]; exact .due (.nil _) a l u lv k d
theorem Sofar.start {t t' t1 : List event} (h : Sofar X img U s t) (e : t = t1 ++ t') : Sofar X img U s t1 := by
  cases h with
  | told h => exact h.start e
  | due h a l u lv k d =>
    rcases List.append_eq_append_iff.1 e with ⟨t2, rfl, e2⟩ | ⟨t2, rfl, e2⟩
    · cases t2 with
      | nil => rw [List.append_nil]; exact .told h
      | cons e3 t2 =>
        injection e2 with e2 e4
        subst e2
        rw [(List.append_eq_nil_iff.1 e4.symm).1]; exact .due h a l u lv k d
    · exact h.start rfl
/-- what is still due can be written or read: then it is a history -/
theorem Sofar.done (h : Sofar X img U s t) : ∃ t2 s', Told X img U s (t ++ t2) s' ∧ calls t2 = [] ∧ (ios t2).length ≤ 1 := by
  cases h with
  | told h => exact ⟨[], _, (List.append_nil t).symm ▸ h, rfl, Nat.zero_le _⟩
  | due h a l u lv k d =>
    obtain ⟨ps, p⟩ := shown_some k
    have g := h.app (Told.cons a l u lv k d p (.nil _))
    exact ⟨ps, _, by rw [List.append_nil] at g; rw [List.append_assoc]; exact g, p.calls, by rw [p.ios]; exact Nat.le_refl _⟩
/-- when `user` is called, everything has been written and read -/
theorem Told.call {w c r} {t' : List event} (h : Told X img U s t s') : ∀ {t1}, t = t1 ++ handover userName 131479 w c r :: t' → ∃ w', Told X img U s t1 (machOf X img w' c) ∧ wordsOf 131479 w' = wordsOf 131479 w ∧ u64n c ≠ 0 := by
  induction h with
  | nil => intro t1 e; cases t1 <;> cases e
  | @cons w1 c1 r1 as s1 o1 q1 s2 ps t s' a l u lv k d p h ih =>
    intro t1 e
    cases t1 with
    | nil =>
      injection e with e _
      unfold handover at e
      injection e with _ h hr
      injection h with hc h
      injection hc with hc
      subst hc
      exact ⟨w1, .nil _, (List.map_inj_right fun _ _ e => by injection e).1 h, a⟩
    | cons e1 t1 =>
      injection e with e1' e
      subst e1'
      rcases List.append_eq_append_iff.1 e with ⟨t2, rfl, e2⟩ | ⟨t2, e1, e2⟩
      · obtain ⟨w', g, ew⟩ := ih e2; exact ⟨w', .cons a l u lv k d p g, ew⟩
      · cases t2 with
        | nil =>
          rw [List.append_nil] at e1; subst e1
          obtain ⟨w', g, ew⟩ := ih (t1 := []) e2.symm
          have := Told.cons a l u lv k d p g
          rw [List.append_nil] at this; exact ⟨w', this, ew⟩
        | cons e3 t2 =>
          injection e2 with e2 _
          subst e2
          have : handover userName 131479 w c r ∈ ps := by rw [e1]; exact List.mem_append.2 (.inr (.head _))
          cases p with
          | none => cases this
          | out => exact absurd (congrArg isCall (List.mem_singleton.1 this)) (by rw [isCall_handover, isCall_putE]; nofun)
          | inp => exact absurd (congrArg isCall (List.mem_singleton.1 this)) (by rw [isCall_handover, isCall_getE]; nofun)
          | rest => exact absurd (congrArg isCall (List.mem_singleton.1 this)) (by rw [isCall_handover, isCall_restE]; nofun)
theorem Sofar.call {w c r} (h : Sofar X img U s (t ++ [handover userName 131479 w c r])) : ∃ w', Told X img U s t (machOf X img w' c) ∧ wordsOf 131479 w' = wordsOf 131479 w ∧ u64n c ≠ 0 := by
  generalize e : t ++ [handover userName 131479 w c r] = t1 at h
  cases h with
  | told h => exact h.call e.symm
  | @due _ w1 _ _ _ _ _ _ _ h a =>
    obtain ⟨rfl, q⟩ := List.append_inj' e rfl
    injection q with q _
    unfold handover at q
    injection q with _ h' hr
    injection h' with hc h'
    injection hc with hc
    subst hc
    exact ⟨w1, h, ((List.map_inj_right fun _ _ e => by injection e).1 h').symm, a⟩
/-- two calls that look the same: the same words, the same `c`, the same answer of the world -/
theorem handover_inj {w w' c c' r r'} (h : handover userName 131479 w c r = handover userName 131479 w' c' r') : wordsOf 131479 w = wordsOf 131479 w' ∧ c = c' ∧ r = r' := by
  unfold handover at h
  injection h with _ h hr
  injection h with hc h
  injection hc with hc
  exact ⟨(List.map_inj_right fun _ _ e => by injection e).1 h, hc, hr⟩
end

/-! ## Behaviours -/
section
variable {fs : List function} {img : Nat → Nat} {pc : Nat} {X : X86.PMem} {U : World} {b : block} {s0 : Trap.Mach} {S : state} {t : List event}
abbrev kge (fs : List function) (img : Nat → Nat) (pc : Nat) : genv := globalenv (progK fs img pc)
/-- the program has shown the history `t`, and it is on its way to the end or to the next event -/
def On (fs : List function) (img : Nat → Nat) (pc : Nat) (X : X86.PMem) (U : World) (b : block) (s0 : Trap.Mach) (S : state) (t : List event) : Prop :=
  (∃ s, Told X img U s0 t s ∧ ((s.c = 0 ∧ ∃ k m, Steps (outer U) (kge fs img pc) k S (.Returnstate (.Vint (I 0)) .Kstop m)) ∨
    ∃ k E, Steps (outer U) (kge fs img pc) k S E ∧ Hands fs img pc X U b s E)) ∨
  ∃ t1 w c r as s1 k E, t = t1 ++ [handover userName 131479 w c r] ∧ Told X img U s0 t1 (machOf X img w c) ∧ u64n c ≠ 0 ∧ Trap.Life 0 (machOf X img w c) as s1 ∧ ByUser as ∧ Leaves U w c r s1 ∧
    Steps (outer U) (kge fs img pc) k S E ∧ Puts fs img pc X U b (u64n (U (wordsOf 131479 w) c r).2) s1 E
theorem On.sofar (o : On fs img pc X U b s0 S t) : Sofar X img U s0 t := by
  rcases o with ⟨s, h, _⟩ | ⟨t1, w, c, r, as, s1, k, E, rfl, h, a, l, u, lv, _, _, _, r0, v0, H⟩
  · exact .told h
  · obtain ⟨_, _, e, r1, s2, _, T, d, _⟩ := H r0 rfl v0
    exact .due h a l u lv T d
theorem head_on (comp : compile halt progT = some fs) (law : Lawful X img U) (hb : Globalenvs.Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b)
    {s k S'} (h : Told X img U s0 t s) (st : Steps (outer U) (kge fs img pc) k S S') (H : Head fs img pc X b s S') : On fs img pc X U b s0 S t := by
  by_cases z : s.c = 0
  · obtain ⟨k2, m, st2⟩ := head_ends (xi := outer U) H z; exact .inl ⟨s, h, .inl ⟨z, _, m, st.trans st2⟩⟩
  · obtain ⟨k2, E, st2, H⟩ := head_hands comp law hb H z; exact .inl ⟨s, h, .inr ⟨_, E, st.trans st2, H⟩⟩
theorem told0 {s} (h : Told X img U s0 t s) : Told X img U s0 (List.append t E0) s := Eq.mpr (congrArg (fun q => Told X img U s0 q s) (List.append_nil t)) h
/-- a call of `user` and a call of `putc` are possible -/
theorem Hands.goes {s E} (H : Hands fs img pc X U b s E) : ∃ e S', step2 (outer U) (kge fs img pc) E [e] S' := by
  obtain ⟨_, w, _, H⟩ := H; obtain ⟨S1, q1, _⟩ := H (.EVlong (L 0)) rfl trivial; exact ⟨_, _, q1⟩
theorem Puts.goes {why s E} (H : Puts fs img pc X U b why s E) : ∃ e S', step2 (outer U) (kge fs img pc) E [e] S' := by
  obtain ⟨_, _, r0, v0, H⟩ := H; obtain ⟨S1, q1, _⟩ := H r0 rfl v0; exact ⟨_, _, q1⟩
theorem On.step (comp : compile halt progT = some fs) (law : Lawful X img U) (hb : Globalenvs.Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b)
    (o : On fs img pc X U b s0 S t) {t1 : List event} {S'} (st : step2 (outer U) (kge fs img pc) S t1 S') : On fs img pc X U b s0 S' (t ++ t1) := by
  rcases o with ⟨s, h, ⟨z, k, m, p⟩ | ⟨k, E, p, H⟩⟩ | ⟨t0, w, c, r, as, s1, k, E, rfl, h, a, l, u, lv, p, H⟩
  · cases p with
    | refl => cases st
    | step q p => obtain ⟨rfl, rfl⟩ := E0_det q st; exact .inl ⟨s, told0 h, .inl ⟨z, _, m, p⟩⟩
  · cases p with
    | step q p => obtain ⟨rfl, rfl⟩ := E0_det q st; exact .inl ⟨s, told0 h, .inr ⟨_, E, p, H⟩⟩
    | refl =>
      obtain ⟨nz, w, es, H⟩ := H
      obtain ⟨S1, q1, _⟩ := H (.EVlong (L 0)) rfl trivial
      have d := (step2_determ (outer U) _ q1 st).1
      cases d with
      | match_traces_syscall _ _ _ r _ v2 ty =>
        obtain ⟨S2, q2, as, s1, l, u, le, Af⟩ := H r ty.symm v2
        obtain rfl := (step2_determ (outer U) _ q2 st).2 rfl
        rcases Af with ⟨s2, T, tr, k, S3, p, H⟩ | ⟨k, E, p, H⟩
        · have g : Told X img U s [handover userName 131479 w (L s.c) r] s2 := by
            have := Told.cons (X := X) (img := img) (U := U) (w := w) (c := L s.c) (r := r) nz (es ▸ l) u le T tr .none (.nil _)
            rwa [← es] at this
          exact head_on comp law hb (h.app g) p H
        · exact .inr ⟨t, w, L s.c, r, as, s1, k, E, rfl, es ▸ h, nz, es ▸ l, u, le, p, H⟩
  · cases p with
    | step q p => obtain ⟨rfl, rfl⟩ := E0_det q st; exact .inr ⟨t0, w, c, r, as, s1, _, E, List.append_nil _, h, a, l, u, lv, p, H⟩
    | refl =>
      obtain ⟨nm, args, r0, v0, H⟩ := H
      obtain ⟨S1, q1, _⟩ := H r0 rfl v0
      have dt := (step2_determ (outer U) _ q1 st).1
      cases dt with
      | match_traces_syscall _ _ _ r2 _ v2 ty =>
        obtain ⟨S2, q2, e, r1, s2, Sh, T, d, k, S3, p, H⟩ := H r2 ty.symm v2
        obtain rfl := (step2_determ (outer U) _ q2 st).2 rfl
        have g := h.app (Told.cons a l u lv T d Sh (.nil _))
        have e : t0 ++ handover userName 131479 w c r :: ([event.Event_syscall nm args r2] ++ []) = t0 ++ [handover userName 131479 w c r] ++ [event.Event_syscall nm args r2] := by rw [List.append_assoc]; rfl
        exact head_on comp law hb (e ▸ g) p H
theorem On.star (comp : compile halt progT = some fs) (law : Lawful X img U) (hb : Globalenvs.Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b)
    {t1 : List event} {S'} (st : Smallstep.star (step2 (outer U)) (kge fs img pc) S t1 S') : ∀ {t}, On fs img pc X U b s0 S t → On fs img pc X U b s0 S' (t ++ t1) := by
  induction st with
  | star_refl => intro t o; exact (List.append_nil t).symm ▸ o
  | star_step _ t1 _ t2 _ _ q _ e ih =>
    intro t o
    subst e
    exact List.append_assoc t t1 t2 ▸ ih (o.step comp law hb q)
theorem On.go (o : On fs img pc X U b s0 S t) : (∃ t1 S', step2 (outer U) (kge fs img pc) S t1 S') ∨ ∃ m s, S = .Returnstate (.Vint (I 0)) .Kstop m ∧ Told X img U s0 t s ∧ s.c = 0 := by
  have key : ∀ {k E}, Steps (outer U) (kge fs img pc) k S E → (∃ e S', step2 (outer U) (kge fs img pc) E [e] S') → ∃ t1 S', step2 (outer U) (kge fs img pc) S t1 S' := fun p g => by
    cases p with
    | step q p => exact ⟨_, _, q⟩
    | refl => obtain ⟨e, S', q⟩ := g; exact ⟨_, _, q⟩
  rcases o with ⟨s, h, ⟨z, k, m, p⟩ | ⟨k, E, p, H⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, p, H⟩
  · cases p with
    | refl => exact .inr ⟨m, s, rfl, h, z⟩
    | step q p => exact .inl ⟨_, _, q⟩
  · exact .inl (key p H.goes)
  · exact .inl (key p H.goes)
/-- the program doesn't run on without an event -/
theorem On.speaks (o : On fs img pc X U b s0 S t) : ¬ Smallstep.forever_silent (step2 (outer U)) (kge fs img pc) S := by
  have key : ∀ {k E}, Steps (outer U) (kge fs img pc) k S E → (∃ e S', step2 (outer U) (kge fs img pc) E [e] S') → ¬ Smallstep.forever_silent (step2 (outer U)) (kge fs img pc) S := fun {k E} p g => by
    clear o
    induction k generalizing S with
    | zero =>
      cases p; intro f; obtain ⟨_, q, _⟩ := silent f
      obtain ⟨e, S', q1⟩ := g
      have := (E0_det q q1).1; cases this
    | succ k ih =>
      cases p with
      | step q p => intro f; obtain ⟨_, q', f'⟩ := silent f; obtain ⟨_, rfl⟩ := E0_det q q'; exact ih p f'
  rcases o with ⟨s, _, ⟨_, k, m, p⟩ | ⟨k, E, p, H⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, p, H⟩
  · clear key
    induction k generalizing S with
    | zero => cases p; intro f; obtain ⟨_, q, _⟩ := silent f; cases q
    | succ k ih =>
      cases p with
      | step q p => intro f; obtain ⟨_, q', f'⟩ := silent f; obtain ⟨_, rfl⟩ := E0_det q q'; exact ih p f'
  · exact key p H.goes
  · exact key p H.goes
theorem inf_get : ∀ (t : List event) (T : traceinf) (i : Nat) (h : i < t.length), Eappinf t T i = t[i]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | e :: t, T, 0, _ => rfl
  | e :: t, T, i + 1, h => inf_get t T i (Nat.lt_of_succ_lt_succ h)
theorem inf_take (t : List event) (T : traceinf) {n : Nat} (h : n ≤ t.length) : (List.range n).map (Eappinf t T) = t.take n := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_take]; omega) fun i h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_take, inf_get t T i (by omega)]
theorem On.reacts (comp : compile halt progT = some fs) (law : Lawful X img U) (hb : Globalenvs.Genv.find_symbol (kge fs img pc).genv_genv (kid fs 1) = some b)
    (n : Nat) : ∀ {S T t}, Smallstep.forever_reactive (step2 (outer U)) (kge fs img pc) S T → On fs img pc X U b s0 S t →
      ∃ (t1 : List event) (T1 : traceinf) (S' : state), n ≤ t1.length ∧ T = Eappinf t1 T1 ∧ On fs img pc X U b s0 S' (t ++ t1) := by
  induction n with
  | zero => intro S T t f o; exact ⟨[], T, S, Nat.zero_le _, rfl, by rw [List.append_nil]; exact o⟩
  | succ n ih =>
    intro S T t f
    refine Smallstep.forever_reactive_casesOn (motive := fun S T => On fs img pc X U b s0 S t → ∃ (t1 : List event) (T1 : traceinf) (S' : state), n + 1 ≤ t1.length ∧ T = Eappinf t1 T1 ∧ On fs img pc X U b s0 S' (t ++ t1))
      (fun S S1 (t1 : List event) T1 st ne f o => ?_) f
    obtain ⟨t2, T2, S2, l, e, o2⟩ := ih f (o.star comp law hb st)
    refine ⟨t1 ++ t2, T2, S2, ?_, ?_, by rw [← List.append_assoc]; exact o2⟩
    · cases t1 with
      | nil => exact absurd rfl ne
      | cons a t1 => rw [List.length_append, List.length_cons]; omega
    · rw [e]; exact (Eappinf_assoc t1 t2 T2).symm

/-- **The kernel as a whole program, in Clight.**  Let the programs in user mode do whatever the processor allows (`Lawful`).  Then the program starts as `Boots` says, and
    every behaviour is one of two: it shows a finite history of the running system, with the characters that programs write and read, at the end of which no program can run any more, and returns 0; or it shows an infinite
    one, that is, after any number of events what can be seen is a history, perhaps with one of these still due.  So it is never undefined, and it always comes back to the programs: no panic, no endless loop inside the kernel. -/
theorem kernel_behaves (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (semantics2 (outer U) (progK fs img pc)) beh) : ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧
      ((∃ t s, beh = .Terminates t (I 0) ∧ Told X img U s0 t s ∧ s.c = 0) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, Sofar X img U s0 ((List.range n).map T)) := by
  obtain ⟨b, hb, hd⟩ := k_find (fs := fs) (img := img) (pc := pc) (.tail _ (.head _))
  obtain ⟨⟨S0, i0⟩, start⟩ := k_start X comp hi hp hb hd
  cases h with
  | program_goes_initially_wrong no => exact absurd i0 (no _)
  | program_runs S _ hs hbeh =>
    obtain ⟨k, S1, s0, st, B, H⟩ := start (xi := outer U) S hs
    have o : On fs img pc X U b s0 S [] := head_on comp law hb (.nil _) st H
    refine ⟨s0, B, ?_⟩
    cases hbeh with
    | state_terminates t S' r st fin =>
      have o := o.star comp law hb st
      cases fin
      rcases o.go with ⟨_, _, q⟩ | ⟨m, s, e, h, z⟩
      · cases q
      · cases e; exact .inl ⟨t, s, rfl, h, z⟩
    | state_diverges t S' st f => exact absurd f (o.star comp law hb st).speaks
    | state_reacts T f =>
      refine .inr ⟨T, rfl, fun n => ?_⟩
      obtain ⟨t1, T1, S', l, rfl, o⟩ := On.reacts comp law hb n f o
      rw [inf_take _ _ l]
      exact o.sofar.start (List.take_append_drop n t1).symm
    | state_goes_wrong t S' st no nf =>
      rcases (o.star comp law hb st).go with ⟨_, _, q⟩ | ⟨m, s, rfl, _⟩
      · exact absurd q (no _ _)
      · exact absurd (.intro _ _) (nf (I 0))
/-- the event `e` occurs in a behaviour -/
def Shows : program_behavior → event → Prop
  | .Terminates t _, e | .Diverges t, e | .Goes_wrong t, e => List.Mem e t
  | .Reacts T, e => ∃ n, T n = e
/-- **What one can see of the kernel at any time.**  Every event of every behaviour writes a character or reads one, or the kernel rests, or it is a hand-over, and then it shows a state of the running system of `Trap.lean`, so that all
    theorems there apply to it.  For example: as long as the first process `q` hasn't ended (`Stays`), it still finds the image where it was put, and can execute it. -/
theorem kernel_always (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (semantics2 (outer U) (progK fs img pc)) beh) : ∃ s0 q, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Trap.Running 0 s0 q ∧
      ∀ e, Shows beh e → (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ (∃ r, e = restE r) ∨ ∃ w c r as, e = handover userName 131479 w c r ∧ u64n c ≠ 0 ∧
      Trap.Life 0 s0 as (machOf X img w c) ∧ Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c) ∧
      (Trap.Stays 0 q s0 (machOf X img w c) → ∀ va, pc / 4096 ≤ va / 4096 → va / 4096 < pc / 4096 + 16 → Trap.sees 0 (machOf X img w c) q va .exec = some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8))) := by
  obtain ⟨s0, B, K⟩ := kernel_behaves comp law hi hp h
  obtain ⟨R, q, run, _, _, V⟩ := Trap.boot_runs B hp
  have Im := (Trap.image_only (p := 0) hi).1
  refine ⟨s0, q, B, run, fun e he => ?_⟩
  have : ∃ t, Sofar X img U s0 t ∧ e ∈ t := by
    rcases K with ⟨t, s, rfl, g, _⟩ | ⟨T, rfl, g⟩
    · exact ⟨t, .told g, he⟩
    · obtain ⟨n, rfl⟩ := he
      exact ⟨_, g (n + 1), List.mem_map.2 ⟨n, List.mem_range.2 (Nat.lt_succ_self n), rfl⟩⟩
  obtain ⟨t, g, m⟩ := this
  rcases g.kinds e m with ⟨w, c, r, rfl⟩ | k | k | k
  · obtain ⟨_, s, S⟩ := g.story
    obtain ⟨w', c', r', as, e, z, l⟩ := (S.shows R).2 _ (List.mem_filter.2 ⟨m, isCall_handover⟩)
    exact .inr (.inr (.inr ⟨w', c', r', as, e, z, l, reached_life R l, fun L va h1 h2 => (Trap.text_stays R L run.1 ((V img Im va .exec).trans (if_pos ⟨h1, h2, nofun⟩))).2.2⟩))
  · exact .inl k
  · exact .inr (.inl k)
  · exact .inr (.inr (.inl k))
/-- **There is always room for everybody**, whenever programs run: what each process, present or future, lacks to 12 frames is free, all of it at once.  (`Trap.never_starved` says what that means for a program.) -/
theorem kernel_room (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (semantics2 (outer U) (progK fs img pc)) beh) {e} (he : Shows beh e) : (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ (∃ r, e = restE r) ∨ ∃ w c r, e = handover userName 131479 w c r ∧
      sums (fun q => 12 - Trap.frames 0 (machOf X img w c).h q) 16 ≤ nfree 0 (machOf X img w c).h := by
  obtain ⟨_, _, _, _, K⟩ := kernel_always comp law hi hp h
  exact (K e he).imp id (Or.imp id (Or.imp id fun ⟨w, c, r, _, q, _, _, R, _⟩ => ⟨w, c, r, q, Trap.room R⟩))
/-- `t` is what a behaviour has shown at some moment -/
def Seen : program_behavior → List event → Prop
  | .Terminates t' _, t | .Diverges t', t | .Goes_wrong t', t => ∃ t2, (t' : List event) = t ++ t2
  | .Reacts T, t => ∃ n, t = (List.range n).map T
/-- **The console.**  At every moment, the characters written so far are those that programs have asked for with system call 7, each once and in the same order (`Trap.Prints`); only the last one may still be due, if the last
    event was a call of `user`.  In `o` each character has the number of the process that asked for it: `Trap.prints_asked` says what that means. -/
theorem kernel_prints (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (semantics2 (outer U) (progK fs img pc)) beh) : ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ ∀ t, Seen beh t → ∃ s as o, Trap.Prints 0 s0 as s o ∧
      (o.map Prod.snd = chars t ∨ ∃ t' w c r k, t = t' ++ [handover userName 131479 w c r] ∧ o.map Prod.snd = chars t ++ [k]) := by
  obtain ⟨s0, B, K⟩ := kernel_behaves comp law hi hp h
  refine ⟨s0, B, fun t m => ?_⟩
  rcases K with ⟨t1, s, rfl, g, _⟩ | ⟨T, rfl, g⟩
  · obtain ⟨t2, e⟩ := m; exact (g.start e).prints (Trap.boot_runs B hp).1
  · obtain ⟨n, rfl⟩ := m; exact (g n).prints (Trap.boot_runs B hp).1
/-- **Input and output.**  At every moment, what the kernel has written and what `getc` has answered so far is, in one order, what programs have asked for (`Trap.Talk`): each character that is written comes from the program that asked for this with system call 7,
    and each answer has gone to the program that asked for it with system call 8, which finds it in rdi (`Trap.talk_asked`, `Trap.call_reads`).  Only the last one may still be due, if the last event was a call of `user`. -/
theorem kernel_talks (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (semantics2 (outer U) (progK fs img pc)) beh) : ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ ∀ t, Seen beh t → ∃ s l, Trap.Talk 0 s0 s l ∧
      (l.map Prod.snd = ios t ∨ ∃ t' w c r e, t = t' ++ [handover userName 131479 w c r] ∧ l.map Prod.snd = ios t ++ [e]) := by
  obtain ⟨s0, B, K⟩ := kernel_behaves comp law hi hp h
  refine ⟨s0, B, fun t m => ?_⟩
  rcases K with ⟨t1, s, rfl, g, _⟩ | ⟨T, rfl, g⟩
  · obtain ⟨t2, e⟩ := m; exact (g.start e).talk
  · obtain ⟨n, rfl⟩ := m; exact (g n).talk
/-- **The program ends only when every process has ended**, and then every one of the 256 frames has been given back: `t` is a history whose last state is like that.  And everything has been written. -/
theorem kernel_exit (comp : compile halt progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {t r} (h : program_behaves (semantics2 (outer U) (progK fs img pc)) (.Terminates t r)) : r = I 0 ∧ ∃ s0 s, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Told X img U s0 t s ∧
      (∀ q, ¬ live 0 s.h q) ∧ nfree 0 s.h = 256 := by
  obtain ⟨s0, B, ⟨t', s, e, g, z⟩ | ⟨_, e, _⟩⟩ := kernel_behaves comp law hi hp h
  · cases e
    obtain ⟨as, l⟩ := (g.story.shows (Trap.boot_runs B hp).1).1
    exact ⟨rfl, s0, s, B, g, Trap.halts_empty (reached_life (Trap.boot_runs B hp).1 l) z⟩
  · cases e
end

/-! ## Worlds exist: any behaviour of programs is one -/
/-- something that a program does: it computes, or it writes a word; whatever is too large for a register is cut off -/
inductive UAct
  | comp (r : Nat → Nat)
  | write (va v : Nat)
def UAct.act : UAct → Trap.Act
  | .comp r => .comp fun i => r i % 2 ^ 64
  | .write va v => .write va (v % 2 ^ 64)
def UAct.run (s : Trap.Mach) : UAct → Trap.Mach
  | .comp r => { s with r := fun i => r i % 2 ^ 64 }
  | .write va v => Trap.cpuWrite 0 s va (v % 2 ^ 64)
/-- **The world in which the programs follow `plan`**: what they do until the next interrupt, and its reason, depending on all that is in the memory and the registers, and on `r` -/
def worldOf (X : X86.PMem) (img : Nat → Nat) (plan : Trap.Mach → eventval → List UAct × Nat) : World := fun ws c r =>
  let s := machOf X img (fun i => ws.getD i (L 0)) c
  let s1 := (plan s r).1.foldl UAct.run s
  (fun i => L (num (Trap.storeRegs 0 s1.r s1.h) i), L (plan s r).2)
/-- registers and memory words fit into 64 bits -/
def Fits (s : Trap.Mach) : Prop := (∀ i, s.r i < 2 ^ 64) ∧ ∀ a, num s.h a < 2 ^ 64
theorem num_arr {a n : Nat} {f : Nat → Nat} {h : Heap Val} {x : Nat} (hf : ∀ i, i < n → f i < 2 ^ 64) (hh : num h x < 2 ^ 64) : num (arr a n (fun i => ((f i : Nat) : Int)) h) x < 2 ^ 64 := by
  unfold num arr at *; dsimp only
  split
  · rename_i e; split at e
    · cases e; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Int.toNat_natCast _)) (hf _ (by omega))
    · rw [e] at hh; exact hh
  · decide
theorem UAct.fits {s} (F : Fits s) (a : UAct) : Fits (a.run s) := by
  cases a with
  | comp r => exact ⟨fun i => Nat.mod_lt _ (by decide), F.2⟩
  | write va v =>
    show Fits (Trap.cpuWrite 0 s va (v % 2 ^ 64))
    unfold Trap.cpuWrite; split
    · exact F
    · split
      · refine ⟨F.1, fun a => ?_⟩
        unfold num hset; dsimp only
        split
        · rename_i e; split at e
          · cases e; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Int.toNat_natCast _)) (Nat.mod_lt _ (by decide))
          · have := F.2 a; unfold num at this; rw [e] at this; exact this
        · decide
      · exact F
theorem run_all : ∀ (as : List UAct) {s : Trap.Mach}, s.c ≠ 0 → Fits s → Fits (as.foldl UAct.run s) ∧ Trap.Life 0 s (as.map UAct.act) (as.foldl UAct.run s)
  | [], s, _, F => ⟨F, .nil⟩
  | a :: as, s, nz, F => by
    have st : Trap.Step 0 s a.act (a.run s) := by
      cases a with
      | comp r => exact .comp nz fun i _ => Nat.mod_lt _ (by decide)
      | write va v => exact .write nz (Nat.mod_lt _ (by decide))
    have c : (a.run s).c = s.c := user_cr3 (.cons st .nil) (by intro b h; cases h with | head => cases a <;> exact fun _ => nofun | tail _ h => cases h)
    obtain ⟨g, l⟩ := run_all as (by rw [c]; exact nz) (UAct.fits F a)
    exact ⟨g, .cons st l⟩
/-- every plan makes a lawful world, so `kernel_behaves` speaks about every way in which programs can react to what they find -/
theorem worldOf_lawful (X : X86.PMem) (img : Nat → Nat) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (plan) : Lawful X img (worldOf X img plan) := by
  intro w c r nz
  have e : shown img (fun i => (wordsOf 131479 w).getD i (L 0)) = shown img w := by
    refine arr_congr fun i l => ?_
    unfold wordsOf; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l]; rfl
  have em : machOf X img (fun i => (wordsOf 131479 w).getD i (L 0)) c = machOf X img w c := by unfold machOf; rw [e]
  have F0 : ∀ a, num (shown img w) a < 2 ^ 64 := fun a => num_arr (fun i _ => u64n_lt _) (num_arr hi (show 0 < 2 ^ 64 by decide))
  obtain ⟨F, l⟩ := run_all (plan (machOf X img w c) r).1 (s := machOf X img w c) nz ⟨fun i => F0 _, F0⟩
  refine ⟨_, _, l, fun a h why => ?_, fun i _ => ?_⟩
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 h; cases b <;> nofun
  · show u64n (L (num _ i)) = _
    rw [em]; exact u64n_L (num_arr (fun i _ => F.1 i) (F.2 i))
/-! ## What a lawful world can't do -/
/-- a word of the kernel's structure that is neither in a frame nor one of the 18 registers stored in `frame` -/
def Own (i : Nat) : Prop := i < 4 ∨ 131076 ≤ i ∧ i < 131141 ∨ 131159 ≤ i ∧ i < 131479
theorem user_keeps {s as s1} (l : Trap.Life 0 s as s1) (u : ByUser as) {i : Nat} (h : Own i) : num s1.h i = num s.h i := by
  induction l with
  | nil => rfl
  | @cons s a s' as s'' m _ ih =>
    refine (ih fun a h => u a (.tail _ h)).trans ?_
    cases m with
    | comp => rfl
    | write =>
      unfold Trap.cpuWrite; split
      · rfl
      · split
        · unfold num hset; dsimp only
          rw [if_neg (fun e => by injection e with e; unfold Own at h; omega)]
        · rfl
    | trap => exact absurd rfl (u _ (.head _) _)
/-- **Programs don't get at the kernel's own data**: the bitmap of frames, the table of processes, who is running, who can run, and the registers of the others -/
theorem lawful_keeps {X : X86.PMem} {img : Nat → Nat} {U : World} (law : Lawful X img U) (w c r) (nz : u64n c ≠ 0) {i : Nat} (h : Own i) :
    (U (wordsOf 131479 w) c r).1 i = w i := by
  obtain ⟨as, s1, l, u, e⟩ := law w c r nz
  have hi : i < 131479 := by unfold Own at h; omega
  have e := e i hi
  have k := user_keeps l u h
  have a : num (Trap.storeRegs 0 s1.r s1.h) i = num s1.h i := by
    unfold num; rw [Trap.storeRegs, arr_ne (by unfold Own at h; omega)]
  have b : num (machOf X img w c).h i = u64n (w i) := by
    unfold machOf shown num arr; dsimp only
    rw [if_pos (by omega)]; exact Int.toNat_natCast _
  rw [a, k, b] at e
  rw [← L_u64n ((U _ c r).1 i), e, L_u64n]
/-- So `Lawful` excludes something: a world in which a program tells the kernel that somebody else is running -/
example (X : X86.PMem) (img : Nat → Nat) : ¬ Lawful X img fun ws _ _ => (fun i => if i = 131124 then L 5 else ws.getD i (L 0), L 1) := fun law => by
  have := lawful_keeps law (fun _ => L 0) (L 1) (.EVlong (L 0)) (by decide) (i := 131124) (.inr (.inl (by omega)))
  exact absurd (congrArg u64n this) (by decide)

#print axioms kernel_behaves
#print axioms kernel_always
#print axioms kernel_prints
#print axioms kernel_talks
#print axioms kernel_exit
#print axioms kernel_room
#print axioms worldOf_lawful
#print axioms lawful_keeps
end MIR.Cl.KernelMain
