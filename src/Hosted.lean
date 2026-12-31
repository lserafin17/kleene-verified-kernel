-- SPDX-License-Identifier: Apache-2.0
/-
  Start-up code and system calls for compiled programs, verified on the machine of `Solo.lean`.

  A compiled program expects a stack, static memory full of zeros, and functions `con_get` and `con_put` that somebody else has written.  Here is what is needed on this kernel, 72 bytes at the beginning of the image (`crt`):

    start:   mov  $1, %eax             # a page, to write, for static data (from below) and the stack (from above)
             mov  $0x410000, %edi
             mov  $1, %esi
             int  $128
             test %eax, %eax           # once more, if there was none
             jne  start
             mov  $0x410ff8, %esp      # the word there is 0, in place of a return address
             jmp  main                 # the first function of the compiled program, at 0x400048
    con_get: mov  $8, %eax             # a character, please
             int  $128
             cmp  $255, %rdi           # 256: there is none
             ja   wait
             mov  %rdi, %rax
             ret
    wait:    mov  $10, %eax            # sleep until something is typed
             int  $128
             jmp  con_get
    con_put: mov  $7, %eax
             int  $128
             ret

  Nothing is known here about a compiler.  `Body` says what is asked of the compiled code, wherever it is, and `Hosts` that it is behind these bytes: from every state that it can be in (`B`), with a list `T` of the calls so far, every way leads to a call, and after a call with any answer it is in such a state again.  So it has to be a program that never ends: there is nothing to which it could return.
  `Hosts.inv`: then, whatever the kernel answers, the whole program is always on its way to its next system call.  So it is safe (`Hosts.safe`), and what it has written and read are the calls of the compiled code (`Hosts.calls`); when it asks for a character, there is no call that hasn't been carried out (`Hosts.asks`).  It never computes for ever without a system call (`Hosts.speaks`), and whatever is typed, there is a run on which it is read (`Hosts.can`).
  `asm/Guest.lean` proves `Hosts` for programs that the verified compiler has made.  `Piped.lean` has other bytes around such a program, which make a pipe of two of them.
-/
import Parrot
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Solo.Hosted
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open OneCpu (W)
open Decode (Ins Bytes decode)
open Solo.Parrot (base read written read_app written_app)

/-! ## The bytes -/
/-- the start-up code and the two functions, and four bytes that are never executed -/
def crt : List Nat := [
  0xb8, 1, 0, 0, 0,  0xbf, 0, 0, 0x41, 0,  0xbe, 1, 0, 0, 0,  0xcd, 0x80,  0x85, 0xc0,  0x75, 0xeb,  0xbc, 0xf8, 0x0f, 0x41, 0,  0xe9, 0x29, 0, 0, 0,
  0xb8, 8, 0, 0, 0,  0xcd, 0x80,  0x48, 0x81, 0xff, 0xff, 0, 0, 0,  0x77, 4,  0x48, 0x89, 0xf8,  0xc3,  0xb8, 10, 0, 0, 0,  0xcd, 0x80,  0xeb, 0xe3,
  0xb8, 7, 0, 0, 0,  0xcd, 0x80,  0xc3,
  0, 0, 0, 0]
/-- the page for static data and the stack: its address, and its upper end -/
def dat : Nat := 4259840
def top : Nat := 4263936
/-- where the compiled program finds the two functions, and where it begins -/
def getA : Nat := base + 31
def putA : Nat := base + 60
def mainA : Nat := base + 72
/-- **The instructions in a list of bytes** that begins at `base` -/
def codeL (l : List Nat) : Machine.Code := fun a => if base ≤ a.toNat then (match decode (fun j => if j < 15 then l[a.toNat - base + j]? else none) a with
  | some (.x (.op o), n) => some (o, a + W n)
  | _ => none) else none
theorem codeL_next {l : List Nat} {s : View} (C : Solo.Code s base l) {o n} (h : codeL l s.ip = some (o, n)) : s.next = some (o, n) := by
  unfold codeL at h
  split at h
  · rename_i b
    split at h
    · rename_i o' k d
      cases h
      have e : s.ip = W (base + (s.ip.toNat - base)) := by rw [show base + (s.ip.toNat - base) = s.ip.toNat by omega, OneCpu.W_to]
      have := C.next (k := s.ip.toNat - base) e (o := o) (n := k) (by rw [← e]; exact d)
      rw [this, show base + (s.ip.toNat - base) + k = s.ip.toNat + k by omega, ← OneCpu.W_add, OneCpu.W_to]
    · cases h
  · cases h
/-- the list `l` begins with `crt` -/
def Begins (l : List Nat) : Prop := l.take 72 = crt
theorem Begins.at {l : List Nat} (h : Begins l) {j x : Nat} (e : crt[j]? = some x) : l[j]? = some x := by
  have : j < 72 := (List.getElem?_eq_some_iff.1 e).1
  rw [← h, List.getElem?_take_of_lt this] at e; exact e
theorem Begins.code {l : List Nat} (h : Begins l) {k : Nat} {o : Op} {n : Nat} (lt : k < 72) (d : decode (fun j => if j < 15 then crt[k + j]? else none) (W (base + k)) = some (.x (.op o), n)) : codeL l (W (base + k)) = some (o, W (base + (k + n))) := by
  have e : (W (base + k)).toNat = base + k := OneCpu.W_nat (by unfold base; omega)
  unfold codeL
  rw [e, if_pos (Nat.le_add_right _ _), show base + k - base = k by omega, Decode.decode_more d fun j x e => ?_]
  · dsimp only; rw [OneCpu.W_add, Nat.add_assoc]
  · split at e
    · rename_i j; rw [if_pos j]; exact h.at e
    · cases e

/-! ## Every way leads somewhere -/
/-- **Every way leads to `P`**, whatever the processor leaves in the flags where `Machine.lean` doesn't say it, and there is one: the processor can always go on until then -/
inductive Ways (rd wr : Word → Bool) (code : Machine.Code) (P : St × Word → Prop) : St × Word → Prop
  | here {x} : P x → Ways rd wr code P x
  | step {x} : (∃ y, Machine.Step rd wr code x y) → (∀ y, Machine.Step rd wr code x y → Ways rd wr code P y) → Ways rd wr code P x
section
variable {rd wr rd' wr' : Word → Bool} {code : Machine.Code} {P Q : St × Word → Prop}
theorem Ways.imp {x} (h : Ways rd wr code P x) (i : ∀ y, P y → Ways rd wr code Q y) : Ways rd wr code Q x := by
  induction h with
  | here p => exact i _ p
  | step a _ ih => exact .step a ih
/-- one instruction -/
theorem Ways.one {o n a} {s : St} (c : code a = some (o, n)) (h : ∀ any, ∃ y, exec ⟨rd, wr, any⟩ n o s = some y ∧ Ways rd wr code P y) : Ways rd wr code P (s, a) := by
  refine .step ?_ fun y g => ?_
  · obtain ⟨y, e, _⟩ := h ⟨false, false, false, false⟩; exact ⟨y, .go c e⟩
  · cases g with
    | go c' e => cases c.symm.trans c'; obtain ⟨y', e', q⟩ := h _; cases e.symm.trans e'; exact q
theorem may_more {p q : Word → Bool} (h : ∀ a, p a = true → q a = true) : ∀ {n a}, may p n a = true → may q n a = true := fun {n} => by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro a g; unfold may at g ⊢; rw [Bool.and_eq_true] at g ⊢; exact ⟨h _ g.1, ih g.2⟩
/-- the processor does the same where it may read and write more -/
theorem exec_more (hr : ∀ a, rd a = true → rd' a = true) (hw : ∀ a, wr a = true → wr' a = true) {any nxt o s r} (e : exec ⟨rd, wr, any⟩ nxt o s = some r) : exec ⟨rd', wr', any⟩ nxt o s = some r := by
  cases o <;> simp only [exec] at e ⊢ <;> first
    | exact e
    | (repeat' split at e) <;> first
      | (cases e; done)
      | (rw [if_pos (may_more hw ‹_›)]; exact e)
      | (rw [if_pos (may_more hr ‹_›)]; exact e)
      | (rw [if_pos (may_more hr ‹_›), if_pos (may_more hw ‹_›)]; exact e)
      | (rw [if_pos ⟨may_more hr (And.left ‹_ ∧ _›), may_more hw (And.right ‹_ ∧ _›)⟩]; exact e)
/-- whether an instruction has a result doesn't depend on what it leaves in the flags -/
theorem exec_any {any any' nxt o s r} (e : exec ⟨rd, wr, any⟩ nxt o s = some r) : ∃ r', exec ⟨rd, wr, any'⟩ nxt o s = some r' := by
  cases o <;> simp only [exec] at e ⊢ <;> first
    | exact ⟨_, rfl⟩
    | (repeat' split at e) <;> first
      | (cases e; done)
      | (rw [if_pos ‹_›]; exact ⟨_, rfl⟩)
      | (rw [if_pos ‹_›, if_pos ‹_›]; exact ⟨_, rfl⟩)
      | (simp_all; done)
theorem Ways.more {x} (hr : ∀ a, rd a = true → rd' a = true) (hw : ∀ a, wr a = true → wr' a = true) (l : Ways rd wr code P x) : Ways rd' wr' code P x := by
  induction l with
  | here p => exact .here p
  | step a _ ih =>
    obtain ⟨y, a⟩ := a
    refine .step ⟨y, ?_⟩ fun z g => ih z ?_
    · cases a with | go c e => exact .go c (exec_more hr hw e)
    · cases a with
      | go c e =>
        cases g with
        | go c' e' =>
          cases c.symm.trans c'
          obtain ⟨z', e2⟩ := exec_any (any' := _) e
          cases (exec_more hr hw e2).symm.trans e'
          exact .go c e2
end

/-! ## What is asked of the compiled code -/
/-- a call: `con_get` has answered with this character, or `con_put` was called with this number in edi -/
inductive Ask | got (c : Nat) | put (n : Nat)
def gots (T : List Ask) : List Nat := T.filterMap fun | .got c => some c | _ => none
def puts (T : List Ask) : List Nat := T.filterMap fun | .put n => some (n % 256) | _ => none
/-- the registers that a function leaves as they are: rbx, rbp, r12 to r15 -/
def saved : List Reg := [1, 6, 12, 13, 14, 15]
/-- **These registers, rsp and the page of data and stack are the same**; anything else may differ -/
structure Near (a b : St) : Prop where
  sp : a.g Machine.rsp = b.g Machine.rsp
  g : ∀ r ∈ saved, a.g r = b.g r
  mem : ∀ x : Word, x.toNat / 4096 = dat / 4096 → a.mem x = b.mem x
/-- the address to which `ret` goes -/
def backTo (s : St) : Word := BitVec.ofNat 64 (rdN s.mem 8 (s.g Machine.rsp))
/-- a function that was called in the state `s` has returned in the state `s'`, with `v` in rax: rsp is 8 bytes higher, and the registers `saved` and the page of data and stack are as they were; the other registers, the flags and other memory may have changed -/
structure Returned (s s' : St) (v : Word) : Prop where
  ax : s'.g 0 = v
  sp : s'.g Machine.rsp = s.g Machine.rsp + 8
  g : ∀ r ∈ saved, s'.g r = s.g r
  mem : ∀ x : Word, x.toNat / 4096 = dat / 4096 → s'.mem x = s.mem x
/-- **Compiled code in the bytes `l`**, whatever else is there: it reads and writes only where `rd` and `wr` say, in the page of its data and its stack; `B T z`: it can be in the state `z`, after the calls `T` -/
structure Body (l : List Nat) (rd wr : Word → Bool) (B : List Ask → St × Word → Prop) : Prop where
  rd_ : ∀ a, rd a = true → a.toNat / 4096 = dat / 4096
  wr_ : ∀ a, wr a = true → a.toNat / 4096 = dat / 4096
  /-- it can begin when the page is full of zeros, with rsp at its last word -/
  init : ∀ s : St, s.g Machine.rsp = W (top - 8) → (∀ j, j < 4096 → s.mem (W (dat + j)) = 0) → B [] (s, W mainA)
  /-- every way leads to a call, with a return address where it should be -/
  go : ∀ {T z}, B T z → Ways rd wr (codeL l) (fun y => B T y ∧ (y.2 = W getA ∨ y.2 = W putA) ∧ may rd 8 (y.1.g Machine.rsp) = true) z
  got : ∀ {T s s'} {c : Nat}, B T (s, W getA) → c < 256 → Returned s s' (W c) → B (T ++ [.got c]) (s', backTo s)
  put : ∀ {T s s'}, B T (s, W putA) → Returned s s' 0 → B (T ++ [.put ((s.g 5).toNat % 2 ^ 32)]) (s', backTo s)
/-- **The compiled code behind `crt`**, `l` being all of it -/
structure Hosts (l : List Nat) (rd wr : Word → Bool) (B : List Ask → St × Word → Prop) : Prop extends Body l rd wr B where
  begins : Begins l
  len : l.length ≤ 65536

/-! ## The program is always on its way to its next system call -/
/-- before the page is there: it asks for it -/
def Asks0 (y : St × Word) : Prop := y.2 = W (base + 15) ∧ y.1.g 0 = 1 ∧ y.1.g 5 = W dat ∧ y.1.g 4 = 1
/-- afterwards: the three places with `int 128`, and what is there -/
def At (rd : Word → Bool) (B : List Ask → St × Word → Prop) (T : List Ask) (y : St × Word) : Prop :=
  (∃ s, B T (s, W getA) ∧ may rd 8 (s.g Machine.rsp) = true ∧ Near y.1 s ∧ (y.2 = W (base + 36) ∧ y.1.g 0 = 8 ∨ y.2 = W (base + 56) ∧ y.1.g 0 = 10)) ∨
  (∃ s, B T (s, W putA) ∧ may rd 8 (s.g Machine.rsp) = true ∧ Near y.1 s ∧ y.1.g 5 = s.g 5 ∧ y.2 = W (base + 65) ∧ y.1.g 0 = 7)
section
variable {l : List Nat} {rd wr : Word → Bool} {B : List Ask → St × Word → Prop} {s0 : View}
/-- the program is where the kernel starts it, and nobody may write there -/
structure Placed (l : List Nat) (s0 : View) : Prop where
  code : Solo.Code s0 base l
  ip : s0.ip = W base
  rom : ∀ a, s0.wr a = false
/-- with the page -/
def paged (s0 : View) : View := s0.page (dat / 4096) true
/-- **The invariant**: either it hasn't got its page yet, or it has had the calls `T`, exactly these characters have been read and written, and every way leads to the next `int 128` -/
def Inv (l : List Nat) (rd : Word → Bool) (B : List Ask → St × Word → Prop) (s0 : View) (es : List Io) (s : View) : Prop := Solo.Code s base l ∧
  (es = [] ∧ (s.rd = s0.rd ∧ s.wr = s0.wr ∧ s.ex = s0.ex) ∧ Ways s.rd s.wr (codeL l) Asks0 (s.st, s.ip) ∨
   ∃ T, (s.rd = (paged s0).rd ∧ s.wr = (paged s0).wr ∧ s.ex = (paged s0).ex) ∧ read es = gots T ∧ written es = puts T ∧ Ways s.rd s.wr (codeL l) (At rd B T) (s.st, s.ip))
/-- the instructions of `crt` -/
theorem crt_code (h : Begins l) :
    (codeL l (W base) = some (.imm .l 0 1, W (base + 5)) ∧ codeL l (W (base + 5)) = some (.imm .l 5 (W dat), W (base + 10)) ∧ codeL l (W (base + 10)) = some (.imm .l 4 1, W (base + 15)) ∧ codeL l (W (base + 17)) = some (.test .l 0 0, W (base + 19)) ∧
     codeL l (W (base + 19)) = some (.jcc .ne (W base), W (base + 21)) ∧ codeL l (W (base + 21)) = some (.imm .l 7 (W (top - 8)), W (base + 26)) ∧ codeL l (W (base + 26)) = some (.jmp (W mainA), W (base + 31))) ∧
    (codeL l (W getA) = some (.imm .l 0 8, W (base + 36)) ∧ codeL l (W (base + 38)) = some (.cmpi .q 5 255, W (base + 45)) ∧ codeL l (W (base + 45)) = some (.jcc .a (W (base + 51)), W (base + 47)) ∧ codeL l (W (base + 47)) = some (.mov .q 0 5, W (base + 50)) ∧ codeL l (W (base + 50)) = some (.ret, W (base + 51)) ∧
     codeL l (W (base + 51)) = some (.imm .l 0 10, W (base + 56)) ∧ codeL l (W (base + 58)) = some (.jmp (W getA), W (base + 60))) ∧
    codeL l (W putA) = some (.imm .l 0 7, W (base + 65)) ∧ codeL l (W (base + 67)) = some (.ret, W (base + 68)) :=
  ⟨⟨h.code (k := 0) (n := 5) (by decide) (by decide +kernel), h.code (k := 5) (n := 5) (by decide) (by decide +kernel), h.code (k := 10) (n := 5) (by decide) (by decide +kernel), h.code (k := 17) (n := 2) (by decide) (by decide +kernel),
     h.code (k := 19) (n := 2) (by decide) (by decide +kernel), h.code (k := 21) (n := 5) (by decide) (by decide +kernel), h.code (k := 26) (n := 5) (by decide) (by decide +kernel)⟩,
   ⟨h.code (k := 31) (n := 5) (by decide) (by decide +kernel), h.code (k := 38) (n := 7) (by decide) (by decide +kernel), h.code (k := 45) (n := 2) (by decide) (by decide +kernel), h.code (k := 47) (n := 3) (by decide) (by decide +kernel), h.code (k := 50) (n := 1) (by decide) (by decide +kernel),
     h.code (k := 51) (n := 5) (by decide) (by decide +kernel), h.code (k := 58) (n := 2) (by decide) (by decide +kernel)⟩,
   h.code (k := 60) (n := 5) (by decide) (by decide +kernel), h.code (k := 67) (n := 1) (by decide) (by decide +kernel)⟩
/-- **One step** of a program that is on its way to `Q`: it is there, or it makes one more instruction of its code, writes and reads nothing, and is still on its way -/
theorem ways_step {Q : St × Word → Prop} {s s' : View} {e : List Io} (C : Solo.Code s base l) (ro : ∀ j, j < l.length → s.wr (W (base + j)) = false) (h : Ways s.rd s.wr (codeL l) Q (s.st, s.ip)) (g : Step s e s') :
    Q (s.st, s.ip) ∨ e = [] ∧ (s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.ex = s.ex) ∧ Solo.Code s' base l ∧ Ways s'.rd s'.wr (codeL l) Q (s'.st, s'.ip) := by
  generalize ez : (s.st, s.ip) = z at h
  cases h with
  | here q => exact .inl (ez ▸ q)
  | step a k =>
    subst ez
    obtain ⟨y, a⟩ := a
    cases a with
    | go c _ =>
      obtain ⟨rfl, any, st, ip, x, rfl⟩ := g.known (codeL_next C c)
      refine .inr ⟨rfl, ⟨rfl, rfl, rfl⟩, fun j v hj => ⟨(C j v hj).1, ?_⟩, k _ (.go c x)⟩
      rw [← (C j v hj).2]
      refine congrArg _ (Classical.byContradiction fun ne => ?_)
      have := exec_where x ne
      cases (ro j (List.getElem?_eq_some_iff.1 hj).1).symm.trans this
theorem g_put {n : Nat} {s : St} {r q : Reg} {v : BitVec n} : (s.put r v).g q = if q = r then v.setWidth 64 else s.g q := rfl
/-- from the beginning to the question for a page -/
theorem to_ask {rd wr : Word → Bool} (h : Begins l) (s : St) : Ways rd wr (codeL l) Asks0 (s, W base) := by
  obtain ⟨⟨c0, c1, c2, _⟩, _⟩ := crt_code h
  exact .one c0 fun _ => ⟨_, rfl, .one c1 fun _ => ⟨_, rfl, .one c2 fun _ => ⟨_, rfl, .here ⟨rfl, rfl, rfl, rfl⟩⟩⟩⟩
/-- **From every state of the compiled code** to its next system call -/
theorem saved_ne {r : Reg} (h : r ∈ saved) : r ≠ 0 ∧ r ≠ 5 ∧ r ≠ Machine.rsp := by revert r; decide
/-- a register that a function may use has another value -/
theorem Near.put {a b : St} {n : Nat} (N : Near a b) (r : Reg) (v : BitVec n) (h : r = 0 ∨ r = 5) : Near (a.put r v) b :=
  ⟨(if_neg (by rcases h with rfl | rfl <;> decide)).trans N.sp, fun q m => (if_neg (by rcases h with rfl | rfl; exact (saved_ne m).1; exact (saved_ne m).2.1)).trans (N.g q m), N.mem⟩
/-- so do the flags -/
theorem Near.fl {a b : St} (N : Near a b) (f : Flags) : Near { a with fl := f } b := ⟨N.sp, N.g, N.mem⟩
theorem Near.refl (s : St) : Near s s := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Hosts.fwd (H : Hosts l rd wr B) {rd' wr' : Word → Bool} (hr : ∀ a, rd a = true → rd' a = true) (hw : ∀ a, wr a = true → wr' a = true) {T z} (b : B T z) : Ways rd' wr' (codeL l) (At rd B T) z := by
  obtain ⟨_, ⟨c2, _⟩, c3, _⟩ := crt_code H.begins
  refine ((H.go b).more hr hw).imp fun ⟨s, a⟩ ⟨b, h, m⟩ => ?_
  rcases h with rfl | rfl
  · exact .one c2 fun _ => ⟨_, rfl, .here (.inl ⟨s, b, m, (Near.refl s).put 0 _ (.inl rfl), .inl ⟨rfl, rfl⟩⟩)⟩
  · exact .one c3 fun _ => ⟨_, rfl, .here (.inr ⟨s, b, m, (Near.refl s).put 0 _ (.inl rfl), rfl, rfl, rfl⟩)⟩
theorem Begins.call {s : View} (h : Begins l) (C : Solo.Code s base l) {k : Nat} (e : s.ip = W (base + k)) (e0 : crt[k]? = some 0xcd) (e1 : crt[k + 1]? = some 0x80) : s.calls := C.calls e (h.at e0) (h.at e1)
theorem ip2 {s : View} {k : Nat} (e : s.ip = W (base + k)) : s.ip + 2 = W (base + (k + 2)) := by rw [e]; exact OneCpu.W_add _ 2
theorem test_zero (a : Word) (h : a.toNat < 2 ^ 32) : (a.setWidth 32 &&& a.setWidth 32 == 0#32) = decide (a = 0) := by
  rw [BitVec.and_self]
  by_cases c : a = 0
  · subst c; rfl
  · rw [decide_eq_false c]
    refine beq_eq_false_iff_ne.2 fun e => c (BitVec.eq_of_toNat_eq ?_)
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h] at this; exact this
theorem paged_more (H : Hosts l rd wr B) (s0 : View) : (∀ a, rd a = true → (paged s0).rd a = true) ∧ ∀ a, wr a = true → (paged s0).wr a = true :=
  ⟨fun a h => if_pos (H.rd_ a h), fun a h => if_pos (H.wr_ a h)⟩
/-- the code isn't in the page for data -/
theorem off_page (H : Hosts l rd wr B) {j : Nat} (h : j < l.length) : ¬ (W (base + j)).toNat / 4096 = dat / 4096 := by
  have := H.len; unfold base dat; rw [OneCpu.W_nat (by omega)]; omega
theorem gots_app (a b : List Ask) : gots (a ++ b) = gots a ++ gots b := List.filterMap_append
theorem puts_app (a b : List Ask) : puts (a ++ b) = puts a ++ puts b := List.filterMap_append
/-- **The page has come**: the stack is empty, and the compiled code begins -/
theorem Hosts.begin (H : Hosts l rd wr B) (s : St) (ax : s.g 0 = 0) (z : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s.mem a = 0) : Ways (paged s0).rd (paged s0).wr (codeL l) (At rd B []) (s, W (base + 17)) := by
  obtain ⟨⟨_, _, _, c3, c4, c5, c6⟩, _⟩ := crt_code H.begins
  refine .one c3 fun _ => ⟨_, rfl, .one c4 fun _ => ⟨_, rfl, ?_⟩⟩
  have f : Machine.Cond.ne.holds (Machine.andFlags (s.get 32 0) (s.get 32 0)) = false := by unfold St.get; rw [ax]; rfl
  dsimp only
  rw [if_neg (by rw [f]; decide)]
  refine .one c5 fun _ => ⟨_, rfl, .one c6 fun _ => ⟨_, rfl, H.fwd (paged_more H s0).1 (paged_more H s0).2 (H.init _ ?_ fun j h => z _ ?_)⟩⟩
  · exact (show ((W (top - 8)).setWidth 32).setWidth 64 = W (top - 8) by decide)
  · rw [OneCpu.W_nat (by unfold dat; omega)]; unfold dat; omega
/-- a number in the page of data and stack -/
theorem rd_near {a b : St} (N : Near a b) (h : ∀ x, rd x = true → x.toNat / 4096 = dat / 4096) : ∀ {n : Nat} {x : Word}, may rd n x = true → rdN a.mem n x = rdN b.mem n x := fun {n} => by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro x m
    unfold may at m; rw [Bool.and_eq_true] at m
    unfold rdN; rw [N.mem x (h x m.1), ih m.2]
/-- the function has returned: what `ret` does -/
theorem Hosts.ret (H : Hosts l rd wr B) {k n : Nat} {st s : St} {T : List Ask} {v : Word} (c : codeL l (W (base + k)) = some (.ret, W (base + n))) (ax : st.g 0 = v) (N : Near st s) (m : may rd 8 (s.g Machine.rsp) = true)
    (b : ∀ s', Returned s s' v → B T (s', backTo s)) : Ways (paged s0).rd (paged s0).wr (codeL l) (At rd B T) (st, W (base + k)) := by
  have sp : st.g Machine.rsp = s.g Machine.rsp := N.sp
  refine .one c fun _ => ⟨(st.put Machine.rsp (st.g Machine.rsp + 8), backTo s), ?_, H.fwd (paged_more H s0).1 (paged_more H s0).2 (b _ ⟨?_, ?_, fun r n => ?_, N.mem⟩)⟩
  · dsimp only [exec]
    rw [if_pos (by rw [sp]; exact may_more (paged_more H s0).1 m)]
    unfold backTo; rw [sp]
    exact congrArg (fun x => some (_, BitVec.ofNat 64 x)) (rd_near N H.rd_ m)
  · rw [g_put, if_neg (by decide)]; exact ax
  · rw [g_put, if_pos rfl, BitVec.setWidth_eq, sp]
  · rw [g_put, if_neg (saved_ne n).2.2]; exact N.g r n
/-- **The invariant holds for ever** -/
theorem Inv.step (H : Hosts l rd wr B) (P : Placed l s0) {es e : List Io} {s s' : View} (I : Inv l rd B s0 es s) (g : Step s e s') : Inv l rd B s0 (es ++ e) s' := by
  obtain ⟨C, I⟩ := I
  obtain ⟨_, ⟨_, e1, e2, e3, e4, e5, e6⟩, _, p1⟩ := crt_code H.begins
  have two : ∀ {n : Nat} {x : Word}, x = W n → n < 100 → ∀ m : Nat, m < 100 → n ≠ m → x ≠ W m := fun h l m l' ne e => ne (by have := congrArg BitVec.toNat (h.symm.trans e); rwa [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this)
  have keep : ∀ {s' : View}, s'.st.mem = s.st.mem → s'.ex = s.ex → Solo.Code s' base l := fun a b j x h => by rw [a, b]; exact C j x h
  rcases I with ⟨rfl, R, w⟩ | ⟨T, R, r1, r2, w⟩
  · rcases ways_step C (fun j _ => by rw [R.2.1]; exact P.rom _) w g with q | ⟨rfl, R', C', w'⟩
    · -- the question for a page
      obtain ⟨ip, g0, g5, g4⟩ := q
      dsimp only at ip g0 g5 g4
      have c := H.begins.call C ip rfl rfl
      have g0 : s.st.g 0 = W 1 := g0
      cases g with
      | op e => rw [View.calls_next c] at e; cases e
      | out _ r => exact absurd r (two g0 (by decide) 7 (by decide) (by decide))
      | inp _ _ r => exact absurd r (two g0 (by decide) 8 (by decide) (by decide))
      | sleep _ r => exact absurd r (two g0 (by decide) 10 (by decide) (by decide))
      | page _ _ _ free =>
        have pg : (s.st.g 5).toNat / 4096 = dat / 4096 := by rw [g5]; decide
        have w1 : (s.st.g 4 != 0) = true := by rw [g4]; decide
        rw [pg, w1]
        refine ⟨fun j x h => ?_, .inr ⟨[], ⟨?_, ?_, ?_⟩, rfl, rfl, ?_⟩⟩
        · have o := off_page H (List.getElem?_eq_some_iff.1 h).1
          exact ⟨(if_neg o).trans (C j x h).1, (congrArg BitVec.toNat (if_neg o)).trans (C j x h).2⟩
        · unfold paged View.page View.back; rw [R.1]
        · unfold paged View.page View.back; rw [R.2.1]
        · unfold paged View.page View.back; rw [R.2.2]
        · have rr : ((s.back 0).page (dat / 4096) true).rd = (paged s0).rd := by unfold paged View.page View.back; rw [R.1]
          have rw_ : ((s.back 0).page (dat / 4096) true).wr = (paged s0).wr := by unfold paged View.page View.back; rw [R.2.1]
          rw [rr, rw_]
          rw [show ((s.back 0).page (dat / 4096) true).ip = W (base + 17) from ip2 ip]
          exact H.begin _ rfl fun a h => if_pos h
      | @full a _ _ n lt =>
        refine ⟨keep rfl rfl, .inl ⟨rfl, R, ?_⟩⟩
        rw [show (s.back a).ip = W (base + 17) from ip2 ip]
        obtain ⟨⟨_, _, _, c3, c4, _⟩, _⟩ := crt_code H.begins
        refine .one c3 fun _ => ⟨_, rfl, .one c4 fun _ => ⟨_, rfl, ?_⟩⟩
        have f : Machine.Cond.ne.holds (Machine.andFlags ((s.back a).st.get 32 0) ((s.back a).st.get 32 0)) = true := by
          show (!((s.back a).st.g 0).setWidth 32 &&& ((s.back a).st.g 0).setWidth 32 == 0#32) = true
          rw [show (s.back a).st.g 0 = a from BitVec.setWidth_eq a, test_zero a (by omega), decide_eq_false n]; rfl
        dsimp only
        rw [if_pos f]
        exact to_ask H.begins _
    · exact ⟨C', .inl ⟨rfl, ⟨R'.1.trans R.1, R'.2.1.trans R.2.1, R'.2.2.trans R.2.2⟩, w'⟩⟩
  · rcases ways_step C (fun j h => by rw [R.2.1]; exact (if_neg (off_page H h)).trans (P.rom _)) w g with q | ⟨rfl, R', C', w'⟩
    · rw [R.1, R.2.1] at w
      rcases q with ⟨z, b, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b, m, N, g5, ip, g0⟩ <;> dsimp only at ip g0
      · -- the question for a character
        have c := H.begins.call C ip rfl rfl
        have g0 : s.st.g 0 = W 8 := g0
        cases g with
        | op e => rw [View.calls_next c] at e; cases e
        | out _ r => exact absurd r (two g0 (by decide) 7 (by decide) (by decide))
        | sleep _ r => exact absurd r (two g0 (by decide) 10 (by decide) (by decide))
        | page _ r => exact absurd r (two g0 (by decide) 1 (by decide) (by decide))
        | full _ r => exact absurd r (two g0 (by decide) 1 (by decide) (by decide))
        | inp x _ _ =>
          have N' : Near ((s.back 0).st.put 5 x) z := (N.put 0 (0 : Word) (.inl rfl)).put 5 x (.inr rfl)
          have x5 : ((s.back 0).st.put 5 x).g 5 = x := BitVec.setWidth_eq x
          by_cases lt : x.toNat < 256
          · refine ⟨keep rfl rfl, .inr ⟨T ++ [.got x.toNat], R, ?_, ?_, ?_⟩⟩
            · rw [read_app, r1, gots_app]; exact congrArg _ (List.filterMap_cons_some (if_pos lt))
            · rw [written_app, r2, puts_app]; rfl
            · show Ways s.rd s.wr _ _ ((s.back 0).st.put 5 x, s.ip + 2)
              rw [R.1, R.2.1, ip2 ip]
              refine .one e1 fun _ => ⟨_, rfl, .one e2 fun _ => ⟨_, rfl, ?_⟩⟩
              dsimp only
              rw [if_neg (by
                have := Parrot.flag (((s.back 0).st.put 5 x).g 5)
                rw [x5] at this
                show ¬ Machine.Cond.a.holds (Machine.subFlags ((((s.back 0).st.put 5 x).g 5).setWidth 64) ((255 : Word).setWidth 64)) = true
                rw [BitVec.setWidth_eq, BitVec.setWidth_eq, x5, this]; omega)]
              refine .one e3 fun _ => ⟨_, rfl, H.ret (s := z) (v := W x.toNat) e4 ?_ ((N'.fl _).put 0 _ (.inl rfl)) m fun s' h => H.got b lt h⟩
              · show ((((s.back 0).st.put 5 x).g 5).setWidth 64).setWidth 64 = _
                rw [x5, BitVec.setWidth_eq, BitVec.setWidth_eq, OneCpu.W_to]
          · refine ⟨keep rfl rfl, .inr ⟨T, R, ?_, ?_, ?_⟩⟩
            · rw [read_app, r1, show read [.inp x.toNat] = [] from List.filterMap_cons_none (if_neg lt), List.append_nil]
            · rw [written_app, r2]; exact List.append_nil _
            · show Ways s.rd s.wr _ _ ((s.back 0).st.put 5 x, s.ip + 2)
              rw [R.1, R.2.1, ip2 ip]
              refine .one e1 fun _ => ⟨_, rfl, .one e2 fun _ => ⟨_, rfl, ?_⟩⟩
              dsimp only
              rw [if_pos (by
                have := Parrot.flag (((s.back 0).st.put 5 x).g 5)
                rw [x5] at this
                show Machine.Cond.a.holds (Machine.subFlags ((((s.back 0).st.put 5 x).g 5).setWidth 64) ((255 : Word).setWidth 64)) = true
                rw [BitVec.setWidth_eq, BitVec.setWidth_eq, x5, this]; omega)]
              exact .one e5 fun _ => ⟨_, rfl, .here (.inl ⟨z, b, m, (N'.fl _).put 0 _ (.inl rfl), .inr ⟨rfl, rfl⟩⟩)⟩
      · -- it sleeps, and asks again
        have c := H.begins.call C ip rfl rfl
        have g0 : s.st.g 0 = W 10 := g0
        cases g with
        | op e => rw [View.calls_next c] at e; cases e
        | out _ r => exact absurd r (two g0 (by decide) 7 (by decide) (by decide))
        | inp _ _ r => exact absurd r (two g0 (by decide) 8 (by decide) (by decide))
        | page _ r => exact absurd r (two g0 (by decide) 1 (by decide) (by decide))
        | full _ r => exact absurd r (two g0 (by decide) 1 (by decide) (by decide))
        | @sleep a _ _ _ =>
          rw [List.append_nil]
          refine ⟨keep rfl rfl, .inr ⟨T, R, r1, r2, ?_⟩⟩
          show Ways s.rd s.wr _ _ ((s.back a).st, s.ip + 2)
          rw [R.1, R.2.1, ip2 ip]
          obtain ⟨_, ⟨c2, _⟩, _⟩ := crt_code H.begins
          exact .one e6 fun _ => ⟨_, rfl, .one c2 fun _ => ⟨_, rfl, .here (.inl ⟨z, b, m, (N.put 0 a (.inl rfl)).put 0 _ (.inl rfl), .inl ⟨rfl, rfl⟩⟩)⟩⟩
      · -- a character is written
        have c := H.begins.call C ip rfl rfl
        have g0 : s.st.g 0 = W 7 := g0
        cases g with
        | op e => rw [View.calls_next c] at e; cases e
        | sleep _ r => exact absurd r (two g0 (by decide) 10 (by decide) (by decide))
        | inp _ _ r => exact absurd r (two g0 (by decide) 8 (by decide) (by decide))
        | page _ r => exact absurd r (two g0 (by decide) 1 (by decide) (by decide))
        | full _ r => exact absurd r (two g0 (by decide) 1 (by decide) (by decide))
        | out _ _ =>
          refine ⟨keep rfl rfl, .inr ⟨T ++ [.put ((z.g 5).toNat % 2 ^ 32)], R, ?_, ?_, ?_⟩⟩
          · rw [read_app, r1, gots_app]; rfl
          · rw [written_app, r2, puts_app]
            refine congrArg (puts T ++ ·) ?_
            show [(s.st.g 5).toNat % 256] = [(z.g 5).toNat % 2 ^ 32 % 256]
            rw [show s.st.g 5 = z.g 5 from g5, show (z.g 5).toNat % 2 ^ 32 % 256 = (z.g 5).toNat % 256 by omega]
          · show Ways s.rd s.wr _ _ ((s.back 0).st, s.ip + 2)
            rw [R.1, R.2.1, ip2 ip]
            exact H.ret (s := z) (v := 0) p1 rfl (N.put 0 (0 : Word) (.inl rfl)) m fun s' h => H.put b h
    · rw [List.append_nil]; exact ⟨C', .inr ⟨T, ⟨R'.1.trans R.1, R'.2.1.trans R.2.1, R'.2.2.trans R.2.2⟩, r1, r2, w'⟩⟩
theorem decode_none (a : Word) : decode (fun _ => none) a = none := rfl
/-- code is only where the list is -/
theorem codeL_in {l : List Nat} {a : Word} (h : codeL l a ≠ none) : base ≤ a.toNat ∧ a.toNat < base + l.length := by
  unfold codeL at h
  split at h
  · rename_i b
    refine ⟨b, Classical.byContradiction fun n => h ?_⟩
    rw [show (fun j => if j < 15 then l[a.toNat - base + j]? else none) = fun _ => none from funext fun j => by rw [List.getElem?_eq_none (by omega), ite_self], decode_none]
  · exact absurd rfl h
/-- in none of these states does the program do anything that is forbidden, or unknown in `Solo.lean` -/
theorem Inv.fine (H : Hosts l rd wr B) {es : List Io} {s : View} (I : Inv l rd B s0 es s) : s.Fine := by
  obtain ⟨C, I⟩ := I
  have len := H.len
  -- on its way
  have go : ∀ {Q : St × Word → Prop}, Ways s.rd s.wr (codeL l) Q (s.st, s.ip) → (Q (s.st, s.ip) → s.Fine) → s.Fine := fun {Q} w q => by
    generalize ez : (s.st, s.ip) = z at w
    cases w with
    | here h => exact q (ez ▸ h)
    | step a _ =>
      subst ez
      obtain ⟨y, a⟩ := a
      cases a with
      | go c e =>
        have := codeL_in (show codeL l s.ip ≠ none by rw [c]; nofun)
        exact ⟨by unfold base at this; omega, .inl ⟨_, _, codeL_next C c, fun any => by obtain ⟨_, e'⟩ := exec_any (any' := any) e; rw [e']; rfl⟩⟩
  have at_ : ∀ {k : Nat}, k < 72 → s.ip = W (base + k) → crt[k]? = some 0xcd → crt[k + 1]? = some 0x80 → (s.st.g 0 = 1 ∨ s.st.g 0 = 7 ∨ s.st.g 0 = 8 ∨ s.st.g 0 = 10) → s.Fine := fun {k} lt e e0 e1 h =>
    ⟨by rw [e, OneCpu.W_nat (by unfold base; omega)]; unfold base; omega, .inr ⟨H.begins.call C e e0 e1, by rw [ip2 e, OneCpu.W_nat (by unfold base; omega)]; unfold base; omega, h⟩⟩
  rcases I with ⟨_, _, w⟩ | ⟨T, _, _, _, w⟩
  · exact go w fun h => at_ (by decide) h.1 rfl rfl (.inl h.2.1)
  · refine go w fun h => ?_
    rcases h with ⟨_, _, _, _, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨_, _, _, _, _, ip, g0⟩
    · exact at_ (by decide) ip rfl rfl (.inr (.inr (.inl g0)))
    · exact at_ (by decide) ip rfl rfl (.inr (.inr (.inr g0)))
    · exact at_ (by decide) ip rfl rfl (.inr (.inl g0))
/-- **At any time**, whatever the kernel has answered, the invariant holds -/
theorem Hosts.inv (H : Hosts l rd wr B) (P : Placed l s0) {es : List Io} {s : View} (g : Steps s0 es s) : Inv l rd B s0 es s :=
  always (I := Inv l rd B s0) ⟨P.code, .inl ⟨rfl, ⟨rfl, rfl, rfl⟩, by rw [P.ip]; exact to_ask H.begins _⟩⟩ (fun _ _ _ _ => Inv.step H P) g
/-- **The program is safe**: it never makes a forbidden access and never does anything that `Solo.lean` doesn't cover -/
theorem Hosts.safe (H : Hosts l rd wr B) (P : Placed l s0) : Safe s0 := fun _ _ g => (H.inv P g).fine H
/-- **What it has written and read are the calls of the compiled code**, at any time: either there are none yet, or there is a state that this code can be in after them -/
theorem Hosts.calls (H : Hosts l rd wr B) (P : Placed l s0) {es : List Io} {s : View} (g : Steps s0 es s) : ∃ T, read es = gots T ∧ written es = puts T ∧ (T = [] ∨ ∃ z, B T z) := by
  obtain ⟨_, ⟨rfl, _⟩ | ⟨T, _, r1, r2, w⟩⟩ := H.inv P g
  · exact ⟨[], rfl, rfl, .inl rfl⟩
  · have : ∀ {rd' wr' code z}, Ways rd' wr' code (At rd B T) z → ∃ z, B T z := fun w => by
      induction w with
      | here h => rcases h with ⟨s, b, _⟩ | ⟨s, b, _⟩ <;> exact ⟨_, b⟩
      | step a _ ih => obtain ⟨y, a⟩ := a; exact ih y a
    exact ⟨T, r1, r2, .inr (this w)⟩
/-- **When it asks for a character**, these are the calls of the compiled code in a state in which it calls `con_get` -/
theorem Hosts.asks (H : Hosts l rd wr B) (P : Placed l s0) {es : List Io} {s : View} (g : Steps s0 es s) (c : s.calls) (g8 : s.st.g 0 = 8) : ∃ T z, read es = gots T ∧ written es = puts T ∧ B T (z, W getA) := by
  obtain ⟨C, I⟩ := H.inv P g
  have no : ∀ {Q : St × Word → Prop}, Ways s.rd s.wr (codeL l) Q (s.st, s.ip) → Q (s.st, s.ip) := fun {Q} w => by
    generalize ez : (s.st, s.ip) = z at w
    cases w with
    | here h => exact ez ▸ h
    | step a _ =>
      subst ez
      obtain ⟨y, a⟩ := a
      cases a with
      | go c' e => have := codeL_next C c'; rw [View.calls_next c] at this; cases this
  rcases I with ⟨_, _, w⟩ | ⟨T, _, r1, r2, w⟩
  · have := (no w).2.1; dsimp only at this; rw [g8] at this; exact absurd this (by decide)
  · rcases no w with ⟨z, b, _⟩ | ⟨_, _, _, _, _, _, g0⟩
    · exact ⟨T, z, r1, r2, b⟩
    · dsimp only at g0; rw [g8] at g0; exact absurd g0 (by decide)
end
/-- **It never computes for ever**: there is no endless run from any state that it gets to without a system call in it -/
theorem Hosts.speaks {l : List Nat} {rd wr : Word → Bool} {B : List Ask → St × Word → Prop} {s0 : View} (H : Hosts l rd wr B) (P : Placed l s0) {es : List Io} {s : View} (g : Steps s0 es s) :
    ¬ ∃ f : Nat → View, f 0 = s ∧ ∀ n, ¬ (f n).calls ∧ ∃ e, Step (f n) e (f (n + 1)) := by
  have key : ∀ {Q : St × Word → Prop} {rd' wr' : Word → Bool} {z : St × Word}, Ways rd' wr' (codeL l) Q z → (∀ {es} {s : View}, Steps s0 es s → Q (s.st, s.ip) → s.rd = rd' → s.calls) → ∀ {es} {s : View}, Steps s0 es s → s.rd = rd' → s.wr = wr' → (s.st, s.ip) = z →
      ¬ ∃ f : Nat → View, f 0 = s ∧ ∀ n, ¬ (f n).calls ∧ ∃ e, Step (f n) e (f (n + 1)) := fun {Q rd' wr' z} w => by
    induction w with
    | here q => rintro at_ es s g r1 r2 rfl ⟨f, rfl, k⟩; exact (k 0).1 (at_ g q r1)
    | step a _ ih =>
      rintro at_ es s g r1 r2 rfl ⟨f, rfl, k⟩
      obtain ⟨y, a⟩ := a
      cases a with
      | go c _ =>
        obtain ⟨_, e, h⟩ := k 0
        obtain ⟨rfl, any, st, ip, x, e1⟩ := h.known (codeL_next (H.inv P g).1 c)
        have g1 := g.snoc h
        refine ih _ (.go c (any := any) (s' := (st, ip)) (by rw [← r1, ← r2]; exact x)) at_ g1 (by rw [e1]; exact r1) (by rw [e1]; exact r2) (by rw [e1]) ⟨fun n => f (n + 1), rfl, fun n => k (n + 1)⟩
  obtain ⟨C, ⟨_, _, w⟩ | ⟨T, _, _, _, w⟩⟩ := H.inv P g
  · exact key w (fun g h _ => H.begins.call (H.inv P g).1 h.1 rfl rfl) g rfl rfl rfl
  · refine key w (fun g h _ => ?_) g rfl rfl rfl
    have C := (H.inv P g).1
    rcases h with ⟨_, _, _, _, ⟨ip, _⟩ | ⟨ip, _⟩⟩ | ⟨_, _, _, _, _, ip, _⟩ <;> exact H.begins.call C ip rfl rfl
/-! ## It does answer -/
/-- induction over a list from its end -/
theorem snoc_ind {α : Type} {P : List α → Prop} (n : P []) (s : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => exact n
  | cons x l ih => rw [List.reverse_cons]; exact s _ _ ih
/-- on its way to `Q`, it can get there -/
theorem to_there {l : List Nat} {Q : St × Word → Prop} {rd' wr' : Word → Bool} {z : St × Word} (w : Ways rd' wr' (codeL l) Q z) : ∀ {s : View}, Solo.Code s base l → (∀ j, j < l.length → s.wr (W (base + j)) = false) → s.rd = rd' → s.wr = wr' → (s.st, s.ip) = z →
    ∃ s', Steps s [] s' ∧ Q (s'.st, s'.ip) ∧ (s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.ex = s.ex) ∧ Solo.Code s' base l := by
  induction w with
  | here q => rintro s C _ _ _ rfl; exact ⟨s, .nil, q, ⟨rfl, rfl, rfl⟩, C⟩
  | step a k ih =>
    rintro s C ro r1 r2 rfl
    obtain ⟨y, a⟩ := a
    cases a with
    | @go _ _ o n any y c x =>
      obtain ⟨st, ip⟩ := y
      have x' : exec ⟨s.rd, s.wr, any⟩ n o s.st = some (st, ip) := by rw [r1, r2]; exact x
      have g : Step s [] { s with st := st, ip := ip } := .op (codeL_next C c) x'
      have C' : Solo.Code { s with st := st, ip := ip } base l := fun j v hj => ⟨(C j v hj).1, by
        rw [← (C j v hj).2]
        refine congrArg _ (Classical.byContradiction fun ne => ?_)
        cases (ro j (List.getElem?_eq_some_iff.1 hj).1).symm.trans (exec_where x' ne)⟩
      obtain ⟨s', S, q, R, C2⟩ := ih _ (.go c x) C' ro r1 r2 rfl
      exact ⟨s', (Steps.snoc .nil g).trans S, q, R, C2⟩
section
variable {l : List Nat} {rd wr : Word → Bool} {B : List Ask → St × Word → Prop} {s0 : View}
/-- **From everywhere it can get to the next question for a character**, without reading any: if it can't write for ever without reading (`most`: at most so many characters after these inputs) -/
theorem Hosts.to_ask (H : Hosts l rd wr B) (P : Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s0.rd a = false) {most : List Nat → Nat} (few : ∀ {T z}, B T z → (puts T).length ≤ most (gots T)) :
    ∀ (k : Nat) {es : List Io} {s : View}, Steps s0 es s → most (read es) - (written es).length < k → ∃ es' s', Steps s es' s' ∧ read es' = [] ∧ s'.calls ∧ s'.st.g 0 = 8 := fun k => by
  -- in the second phase
  have main : ∀ (k : Nat) {es : List Io} {s : View}, Steps s0 es s → most (read es) - (written es).length < k → s.rd = (paged s0).rd → ∃ es' s', Steps s es' s' ∧ read es' = [] ∧ s'.calls ∧ s'.st.g 0 = 8 := fun k => by
    induction k with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro es s g lt r
      obtain ⟨C, ⟨_, R, _⟩ | ⟨T, R, r1, r2, w⟩⟩ := H.inv P g
      · -- the rights are others there
        have a := congrFun (R.1.symm.trans r) (W dat)
        rw [free _ (by decide)] at a
        have b : (paged s0).rd (W dat) = true := (if_pos (show (W dat).toNat / 4096 = dat / 4096 by decide) : (if (W dat).toNat / 4096 = dat / 4096 then true else s0.rd (W dat)) = true)
        rw [b] at a; cases a
      have ro : ∀ {s' : View}, s'.wr = s.wr → ∀ j, j < l.length → s'.wr (W (base + j)) = false := fun e j h => by rw [e, R.2.1]; exact (if_neg (off_page H h)).trans (P.rom _)
      obtain ⟨s1, S1, q, R1, C1⟩ := to_there w C (ro rfl) rfl rfl rfl
      have g1 := g.trans S1; rw [List.append_nil] at g1
      obtain ⟨_, ⟨c2, _, _, _, _, _, e6⟩, _⟩ := crt_code H.begins
      rcases q with ⟨z, b, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b, m, N, g5, ip, g0⟩
      · exact ⟨[], s1, S1, rfl, H.begins.call C1 ip rfl rfl, g0⟩
      · -- it sleeps first
        have g2 : Step s1 [] (s1.back 0) := .sleep (H.begins.call C1 ip rfl rfl) g0 (by decide)
        have w2 : Ways s1.rd s1.wr (codeL l) (fun y => y.2 = W (base + 36) ∧ y.1.g 0 = 8) ((s1.back 0).st, (s1.back 0).ip) := by
          rw [show (s1.back 0).ip = W (base + 58) from ip2 ip]
          exact .one e6 fun _ => ⟨_, rfl, .one c2 fun _ => ⟨_, rfl, .here ⟨rfl, rfl⟩⟩⟩
        obtain ⟨s3, S3, q3, _, C3⟩ := to_there w2 (s := s1.back 0) C1 (ro R1.2.1) rfl rfl rfl
        exact ⟨[], s3, (S1.trans (.snoc .nil g2)).trans S3, rfl, H.begins.call C3 q3.1 rfl rfl, q3.2⟩
      · -- it writes a character
        have g2 := Step.out (s := s1) (H.begins.call C1 ip rfl rfl) g0
        have g3 := g1.snoc g2
        have e1 := read_app es [.out ((s1.st.g 5).toNat % 256)]
        have e2 := written_app es [.out ((s1.st.g 5).toNat % 256)]
        have e1 : read (es ++ [.out ((s1.st.g 5).toNat % 256)]) = read es := e1.trans (List.append_nil _)
        -- so there was room for one more
        have lt2 : (written es).length + 1 ≤ most (read es) := by
          obtain ⟨T', t1, t2, h⟩ := H.calls P g3
          rw [e1] at t1
          have : (written (es ++ [.out ((s1.st.g 5).toNat % 256)])).length = (written es).length + 1 := by rw [e2, List.length_append]; rfl
          rw [← this, t2, t1]
          rcases h with rfl | ⟨z, b⟩
          · rw [t2] at this; exact absurd this (Nat.succ_ne_zero _).symm
          · exact few b
        obtain ⟨es', s', S', no, c, g8⟩ := ih g3 (by rw [e1, e2, List.length_append]; show most (read es) - ((written es).length + 1) < k; omega) (R1.1.trans r)
        exact ⟨_, s', (S1.trans (.snoc .nil g2)).trans S', by rw [read_app, no]; rfl, c, g8⟩
  intro es s g lt
  obtain ⟨C, ⟨rfl, R, w⟩ | ⟨T, R, _⟩⟩ := H.inv P g
  · -- first it gets its page
    obtain ⟨s1, S1, ⟨ip, g0, g5, g4⟩, R1, C1⟩ := to_there w C (fun j h => by rw [R.2.1]; exact P.rom _) rfl rfl rfl
    dsimp only at ip g0 g5 g4
    have pg : (s1.st.g 5).toNat / 4096 = dat / 4096 := by rw [g5]; decide
    have g2 : Step s1 [] _ := .page (H.begins.call C1 ip rfl rfl) g0 (by rw [g5]; decide) fun a h => by rw [R1.1, R.1]; exact free a (h.trans pg)
    obtain ⟨es', s', S', no, c, g8⟩ := main k ((g.trans S1).snoc g2) lt (by rw [pg]; unfold paged View.page View.back; rw [R1.1, R.1])
    exact ⟨_, s', (S1.trans (.snoc .nil g2)).trans S', no, c, g8⟩
  · exact main k g lt R.1
/-- **Whatever is typed, there is a run on which exactly this is read**, up to the next question for a character -/
theorem Hosts.can (H : Hosts l rd wr B) (P : Placed l s0) (free : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s0.rd a = false) {most : List Nat → Nat} (few : ∀ {T z}, B T z → (puts T).length ≤ most (gots T)) (t : List Nat) (h : ∀ c ∈ t, c < 256) :
    ∃ es s, Steps s0 es s ∧ read es = t ∧ s.calls ∧ s.st.g 0 = 8 := by
  revert h
  refine snoc_ind (P := fun t => (∀ c ∈ t, c < 256) → ∃ es s, Steps s0 es s ∧ read es = t ∧ s.calls ∧ s.st.g 0 = 8) (fun _ => ?_) (fun t x ih h => ?_) t
  · obtain ⟨es, s, S, no, c, g8⟩ := H.to_ask P free few _ .nil (Nat.lt_succ_self _)
    exact ⟨_, s, S, no, c, g8⟩
  · obtain ⟨es, s, S, e, c, g8⟩ := ih fun c m => h c (List.mem_append_left _ m)
    have lt := h x (List.mem_append_right _ List.mem_cons_self)
    have S1 := S.snoc (.inp (W x) c g8)
    obtain ⟨es', s', S', no, c', g8'⟩ := H.to_ask P free few _ S1 (Nat.lt_succ_self _)
    refine ⟨_, s', S1.trans S', ?_, c', g8'⟩
    rw [read_app, no, List.append_nil, read_app, e]
    refine congrArg (t ++ ·) (List.filterMap_cons_some ?_)
    rw [OneCpu.W_nat (by omega)]; exact if_pos lt
end
/-- on the wire, where only characters are seen: the same characters have come in -/
theorem read_wire (es : List Io) : read (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) = read es := by
  unfold Parrot.read; rw [List.filterMap_filterMap]; congr 1; funext x
  cases x with
  | inp x => unfold MIR.Calls.Paging.Process.Trap.Entry.Port.onWire; dsimp only; split <;> simp_all
  | _ => rfl
/-- ... and gone out -/
theorem written_wire (es : List Io) : written (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) = (written es).map (· % 256) := by
  unfold Parrot.written; rw [List.filterMap_filterMap, List.map_filterMap]; congr 1; funext x
  cases x with
  | inp x => unfold MIR.Calls.Paging.Process.Trap.Entry.Port.onWire; dsimp only; split <;> rfl
  | _ => rfl
/-- the image `img`, 64-bit words, begins with the bytes `l` -/
def In (l : List Nat) (img : Nat → Nat) : Prop := ∀ j x, l[j]? = some x → img (j / 8) / 256 ^ (j % 8) % 256 = x
/-- an image that is these bytes, and zeros behind them -/
def word (l : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => l.getD a 0 % 256 + 256 * word l n (a + 1)
def imageOf (l : List Nat) (i : Nat) : Nat := word l 8 (8 * i)
theorem word_lt (l : List Nat) : ∀ n a, word l n a < 256 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, a => by unfold word; have := word_lt l n (a + 1); rw [Nat.pow_succ]; omega
theorem word_at (l : List Nat) : ∀ n a j, j < n → word l n a / 256 ^ j % 256 = l.getD (a + j) 0 % 256
  | n + 1, a, 0, _ => by show (l.getD a 0 % 256 + 256 * word l n (a + 1)) / 256 ^ 0 % 256 = l.getD a 0 % 256; rw [Nat.pow_zero, Nat.div_one]; omega
  | n + 1, a, j + 1, h => by
    unfold word
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul, show (l.getD a 0 % 256 + 256 * word l n (a + 1)) / 256 = word l n (a + 1) by omega, word_at l n (a + 1) j (by omega), show a + 1 + j = a + (j + 1) by omega]
theorem imageOf_in {l : List Nat} (b : l.all (fun x => decide (x < 256)) = true) : In l (imageOf l) ∧ ∀ i, imageOf l i < 2 ^ 64 := by
  refine ⟨fun j x h => ?_, fun i => word_lt l 8 _⟩
  have := of_decide_eq_true (List.all_eq_true.1 b x (List.mem_of_getElem? h))
  unfold imageOf
  rw [word_at l 8 _ _ (by omega), show 8 * (j / 8) + j % 8 = j by omega, List.getD_eq_getElem?_getD, h]
  exact Nat.mod_eq_of_lt this
/-- **So the first program is this one** -/
theorem first_placed {l : List Nat} {img : Nat → Nat} (len : l.length ≤ 65536) (h : In l img) : Placed l (first img) := by
  have rom : ∀ a, (first img).wr a = false := fun a => by
    show (imageAt img _ .write).isSome = false
    unfold imageAt; rw [if_neg (by rintro ⟨_, _, h⟩; exact h rfl)]; rfl
  refine ⟨fun j x e => ?_, rfl, rom⟩
  have lt : j < l.length := (List.getElem?_eq_some_iff.1 e).1
  have v : (W (base + j)).toNat = 4194304 + j := OneCpu.W_nat (by unfold base; omega)
  have s : ∀ a, a ≠ .write → imageAt img (W (base + j)).toNat a = some (img (j / 8)) := fun a n => by
    unfold imageAt
    rw [v, if_pos ⟨by omega, by omega, n⟩, show ((4194304 + j) / 4096 - 4194304 / 4096) * 512 + (4194304 + j) % 4096 / 8 = j / 8 by omega]
  constructor
  · show (imageAt img _ .exec).isSome = true
    rw [s .exec nofun]; rfl
  · show (byteOf (imageAt img _ .read) (W (base + j))).toNat = x
    rw [s .read nofun]
    unfold byteOf
    dsimp only
    rw [v, BitVec.toNat_ofNat, show (4194304 + j) % 8 = j % 8 by omega]; exact h j x e
end Solo.Hosted
#print axioms Solo.Hosted.Hosts.safe
#print axioms Solo.Hosted.Hosts.calls
#print axioms Solo.Hosted.Hosts.asks
#print axioms Solo.Hosted.Hosts.speaks
#print axioms Solo.Hosted.Hosts.can
