-- SPDX-License-Identifier: Apache-2.0
/-
  A pipe between two compiled programs, verified on the machine of `Many.lean`: the first one reads characters from outside, and what it writes the second one reads, which writes to the outside.  As with `|` in a shell, neither program knows of it: both call `con_get` and `con_put` as they do when they are alone (`Hosted.lean`), and only the bytes in front of them and behind them are others.

    in front of the first one (`headA`), at 0x400000          behind it (`tailA`), at 0x400e00
           jmp  start                                         start: mov  $1, %eax        # a page for messages
           (26 bytes that are never executed)                        mov  $0x420000, %edi
    con_get, at 0x40001f:                                            mov  $1, %esi
           mov  $8, %eax           # a character, please             int  $128
           int  $128                                                 test %rax, %rax
           cmp  $255, %rdi                                           jne  start
           ja   wait               # there is none            child: mov  $0x400000, %edi # the second program: a copy of the second page
           mov  %rdi, %rax                                           mov  $0x401000, %esi
           ret                                                       mov  $0, %eax
    wait:  mov  $10, %eax                                            int  $128
           int  $128                                                 cmp  $15, %rax
           jmp  con_get                                              ja   child           # there is no room
    con_put, at 0x40003c:                                            mov  $0x420008, %edi # its number
           jmp  put                                                  mov  %rax, (%rdi)
           (seven bytes that are never executed)              data:  mov  $1, %eax        # a page for data and stack
    the compiled program begins at 0x400048                          mov  $0x410000, %edi
                                                                     mov  $1, %esi
    in front of the second one (`headB`)                             int  $128
           jmp  start                                                test %rax, %rax
    con_get, at 0x40001f:                                            jne  data
           jmp  get                                                  mov  $0x410ff8, %esp
    con_put, at 0x40003c:                                            jmp  main            # 0x400048
           mov  $7, %eax                                      put:   movzbl %dil, %edi    # the character is the word
           int  $128                                                 mov  $0x420000, %esi
           ret                                                       mov  %rdi, (%rsi)
                                                              send:  mov  $0x420008, %edi
    behind it (`tailB`)                                              mov  (%rdi), %rdi    # to whom
           start, data: as in the first one, without `child`         mov  $1, %edx
    get:   mov  $0x420000, %edi                                      mov  $3, %eax
           mov  $256, %eax                                           int  $128            # a message of one word
           mov  %rax, (%rdi)       # 256: nothing has come           test %rax, %rax
           mov  $1, %esi                                             jne  send            # its window was closed
           mov  $2, %eax                                             ret
           int  $128               # open the window
    look:  mov  (%rdi), %rax
           cmp  $255, %rax
           ja   nap
           ret
    nap:   mov  $10, %eax          # sleep until a message has come
           int  $128
           jmp  look

  Both programs run at 0x400000, each in its own memory, with data and stack at 0x410000 and the word for messages at 0x420000.

    Part 1  the bytes, and that they are these instructions      Part 4  what follows (`safe`, `calls`, `waits`)
    Part 2  ways through them, to the next system call           Part 5  a run for every text (`can`)
    Part 3  the invariant, and that every step keeps it          Part 6  how the bytes are put together (`dress`), and the image

  Nothing is known here about a compiler: `Body` in `Hosted.lean` says what is asked of the compiled code.
  Main theorems: `Pipe.safe`: neither program ever does anything that is forbidden or unknown.  `Pipe.calls`: at every moment, what has been read is what the first program has got; what it has put, the second one has got, but for one character at most; and what that one has put has been written.  `Pipe.waits`: when the first one asks for a character while the second one has its window open, nothing is on its way.  `Pipe.can`: whatever is typed, there are steps in which exactly this is read, up to such a moment.
  `asm/GuestPipe.lean` has two programs that the verified compiler has made, and `asm/KernelPipe.lean` the same about the kernel in the finished file.
-/
import Hosted
import Relay
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Piped
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Body Ask gots puts gots_app puts_app Near Returned backTo dat top getA putA mainA exec_any)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Decode (decode)
open Many.Relay (alone_put pair pair_first pair_second pair_q pair_c alone_second cmp15 test0 not_true lt16 lift)

/-! ## Part 1. The bytes in front of a compiled program and behind it -/
/-- the page for messages: the word that is sent or that comes, and in the first program behind it the number of the second one -/
abbrev M : Nat := 4325376
/-- the 72 bytes in front of the first program, and the 123 bytes at 3584 -/
def headA : List Nat := [233, 251, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  184, 8, 0, 0, 0, 205, 128, 72, 129, 255, 255, 0, 0, 0, 119, 4, 72, 137, 248, 195, 184, 10, 0, 0, 0, 205, 128, 235, 227, 233, 20, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tailA : List Nat := [184, 1, 0, 0, 0, 191, 0, 0, 66, 0, 190, 1, 0, 0, 0, 205, 128, 72, 133, 192, 117, 234, 191, 0, 0, 64, 0, 190, 0, 16, 64, 0, 184, 0, 0, 0, 0, 205, 128, 72, 131, 248, 15, 119, 233, 191, 8, 0, 66, 0, 72, 137, 7,
  184, 1, 0, 0, 0, 191, 0, 0, 65, 0, 190, 1, 0, 0, 0, 205, 128, 72, 133, 192, 117, 234, 188, 248, 15, 65, 0, 233, 243, 241, 255, 255,
  64, 15, 182, 255, 190, 0, 0, 66, 0, 72, 137, 62, 191, 8, 0, 66, 0, 72, 139, 63, 186, 1, 0, 0, 0, 184, 3, 0, 0, 0, 205, 128, 72, 133, 192, 117, 231, 195]
/-- the 72 bytes in front of the second one, and the 100 bytes at 3584 -/
def headB : List Nat := [233, 251, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  233, 18, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 184, 7, 0, 0, 0, 205, 128, 195, 0, 0, 0, 0]
def tailB : List Nat := [184, 1, 0, 0, 0, 191, 0, 0, 66, 0, 190, 1, 0, 0, 0, 205, 128, 72, 133, 192, 117, 234, 184, 1, 0, 0, 0, 191, 0, 0, 65, 0, 190, 1, 0, 0, 0, 205, 128, 72, 133, 192, 117, 234, 188, 248, 15, 65, 0, 233, 18, 242, 255, 255,
  191, 0, 0, 66, 0, 184, 0, 1, 0, 0, 72, 137, 7, 190, 1, 0, 0, 0, 184, 2, 0, 0, 0, 205, 128, 72, 139, 7, 72, 61, 255, 0, 0, 0, 119, 1, 195, 184, 10, 0, 0, 0, 205, 128, 235, 235]
/-- the bytes that are known, by their places -/
def sk (h t : List Nat) (j : Nat) : Option Nat := if j < 72 then h[j]? else if 3584 ≤ j then t[j - 3584]? else none
/-- **A compiled program between `h` and `t`**, in one page -/
structure Dressed (h t l : List Nat) : Prop where
  len : l.length ≤ 4096
  has : ∀ j x, sk h t j = some x → l[j]? = some x
/-- the instructions, but for `int 128`: where, what, and where the next one is -/
def ta : List (Nat × Op × Nat) := [(0, .jmp (W (base + 3584)), 5), (31, .imm .l 0 8, 36), (38, .cmpi .q 5 255, 45), (45, .jcc .a (W (base + 51)), 47), (47, .mov .q 0 5, 50), (50, .ret, 51), (51, .imm .l 0 10, 56), (58, .jmp (W (base + 31)), 60), (60, .jmp (W (base + 3669)), 65),
  (3584, .imm .l 0 1, 3589), (3589, .imm .l 5 (W M), 3594), (3594, .imm .l 4 1, 3599), (3601, .test .q 0 0, 3604), (3604, .jcc .ne (W (base + 3584)), 3606),
  (3606, .imm .l 5 (W base), 3611), (3611, .imm .l 4 (W 4198400), 3616), (3616, .imm .l 0 0, 3621), (3623, .cmpi .q 0 15, 3627), (3627, .jcc .a (W (base + 3606)), 3629), (3629, .imm .l 5 (W (M + 8)), 3634), (3634, .store .q ⟨some 5, none, 0⟩ 0, 3637),
  (3637, .imm .l 0 1, 3642), (3642, .imm .l 5 (W dat), 3647), (3647, .imm .l 4 1, 3652), (3654, .test .q 0 0, 3657), (3657, .jcc .ne (W (base + 3637)), 3659), (3659, .imm .l 7 (W (top - 8)), 3664), (3664, .jmp (W (base + 72)), 3669),
  (3669, .ext .b false 5 5, 3673), (3673, .imm .l 4 (W M), 3678), (3678, .store .q ⟨some 4, none, 0⟩ 5, 3681), (3681, .imm .l 5 (W (M + 8)), 3686), (3686, .load .q false 5 ⟨some 5, none, 0⟩, 3689), (3689, .imm .l 3 1, 3694), (3694, .imm .l 0 3, 3699),
  (3701, .test .q 0 0, 3704), (3704, .jcc .ne (W (base + 3681)), 3706), (3706, .ret, 3707)]
def tb : List (Nat × Op × Nat) := [(0, .jmp (W (base + 3584)), 5), (31, .jmp (W (base + 3638)), 36), (60, .imm .l 0 7, 65), (67, .ret, 68),
  (3584, .imm .l 0 1, 3589), (3589, .imm .l 5 (W M), 3594), (3594, .imm .l 4 1, 3599), (3601, .test .q 0 0, 3604), (3604, .jcc .ne (W (base + 3584)), 3606),
  (3606, .imm .l 0 1, 3611), (3611, .imm .l 5 (W dat), 3616), (3616, .imm .l 4 1, 3621), (3623, .test .q 0 0, 3626), (3626, .jcc .ne (W (base + 3606)), 3628), (3628, .imm .l 7 (W (top - 8)), 3633), (3633, .jmp (W (base + 72)), 3638),
  (3638, .imm .l 5 (W M), 3643), (3643, .imm .l 0 256, 3648), (3648, .store .q ⟨some 5, none, 0⟩ 0, 3651), (3651, .imm .l 4 1, 3656), (3656, .imm .l 0 2, 3661),
  (3663, .load .q false 0 ⟨some 5, none, 0⟩, 3666), (3666, .cmpi .q 0 255, 3672), (3672, .jcc .a (W (base + 3675)), 3674), (3674, .ret, 3675), (3675, .imm .l 0 10, 3680), (3682, .jmp (W (base + 3663)), 3684)]
/-- the tables are right: decoded from the bytes -/
theorem ta_right : ∀ e ∈ ta, e.1 < 4096 ∧ decode (fun j => if j < 15 then sk headA tailA (e.1 + j) else none) (W (base + e.1)) = some (.x (.op e.2.1), e.2.2 - e.1) ∧ e.1 ≤ e.2.2 := by decide +kernel
theorem tb_right : ∀ e ∈ tb, e.1 < 4096 ∧ decode (fun j => if j < 15 then sk headB tailB (e.1 + j) else none) (W (base + e.1)) = some (.x (.op e.2.1), e.2.2 - e.1) ∧ e.1 ≤ e.2.2 := by decide +kernel
section
variable {h t l : List Nat}
theorem Dressed.code (D : Dressed h t l) {k n : Nat} {o : Op} (lt : k < 4096) (d : decode (fun j => if j < 15 then sk h t (k + j) else none) (W (base + k)) = some (.x (.op o), n)) : codeL l (W (base + k)) = some (o, W (base + (k + n))) := by
  have e : (W (base + k)).toNat = base + k := OneCpu.W_nat (by unfold base; omega)
  unfold codeL
  rw [e, if_pos (Nat.le_add_right _ _), show base + k - base = k by omega, Decode.decode_more d fun j x e => ?_]
  · dsimp only; rw [OneCpu.W_add, Nat.add_assoc]
  · split at e
    · rename_i j; rw [if_pos j]; exact D.has _ _ e
    · cases e
theorem Dressed.calls (D : Dressed h t l) {s : View} (C : Code s base l) {k : Nat} (e : s.ip = W (base + k)) (e0 : sk h t k = some 0xcd) (e1 : sk h t (k + 1) = some 0x80) : s.calls := C.calls e (D.has _ _ e0) (D.has _ _ e1)
end
theorem ca {l : List Nat} (D : Dressed headA tailA l) (i : Nat) {k n : Nat} {o : Op} (h : ta[i]? = some (k, o, n)) : codeL l (W (base + k)) = some (o, W (base + n)) := by
  obtain ⟨a, b, c⟩ := ta_right _ (List.mem_of_getElem? h)
  have := D.code a b
  rwa [show k + (n - k) = n by dsimp only at c; omega] at this
theorem cb {l : List Nat} (D : Dressed headB tailB l) (i : Nat) {k n : Nat} {o : Op} (h : tb[i]? = some (k, o, n)) : codeL l (W (base + k)) = some (o, W (base + n)) := by
  obtain ⟨a, b, c⟩ := tb_right _ (List.mem_of_getElem? h)
  have := D.code a b
  rwa [show k + (n - k) = n by dsimp only at c; omega] at this

/-! ## Part 2. Ways through these bytes -/
/-- the word that is sent, or that has come -/
abbrev word (m : Word → BitVec 8) : Nat := wd m M
/-- the number that the first program has kept -/
abbrev kid (m : Word → BitVec 8) : Nat := wd m (M + 8)
section
variable {rd wr rd' wr' : Word → Bool} {l : List Nat} {P Q : St × Word → Prop} {B : List Ask → St × Word → Prop}
/-- on the way, memory where nothing may be written stays as it is -/
theorem _root_.Solo.Hosted.Ways.frame {code : Machine.Code} {x : St × Word} (w : Ways rd wr code P x) : Ways rd wr code (fun y => P y ∧ ∀ a, wr a = false → y.1.mem a = x.1.mem a) x := by
  induction w with
  | here p => exact .here ⟨p, fun _ _ => rfl⟩
  | step a _ ih =>
    refine .step a fun y g => (ih y g).imp fun z p => .here ⟨p.1, fun a h => (p.2 a h).trans ?_⟩
    cases g with
    | go c e => exact Classical.byContradiction fun ne => absurd (h.symm.trans (Solo.exec_where e ne)) (by decide)
/-- a program with its pages: it may use the page of its data and its stack, where its compiled code may, and that for messages -/
structure Rich (rd wr rd' wr' : Word → Bool) : Prop where
  r : ∀ a, rd a = true → rd' a = true
  w : ∀ a, wr a = true → wr' a = true
  m : ∀ a : Word, a.toNat / 4096 = M / 4096 → rd' a = true ∧ wr' a = true
theorem Rich.may_ (R : Rich rd wr rd' wr') {a : Nat} (h : a / 4096 = M / 4096 ∧ (a + 7) / 4096 = M / 4096) : may rd' 8 (W a) = true ∧ may wr' 8 (W a) = true := by
  have hM : M = 4325376 := rfl
  have e : ∀ j, j < 8 → (W (a + j)).toNat / 4096 = M / 4096 := fun j l => by rw [OneCpu.W_nat (by omega)]; omega
  exact ⟨OneCpu.may_W 8 a fun j l => (R.m _ (e j l)).1, OneCpu.may_W 8 a fun j l => (R.m _ (e j l)).2⟩
theorem at_reg {s : St} {r : Reg} {a : Word} (h : s.g r = a) : (⟨some r, none, 0⟩ : Machine.Addr).at s = a := by
  show s.g r + (0 + 0) = a; rw [h]; simp
theorem w32 {n : Nat} (h : n < 2 ^ 32) : ((W n).setWidth 32).setWidth 64 = W n := BitVec.eq_of_toNat_eq (by simp [OneCpu.W]; omega)
/-- eight bytes at an address, stored and loaded -/
theorem Ways.store {r q : Reg} {a : Nat} {s : St} {n ip : Word} (c : codeL l ip = some (.store .q ⟨some r, none, 0⟩ q, n)) (g : s.g r = W a) (m : may wr' 8 (W a) = true) (h : Ways rd' wr' (codeL l) Q ({ s with mem := wrN s.mem 8 (W a) (s.g q).toNat }, n)) : Ways rd' wr' (codeL l) Q (s, ip) := by
  refine .one c fun _ => ⟨_, ?_, h⟩
  show (if may wr' 8 ((⟨some r, none, 0⟩ : Machine.Addr).at s) = true then _ else _) = _
  rw [at_reg g, if_pos m]
theorem ext_wd {m : Word → BitVec 8} {a : Nat} {n : Nat} (h : wd m a = n) : (Machine.extend false (BitVec.ofNat (8 * 8) (rdN m 8 (W a)))).setWidth 64 = W n := by
  rw [show rdN m 8 (W a) = n from h]; simp [Machine.extend]
theorem Ways.load {r q : Reg} {a n : Nat} {s : St} {ip nx : Word} (c : codeL l ip = some (.load .q false q ⟨some r, none, 0⟩, nx)) (g : s.g r = W a) (m : may rd' 8 (W a) = true) (e : wd s.mem a = n) (h : Ways rd' wr' (codeL l) Q (s.put q (W n), nx)) : Ways rd' wr' (codeL l) Q (s, ip) := by
  refine .one c fun _ => ⟨_, ?_, h⟩
  show (if may rd' 8 ((⟨some r, none, 0⟩ : Machine.Addr).at s) = true then some (s.put q (Machine.extend false (BitVec.ofNat (8 * 8) (rdN s.mem 8 ((⟨some r, none, 0⟩ : Machine.Addr).at s)))), nx) else none) = _
  rw [at_reg g, if_pos m]
  refine congrArg (fun x => some (x, nx)) (congrArg (fun g => St.mk g s.fl s.mem) (funext fun x => ?_))
  by_cases c : x = q
  · rw [if_pos c, if_pos c, ext_wd e, BitVec.setWidth_eq]
  · rw [if_neg c, if_neg c]

/-! ### Asking for a page -/
/-- seven instructions at `k` that ask for a page at `P` until there is one -/
structure Loop (l : List Nat) (k P : Nat) : Prop where
  c0 : codeL l (W (base + k)) = some (.imm .l 0 1, W (base + (k + 5)))
  c1 : codeL l (W (base + (k + 5))) = some (.imm .l 5 (W P), W (base + (k + 10)))
  c2 : codeL l (W (base + (k + 10))) = some (.imm .l 4 1, W (base + (k + 15)))
  c3 : codeL l (W (base + (k + 17))) = some (.test .q 0 0, W (base + (k + 20)))
  c4 : codeL l (W (base + (k + 20))) = some (.jcc .ne (W (base + k)), W (base + (k + 22)))
  i0 : l[k + 15]? = some 0xcd
  i1 : l[k + 16]? = some 0x80
/-- about to ask, with `F` for the memory -/
def AskP (k P : Nat) (F : (Word → BitVec 8) → Prop) (y : St × Word) : Prop := y.2 = W (base + (k + 15)) ∧ y.1.g 0 = 1 ∧ y.1.g 5 = W P ∧ y.1.g 4 = 1 ∧ F y.1.mem
section
variable {k p : Nat} {F : (Word → BitVec 8) → Prop} {s : St}
theorem Loop.into (L : Loop l k p) (lt : p < 2 ^ 32) (h : F s.mem) : Ways rd wr (codeL l) (AskP k p F) (s, W (base + k)) :=
  .one L.c0 fun _ => ⟨_, rfl, .one L.c1 fun _ => ⟨_, rfl, .one L.c2 fun _ => ⟨_, rfl, .here ⟨rfl, rfl, w32 lt, rfl, h⟩⟩⟩⟩
theorem Loop.again (L : Loop l k p) (lt : p < 2 ^ 32) (h : F s.mem) (n : s.g 0 ≠ 0) : Ways rd wr (codeL l) (AskP k p F) (s, W (base + (k + 17))) := by
  refine .one L.c3 fun _ => ⟨_, rfl, .one L.c4 fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_pos (Classical.byContradiction fun f => n ((test0 (s.g 0)).2.1 (by simpa [St.get] using not_true f)))]
  exact L.into lt h
theorem Loop.out (L : Loop l k p) (z : s.g 0 = 0) (h : ∀ fl, Ways rd wr (codeL l) Q ({ s with fl := fl }, W (base + (k + 22)))) : Ways rd wr (codeL l) Q (s, W (base + (k + 17))) := by
  refine .one L.c3 fun _ => ⟨_, rfl, .one L.c4 fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg (fun f => by have := (test0 (s.g 0)).2.2 z; simp [St.get] at f; rw [f] at this; cases this)]
  exact h _
end
theorem dressed_a (D : Dressed headA tailA l) : Loop l 3584 M ∧ Loop l 3637 dat :=
  ⟨⟨ca D 9 rfl, ca D 10 rfl, ca D 11 rfl, ca D 12 rfl, ca D 13 rfl, D.has _ _ (by decide +kernel), D.has _ _ (by decide +kernel)⟩, ⟨ca D 21 rfl, ca D 22 rfl, ca D 23 rfl, ca D 24 rfl, ca D 25 rfl, D.has _ _ (by decide +kernel), D.has _ _ (by decide +kernel)⟩⟩
theorem dressed_b (D : Dressed headB tailB l) : Loop l 3584 M ∧ Loop l 3606 dat :=
  ⟨⟨cb D 4 rfl, cb D 5 rfl, cb D 6 rfl, cb D 7 rfl, cb D 8 rfl, D.has _ _ (by decide +kernel), D.has _ _ (by decide +kernel)⟩, ⟨cb D 9 rfl, cb D 10 rfl, cb D 11 rfl, cb D 12 rfl, cb D 13 rfl, D.has _ _ (by decide +kernel), D.has _ _ (by decide +kernel)⟩⟩

/-! ### The compiled code -/
/-- the function that was called in the state `z` returns: what `ret` does -/
theorem ret_ways (H : Body l rd wr B) (R : Rich rd wr rd' wr') {k n : Nat} {st z : St} {T : List Ask} {v : Word} (c : codeL l (W (base + k)) = some (.ret, W (base + n))) (ax : st.g 0 = v) (N : Near st z) (m : may rd 8 (z.g Machine.rsp) = true)
    (b : ∀ s', Returned z s' v → B T (s', backTo z)) (go : ∀ {s'}, B T s' → s'.1.mem = st.mem → Ways rd' wr' (codeL l) Q s') : Ways rd' wr' (codeL l) Q (st, W (base + k)) := by
  refine .one c fun _ => ⟨(st.put Machine.rsp (st.g Machine.rsp + 8), backTo z), ?_, go (b _ ⟨?_, ?_, fun r n => ?_, N.mem⟩) rfl⟩
  · dsimp only [exec]
    rw [if_pos (by rw [N.sp]; exact Solo.Hosted.may_more R.r m)]
    unfold backTo; rw [N.sp]
    exact congrArg (fun x => some (_, BitVec.ofNat 64 x)) (Solo.Hosted.rd_near N H.rd_ m)
  · rw [Solo.Hosted.g_put, if_neg (by decide)]; exact ax
  · rw [Solo.Hosted.g_put, if_pos rfl, BitVec.setWidth_eq, N.sp]
  · exact (if_neg (Solo.Hosted.saved_ne n).2.2).trans (N.g r n)
/-- what is outside of the page of data and stack doesn't change that -/
theorem _root_.Solo.Hosted.Near.other {a b : St} (N : Near a b) {m : Word → BitVec 8} (h : ∀ x : Word, x.toNat / 4096 = dat / 4096 → m x = a.mem x) : Near { a with mem := m } b := ⟨N.sp, N.g, fun x e => (h x e).trans (N.mem x e)⟩
theorem _root_.Solo.Hosted.Near.set {a b : St} {n : Nat} (N : Near a b) (r : Reg) (v : BitVec n) (h : r = 0 ∨ r = 3 ∨ r = 4 ∨ r = 5) : Near (a.put r v) b :=
  ⟨(if_neg (by rcases h with rfl | rfl | rfl | rfl <;> decide)).trans N.sp, fun q m => (if_neg (by rintro rfl; revert m; rcases h with rfl | rfl | rfl | rfl <;> decide)).trans (N.g q m), N.mem⟩
theorem mail_off {m : Word → BitVec 8} {a v : Nat} (h : a = M ∨ a = M + 8) (x : Word) (e : x.toNat / 4096 = dat / 4096) : wrN m 8 (W a) v x = m x := by
  have hM : M = 4325376 := rfl
  have hd : dat = 4259840 := rfl
  exact OneCpu.wr_out (by omega) (by omega)
/-- compiled code leaves the page for messages alone -/
theorem Body.mail (H : Body l rd wr B) {m m' : Word → BitVec 8} (h : ∀ a, wr a = false → m a = m' a) : word m = word m' ∧ kid m = kid m' := by
  have hM : M = 4325376 := rfl
  have hd : dat = 4259840 := rfl
  have e : ∀ a : Word, a.toNat / 4096 = M / 4096 → m a = m' a := fun a e => h a (not_true fun w => by have := H.wr_ a w; omega)
  exact ⟨OneCpu.rdN_congr 8 M fun j l => e _ (by rw [OneCpu.W_nat (by omega)]; omega), OneCpu.rdN_congr 8 (M + 8) fun j l => e _ (by rw [OneCpu.W_nat (by omega)]; omega)⟩
/-- **The first program at its next system call**, once it runs: it asks for a character, or sleeps until there is one; or it sends the one that `con_put` was called with to the process `c` -/
def AtA (rd : Word → Bool) (B : List Ask → St × Word → Prop) (c : Nat) (T : List Ask) (y : St × Word) : Prop := kid y.1.mem = c ∧
  ((∃ z, B T (z, W getA) ∧ may rd 8 (z.g Machine.rsp) = true ∧ Near y.1 z ∧ (y.2 = W (base + 36) ∧ y.1.g 0 = 8 ∨ y.2 = W (base + 56) ∧ y.1.g 0 = 10)) ∨
   (∃ z, B T (z, W putA) ∧ may rd 8 (z.g Machine.rsp) = true ∧ Near y.1 z ∧ y.2 = W (base + 3699) ∧ y.1.g 0 = 3 ∧ y.1.g 5 = W c ∧ y.1.g 4 = W M ∧ y.1.g 3 = 1 ∧ word y.1.mem = (z.g 5).toNat % 256))
/-- **... and it doesn't ask to sleep**: that it does only after it has asked for a character, and there was none -/
def NoNap (Q : St × Word → Prop) (y : St × Word) : Prop := Q y ∧ y.1.g 0 ≠ 10
theorem _root_.Solo.Hosted.Ways.weak {code : Machine.Code} {x : St × Word} (w : Ways rd wr code (NoNap Q) x) : Ways rd wr code Q x := w.imp fun _ h => .here h.1
/-- from the instruction at 3681, `send` -/
theorem to_send (D : Dressed headA tailA l) (R : Rich rd wr rd' wr') {c : Nat} {T : List Ask} {st z : St} (b : B T (z, W putA)) (m : may rd 8 (z.g Machine.rsp) = true) (N : Near st z) (g4 : st.g 4 = W M) (k : kid st.mem = c) (w : word st.mem = (z.g 5).toNat % 256) :
    Ways rd' wr' (codeL l) (NoNap (AtA rd B c T)) (st, W (base + 3681)) := by
  refine .one (ca D 31 rfl) fun _ => ⟨_, rfl, ?_⟩
  refine Ways.load (a := M + 8) (n := c) (ca D 32 rfl) rfl (R.may_ (by decide)).1 k ?_
  refine .one (ca D 33 rfl) fun _ => ⟨_, rfl, .one (ca D 34 rfl) fun _ => ⟨_, rfl, .here ⟨⟨k, .inr ⟨z, b, m, ?_, rfl, rfl, ?_, g4, rfl, w⟩⟩, (by decide : ¬ (3 : Word) = 10)⟩⟩⟩
  · exact (((N.set 5 _ (by decide)).set 5 _ (by decide)).set 3 _ (by decide)).set 0 _ (by decide)
  · exact BitVec.setWidth_eq _
/-- **From every state of the compiled code** to the next system call -/
theorem to_atA (D : Dressed headA tailA l) (H : Body l rd wr B) (R : Rich rd wr rd' wr') {c : Nat} {T : List Ask} {z : St × Word} (b : B T z) (k : kid z.1.mem = c) : Ways rd' wr' (codeL l) (NoNap (AtA rd B c T)) z := by
  refine ((Ways.frame (H.go b)).more R.r R.w).imp fun ⟨s, a⟩ ⟨⟨b, h, m⟩, e⟩ => ?_
  have k : kid s.mem = c := (Body.mail H e).2.trans k
  rcases h with rfl | rfl
  · exact .one (ca D 1 rfl) fun _ => ⟨_, rfl, .here ⟨⟨k, .inl ⟨s, b, m, (Near.refl s).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩, (by decide : ¬ (8 : Word) = 10)⟩⟩
  · have hM : M = 4325376 := rfl
    refine .one (ca D 8 rfl) fun _ => ⟨_, rfl, .one (ca D 28 rfl) fun _ => ⟨_, rfl, .one (ca D 29 rfl) fun _ => ⟨_, rfl, ?_⟩⟩⟩
    refine Ways.store (a := M) (ca D 30 rfl) rfl (R.may_ (by decide)).2 ?_
    refine to_send D R b m (((Near.refl s).set 5 _ (by decide)).set 4 _ (by decide) |>.other (mail_off (.inl rfl))) rfl ?_ ?_
    · exact (OneCpu.wd_other (by omega) (by omega) (by omega)).trans k
    · refine (OneCpu.wd_same (by omega) (BitVec.isLt _)).trans ?_
      show ((Machine.extend false ((s.g 5).setWidth (8 * 1))).setWidth 64).toNat = _
      simp [Machine.extend]; omega
/-- **The second program at its next system call**, once it runs: it opens its window for a character, or writes one -/
def AtB (rd : Word → Bool) (B : List Ask → St × Word → Prop) (T : List Ask) (y : St × Word) : Prop :=
  (∃ z, B T (z, W getA) ∧ may rd 8 (z.g Machine.rsp) = true ∧ Near y.1 z ∧ y.2 = W (base + 3661) ∧ y.1.g 0 = 2 ∧ y.1.g 5 = W M ∧ y.1.g 4 = 1 ∧ word y.1.mem = 256) ∨
  (∃ z, B T (z, W putA) ∧ may rd 8 (z.g Machine.rsp) = true ∧ Near y.1 z ∧ y.2 = W (base + 65) ∧ y.1.g 0 = 7 ∧ y.1.g 5 = z.g 5)
theorem to_atB (D : Dressed headB tailB l) (H : Body l rd wr B) (R : Rich rd wr rd' wr') {T : List Ask} {z : St × Word} (b : B T z) : Ways rd' wr' (codeL l) (AtB rd B T) z := by
  refine ((H.go b).more R.r R.w).imp fun ⟨s, a⟩ ⟨b, h, m⟩ => ?_
  rcases h with rfl | rfl
  · refine .one (cb D 1 rfl) fun _ => ⟨_, rfl, .one (cb D 16 rfl) fun _ => ⟨_, rfl, .one (cb D 17 rfl) fun _ => ⟨_, rfl, ?_⟩⟩⟩
    refine Ways.store (a := M) (cb D 18 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cb D 19 rfl) fun _ => ⟨_, rfl, .one (cb D 20 rfl) fun _ => ⟨_, rfl, .here (.inl ⟨s, b, m, ?_, rfl, rfl, rfl, rfl, ?_⟩)⟩⟩
    · exact ((((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide) |>.other (mail_off (.inl rfl))).set 4 _ (by decide)).set 0 _ (by decide)
    · exact OneCpu.wd_same (by decide) (BitVec.isLt _)
  · exact .one (cb D 2 rfl) fun _ => ⟨_, rfl, .here (.inr ⟨s, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl, rfl⟩)⟩

/-! ### The beginning of the first program -/
/-- it starts the second one, a copy of its page at 0x401000 -/
def AskC (F : (Word → BitVec 8) → Prop) (y : St × Word) : Prop := y.2 = W (base + 3621) ∧ y.1.g 0 = 0 ∧ y.1.g 5 = W base ∧ y.1.g 4 = W 4198400 ∧ F y.1.mem
theorem to_child (D : Dressed headA tailA l) {F : (Word → BitVec 8) → Prop} {s : St} (h : F s.mem) : Ways rd' wr' (codeL l) (AskC F) (s, W (base + 3606)) :=
  .one (ca D 14 rfl) fun _ => ⟨_, rfl, .one (ca D 15 rfl) fun _ => ⟨_, rfl, .one (ca D 16 rfl) fun _ => ⟨_, rfl, .here ⟨rfl, rfl, rfl, rfl, h⟩⟩⟩⟩
/-- there was no room for it -/
theorem no_child (D : Dressed headA tailA l) {F : (Word → BitVec 8) → Prop} {s : St} (h : F s.mem) (g : 16 ≤ (s.g 0).toNat) : Ways rd' wr' (codeL l) (AskC F) (s, W (base + 3623)) := by
  refine .one (ca D 17 rfl) fun _ => ⟨_, rfl, .one (ca D 18 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_pos (by have := (cmp15 (s.g 0)).2 g; simpa [St.get] using this)]
  exact to_child D h
/-- it keeps its number, and asks for the page of data and stack -/
theorem a_child (D : Dressed headA tailA l) {c : Nat} {s : St} (lt : c < 16) (g : s.g 0 = W c) (m : may wr' 8 (W (M + 8)) = true) : Ways rd' wr' (codeL l) (AskP 3637 dat (kid · = c)) (s, W (base + 3623)) := by
  refine .one (ca D 17 rfl) fun _ => ⟨_, rfl, .one (ca D 18 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by have := (cmp15 (s.g 0)).1 (by simpa [St.get] using f); rw [g, lt16 lt] at this; omega]
  refine .one (ca D 19 rfl) fun _ => ⟨_, rfl, Ways.store (a := M + 8) (ca D 20 rfl) rfl m ((dressed_a D).2.into (by decide) ?_)⟩
  refine (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans ?_
  show (s.g 0).toNat = c
  rw [g, lt16 lt]
/-- the page has come: the stack is empty, and the compiled code begins -/
theorem begin_ {k n n' : Nat} (H : Body l rd wr B) (c0 : codeL l (W (base + k)) = some (.imm .l 7 (W (top - 8)), W (base + n))) (c1 : codeL l (W (base + n)) = some (.jmp (W (base + 72)), W (base + n'))) {s : St} (z : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s.mem a = 0)
    (go : ∀ {s'}, B [] s' → s'.1.mem = s.mem → Ways rd' wr' (codeL l) Q s') : Ways rd' wr' (codeL l) Q (s, W (base + k)) := by
  refine .one c0 fun _ => ⟨_, rfl, .one c1 fun _ => ⟨_, rfl, go (H.init _ ?_ fun j h => z _ ?_) rfl⟩⟩
  · exact (show ((W (top - 8)).setWidth 32).setWidth 64 = W (top - 8) by decide)
  · rw [OneCpu.W_nat (by unfold dat; omega)]; unfold dat; omega
end

/-! ## Part 3. What is true of all processes, always -/
/-- the same rights -/
def Rts (v w : View) : Prop := v.rd = w.rd ∧ v.wr = w.wr ∧ v.ex = w.ex
/-- with the page for messages, and with the other one too -/
def P1 (s : View) : View := s.page (M / 4096) true
def P2 (s : View) : View := (P1 s).page (dat / 4096) true
/-- the bytes of the second program, in the second page of the image -/
def Img (l : List Nat) (m : Word → BitVec 8) : Prop := ∀ j x, l[j]? = some x → (m (W (4198400 + j))).toNat = x
section
variable {l1 l2 : List Nat} {rd1 wr1 rd2 wr2 : Word → Bool} {B1 B2 : List Ask → St × Word → Prop} {s0 : View}
theorem rts_back {v w : View} {a : Word} (R : Rts v w) : Rts (v.back a) w := R
theorem rts_page {v w : View} {p : Nat} (R : Rts v w) : Rts (v.page p true) (w.page p true) := by
  obtain ⟨a, b, c⟩ := R
  refine ⟨?_, ?_, ?_⟩ <;> (unfold View.page; dsimp only) <;> simp only [a, b, c]
theorem p2_rich {l : List Nat} {rd wr : Word → Bool} {B : List Ask → St × Word → Prop} (H : Body l rd wr B) {v s : View} (R : Rts v (P2 s)) : Rich rd wr v.rd v.wr := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  rw [show v.rd = _ from R.1, show v.wr = _ from R.2.1]
  exact ⟨fun a h => if_pos (H.rd_ a h), fun a h => if_pos (H.wr_ a h), fun a h => ⟨(if_neg (by omega)).trans (if_pos h), (if_neg (by omega)).trans (if_pos h)⟩⟩
theorem p1_may {v s : View} (R : Rts v (P1 s)) : may v.wr 8 (W (M + 8)) = true := by
  have hM : M = 4325376 := rfl
  rw [show v.wr = _ from R.2.1]
  exact OneCpu.may_W 8 _ fun j l => if_pos (by rw [OneCpu.W_nat (by omega)]; omega)
/-- nobody may write where the code is -/
theorem code_ro {l : List Nat} (len : l.length ≤ 4096) (ro : ∀ a, s0.wr a = false) {v : View} (R : Rts v s0 ∨ Rts v (P1 s0) ∨ Rts v (P2 s0)) {j : Nat} (h : j < l.length) : v.wr (W (base + j)) = false := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  have hb : base = 4194304 := rfl
  have e : (W (base + j)).toNat / 4096 = 1024 := by rw [OneCpu.W_nat (by omega)]; omega
  rcases R with ⟨_, R, _⟩ | ⟨_, R, _⟩ | ⟨_, R, _⟩ <;> rw [R]
  · exact ro _
  · exact (if_neg (by omega)).trans (ro _)
  · exact (if_neg (by omega)).trans ((if_neg (by omega)).trans (ro _))
/-- a new page isn't where the code is -/
theorem code_page {v : View} {l : List Nat} {p : Nat} {w : Bool} (len : l.length ≤ 4096) (C : Code v base l) (n : p ≠ 1024) : Code (v.page p w) base l := fun j y h => by
  have hb : base = 4194304 := rfl
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have n : ¬ (W (base + j)).toNat / 4096 = p := by rw [OneCpu.W_nat (by omega)]; omega
  exact ⟨(if_neg n).trans (C j y h).1, (congrArg BitVec.toNat (if_neg n)).trans (C j y h).2⟩
/-- a message isn't either -/
theorem code_got {v v' : View} {l : List Nat} (len : l.length ≤ 4096) (C : Code v base l) : Code (got v v' M M 1) base l := fun j y h => by
  have hb : base = 4194304 := rfl
  have hM : M = 4325376 := rfl
  have lt := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨(C j y h).1, ?_⟩
  show (if M ≤ (W (base + j)).toNat ∧ (W (base + j)).toNat < M + 8 * 1 then _ else _ : BitVec 8).toNat = y
  rw [if_neg (by rw [OneCpu.W_nat (by omega)]; omega)]; exact (C j y h).2
theorem word_got {v v' : View} : word (got v v' M M 1).st.mem = word v'.st.mem := OneCpu.rdN_congr 8 M fun j l => by
  have hM : M = 4325376 := rfl
  have e : (W (M + j)).toNat = M + j := OneCpu.W_nat (by omega)
  show (if M ≤ (W (M + j)).toNat ∧ (W (M + j)).toNat < M + 8 * 1 then v'.st.mem (W (M + ((W (M + j)).toNat - M))) else _) = _
  rw [e, if_pos (by omega), Nat.add_sub_cancel_left]

/-- on its way to `Q` -/
abbrev On (l : List Nat) (Q : St × Word → Prop) (v : View) : Prop := Ways v.rd v.wr (codeL l) Q (v.st, v.ip)
/-- **The first program**: it is on its way to the question for its first page, to the start of the second program, to the question for its second page, or it runs: with the number of the second one, if there is one, and the calls that the compiled code has made -/
inductive First (l1 l2 : List Nat) (rd1 : Word → Bool) (B1 : List Ask → St × Word → Prop) (s0 v : View) : Option Nat → List Ask → Prop
  | mail : Rts v s0 → On l1 (AskP 3584 M (Img l2)) v → First l1 l2 rd1 B1 s0 v none []
  | child : Rts v (P1 s0) → On l1 (AskC (Img l2)) v → First l1 l2 rd1 B1 s0 v none []
  | data {c} : Rts v (P1 s0) → On l1 (AskP 3637 dat (kid · = c)) v → First l1 l2 rd1 B1 s0 v (some c) []
  | run {c T} : Rts v (P2 s0) → On l1 (AtA rd1 B1 c T) v → First l1 l2 rd1 B1 s0 v (some c) T
/-- what the second program is waiting for: its window is open, one word, and its word is still 256; or it is closed, and its word is the character `x` -/
def Mail (T : Task) (x : List Nat) : Prop := T.len = 1 ∧ T.at_ = M ∧ word T.v.st.mem = 256 ∧ x = [] ∨ T.len = 0 ∧ word T.v.st.mem < 256 ∧ x = [word T.v.st.mem]
/-- the six places where it is while it waits -/
def Place (v : View) : Prop := v.ip = W (base + 3663) ∨ v.ip = W (base + 3666) ∧ v.st.g 0 = 256 ∨ v.ip = W (base + 3672) ∧ Machine.Cond.a.holds v.st.fl = true ∨ v.ip = W (base + 3675) ∨ v.ip = W (base + 3680) ∧ v.st.g 0 = 10 ∨ v.ip = W (base + 3682)
/-- a new process with a copy of the page at 0x401000: its rights -/
abbrev nb (s0 : View) : View := newborn s0 base 1025
/-- **The second program**: on its way to its two pages; or it runs, after the calls `A` of the compiled code; or it waits for a character, and `x` is what has come -/
inductive Second (l2 : List Nat) (rd2 : Word → Bool) (B2 : List Ask → St × Word → Prop) (s0 : View) (T : Task) : List Ask → List Nat → Prop
  | mail : T.len = 0 → Rts T.v (nb s0) → On l2 (AskP 3584 M fun _ => True) T.v → Second l2 rd2 B2 s0 T [] []
  | data : T.len = 0 → Rts T.v (P1 (nb s0)) → On l2 (AskP 3606 dat fun _ => True) T.v → Second l2 rd2 B2 s0 T [] []
  | run {A} : T.len = 0 → Rts T.v (P2 (nb s0)) → On l2 (AtB rd2 B2 A) T.v → Second l2 rd2 B2 s0 T A []
  | hears {A z x} : Rts T.v (P2 (nb s0)) → B2 A (z, W getA) → may rd2 8 (z.g Machine.rsp) = true → Near T.v.st z → T.v.st.g 5 = W M → Place T.v → Mail T x → Second l2 rd2 B2 s0 T A x
/-- **The invariant**: one process or two, and what has been read, sent, received and written -/
inductive Inv (l1 l2 : List Nat) (rd1 rd2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) (s0 : View) (q : Nat) (es : List Io) : Net → Prop
  | one {v} : Code v base l1 → First l1 l2 rd1 B1 s0 v none [] → read es = [] → written es = [] → Inv l1 l2 rd1 rd2 B1 B2 s0 q es (alone q v)
  | two {v c T A1 A2 x} : c ≠ q → c < 16 → Code v base l1 → First l1 l2 rd1 B1 s0 v (some c) A1 → Code T.v base l2 → Second l2 rd2 B2 s0 T A2 x → read es = gots A1 → written es = puts A2 → puts A1 = gots A2 ++ x → Inv l1 l2 rd1 rd2 B1 B2 s0 q es (pair q v c T)

/-- **One instruction** of a process that is on its way to `Q`, or it is there -/
theorem way_op {N N' : Net} {q : Nat} {T : Task} {e : List Io} {l : List Nat} {Q : St × Word → Prop} (t : N q = some T) (C : Code T.v base l) (ro : ∀ j, j < l.length → T.v.wr (W (base + j)) = false) (w : On l Q T.v) (g : Step N q e N') :
    Q (T.v.st, T.v.ip) ∨ e = [] ∧ ∃ st ip, N' = N.put q (some { T with v := { T.v with st := st, ip := ip } }) ∧ Code { T.v with st := st, ip := ip } base l ∧ On l Q { T.v with st := st, ip := ip } := by
  unfold On at w
  generalize ez : (T.v.st, T.v.ip) = z at w
  cases w with
  | here h => exact .inl h
  | step a k =>
    subst ez
    obtain ⟨y, a⟩ := a
    cases a with
    | go c _ =>
      obtain ⟨rfl, any, st, ip, x, rfl⟩ := g.op t (codeL_next C c)
      refine .inr ⟨rfl, st, ip, rfl, fun j v hj => ⟨(C j v hj).1, ?_⟩, k _ (.go c x)⟩
      rw [← (C j v hj).2]
      refine congrArg _ (Classical.byContradiction fun ne => ?_)
      cases (ro j (List.getElem?_eq_some_iff.1 hj).1).symm.trans (Solo.exec_where x ne)
theorem ip2 {v : View} {k : Nat} (e : v.ip = W (base + k)) : v.ip + 2 = W (base + (k + 2)) := by rw [e]; exact OneCpu.W_add _ 2
theorem arg_W {v : View} {r : Reg} {n : Nat} (h : v.st.g r = W n) (l : n < 2 ^ 64) : arg v r = n := by unfold arg; rw [h, OneCpu.W_nat l]
/-- the two programs, each a compiled one between the bytes of part 1 -/
structure Pipe (l1 l2 : List Nat) (rd1 wr1 rd2 wr2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) : Prop where
  a : Dressed headA tailA l1
  b : Dressed headB tailB l2
  ha : Body l1 rd1 wr1 B1
  hb : Body l2 rd2 wr2 B2
/-- where the first process begins: with both, in two pages of its memory, and it may write nowhere -/
structure Starts (l1 l2 : List Nat) (s0 : View) : Prop where
  code : Code s0 base l1
  img : Img l2 s0.st.mem
  ip : s0.ip = W base
  ro : ∀ a, s0.wr a = false
/-- a page that has come, as the answer to `AskP` -/
theorem page_is {v : View} {k p : Nat} {F : (Word → BitVec 8) → Prop} (h : AskP k p F (v.st, v.ip)) (lt : p < 2 ^ 64) : (v.back 0).page (arg v 5 / 4096) (v.st.g 4 != 0) = (v.back 0).page (p / 4096) true := by
  rw [arg_W h.2.2.1 lt, show v.st.g 4 = 1 from h.2.2.2.1]; rfl
/-- what the page for data and stack leaves alone -/
theorem page_word {v : View} {a : Nat} (h : a = M ∨ a = M + 8) {w : Bool} : wd (v.page (dat / 4096) w).st.mem a = wd v.st.mem a := OneCpu.rdN_congr 8 a fun j l => by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M = 4325376 := rfl
  exact if_neg (by rw [OneCpu.W_nat (by omega)]; omega)
theorem back0 {v : View} (a : Word) : (v.back a).st.g 0 = a := BitVec.setWidth_eq a
section
variable (X : Pipe l1 l2 rd1 wr1 rd2 wr2 B1 B2)
include X
/-! ### What follows a system call -/
section
variable {q c : Nat} {v : View} {T : Task} {A : List Ask} {z : St} {k : Nat}
/-- the first program has its page for messages -/
theorem Pipe.a1 (h : AskP 3584 M (Img l2) (v.st, v.ip)) : On l1 (AskC (Img l2)) ((v.back 0).page (M / 4096) true) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 h.1]
  refine (dressed_a X.a).1.out rfl fun fl => to_child X.a fun j x e => ?_
  have hM : M / 4096 = 1056 := rfl
  have := (List.getElem?_eq_some_iff.1 e).1
  have := X.b.len
  exact (congrArg BitVec.toNat (if_neg (by rw [OneCpu.W_nat (by omega)]; omega))).trans (h.2.2.2.2 j x e)
/-- it has started the second one, with the number `c` -/
theorem Pipe.a2 (R : Rts v (P1 s0)) (h : AskC (Img l2) (v.st, v.ip)) (l : c < 16) : On l1 (AskP 3637 dat (kid · = c)) (v.back (W c)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 h.1]
  exact a_child X.a l (back0 _) (p1_may R)
/-- ... which has its bytes, and begins -/
theorem Pipe.b0 (h : AskC (Img l2) (v.st, v.ip)) : Code (newborn v base 1025) base l2 ∧ On l2 (AskP 3584 M fun _ => True) (newborn v base 1025) := by
  have hb : base = 4194304 := rfl
  refine ⟨fun j x e => ?_, .one (cb X.b 0 rfl) fun _ => ⟨_, rfl, (dressed_b X.b).1.into (by decide) trivial⟩⟩
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have := X.b.len
  have e1 : (W (base + j)).toNat = base + j := OneCpu.W_nat (by omega)
  have p : (base + j) / 4096 = base / 4096 := by omega
  show decide ((W (base + j)).toNat / 4096 = base / 4096) = true ∧ (if (W (base + j)).toNat / 4096 = base / 4096 then v.st.mem (W (1025 * 4096 + (W (base + j)).toNat % 4096)) else 0 : BitVec 8).toNat = x
  rw [e1, if_pos p, decide_eq_true p, show 1025 * 4096 + (base + j) % 4096 = 4198400 + j by omega]
  exact ⟨rfl, h.2.2.2.2 j x e⟩
/-- the first program has its other page, and its compiled code begins -/
theorem Pipe.a3 (R : Rts v (P1 s0)) (h : AskP 3637 dat (kid · = c) (v.st, v.ip)) : On l1 (NoNap (AtA rd1 B1 c [])) ((v.back 0).page (dat / 4096) true) := by
  have R' : Rts ((v.back 0).page (dat / 4096) true) (P2 s0) := rts_page (rts_back R)
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 h.1]
  exact (dressed_a X.a).2.out rfl fun fl => begin_ X.ha (ca X.a 26 rfl) (ca X.a 27 rfl) (fun a e => if_pos e) fun b m => to_atA X.a X.ha (p2_rich X.ha R') b (by rw [m]; exact (page_word (v := v.back 0) (w := true) (.inr rfl)).trans h.2.2.2.2)
/-- a character has come in -/
theorem Pipe.a4 (R : Rts v (P2 s0)) (k : kid v.st.mem = c) (b : B1 A (z, W getA)) (m : may rd1 8 (z.g Machine.rsp) = true) (N : Near v.st z) (ip : v.ip = W (base + 36)) {y : Word} (l : y.toNat < 256) :
    On l1 (NoNap (AtA rd1 B1 c (A ++ [.got y.toNat]))) { v.back 0 with st := (v.back 0).st.put 5 y } := by
  have ri := p2_rich X.ha R
  have x5 : ((v.back 0).st.put 5 y).g 5 = y := BitVec.setWidth_eq y
  have N' : Near ((v.back 0).st.put 5 y) z := (N.set 0 (0 : Word) (by decide)).set 5 y (by decide)
  have fl := Solo.Parrot.flag y
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (ca X.a 2 rfl) fun _ => ⟨_, rfl, .one (ca X.a 3 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by have := fl.1 (by simpa [St.get, St.put] using f); omega]
  refine .one (ca X.a 4 rfl) fun _ => ⟨_, rfl, ret_ways X.ha ri (v := W y.toNat) (ca X.a 5 rfl) ?_ ((N'.fl _).set 0 _ (by decide)) m (fun s' h => X.ha.got b l h) fun b' m' => to_atA X.a X.ha ri b' (by rw [m']; exact k)⟩
  show ((((v.back 0).st.put 5 y).g 5).setWidth 64).setWidth 64 = _
  rw [x5, BitVec.setWidth_eq, BitVec.setWidth_eq, OneCpu.W_to]
/-- it asks again, after it has slept -/
theorem Pipe.a5 (k : kid v.st.mem = c) (b : B1 A (z, W getA)) (m : may rd1 8 (z.g Machine.rsp) = true) (N : Near v.st z) (ip : v.ip = W (base + 56)) (a : Word) :
    On l1 (fun y => AtA rd1 B1 c A y ∧ y.2 = W (base + 36) ∧ y.1.g 0 = 8) (v.back a) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact .one (ca X.a 7 rfl) fun _ => ⟨_, rfl, .one (ca X.a 1 rfl) fun _ => ⟨_, rfl, .here ⟨⟨k, .inl ⟨z, b, m, (N.set 0 a (by decide)).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩, rfl, rfl⟩⟩⟩
/-- a character has been sent -/
theorem Pipe.a6 (R : Rts v (P2 s0)) (k : kid v.st.mem = c) (b : B1 A (z, W putA)) (m : may rd1 8 (z.g Machine.rsp) = true) (N : Near v.st z) (ip : v.ip = W (base + 3699)) :
    On l1 (NoNap (AtA rd1 B1 c (A ++ [.put ((z.g 5).toNat % 2 ^ 32)]))) (v.back 0) := by
  have ri := p2_rich X.ha R
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (ca X.a 35 rfl) fun _ => ⟨_, rfl, .one (ca X.a 36 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by have := (test0 0).2.2 rfl; exact absurd (this.symm.trans f) (by decide)]
  exact ret_ways X.ha ri (v := 0) (ca X.a 37 rfl) rfl ((N.set 0 (0 : Word) (by decide)).fl _) m (fun s' h => X.ha.put b h) fun b' m' => to_atA X.a X.ha ri b' (by rw [m']; exact k)
/-- the second program has its page for messages -/
theorem Pipe.b1 (h : AskP 3584 M (fun _ => True) (v.st, v.ip)) : On l2 (AskP 3606 dat fun _ => True) ((v.back 0).page (M / 4096) true) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 h.1]
  exact (dressed_b X.b).1.out rfl fun fl => (dressed_b X.b).2.into (by decide) trivial
/-- and the other one; its compiled code begins -/
theorem Pipe.b2 (R : Rts v (P1 (nb s0))) (h : AskP 3606 dat (fun _ => True) (v.st, v.ip)) : On l2 (AtB rd2 B2 []) ((v.back 0).page (dat / 4096) true) := by
  have R' : Rts ((v.back 0).page (dat / 4096) true) (P2 (nb s0)) := rts_page (rts_back R)
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 h.1]
  exact (dressed_b X.b).2.out rfl fun fl => begin_ X.hb (cb X.b 14 rfl) (cb X.b 15 rfl) (fun a e => if_pos e) fun b _ => to_atB X.b X.hb (p2_rich X.hb R') b
/-- it has written a character -/
theorem Pipe.b4 (R : Rts v (P2 (nb s0))) (b : B2 A (z, W putA)) (m : may rd2 8 (z.g Machine.rsp) = true) (N : Near v.st z) (ip : v.ip = W (base + 65)) : On l2 (AtB rd2 B2 (A ++ [.put ((z.g 5).toNat % 2 ^ 32)])) (v.back 0) := by
  have ri := p2_rich X.hb R
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact ret_ways X.hb ri (v := 0) (cb X.b 3 rfl) rfl (N.set 0 (0 : Word) (by decide)) m (fun s' h => X.hb.put b h) fun b' _ => to_atB X.b X.hb ri b'
/-- it has looked at its word -/
abbrev looked (v : View) : View := { v with st := v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M)))), ip := W (base + 3666) }
theorem Pipe.looks (R : Rts v (P2 (nb s0))) (g5 : v.st.g 5 = W M) (any : Flags) : exec ⟨v.rd, v.wr, any⟩ (W (base + 3666)) (.load .q false 0 ⟨some 5, none, 0⟩) v.st = some ((looked v).st, W (base + 3666)) := by
  show (if may v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at v.st) = true then some (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at v.st)))), W (base + 3666)) else none) = _
  rw [at_reg g5, if_pos ((p2_rich X.hb R).may_ (a := M) (by decide)).1]
/-- ... and there was a character -/
theorem Pipe.b5 (R : Rts v (P2 (nb s0))) (b : B2 A (z, W getA)) (m : may rd2 8 (z.g Machine.rsp) = true) (N : Near v.st z) (wo : word v.st.mem < 256) : On l2 (AtB rd2 B2 (A ++ [.got (word v.st.mem)])) (looked v) := by
  have ri := p2_rich X.hb R
  have k0 : (looked v).st.g 0 = W (word v.st.mem) := ext_wd rfl
  have N' : Near (looked v).st z := N.set 0 _ (by decide)
  refine .one (cb X.b 22 rfl) fun _ => ⟨_, rfl, .one (cb X.b 23 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by
    have := (Solo.Parrot.flag (W (word v.st.mem))).1 (by rw [← k0]; simpa [St.get] using f)
    rw [OneCpu.W_nat (by omega)] at this; omega]
  exact ret_ways X.hb ri (v := W (word v.st.mem)) (cb X.b 24 rfl) k0 (N'.fl _) m (fun s' h => X.hb.got b wo h) fun b' _ => to_atB X.b X.hb ri b'
end

/-! ### Every step keeps the invariant -/
variable (S : Starts l1 l2 s0)
include S
section
variable {q c : Nat} {v : View} {T : Task} {es e : List Io} {N' : Net} {A1 A2 : List Ask} {x : List Nat}
theorem Inv.lone (C : Code v base l1) (h : First l1 l2 rd1 B1 s0 v none []) (r1 : read es = []) (r2 : written es = []) (g : Step (alone q v) q e N') : Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ e) N' := by
  have t : alone q v q = some ⟨v, 0, 0, 16⟩ := if_pos rfl
  have go : ∀ {v' : View}, Code v' base l1 → First l1 l2 rd1 B1 s0 v' none [] → Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ []) (alone q v') := fun a b => by rw [List.append_nil]; exact .one a b r1 r2
  cases h with
  | mail R w =>
    rcases way_op t C (fun j h => code_ro X.a.len S.ro (.inl R) h) w g with h | ⟨rfl, st, ip, rfl, C', w'⟩
    · have c := X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call1 t c h.2.1
      · rw [alone_put, page_is h (by decide)]
        exact go (code_page (v := v.back 0) X.a.len C (by decide)) (.child (rts_page (rts_back R)) (X.a1 h))
      · rw [alone_put]
        refine go (v' := v.back a) C (.mail (rts_back R) ?_)
        show Ways _ _ _ _ (_, v.ip + 2)
        rw [ip2 h.1]
        exact (dressed_a X.a).1.again (by decide) (show Img l2 v.st.mem from h.2.2.2.2) (by rw [show (v.back a).st.g 0 = a from BitVec.setWidth_eq a]; exact a0)
    · rw [alone_put]; exact go C' (.mail R w')
  | child R w =>
    rcases way_op t C (fun j h => code_ro X.a.len S.ro (.inr (.inl R)) h) w g with h | ⟨rfl, st, ip, rfl, C', w'⟩
    · have c := X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
      obtain ⟨rfl, ⟨i, i16, no, _, rfl⟩ | ⟨a, a1, a2, rfl⟩⟩ := g.call0 t c h.2.1
      · have ne : i ≠ q := fun e => by rw [e, t] at no; cases no
        have a5 : arg v 5 = base := arg_W h.2.2.1 (by decide)
        have a4 : arg v 4 = 4198400 := arg_W h.2.2.2.1 (by decide)
        rw [alone_put, alone_second ne, List.append_nil, a5, a4]
        obtain ⟨b1, b2⟩ := X.b0 h
        exact .two (A1 := []) (A2 := []) (x := []) ne i16 (v := v.back (W i)) C (.data (rts_back R) (X.a2 R h i16)) b1 (.mail rfl ⟨rfl, rfl, rfl⟩ b2) r1 r2 rfl
      · rw [alone_put]
        refine go (v' := v.back a) C (.child (rts_back R) ?_)
        show Ways _ _ _ _ (_, v.ip + 2)
        rw [ip2 h.1]
        exact no_child X.a (show Img l2 v.st.mem from h.2.2.2.2) (by rw [show (v.back a).st.g 0 = a from BitVec.setWidth_eq a]; exact a1)
    · rw [alone_put]; exact go C' (.child R w')
omit S in
/-- the word that the second program finds when a message comes in -/
theorem Second.mailed {y : Nat} (h : Second l2 rd2 B2 s0 T A2 x) (o : 1 ≤ T.len) (C2 : Code T.v base l2) (b : word v.st.mem < 256) : x = [] ∧ T.at_ = M ∧ (∀ j, j < 8 → T.v.wr (W (M + j)) = true) ∧ Code (got T.v v M M 1) base l2 ∧ Second l2 rd2 B2 s0 ⟨got T.v v M M 1, y + 1, 0, T.only⟩ A2 [word v.st.mem] := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M = 4325376 := rfl
  cases h with
  | mail z => omega
  | data z => omega
  | run z => omega
  | hears R b1 m N g5 p w =>
    rcases w with ⟨_, a, _, rfl⟩ | ⟨z, _⟩
    · refine ⟨rfl, a, fun j l => ?_, code_got X.b.len C2, .hears R b1 m (N.other fun x e => if_neg (by omega)) g5 p (.inr ⟨rfl, ?_, ?_⟩)⟩
      · rw [show T.v.wr = _ from R.2.1]; exact (if_neg (by rw [OneCpu.W_nat (by omega)]; omega)).trans (if_pos (by rw [OneCpu.W_nat (by omega)]; omega))
      · rw [word_got]; exact b
      · rw [word_got]
    · omega
theorem Inv.first (ne : c ≠ q) (lt : c < 16) (C : Code v base l1) (h : First l1 l2 rd1 B1 s0 v (some c) A1) (C2 : Code T.v base l2) (h2 : Second l2 rd2 B2 s0 T A2 x) (r1 : read es = gots A1) (r2 : written es = puts A2) (r3 : puts A1 = gots A2 ++ x) (g : Step (pair q v c T) q e N') :
    Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ e) N' := by
  have t : pair q v c T q = some ⟨v, 0, 0, 16⟩ := pair_q
  have go : ∀ {v' : View}, Code v' base l1 → First l1 l2 rd1 B1 s0 v' (some c) A1 → Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ []) (pair q v' c T) := fun a b => by rw [List.append_nil]; exact .two ne lt a b C2 h2 r1 r2 r3
  cases h with
  | data R w =>
    rcases way_op t C (fun j h => code_ro X.a.len S.ro (.inr (.inl R)) h) w g with h | ⟨rfl, st, ip, rfl, C', w'⟩
    · have ca_ := X.a.calls C h.1 (by decide +kernel) (by decide +kernel)
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call1 t ca_ h.2.1
      · rw [pair_first, page_is h (by decide)]
        exact go (code_page (v := v.back 0) X.a.len C (by decide)) (.run (rts_page (rts_back R)) (X.a3 R h).weak)
      · rw [pair_first]
        refine go (v' := v.back a) C (.data (rts_back R) ?_)
        show Ways _ _ _ _ (_, v.ip + 2)
        rw [ip2 h.1]
        exact (dressed_a X.a).2.again (F := (kid · = c)) (by decide) (show kid v.st.mem = c from h.2.2.2.2) (by rw [show (v.back a).st.g 0 = a from BitVec.setWidth_eq a]; exact a0)
    · rw [pair_first]; exact go C' (.data R w')
  | run R w =>
    have ri := p2_rich X.ha R
    rcases way_op t C (fun j h => code_ro X.a.len S.ro (.inr (.inr R)) h) w g with ⟨k, ⟨z, b, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b, m, N, ip, g0, g5, g4, g3, wo⟩⟩ | ⟨rfl, st, ip, rfl, C', w'⟩
    · -- a character comes in, or not
      dsimp only at k N ip g0
      obtain ⟨y, rfl, rfl⟩ := g.call8 t (X.a.calls C ip (by decide +kernel) (by decide +kernel)) g0
      rw [pair_first]
      have x5 : ((v.back 0).st.put 5 y).g 5 = y := BitVec.setWidth_eq y
      have N' : Near ((v.back 0).st.put 5 y) z := (Solo.Hosted.Near.set N 0 (0 : Word) (by decide)).set 5 y (by decide)
      have fl := Solo.Parrot.flag y
      by_cases l : y.toNat < 256
      · refine .two ne lt (v := { v.back 0 with st := (v.back 0).st.put 5 y }) (A1 := A1 ++ [.got y.toNat]) C (.run R (X.a4 R k b m N ip l).weak) C2 h2 ?_ ?_ ?_
        · rw [read_app, r1, gots_app]; exact congrArg _ (List.filterMap_cons_some (if_pos l))
        · rw [written_app, r2]; exact List.append_nil _
        · rw [puts_app, r3]; exact List.append_nil _
      · refine .two ne lt (v := { v.back 0 with st := (v.back 0).st.put 5 y }) (A1 := A1) C (.run R ?_) C2 h2 ?_ ?_ r3
        · show Ways _ _ _ _ (_, v.ip + 2)
          rw [ip2 ip]
          refine .one (ca X.a 2 rfl) fun _ => ⟨_, rfl, .one (ca X.a 3 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
          dsimp only
          rw [if_pos (by have := fl.2 (by omega); simpa [St.get, St.put] using this)]
          exact .one (ca X.a 6 rfl) fun _ => ⟨_, rfl, .here ⟨k, .inl ⟨z, b, m, (N'.fl _).set 0 _ (by decide), .inr ⟨rfl, rfl⟩⟩⟩⟩
        · rw [read_app, r1, show read [.inp y.toNat] = [] from List.filterMap_cons_none (if_neg l), List.append_nil]
        · rw [written_app, r2]; exact List.append_nil _
    · -- it sleeps, and asks again
      dsimp only at k N ip g0
      obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (X.a.calls C ip (by decide +kernel) (by decide +kernel)) g0
      rw [pair_first]
      exact go (v' := v.back a) C (.run (rts_back R) ((X.a5 k b m N ip a).imp fun _ h => .here h.1))
    · -- it sends a character
      dsimp only at k N ip g0 g5 g4 g3 wo
      have a5 : arg v 5 = c := arg_W g5 (by omega)
      have a4 : arg v 4 = M := arg_W g4 (by decide)
      have a3 : arg v 3 = 1 := by unfold arg; rw [g3]; rfl
      obtain ⟨rfl, ⟨j, a, l1', ans, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call3 t (X.a.calls C ip (by decide +kernel) (by decide +kernel)) g0 (T := ⟨v, 0, 0, 16⟩) (R := T) (by show arg v 5 ≠ q; rw [a5]; exact ne) (by show pair q v c T (arg v 5) = _; rw [a5]; exact pair_c ne)
      · have l1' : arg v 3 ≤ T.len := l1'
        have ans : a = 0 ∧ j = arg v 3 ∨ a ≠ 0 ∧ j < arg v 3 ∧ (v.rd (W (arg v 4 + 8 * j)) = false ∨ T.v.wr (W (T.at_ + 8 * j)) = false) := ans
        rw [a3] at l1' ans; rw [a4] at ans
        have small : word v.st.mem < 256 := by rw [wo]; omega
        obtain ⟨rfl, ta, w2, C3, h3⟩ := Second.mailed X (y := q) (v := v) h2 l1' C2 small
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ j = 1 := by
          rcases ans with h | ⟨_, jl, h⟩
          · exact h
          · obtain rfl : j = 0 := by omega
            rw [ta] at h
            rcases h with h | h
            · exact absurd ((ri.m (W M) (by decide)).1.symm.trans h) (by decide)
            · exact absurd ((w2 0 (by decide)).symm.trans h) (by decide)
        rw [pair_first, show arg (Task.mk v 0 0 16).v 5 = c from a5, pair_second ne, show arg (Task.mk v 0 0 16).v 4 = M from a4, ta, List.append_nil]
        refine .two ne lt (v := v.back 0) (A1 := A1 ++ [.put ((z.g 5).toNat % 2 ^ 32)]) C (.run (rts_back R) (X.a6 R k b m N ip).weak) C3 h3 ?_ r2 ?_
        · rw [r1, gots_app]; exact (List.append_nil _).symm
        · rw [puts_app, r3, List.append_nil, wo]
          show _ ++ [(z.g 5).toNat % 2 ^ 32 % 256] = _
          rw [show (z.g 5).toNat % 2 ^ 32 % 256 = (z.g 5).toNat % 256 by omega]
      · rw [pair_first]
        refine go (v' := v.back a) C (.run (rts_back R) ?_)
        show Ways _ _ _ _ (_, v.ip + 2)
        rw [ip2 ip]
        refine .one (ca X.a 35 rfl) fun _ => ⟨_, rfl, .one (ca X.a 36 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
        dsimp only
        rw [if_pos (Classical.byContradiction fun f => a0 ((test0 a).2.1 (by simpa [St.get, View.back, St.put] using not_true f)))]
        exact (to_send X.a ri b m ((Solo.Hosted.Near.set N 0 a (by decide)).fl _) g4 k wo).weak
    · rw [pair_first]; exact go C' (.run R w')
omit S in
theorem Inv.second (ne : c ≠ q) (lt : c < 16) (C : Code v base l1) (h : First l1 l2 rd1 B1 s0 v (some c) A1) (C2 : Code T.v base l2) (h2 : Second l2 rd2 B2 s0 T A2 x) (r1 : read es = gots A1) (r2 : written es = puts A2) (r3 : puts A1 = gots A2 ++ x) (g : Step (pair q v c T) c e N') :
    Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ e) N' := by
  have t : pair q v c T c = some T := pair_c ne
  have go : ∀ {T' : Task}, Code T'.v base l2 → Second l2 rd2 B2 s0 T' A2 x → Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ []) (pair q v c T') := fun a b => by rw [List.append_nil]; exact .two ne lt C h a b r1 r2 r3
  have ro : ∀ a, (nb s0).wr a = false := fun _ => rfl
  cases h2 with
  | mail z R w =>
    rcases way_op t C2 (fun j h => code_ro X.b.len ro (.inl R) h) w g with h | ⟨rfl, st, ip, rfl, C', w'⟩
    · have c_ := X.b.calls C2 h.1 (by decide +kernel) (by decide +kernel)
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call1 t c_ h.2.1
      · rw [pair_second ne, page_is h (by decide)]
        exact go (T' := ⟨(T.v.back 0).page (M / 4096) true, _, _, _⟩) (code_page (v := T.v.back 0) X.b.len C2 (by decide)) (.data z (rts_page (rts_back R)) (X.b1 h))
      · rw [pair_second ne]
        refine go (T' := ⟨T.v.back a, _, _, _⟩) C2 (.mail z (rts_back R) ?_)
        show Ways _ _ _ _ (_, T.v.ip + 2)
        rw [ip2 h.1]
        exact (dressed_b X.b).1.again (by decide) trivial (by rw [show (T.v.back a).st.g 0 = a from BitVec.setWidth_eq a]; exact a0)
    · rw [pair_second ne]; exact go C' (.mail z R w')
  | data z R w =>
    rcases way_op t C2 (fun j h => code_ro X.b.len ro (.inr (.inl R)) h) w g with h | ⟨rfl, st, ip, rfl, C', w'⟩
    · have c_ := X.b.calls C2 h.1 (by decide +kernel) (by decide +kernel)
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call1 t c_ h.2.1
      · rw [pair_second ne, page_is h (by decide)]
        exact go (T' := ⟨(T.v.back 0).page (dat / 4096) true, _, _, _⟩) (code_page (v := T.v.back 0) X.b.len C2 (by decide)) (.run z (rts_page (rts_back R)) (X.b2 R h))
      · rw [pair_second ne]
        refine go (T' := ⟨T.v.back a, _, _, _⟩) C2 (.data z (rts_back R) ?_)
        show Ways _ _ _ _ (_, T.v.ip + 2)
        rw [ip2 h.1]
        exact (dressed_b X.b).2.again (by decide) trivial (by rw [show (T.v.back a).st.g 0 = a from BitVec.setWidth_eq a]; exact a0)
    · rw [pair_second ne]; exact go C' (.data z R w')
  | run z R w =>
    have ri := p2_rich X.hb R
    rcases way_op t C2 (fun j h => code_ro X.b.len ro (.inr (.inr R)) h) w g with (⟨y, b, m, N, ip, g0, g5, g4, wo⟩ | ⟨y, b, m, N, ip, g0, g5⟩) | ⟨rfl, st, ip, rfl, C', w'⟩
    · -- it opens its window
      dsimp only at N ip g0 g5 g4 wo
      have a5 : arg T.v 5 = M := arg_W g5 (by decide)
      have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
      obtain ⟨rfl, rfl⟩ := g.call2 t (X.b.calls C2 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
      rw [pair_second ne, a5, a4]
      exact go (T' := ⟨T.v.back 0, M, 1, _⟩) C2 (.hears (rts_back R) b m (Solo.Hosted.Near.set N 0 (0 : Word) (by decide)) g5 (.inl (ip2 ip)) (.inl ⟨rfl, rfl, wo, rfl⟩))
    · -- it writes a character
      dsimp only at N ip g0 g5
      obtain ⟨rfl, rfl⟩ := g.call7 t (X.b.calls C2 ip (by decide +kernel) (by decide +kernel)) g0
      rw [pair_second ne]
      refine .two ne lt C h (T := ⟨T.v.back 0, _, _, _⟩) (A2 := A2 ++ [.put ((y.g 5).toNat % 2 ^ 32)]) (x := []) C2 (.run z (rts_back R) (X.b4 R b m N ip)) ?_ ?_ ?_
      · rw [read_app, r1]; exact List.append_nil _
      · rw [written_app, r2, puts_app]
        refine congrArg (puts A2 ++ ·) ?_
        show [(T.v.st.g 5).toNat % 256] = [(y.g 5).toNat % 2 ^ 32 % 256]
        rw [g5, show (y.g 5).toNat % 2 ^ 32 % 256 = (y.g 5).toNat % 256 by omega]
      · rw [r3, gots_app]; exact congrArg (· ++ []) (List.append_nil _).symm
    · rw [pair_second ne]; exact go C' (.run z R w')
  | @hears _ y _ R b m N g5 p w =>
    have ri := p2_rich X.hb R
    rcases p with ip | ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, g0⟩ | ip
    · -- it looks at its word
      obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C2 (by rw [ip]; exact cb X.b 21 rfl))
      cases (X.looks R g5 any).symm.trans x'
      rw [pair_second ne]
      rcases w with ⟨a, a', wo, rfl⟩ | ⟨z, wo, rfl⟩
      · exact go C2 (.hears R b m (Solo.Hosted.Near.set N 0 _ (by decide)) g5 (.inr (.inl ⟨rfl, ext_wd wo⟩)) (.inl ⟨a, a', wo, rfl⟩))
      · -- a character has come
        rw [List.append_nil]
        refine .two ne lt C h (T := ⟨looked T.v, _, _, _⟩) (A2 := A2 ++ [.got (word T.v.st.mem)]) (x := []) C2 (.run z R (X.b5 R b m N wo)) r1 ?_ ?_
        · rw [r2, puts_app]; exact (List.append_nil _).symm
        · rw [r3, gots_app, List.append_nil]; rfl
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C2 (by rw [ip]; exact cb X.b 22 rfl)); cases x'
      rw [pair_second ne]
      exact go C2 (.hears R b m ⟨N.sp, N.g, N.mem⟩ g5 (.inr (.inr (.inl ⟨rfl, by have := (Solo.Parrot.flag (T.v.st.g 0)).2 (by rw [g0]; decide); simpa [St.get] using this⟩))) w)
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C2 (by rw [ip]; exact cb X.b 23 rfl)); cases x'
      rw [pair_second ne]
      exact go C2 (.hears R b m N g5 (.inr (.inr (.inr (.inl (if_pos f))))) w)
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C2 (by rw [ip]; exact cb X.b 25 rfl)); cases x'
      rw [pair_second ne]
      exact go C2 (.hears R b m (Solo.Hosted.Near.set N 0 _ (by decide)) g5 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) w)
    · obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (X.b.calls C2 ip (by decide +kernel) (by decide +kernel)) g0
      rw [pair_second ne]
      exact go (T' := ⟨T.v.back a, _, _, _⟩) C2 (.hears (rts_back R) b m (Solo.Hosted.Near.set N 0 a (by decide)) g5 (.inr (.inr (.inr (.inr (.inr (ip2 ip)))))) w)
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C2 (by rw [ip]; exact cb X.b 26 rfl)); cases x'
      rw [pair_second ne]
      exact go C2 (.hears R b m N g5 (.inl rfl) w)
/-- **Every step keeps the invariant**, whoever makes it -/
theorem Inv.step {N : Net} {p : Nat} (I : Inv l1 l2 rd1 rd2 B1 B2 s0 q es N) (g : Step N p e N') : Inv l1 l2 rd1 rd2 B1 B2 s0 q (es ++ e) N' := by
  obtain ⟨T0, t⟩ := g.there
  cases I with
  | one C h r1 r2 =>
    obtain rfl : p = q := Classical.byContradiction fun n => by unfold alone at t; rw [if_neg n] at t; cases t
    exact Inv.lone X S C h r1 r2 g
  | @two v c T A1 A2 x ne lt C h C2 h2 r1 r2 r3 =>
    by_cases a : p = q
    · subst a; exact Inv.first X S ne lt C h C2 h2 r1 r2 r3 g
    by_cases b : p = c
    · subst b; exact Inv.second X ne lt C h C2 h2 r1 r2 r3 g
    · unfold pair at t; rw [if_neg a, if_neg b] at t; cases t
end

/-! ## Part 4. What follows -/
section
variable {q c : Nat} {v : View} {T : Task} {es : List Io} {N : Net} {A : List Ask}
omit X S in
/-- on its way it does what is known, and at the end of it too, if that is a system call -/
theorem On.known {l : List Nat} {Q : St × Word → Prop} (len : l.length ≤ 4096) (C : Code v base l) (w : On l Q v) (h : Q (v.st, v.ip) → ∃ k, k < 4094 ∧ v.ip = W (base + k) ∧ v.calls) : v.Known := by
  have hb : base = 4194304 := rfl
  unfold On at w
  generalize ez : (v.st, v.ip) = z at w
  cases w with
  | here q =>
    obtain ⟨k, lt, ip, c⟩ := h (ez ▸ q)
    refine ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inr ⟨c, by rw [ip2 ip, OneCpu.W_nat (by omega)]; omega⟩⟩
  | step a _ =>
    subst ez
    obtain ⟨y, a⟩ := a
    cases a with
    | go c e =>
      have := codeL_in (show codeL l v.ip ≠ none by rw [c]; nofun)
      exact ⟨by omega, .inl ⟨_, _, codeL_next C c, fun any => by obtain ⟨_, e'⟩ := exec_any (any' := any) e; rw [e']; rfl⟩⟩
omit S in
theorem First.known {n : Option Nat} (C : Code v base l1) (h : First l1 l2 rd1 B1 s0 v n A) : v.Known := by
  have c : ∀ {k}, k < 4094 → v.ip = W (base + k) → sk headA tailA k = some 0xcd → sk headA tailA (k + 1) = some 0x80 → ∃ k, k < 4094 ∧ v.ip = W (base + k) ∧ v.calls := fun lt ip e0 e1 => ⟨_, lt, ip, X.a.calls C ip e0 e1⟩
  cases h with
  | mail _ w => exact On.known X.a.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | child _ w => exact On.known X.a.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | data _ w => exact On.known X.a.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | run _ w =>
    refine On.known X.a.len C w fun h => ?_
    rcases h.2 with ⟨_, _, _, _, ⟨ip, _⟩ | ⟨ip, _⟩⟩ | ⟨_, _, _, _, ip, _⟩
    · exact c (by decide) ip (by decide +kernel) (by decide +kernel)
    · exact c (by decide) ip (by decide +kernel) (by decide +kernel)
    · exact c (by decide) ip (by decide +kernel) (by decide +kernel)
omit S in
theorem Second.known {x : List Nat} (C : Code T.v base l2) (h : Second l2 rd2 B2 s0 T A x) : T.v.Known := by
  have hb : base = 4194304 := rfl
  have c : ∀ {k}, k < 4094 → T.v.ip = W (base + k) → sk headB tailB k = some 0xcd → sk headB tailB (k + 1) = some 0x80 → ∃ k, k < 4094 ∧ T.v.ip = W (base + k) ∧ T.v.calls := fun lt ip e0 e1 => ⟨_, lt, ip, X.b.calls C ip e0 e1⟩
  cases h with
  | mail _ _ w => exact On.known X.b.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | data _ _ w => exact On.known X.b.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | run _ _ w =>
    refine On.known X.b.len C w fun h => ?_
    rcases h with ⟨_, _, _, _, ip, _⟩ | ⟨_, _, _, _, ip, _⟩ <;> exact c (by decide) ip (by decide +kernel) (by decide +kernel)
  | hears R _ _ _ g5 p =>
    have op : ∀ {k n : Nat} {o : Op}, k < 4096 → T.v.ip = W (base + k) → codeL l2 (W (base + k)) = some (o, W (base + n)) → (∀ any, (exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + n)) o T.v.st).isSome) → T.v.Known := fun lt ip c e =>
      ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inl ⟨_, _, codeL_next C (by rw [ip]; exact c), e⟩⟩
    rcases p with ip | ⟨ip, _⟩ | ⟨ip, _⟩ | ip | ⟨ip, _⟩ | ip
    · exact op (by decide) ip (cb X.b 21 rfl) fun any => by rw [X.looks R g5 any]; rfl
    · exact op (by decide) ip (cb X.b 22 rfl) fun _ => rfl
    · exact op (by decide) ip (cb X.b 23 rfl) fun _ => rfl
    · exact op (by decide) ip (cb X.b 25 rfl) fun _ => rfl
    · obtain ⟨k, lt, ip, cc⟩ := c (by decide) ip (by decide +kernel) (by decide +kernel)
      exact ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inr ⟨cc, by rw [ip2 ip, OneCpu.W_nat (by omega)]; omega⟩⟩
    · exact op (by decide) ip (cb X.b 26 rfl) fun _ => rfl
omit S in
theorem Inv.known (I : Inv l1 l2 rd1 rd2 B1 B2 s0 q es N) : N.Known := fun x T t => by
  cases I with
  | one C h =>
    unfold alone at t; split at t
    · cases t; exact h.known X C
    · cases t
  | two ne _ C h C2 h2 =>
    unfold pair at t; split at t
    · cases t; exact h.known X C
    split at t
    · cases t; exact h2.known X C2
    · cases t
/-- **At any time**, whoever's turn it is and whatever the kernel answers, the invariant holds -/
theorem Pipe.inv (g : Steps (alone q s0) es N) : Inv l1 l2 rd1 rd2 B1 B2 s0 q es N :=
  always (I := Inv l1 l2 rd1 rd2 B1 B2 s0 q) (.one S.code (.mail ⟨rfl, rfl, rfl⟩ (by unfold On; rw [S.ip]; exact .one (ca X.a 0 rfl) fun _ => ⟨_, rfl, (dressed_a X.a).1.into (by decide) S.img⟩)) rfl rfl) (fun _ _ _ _ _ i g => i.step X S g) g
/-- **Neither program ever does anything that is forbidden, or unknown** in `Many.lean` -/
theorem Pipe.safe : Safe (alone q s0) := fun _ _ g => (X.inv S g).known X
omit X S in
theorem has_a {rd' wr' : Word → Bool} {l : List Nat} {rd : Word → Bool} {B : List Ask → St × Word → Prop} {z : St × Word} (w : Ways rd' wr' (codeL l) (AtA rd B c A) z) : ∃ z, B A z := by
  induction w with
  | here h => rcases h.2 with ⟨_, b, _⟩ | ⟨_, b, _⟩ <;> exact ⟨_, b⟩
  | step a _ ih => obtain ⟨y, a⟩ := a; exact ih y a
omit X S in
theorem has_b {rd' wr' : Word → Bool} {l : List Nat} {rd : Word → Bool} {B : List Ask → St × Word → Prop} {z : St × Word} (w : Ways rd' wr' (codeL l) (AtB rd B A) z) : ∃ z, B A z := by
  induction w with
  | here h => rcases h with ⟨_, b, _⟩ | ⟨_, b, _⟩ <;> exact ⟨_, b⟩
  | step a _ ih => obtain ⟨y, a⟩ := a; exact ih y a
/-- **What is read and written**, at any time.  `A1`, `A2`: calls after which there is a state that the compiled code of the first and of the second program can be in, or none.  What has been read is what the first one has got; what it has put, the second one has got, in the same order, but for one character at most; and what that one has put has been written -/
theorem Pipe.calls (g : Steps (alone q s0) es N) : ∃ A1 A2 x, (A1 = [] ∨ ∃ z, B1 A1 z) ∧ (A2 = [] ∨ ∃ z, B2 A2 z) ∧ read es = gots A1 ∧ puts A1 = gots A2 ++ x ∧ x.length ≤ 1 ∧ written es = puts A2 := by
  cases X.inv S g with
  | one _ _ r1 r2 => exact ⟨[], [], [], .inl rfl, .inl rfl, r1, rfl, Nat.zero_le _, r2⟩
  | @two _ _ _ A1 A2 x _ _ _ h _ h2 r1 r2 r3 =>
    refine ⟨A1, A2, x, ?_, ?_, r1, r3, ?_, r2⟩
    · cases h with
      | data => exact .inl rfl
      | run _ w => exact .inr (has_a w)
    · cases h2 with
      | mail => exact .inl rfl
      | data => exact .inl rfl
      | run _ _ w => exact .inr (has_b w)
      | hears _ b => exact .inr ⟨_, b⟩
    · cases h2 with
      | hears _ _ _ _ _ _ w => rcases w with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      | _ => simp
/-- **Both wait**: the process `q` is about to ask for a character, and another one has its window open -/
def Wait (N : Net) (q : Nat) : Prop := ∃ T c R, N q = some T ∧ T.v.calls ∧ T.v.st.g 0 = 8 ∧ c ≠ q ∧ N c = some R ∧ 1 ≤ R.len
/-- **Then nothing is on its way**: both compiled programs are in a state in which they ask for a character, and the second one has got all that the first one has put -/
theorem Pipe.waits (g : Steps (alone q s0) es N) (w : Wait N q) : ∃ A1 A2 z1 z2, B1 A1 (z1, W getA) ∧ B2 A2 (z2, W getA) ∧ read es = gots A1 ∧ puts A1 = gots A2 ∧ written es = puts A2 := by
  obtain ⟨T, c, R, t, cl, g8, ne, r, o⟩ := w
  have no : ∀ {v : View} {Q : St × Word → Prop}, Code v base l1 → v.calls → On l1 Q v → Q (v.st, v.ip) := fun {v Q} C cl w => by
    unfold On at w
    generalize ez : (v.st, v.ip) = z at w
    cases w with
    | here h => exact ez ▸ h
    | step a _ =>
      subst ez
      obtain ⟨y, a⟩ := a
      cases a with
      | go c' e => have := codeL_next C c'; rw [View.calls_next cl] at this; cases this
  cases X.inv S g with
  | one => unfold alone at r; rw [if_neg ne] at r; cases r
  | @two v c' T' A1 A2 x ne' _ C h _ h2 r1 r2 r3 =>
    obtain rfl : c = c' := Classical.byContradiction fun n => by unfold pair at r; rw [if_neg ne, if_neg n] at r; cases r
    cases (pair_c ne').symm.trans r
    cases pair_q.symm.trans t
    have f : ∃ z1, B1 A1 (z1, W getA) := by
      cases h with
      | data _ w => have := (no C cl w).2.1; dsimp only at this g8; rw [g8] at this; exact absurd this (by decide)
      | run _ w =>
        rcases (no C cl w).2 with ⟨_, b, _⟩ | ⟨_, _, _, _, _, g0, _⟩
        · exact ⟨_, b⟩
        · dsimp only at g0 g8; rw [g8] at g0; exact absurd g0 (by decide)
    obtain ⟨z1, b1⟩ := f
    cases h2 with
    | mail z => omega
    | data z => omega
    | run z => omega
    | hears _ b _ _ _ _ w =>
      rcases w with ⟨_, _, _, rfl⟩ | ⟨z, _⟩
      · exact ⟨A1, A2, z1, _, b1, b, r1, by rw [r3, List.append_nil], r2⟩
      · omega
end

/-! ## Part 5. There is a run for every text -/
section
variable {q c : Nat} {v : View} {T : Task} {A1 A2 : List Ask}
omit X S in
/-- on its way to `Q`, it can get there -/
theorem go_there {N : Net} {l : List Nat} {Q : St × Word → Prop} (t : N q = some T) (C : Code T.v base l) (ro : ∀ j, j < l.length → T.v.wr (W (base + j)) = false) (w : On l Q T.v) : ∃ v', Steps N [] (N.put q (some { T with v := v' })) ∧ Q (v'.st, v'.ip) ∧ Rts v' T.v ∧ Code v' base l := by
  obtain ⟨v', S, h, R, C'⟩ := Solo.Hosted.to_there w C ro rfl rfl rfl
  exact ⟨v', lift S t, h, R, C'⟩
omit X S in
theorem Rts.trans {a b d : View} (h : Rts a b) (g : Rts b d) : Rts a d := ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩
/-- the first program runs, after the calls `A` of the compiled code -/
structure Runs1 (l1 : List Nat) (rd1 : Word → Bool) (B1 : List Ask → St × Word → Prop) (s0 : View) (c : Nat) (v : View) (A : List Ask) : Prop where
  code : Code v base l1
  rts : Rts v (P2 s0)
  on : On l1 (AtA rd1 B1 c A) v
/-- ... and is about to ask for a character -/
structure Asks1 (l1 : List Nat) (rd1 : Word → Bool) (B1 : List Ask → St × Word → Prop) (s0 : View) (c : Nat) (v : View) (A : List Ask) : Prop where
  code : Code v base l1
  rts : Rts v (P2 s0)
  at_ : AtA rd1 B1 c A (v.st, v.ip)
  ip : v.ip = W (base + 36)
  g0 : v.st.g 0 = 8
/-- the second program has opened its window, and nothing has come -/
structure Hears2 (l2 : List Nat) (rd2 : Word → Bool) (B2 : List Ask → St × Word → Prop) (s0 : View) (T : Task) (A : List Ask) : Prop where
  code : Code T.v base l2
  rts : Rts T.v (P2 (nb s0))
  z : ∃ z, B2 A (z, W getA) ∧ may rd2 8 (z.g Machine.rsp) = true ∧ Near T.v.st z
  g5 : T.v.st.g 5 = W M
  ip : T.v.ip = W (base + 3663)
  open_ : T.len = 1 ∧ T.at_ = M ∧ word T.v.st.mem = 256 ∧ T.only = 16
omit S in
/-- **The second program gets back to its question for a character**, by itself, and writes on its way what there is to write; `most2`: at most so many characters after these inputs -/
theorem Pipe.drain (ne : c ≠ q) {most2 : List Nat → Nat} (few : ∀ {T z}, B2 T z → (puts T).length ≤ most2 (gots T)) : ∀ (k : Nat) {T : Task} {A : List Ask}, T.len = 0 ∧ T.only = 16 → Code T.v base l2 → Rts T.v (P2 (nb s0)) → On l2 (AtB rd2 B2 A) T.v → most2 (gots A) - (puts A).length < k →
    ∃ es T' A', Steps (pair q v c T) es (pair q v c T') ∧ read es = [] ∧ gots A' = gots A ∧ Hears2 l2 rd2 B2 s0 T' A' := fun k => by
  induction k with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro T A z C R w lt
    obtain ⟨v1, s1, h, R1, C1⟩ := go_there (N := pair q v c T) (q := c) (T := T) (pair_c ne) C (fun j h => code_ro X.b.len (fun _ => rfl) (.inr (.inr R)) h) w
    rw [pair_second ne] at s1
    have R1 := R1.trans R
    rcases h with ⟨y, b, m, N, ip, g0, g5, g4, wo⟩ | ⟨y, b, m, N, ip, g0, g5⟩
    · dsimp only at N ip g0 g5 g4 wo
      have a5 : arg v1 5 = M := arg_W g5 (by decide)
      have a4 : arg v1 4 = 1 := by unfold arg; rw [g4]; rfl
      have o := Step.opens (N := pair q v c ⟨v1, T.at_, T.len, T.only⟩) (q := c) (pair_c ne) (X.b.calls C1 ip (by decide +kernel) (by decide +kernel)) g0 (by show arg v1 5 < _; rw [a5]; decide) (by show arg v1 5 % 8 = 0; rw [a5]; decide) (by show arg v1 4 ≤ _; rw [a4]; decide)
      rw [pair_second ne, show arg (Task.mk v1 T.at_ T.len T.only).v 5 = M from a5, show arg (Task.mk v1 T.at_ T.len T.only).v 4 = 1 from a4] at o
      exact ⟨_, ⟨v1.back 0, M, 1, T.only⟩, A, s1.snoc o, rfl, rfl, C1, R1, ⟨y, b, m, N.set 0 (0 : Word) (by decide)⟩, g5, ip2 ip, rfl, rfl, wo, z.2⟩
    · dsimp only at N ip g0 g5
      have o := Step.own (N := pair q v c ⟨v1, T.at_, T.len, T.only⟩) (q := c) (pair_c ne) (.out (X.b.calls C1 ip (by decide +kernel) (by decide +kernel)) g0)
      rw [pair_second ne] at o
      have w' := X.b4 R1 b m N ip
      obtain ⟨_, b'⟩ := has_b w'
      have f := few b'
      rw [puts_app, gots_app, List.length_append] at f
      have f : (puts A).length + 1 ≤ most2 (gots A ++ []) := f
      rw [List.append_nil] at f
      obtain ⟨es, T', A', s2, r, e, H⟩ := ih (T := ⟨v1.back 0, T.at_, T.len, T.only⟩) z C1 R1 w' (by rw [puts_app, gots_app, List.length_append]; show most2 (gots A ++ []) - ((puts A).length + 1) < k; rw [List.append_nil]; omega)
      refine ⟨_, T', A', (s1.snoc o).trans s2, by rw [read_app, r]; rfl, by rw [e, gots_app]; exact List.append_nil _, H⟩
omit S in
/-- **A character goes through the pipe**: the first program sends it, the second one gets it, and both are on their way again -/
theorem Pipe.pass (ne : c ≠ q) (lt : c < 16) {most2 : List Nat → Nat} (few : ∀ {T z}, B2 T z → (puts T).length ≤ most2 (gots T)) (C : Code v base l1) (R : Rts v (P2 s0)) (k : kid v.st.mem = c) {z : St} (b : B1 A1 (z, W putA)) (m : may rd1 8 (z.g Machine.rsp) = true) (N : Near v.st z) (ip : v.ip = W (base + 3699))
    (g0 : v.st.g 0 = 3) (g5 : v.st.g 5 = W c) (g4 : v.st.g 4 = W M) (g3 : v.st.g 3 = 1) (wo : word v.st.mem = (z.g 5).toNat % 256) (H : Hears2 l2 rd2 B2 s0 T A2) :
    ∃ es T' A2', Steps (pair q v c T) es (pair q (v.back 0) c T') ∧ read es = [] ∧ Runs1 l1 rd1 B1 s0 c (v.back 0) (A1 ++ [.put ((z.g 5).toNat % 2 ^ 32)]) ∧ Hears2 l2 rd2 B2 s0 T' A2' := by
  have a5 : arg v 5 = c := arg_W g5 (by omega)
  have a4 : arg v 4 = M := arg_W g4 (by decide)
  have a3 : arg v 3 = 1 := by unfold arg; rw [g3]; rfl
  obtain ⟨n1, a1, w1, al⟩ := H.open_
  obtain ⟨y, b2, m2, N2⟩ := H.z
  have small : word v.st.mem < 256 := by rw [wo]; omega
  have bytes : ∀ {p : Word → Bool}, may p 8 (W M) = true → ∀ i, i < 8 → p (W (M + i)) = true := fun h i l => by have := Solo.may_at h i l; rwa [OneCpu.W_add] at this
  have o := Step.sends (N := pair q v c T) (q := q) (T := ⟨v, 0, 0, 16⟩) (R := T) (j := 1) (a := 0) pair_q (X.a.calls C ip (by decide +kernel) (by decide +kernel)) g0 (by show arg v 5 ≠ q; rw [a5]; exact ne) (by show pair q v c T (arg v 5) = _; rw [a5]; exact pair_c ne)
    (by show arg v 4 < _; rw [a4]; decide) (by show arg v 4 % 8 = 0; rw [a4]; decide) (by show 0 < arg v 3; rw [a3]; decide) (by show arg v 3 ≤ _; rw [a3, n1]; exact Nat.le_refl _) (Task.bars_all al q) (by decide) (.inl ⟨rfl, by show 1 = arg v 3; rw [a3]⟩)
    (fun i hi => ⟨by show v.rd (W (arg v 4 + i)) = true; rw [a4]; exact bytes ((p2_rich X.ha R).may_ (a := M) (by decide)).1 i hi, by rw [a1]; exact bytes ((p2_rich X.hb H.rts).may_ (a := M) (by decide)).2 i hi⟩)
  rw [pair_first, show arg (Task.mk v 0 0 16).v 5 = c from a5, pair_second ne, show arg (Task.mk v 0 0 16).v 4 = M from a4, a1] at o
  -- the second one looks at its word
  obtain ⟨_, _, _, C3, h3⟩ := Second.mailed X (y := q) (v := v) (.hears H.rts b2 m2 N2 H.g5 (.inl H.ip) (.inl ⟨n1, a1, w1, rfl⟩)) (by omega) H.code small
  have R3 : Rts (got T.v v M M 1) (P2 (nb s0)) := H.rts
  have N3 : Near (got T.v v M M 1).st y := N2.other fun x e => if_neg (by have hM : M = 4325376 := rfl; have hd : dat / 4096 = 1040 := rfl; omega)
  have l := Step.own (N := pair q (v.back 0) c ⟨got T.v v M M 1, q + 1, 0, T.only⟩) (q := c) (pair_c ne) (.op (any := T.v.st.fl) (codeL_next C3 (by rw [show (got T.v v M M 1).ip = _ from H.ip]; exact cb X.b 21 rfl)) (X.looks R3 H.g5 _))
  rw [pair_second ne] at l
  have w' := X.b5 R3 b2 m2 N3 (by rw [word_got]; exact small)
  obtain ⟨es, T', A', s2, r, _, H'⟩ := X.drain (v := v.back 0) ne few _ (T := ⟨looked (got T.v v M M 1), q + 1, 0, T.only⟩) ⟨rfl, al⟩ C3 R3 w' (Nat.lt_succ_self _)
  refine ⟨_, T', A', ((Steps.nil.snoc o).snoc l).trans s2, by rw [read_app, r]; rfl, ⟨C, R, (X.a6 R k b m N ip).weak⟩, H'⟩
/-- **The first program gets to its next question for a character**, and the second one waits again: if it can't write for ever without reading -/
theorem Pipe.to_ask (ne : c ≠ q) (lt : c < 16) {most1 most2 : List Nat → Nat} (few1 : ∀ {T z}, B1 T z → (puts T).length ≤ most1 (gots T)) (few2 : ∀ {T z}, B2 T z → (puts T).length ≤ most2 (gots T)) : ∀ (k : Nat) {v : View} {T : Task} {A1 A2 : List Ask}, Runs1 l1 rd1 B1 s0 c v A1 → Hears2 l2 rd2 B2 s0 T A2 → most1 (gots A1) - (puts A1).length < k →
    ∃ es v' T' A1' A2', Steps (pair q v c T) es (pair q v' c T') ∧ read es = [] ∧ Asks1 l1 rd1 B1 s0 c v' A1' ∧ Hears2 l2 rd2 B2 s0 T' A2' := fun k => by
  induction k with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro v T A1 A2 P H l
    have ro : ∀ {v : View}, Rts v (P2 s0) → ∀ j, j < l1.length → v.wr (W (base + j)) = false := fun R j h => code_ro X.a.len S.ro (.inr (.inr R)) h
    obtain ⟨v1, s1, h, R1, C1⟩ := go_there (N := pair q v c T) (q := q) (T := ⟨v, 0, 0, 16⟩) pair_q P.code (ro P.rts) P.on
    rw [pair_first] at s1
    have R1 := R1.trans P.rts
    obtain ⟨kd, h⟩ := h
    rcases h with ⟨z, b, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b, m, N, ip, g0, g5, g4, g3, wo⟩
    · exact ⟨_, v1, T, A1, A2, s1, rfl, ⟨C1, R1, ⟨kd, .inl ⟨z, b, m, N, .inl ⟨ip, g0⟩⟩⟩, ip, g0⟩, H⟩
    · -- it sleeps first
      dsimp only at kd N ip g0
      have o := Step.own (N := pair q v1 c T) (q := q) (T := ⟨v1, 0, 0, 16⟩) pair_q (.sleep (a := 0) (X.a.calls C1 ip (by decide +kernel) (by decide +kernel)) g0 (by decide))
      rw [pair_first] at o
      obtain ⟨v2, s2, ⟨h, ip', g0'⟩, R2, C2⟩ := go_there (N := pair q (v1.back 0) c T) (q := q) (T := ⟨v1.back 0, 0, 0, 16⟩) pair_q C1 (ro (v := v1.back 0) R1) (X.a5 kd b m N ip 0)
      rw [pair_first] at s2
      exact ⟨_, v2, T, A1, A2, (s1.snoc o).trans s2, rfl, ⟨C2, R2.trans R1, h, ip', g0'⟩, H⟩
    · dsimp only at kd N ip g0 g5 g4 g3 wo
      obtain ⟨es, T', A2', s2, r, P', H'⟩ := X.pass ne lt few2 C1 R1 kd b m N ip g0 g5 g4 g3 wo H
      obtain ⟨_, b'⟩ := has_a P'.on
      have f := few1 b'
      rw [puts_app, gots_app, List.length_append] at f
      have f : (puts A1).length + 1 ≤ most1 (gots A1 ++ []) := f
      rw [List.append_nil] at f
      obtain ⟨es', v', T'', A1', A2'', s3, r', K⟩ := ih P' H' (by rw [puts_app, gots_app, List.length_append]; show most1 (gots A1 ++ []) - ((puts A1).length + 1) < k; rw [List.append_nil]; omega)
      exact ⟨_, v', T'', A1', A2'', (s1.trans s2).trans s3, by rw [read_app, read_app, r, r']; rfl, K⟩
/-- **Both get ready** -/
theorem Pipe.readies (ne : c ≠ q) (lt : c < 16) {most2 : List Nat → Nat} (few2 : ∀ {T z}, B2 T z → (puts T).length ≤ most2 (gots T)) (r1 : ∀ a : Word, a.toNat / 4096 = 1025 → s0.rd a = true) (no : ∀ a : Word, a.toNat / 4096 = M / 4096 ∨ a.toNat / 4096 = dat / 4096 → s0.rd a = false) :
    ∃ es v T A2, Steps (alone q s0) es (pair q v c T) ∧ read es = [] ∧ Runs1 l1 rd1 B1 s0 c v [] ∧ Hears2 l2 rd2 B2 s0 T A2 := by
  have hM : M / 4096 = 1056 := rfl
  have hd : dat / 4096 = 1040 := rfl
  have hb : base / 4096 = 1024 := rfl
  have t : ∀ {v : View}, alone q v q = some ⟨v, 0, 0, 16⟩ := fun {v} => if_pos rfl
  -- the first page
  obtain ⟨v1, s1, h1, R1, C1⟩ := go_there (N := alone q s0) (q := q) (T := ⟨s0, 0, 0, 16⟩) (Q := AskP 3584 M (Img l2)) t S.code (fun j _ => S.ro _) (by unfold On; dsimp only; rw [S.ip]; exact .one (ca X.a 0 rfl) fun _ => ⟨_, rfl, (dressed_a X.a).1.into (by decide) S.img⟩)
  rw [alone_put] at s1
  have o1 := s1.snoc (.own (T := ⟨v1, 0, 0, 16⟩) t (.page (X.a.calls C1 h1.1 (by decide +kernel) (by decide +kernel)) h1.2.1 (by rw [show v1.st.g 5 = _ from h1.2.2.1]; decide) fun a h => by rw [show v1.rd = _ from R1.1]; exact no a (.inl (h.trans (by rw [show v1.st.g 5 = _ from h1.2.2.1]; decide)))))
  rw [alone_put] at o1
  have e1 := page_is h1 (by decide); unfold arg at e1
  dsimp only at o1
  rw [e1] at o1
  -- the second program
  have R1' : Rts ((v1.back 0).page (M / 4096) true) (P1 s0) := rts_page (rts_back R1)
  obtain ⟨v2, s2, h2, R2, C2⟩ := go_there (N := alone q _) (q := q) (T := ⟨(v1.back 0).page (M / 4096) true, 0, 0, 16⟩) t (code_page (v := v1.back 0) X.a.len C1 (by decide)) (fun j h => code_ro X.a.len S.ro (.inr (.inl R1')) h) (X.a1 h1)
  rw [alone_put] at s2
  have R2 := R2.trans R1'
  have a5 : arg v2 5 = base := arg_W h2.2.2.1 (by decide)
  have a4 : arg v2 4 = 4198400 := arg_W h2.2.2.2.1 (by decide)
  have o2 := (o1.trans s2).snoc (.starts (T := ⟨v2, 0, 0, 16⟩) (i := c) t (X.a.calls C2 h2.1 (by decide +kernel) (by decide +kernel)) h2.2.1 lt (if_neg ne) (by show arg v2 5 < _; rw [a5]; decide) fun a h => by
    have h : a.toNat / 4096 = arg v2 4 / 4096 := h
    rw [a4] at h; show v2.rd a = true; rw [R2.1]; exact (if_neg (by omega)).trans (r1 a (by omega)))
  rw [alone_put, alone_second ne, show arg (Task.mk v2 0 0 16).v 5 = base from a5, show arg (Task.mk v2 0 0 16).v 4 = 4198400 from a4] at o2
  obtain ⟨D0, w0⟩ := X.b0 h2
  -- the other page of the first one
  obtain ⟨v3, s3, h3, R3, C3⟩ := go_there (N := pair q (v2.back (W c)) c _) (q := q) (T := ⟨v2.back (W c), 0, 0, 16⟩) pair_q C2 (fun j h => code_ro X.a.len S.ro (.inr (.inl (rts_back R2))) h) (X.a2 R2 h2 lt)
  rw [pair_first] at s3
  have R3 : Rts v3 (P1 s0) := R3.trans R2
  have o3 := (o2.trans s3).snoc (.own (T := ⟨v3, 0, 0, 16⟩) pair_q (.page (X.a.calls C3 h3.1 (by decide +kernel) (by decide +kernel)) h3.2.1 (by rw [show v3.st.g 5 = _ from h3.2.2.1]; decide) fun a h => by
    have e : a.toNat / 4096 = dat / 4096 := h.trans (by rw [show v3.st.g 5 = _ from h3.2.2.1]; decide)
    rw [show v3.rd = _ from R3.1]; exact (if_neg (by omega)).trans (no a (.inr e))))
  rw [pair_first] at o3
  have e3 := page_is h3 (by decide); unfold arg at e3
  dsimp only at o3
  rw [e3] at o3
  -- the two pages of the second one
  have rob : ∀ {v : View}, Rts v (nb s0) ∨ Rts v (P1 (nb s0)) ∨ Rts v (P2 (nb s0)) → ∀ j, j < l2.length → v.wr (W (base + j)) = false := fun R j h => code_ro X.b.len (fun _ => rfl) R h
  obtain ⟨u1, p1, k1, Q1, D1⟩ := go_there (N := pair q _ c ⟨newborn v2 base 1025, 0, 0, 16⟩) (q := c) (T := ⟨newborn v2 base 1025, 0, 0, 16⟩) (pair_c ne) D0 (rob (.inl ⟨rfl, rfl, rfl⟩)) w0
  rw [pair_second ne] at p1
  have Q1 : Rts u1 (nb s0) := Q1
  have o4 := (o3.trans p1).snoc (.own (T := ⟨u1, 0, 0, 16⟩) (pair_c ne) (.page (X.b.calls D1 k1.1 (by decide +kernel) (by decide +kernel)) k1.2.1 (by rw [show u1.st.g 5 = _ from k1.2.2.1]; decide) fun a h => by
    have e : a.toNat / 4096 = M / 4096 := h.trans (by rw [show u1.st.g 5 = _ from k1.2.2.1]; decide)
    rw [show u1.rd = _ from Q1.1]; exact decide_eq_false (by omega)))
  rw [pair_second ne] at o4
  have e4 := page_is k1 (by decide); unfold arg at e4
  dsimp only at o4
  rw [e4] at o4
  have Q1' : Rts ((u1.back 0).page (M / 4096) true) (P1 (nb s0)) := rts_page (rts_back Q1)
  obtain ⟨u2, p2, k2, Q2, D2⟩ := go_there (N := pair q _ c ⟨(u1.back 0).page (M / 4096) true, 0, 0, 16⟩) (q := c) (T := ⟨(u1.back 0).page (M / 4096) true, 0, 0, 16⟩) (pair_c ne) (code_page (v := u1.back 0) X.b.len D1 (by decide)) (rob (.inr (.inl Q1'))) (X.b1 k1)
  rw [pair_second ne] at p2
  have Q2 := Q2.trans Q1'
  have o5 := (o4.trans p2).snoc (.own (T := ⟨u2, 0, 0, 16⟩) (pair_c ne) (.page (X.b.calls D2 k2.1 (by decide +kernel) (by decide +kernel)) k2.2.1 (by rw [show u2.st.g 5 = _ from k2.2.2.1]; decide) fun a h => by
    have e : a.toNat / 4096 = dat / 4096 := h.trans (by rw [show u2.st.g 5 = _ from k2.2.2.1]; decide)
    rw [show u2.rd = _ from Q2.1]; exact (if_neg (by omega)).trans (decide_eq_false (by omega))))
  rw [pair_second ne] at o5
  have e5 := page_is k2 (by decide); unfold arg at e5
  dsimp only at o5
  rw [e5] at o5
  obtain ⟨es, T', A', s6, r, _, H⟩ := X.drain (v := (v3.back 0).page (dat / 4096) true) ne few2 _ (T := ⟨(u2.back 0).page (dat / 4096) true, 0, 0, 16⟩) ⟨rfl, rfl⟩ (code_page (v := u2.back 0) X.b.len D2 (by decide)) (rts_page (rts_back Q2)) (X.b2 Q2 k2) (Nat.lt_succ_self _)
  exact ⟨_, _, T', A', o5.trans s6, by rw [read_app, r]; rfl, ⟨code_page (v := v3.back 0) X.a.len C3 (by decide), rts_page (rts_back R3), (X.a3 R3 h3).weak⟩, H⟩
/-- **Whatever is typed can go through the pipe**: there are steps in which exactly this text is read, and after them both programs wait; `c`: the number that the second process gets -/
theorem Pipe.can (ne : c ≠ q) (lt : c < 16) {most1 most2 : List Nat → Nat} (few1 : ∀ {T z}, B1 T z → (puts T).length ≤ most1 (gots T)) (few2 : ∀ {T z}, B2 T z → (puts T).length ≤ most2 (gots T)) (r1 : ∀ a : Word, a.toNat / 4096 = 1025 → s0.rd a = true)
    (no : ∀ a : Word, a.toNat / 4096 = M / 4096 ∨ a.toNat / 4096 = dat / 4096 → s0.rd a = false) (t : List Nat) (h : ∀ x ∈ t, x < 256) : ∃ es N, Steps (alone q s0) es N ∧ read es = t ∧ Wait N q := by
  have key : ∃ es v T A1 A2, Steps (alone q s0) es (pair q v c T) ∧ read es = t ∧ Asks1 l1 rd1 B1 s0 c v A1 ∧ Hears2 l2 rd2 B2 s0 T A2 := by
    revert h
    refine Solo.Hosted.snoc_ind (P := fun t => (∀ x ∈ t, x < 256) → ∃ es v T A1 A2, Steps (alone q s0) es (pair q v c T) ∧ read es = t ∧ Asks1 l1 rd1 B1 s0 c v A1 ∧ Hears2 l2 rd2 B2 s0 T A2) (fun _ => ?_) (fun t x ih h => ?_) t
    · obtain ⟨es, v, T, A2, s, r, P, H⟩ := X.readies S ne lt few2 r1 no
      obtain ⟨es', v', T', A1', A2', s', r', K⟩ := X.to_ask S ne lt few1 few2 _ P H (Nat.lt_succ_self _)
      exact ⟨_, v', T', A1', A2', s.trans s', by rw [read_app, r, r']; rfl, K⟩
    · obtain ⟨es, v, T, A1, A2, s, r, P, H⟩ := ih fun y m => h y (List.mem_append_left _ m)
      have lx := h x (List.mem_append_right _ List.mem_cons_self)
      have ex : (W x).toNat = x := OneCpu.W_nat (by omega)
      have o := Step.own (N := pair q v c T) (q := q) (T := ⟨v, 0, 0, 16⟩) pair_q (.inp (W x) (X.a.calls P.code P.ip (by decide +kernel) (by decide +kernel)) P.g0)
      rw [pair_first] at o
      obtain ⟨kd, hh⟩ := P.at_
      rcases hh with ⟨z, b, m, N, _⟩ | ⟨_, _, _, _, _, g0, _⟩
      · have w := (X.a4 P.rts kd b m N P.ip (y := W x) (by omega)).weak
        obtain ⟨es', v', T', A1', A2', s', r', K⟩ := X.to_ask S ne lt few1 few2 _ (v := { v.back 0 with st := (v.back 0).st.put 5 (W x) }) ⟨P.code, P.rts, w⟩ H (Nat.lt_succ_self _)
        refine ⟨_, v', T', A1', A2', (s.snoc o).trans s', ?_, K⟩
        rw [read_app, read_app, r, r', List.append_nil, ex]
        exact congrArg _ (List.filterMap_cons_some (if_pos lx))
      · have g8 := P.g0; dsimp only at g0; rw [g8] at g0; exact absurd g0 (by decide)
  obtain ⟨es, v, T, A1, A2, s, r, P, H⟩ := key
  exact ⟨es, _, s, r, ⟨v, 0, 0, 16⟩, c, T, pair_q, X.a.calls P.code P.ip (by decide +kernel) (by decide +kernel), P.g0, ne, pair_c ne, by rw [H.open_.1]; exact Nat.le_refl _⟩
end
end
end

/-! ## Part 6. How the bytes are put together, and where the first process has them -/
/-- the compiled program in the bytes `l`, which begin with 72 others, between `h` and `t` -/
def dress (h t l : List Nat) : List Nat := h ++ (l.drop 72 ++ (List.replicate (3584 - l.length) 0 ++ t))
theorem dress_ok {h t l : List Nat} (h72 : h.length = 72) (t512 : t.length ≤ 512) (a : 72 ≤ l.length) (b : l.length ≤ 3584) : Dressed h t (dress h t l) ∧ ∀ j x, 72 ≤ j → l[j]? = some x → (dress h t l)[j]? = some x := by
  have d : (l.drop 72).length = l.length - 72 := List.length_drop
  refine ⟨⟨by unfold dress; simp only [List.length_append, List.length_replicate, d]; omega, fun j x e => ?_⟩, fun j x lo e => ?_⟩
  · unfold sk at e
    unfold dress
    split at e
    · rw [List.getElem?_append_left (by omega)]; exact e
    · split at e
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, d, h72, show j - 72 - (l.length - 72) - (3584 - l.length) = j - 3584 by omega]; exact e
      · cases e
  · have lt := (List.getElem?_eq_some_iff.1 e).1
    unfold dress
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), h72, List.getElem?_drop, show 72 + (j - 72) = j by omega]; exact e
/-- the image `img`, 64-bit words, has the bytes `l1` at its beginning, and `l2` at the beginning of its second page -/
def In (l1 l2 : List Nat) (img : Nat → Nat) : Prop := (∀ j x, l1[j]? = some x → img (j / 8) / 256 ^ (j % 8) % 256 = x) ∧ ∀ j x, l2[j]? = some x → img (512 + j / 8) / 256 ^ (j % 8) % 256 = x
/-- such an image, with zeros in all other places -/
theorem there_is {l1 l2 : List Nat} (a : l1.length ≤ 4096) (b1 : l1.all (fun x => decide (x < 256)) = true) (b2 : l2.all (fun x => decide (x < 256)) = true) : ∃ img, In l1 l2 img ∧ ∀ i, img i < 2 ^ 64 := by
  obtain ⟨h, lt⟩ := Solo.Hosted.imageOf_in (l := l1 ++ (List.replicate (4096 - l1.length) 0 ++ l2)) (by
    rw [List.all_append, List.all_append, b1, b2]
    simp)
  refine ⟨_, ⟨fun j x e => h j x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e), fun j x e => ?_⟩, lt⟩
  have := h (4096 + j) x (by rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, show 4096 + j - l1.length - (4096 - l1.length) = j by omega]; exact e)
  rwa [show (4096 + j) / 8 = 512 + j / 8 by omega, show (4096 + j) % 8 = j % 8 by omega] at this
/-- **So the first process begins with them** -/
theorem first_starts {l1 l2 : List Nat} {img : Nat → Nat} (a : l1.length ≤ 4096) (b : l2.length ≤ 4096) (h : In l1 l2 img) : Starts l1 l2 (Solo.first img) := by
  have hb : base = 4194304 := rfl
  have s : ∀ i a, i < 65536 → a ≠ .write → Solo.imageAt img (W (base + i)).toNat a = some (img (i / 8)) := fun i a l n => by
    have v : (W (base + i)).toNat = 4194304 + i := OneCpu.W_nat (by omega)
    unfold Solo.imageAt
    rw [v, if_pos ⟨by omega, by omega, n⟩, show ((4194304 + i) / 4096 - 4194304 / 4096) * 512 + (4194304 + i) % 4096 / 8 = i / 8 by omega]
  have m : ∀ i, i < 65536 → ((Solo.first img).st.mem (W (base + i))).toNat = img (i / 8) / 256 ^ (i % 8) % 256 := fun i l => by
    show (Solo.byteOf (Solo.imageAt img _ .read) (W (base + i))).toNat = _
    rw [s i .read l nofun]
    unfold Solo.byteOf
    dsimp only
    rw [OneCpu.W_nat (by omega), BitVec.toNat_ofNat, show (base + i) % 8 = i % 8 by omega]
  refine ⟨fun j x e => ?_, fun j x e => ?_, rfl, fun a => ?_⟩
  · have l := (List.getElem?_eq_some_iff.1 e).1
    refine ⟨?_, (m j (by omega)).trans (h.1 j x e)⟩
    show (Solo.imageAt img _ .exec).isSome = true
    rw [s j .exec (by omega) nofun]; rfl
  · have l := (List.getElem?_eq_some_iff.1 e).1
    have := m (4096 + j) (by omega)
    rw [show base + (4096 + j) = 4198400 + j by omega, show (4096 + j) / 8 = 512 + j / 8 by omega, show (4096 + j) % 8 = j % 8 by omega] at this
    exact this.trans (h.2 j x e)
  · show (Solo.imageAt img _ .write).isSome = false
    unfold Solo.imageAt; rw [if_neg (by rintro ⟨_, _, h⟩; exact h rfl)]; rfl
/-- `Pipe.can` for such an image -/
theorem Pipe.can_first {l1 l2 : List Nat} {rd1 wr1 rd2 wr2 : Word → Bool} {B1 B2 : List Ask → St × Word → Prop} (X : Pipe l1 l2 rd1 wr1 rd2 wr2 B1 B2) {img : Nat → Nat} (h : In l1 l2 img) {q c : Nat} (ne : c ≠ q) (lt : c < 16) {most1 most2 : List Nat → Nat}
    (few1 : ∀ {T z}, B1 T z → (puts T).length ≤ most1 (gots T)) (few2 : ∀ {T z}, B2 T z → (puts T).length ≤ most2 (gots T)) (t : List Nat) (k : ∀ x ∈ t, x < 256) : ∃ es N, Steps (alone q (Solo.first img)) es N ∧ read es = t ∧ Wait N q :=
  X.can (first_starts X.a.len X.b.len h) ne lt few1 few2 (fun a e => by
    show (Solo.imageAt img a.toNat .read).isSome = true
    unfold Solo.imageAt; rw [if_pos ⟨by omega, by omega, nofun⟩]; rfl) (fun a e => by
    show (Solo.imageAt img a.toNat .read).isSome = false
    have hM : M / 4096 = 1056 := rfl
    have hd : dat / 4096 = 1040 := rfl
    unfold Solo.imageAt; rw [if_neg (by omega)]; rfl) t k
end Many.Piped
#print axioms Many.Piped.Pipe.safe
#print axioms Many.Piped.Pipe.calls
#print axioms Many.Piped.Pipe.waits
#print axioms Many.Piped.Pipe.can
#print axioms Many.Piped.first_starts
