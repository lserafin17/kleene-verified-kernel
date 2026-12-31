-- SPDX-License-Identifier: Apache-2.0
/-
  Two programs in machine code that work together, verified on the machine of `Many.lean`: the first one reads characters and sends them to the second one, which it has started; the second one writes them.

    first, at 0x400000 (`pb`, 103 bytes)               second, at 0x401000 in the image, runs at 0x500000 (`cb`, 78 bytes)
    start:  mov  $0x500000, %edi                       start:  mov  $1, %eax          # a page for its word
            mov  $0x401000, %esi                               mov  $0x600000, %edi
            mov  $0, %eax                                      mov  $1, %esi
            int  $128             # a new process              int  $128
            cmp  $15, %rax                                     test %rax, %rax
            ja   start            # there is no room           jne  start
            mov  %rax, %rbx       # its number                 mov  %rdi, %rbx
    page:   mov  $1, %eax         # a page for its word        mov  $256, %ecx
            mov  $0x600000, %edi                       loop:   mov  %rcx, (%rbx)      # 256: nothing has come
            mov  $1, %esi                                      mov  $2, %eax          # open a window for one word
            int  $128                                          mov  %rbx, %rdi
            test %rax, %rax                                    mov  $1, %esi
            jne  page                                          int  $128
    next:   mov  $8, %eax         # a character        look:   mov  (%rbx), %rdi
            int  $128                                          cmp  $255, %rdi
            cmp  $255, %rdi                                    ja   nap
            ja   wait             # there is none              mov  $7, %eax          # write it
            mov  $0x600000, %esi                               int  $128
            mov  %rdi, (%rsi)                                  jmp  loop
    send:   mov  %rbx, %rdi                            nap:    mov  $10, %eax         # sleep until a message has come
            mov  $1, %edx                                      int  $128
            mov  $3, %eax                                      jmp  look
            int  $128             # send the word
            test %rax, %rax
            je   next
            jmp  send             # its window was closed
    wait:   mov  $10, %eax        # sleep until something is typed
            int  $128
            jmp  next

    Part 1  the bytes, and that they are these instructions        Part 4  every step keeps the invariant (`Inv.step`)
    Part 2  the invariant (`P`, `K`, `Waits`, `Inv`)               Part 5  what follows (`safe`, `relays`)
    Part 3  small facts                                            Part 6  a run for every text (`can`)

  Main theorems: `safe`: neither program ever does anything that is forbidden or unknown; `relays`: at every moment, what has been written is what has been read, in the same order, but for the last two characters at most; `can`: whatever is typed, there are steps in which exactly this is read and exactly this is written.
  Both have their word at the same address, 0x600000, each in a page of its own.
  `asm/KernelMany.lean` has the same about the kernel in the finished file with these programs in its image.
-/
import Many
import Parrot
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Relay
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View Code)
open Solo.Parrot (read written read_app written_app)
open OneCpu (W)
open Decode (decode)

/-! ## Part 1. The two programs -/
/-- the first program, at 0x400000 -/
def pb : List Nat := [191, 0, 0, 80, 0,  190, 0, 16, 64, 0,  184, 0, 0, 0, 0,  205, 128,  72, 131, 248, 15,  119, 233,  72, 137, 195,  184, 1, 0, 0, 0,  191, 0, 0, 96, 0,  190, 1, 0, 0, 0,  205, 128,  72, 133, 192,  117, 234,
  184, 8, 0, 0, 0,  205, 128,  72, 129, 255, 255, 0, 0, 0,  119, 30,  190, 0, 0, 96, 0,  72, 137, 62,  72, 137, 223,  186, 1, 0, 0, 0,  184, 3, 0, 0, 0,  205, 128,  72, 133, 192,  116, 212,  235, 234,  184, 10, 0, 0, 0,  205, 128,  235, 201]
/-- the second one, at 0x401000 in the image, and at 0x500000 when it runs -/
def cb : List Nat := [184, 1, 0, 0, 0,  191, 0, 0, 96, 0,  190, 1, 0, 0, 0,  205, 128,  72, 133, 192,  117, 234,  72, 137, 251,  185, 0, 1, 0, 0,  72, 137, 11,  184, 2, 0, 0, 0,  72, 137, 223,  190, 1, 0, 0, 0,  205, 128,
  72, 139, 59,  72, 129, 255, 255, 0, 0, 0,  119, 9,  184, 7, 0, 0, 0,  205, 128,  235, 217,  184, 10, 0, 0, 0,  205, 128,  235, 226]
abbrev PB : Nat := 4194304
abbrev CB : Nat := 5242880
/-- where each of them has its word, in a page of its own -/
abbrev D : Nat := 6291456
/-- the instructions, but for `int 128`: where, what, and where the next one is -/
def pt : List (Nat × Op × Nat) := [(0, .imm .l 5 5242880, 5), (5, .imm .l 4 4198400, 10), (10, .imm .l 0 0, 15), (17, .cmpi .q 0 15, 21), (21, .jcc .a (W (PB + 0)), 23), (23, .mov .q 1 0, 26), (26, .imm .l 0 1, 31), (31, .imm .l 5 6291456, 36), (36, .imm .l 4 1, 41), (43, .test .q 0 0, 46), (46, .jcc .ne (W (PB + 26)), 48),
  (48, .imm .l 0 8, 53), (55, .cmpi .q 5 255, 62), (62, .jcc .a (W (PB + 94)), 64), (64, .imm .l 4 6291456, 69), (69, .store .q ⟨some 4, none, 0⟩ 5, 72), (72, .mov .q 5 1, 75), (75, .imm .l 3 1, 80), (80, .imm .l 0 3, 85), (87, .test .q 0 0, 90), (90, .jcc .e (W (PB + 48)), 92), (92, .jmp (W (PB + 72)), 94), (94, .imm .l 0 10, 99), (101, .jmp (W (PB + 48)), 103)]
def ct : List (Nat × Op × Nat) := [(0, .imm .l 0 1, 5), (5, .imm .l 5 6291456, 10), (10, .imm .l 4 1, 15), (17, .test .q 0 0, 20), (20, .jcc .ne (W (CB + 0)), 22), (22, .mov .q 1 5, 25), (25, .imm .l 2 256, 30), (30, .store .q ⟨some 1, none, 0⟩ 2, 33), (33, .imm .l 0 2, 38), (38, .mov .q 5 1, 41), (41, .imm .l 4 1, 46),
  (48, .load .q false 5 ⟨some 1, none, 0⟩, 51), (51, .cmpi .q 5 255, 58), (58, .jcc .a (W (CB + 69)), 60), (60, .imm .l 0 7, 65), (67, .jmp (W (CB + 30)), 69), (69, .imm .l 0 10, 74), (76, .jmp (W (CB + 48)), 78)]
/-- the tables are right: decoded from the bytes -/
theorem pt_right : ∀ e ∈ pt, decode (fun j => if j < 15 then pb[e.1 + j]? else none) (W (PB + e.1)) = some (.x (.op e.2.1), e.2.2 - e.1) ∧ e.1 ≤ e.2.2 := by decide +kernel
theorem ct_right : ∀ e ∈ ct, decode (fun j => if j < 15 then cb[e.1 + j]? else none) (W (CB + e.1)) = some (.x (.op e.2.1), e.2.2 - e.1) ∧ e.1 ≤ e.2.2 := by decide +kernel
theorem pnext {v : View} (C : Code v PB pb) (i : Nat) {k n : Nat} {o : Op} (h : pt[i]? = some (k, o, n)) (ip : v.ip = W (PB + k)) : v.next = some (o, W (PB + n)) := by
  obtain ⟨a, b⟩ := pt_right _ (List.mem_of_getElem? h)
  have := C.next ip a
  rwa [show PB + k + (n - k) = PB + n by dsimp only at b; omega] at this
theorem cnext {v : View} (C : Code v CB cb) (i : Nat) {k n : Nat} {o : Op} (h : ct[i]? = some (k, o, n)) (ip : v.ip = W (CB + k)) : v.next = some (o, W (CB + n)) := by
  obtain ⟨a, b⟩ := ct_right _ (List.mem_of_getElem? h)
  have := C.next ip a
  rwa [show CB + k + (n - k) = CB + n by dsimp only at b; omega] at this

/-! ## Part 2. What is true of each program, at each of its instructions -/
/-- its word, and that it may use it -/
def word (v : View) : Nat := rdN v.st.mem 8 (W D)
def Has (v : View) : Prop := may v.rd 8 (W D) = true ∧ may v.wr 8 (W D) = true
/-- the characters in a number that the kernel has given as an answer: one, or none -/
def char (x : Word) : List Nat := if x.toNat < 256 then [x.toNat] else []
/-- **The first program**, at its instruction `k`; `c`: the number of the second one, if there is one; `l`: what it has read, but hasn't sent yet -/
inductive P (v : View) : Option Nat → Nat → List Nat → Prop
  | a0 : P v none 0 []
  | a5 : v.st.g 5 = 5242880 → P v none 5 []
  | a10 : v.st.g 5 = 5242880 → v.st.g 4 = 4198400 → P v none 10 []
  | a15 : v.st.g 5 = 5242880 → v.st.g 4 = 4198400 → v.st.g 0 = 0 → P v none 15 []
  | a17 : 16 ≤ (v.st.g 0).toNat → P v none 17 []
  | a21 : (Machine.Cond.a.holds v.st.fl = true) → P v none 21 []
  | b17 {c} : v.st.g 0 = W c → c < 16 → P v (some c) 17 []
  | b21 {c} : v.st.g 0 = W c → c < 16 → (Machine.Cond.a.holds v.st.fl = false) → P v (some c) 21 []
  | b23 {c} : v.st.g 0 = W c → c < 16 → P v (some c) 23 []
  | b26 {c} : v.st.g 1 = W c → c < 16 → P v (some c) 26 []
  | b31 {c} : v.st.g 1 = W c → c < 16 → v.st.g 0 = 1 → P v (some c) 31 []
  | b36 {c} : v.st.g 1 = W c → c < 16 → v.st.g 0 = 1 → v.st.g 5 = 6291456 → P v (some c) 36 []
  | b41 {c} : v.st.g 1 = W c → c < 16 → v.st.g 0 = 1 → v.st.g 5 = 6291456 → v.st.g 4 = 1 → P v (some c) 41 []
  | b43 {c} : v.st.g 1 = W c → c < 16 → (v.st.g 0 = 0 → Has v) → P v (some c) 43 []
  | b46 {c} : v.st.g 1 = W c → c < 16 → (Machine.Cond.ne.holds v.st.fl = false → Has v) → P v (some c) 46 []
  | b48 {c} : v.st.g 1 = W c → c < 16 → Has v → P v (some c) 48 []
  | b53 {c} : v.st.g 1 = W c → c < 16 → Has v → v.st.g 0 = 8 → P v (some c) 53 []
  | b55 {c} : v.st.g 1 = W c → c < 16 → Has v → P v (some c) 55 (char (v.st.g 5))
  | b62 {c} : v.st.g 1 = W c → c < 16 → Has v → (Machine.Cond.a.holds v.st.fl = true ↔ 256 ≤ (v.st.g 5).toNat) → P v (some c) 62 (char (v.st.g 5))
  | b64 {c} : v.st.g 1 = W c → c < 16 → Has v → (v.st.g 5).toNat < 256 → P v (some c) 64 [(v.st.g 5).toNat]
  | b69 {c} : v.st.g 1 = W c → c < 16 → Has v → (v.st.g 5).toNat < 256 → v.st.g 4 = 6291456 → P v (some c) 69 [(v.st.g 5).toNat]
  | b72 {c} : v.st.g 1 = W c → c < 16 → Has v → word v < 256 → v.st.g 4 = 6291456 → P v (some c) 72 [word v]
  | b75 {c} : v.st.g 1 = W c → c < 16 → Has v → word v < 256 → v.st.g 4 = 6291456 → v.st.g 5 = W c → P v (some c) 75 [word v]
  | b80 {c} : v.st.g 1 = W c → c < 16 → Has v → word v < 256 → v.st.g 4 = 6291456 → v.st.g 5 = W c → v.st.g 3 = 1 → P v (some c) 80 [word v]
  | b85 {c} : v.st.g 1 = W c → c < 16 → Has v → word v < 256 → v.st.g 4 = 6291456 → v.st.g 5 = W c → v.st.g 3 = 1 → v.st.g 0 = 3 → P v (some c) 85 [word v]
  | b87 {c l} : v.st.g 1 = W c → c < 16 → Has v → v.st.g 4 = 6291456 → (v.st.g 0 = 0 ∧ l = [] ∨ v.st.g 0 ≠ 0 ∧ word v < 256 ∧ l = [word v]) → P v (some c) 87 l
  | b90 {c l} : v.st.g 1 = W c → c < 16 → Has v → v.st.g 4 = 6291456 → (Machine.Cond.e.holds v.st.fl = true ∧ l = [] ∨ Machine.Cond.e.holds v.st.fl = false ∧ word v < 256 ∧ l = [word v]) → P v (some c) 90 l
  | b92 {c} : v.st.g 1 = W c → c < 16 → Has v → word v < 256 → v.st.g 4 = 6291456 → P v (some c) 92 [word v]
  | b94 {c} : v.st.g 1 = W c → c < 16 → Has v → P v (some c) 94 []
  | b99 {c} : v.st.g 1 = W c → c < 16 → Has v → v.st.g 0 = 10 → P v (some c) 99 []
  | b101 {c} : v.st.g 1 = W c → c < 16 → Has v → P v (some c) 101 []
/-- what the second program is waiting for: its window is open, one word, and its word is still 256; or it is closed, and its word is the character `l` -/
def Waits (T : Task) (l : List Nat) : Prop := T.len = 1 ∧ T.at_ = D ∧ word T.v = 256 ∧ l = [] ∨ T.len = 0 ∧ word T.v < 256 ∧ l = [word T.v]
/-- its page, and its registers rbx and rcx -/
def Own (v : View) : Prop := Has v ∧ v.st.g 1 = 6291456 ∧ v.st.g 2 = 256
/-- **The second program**, at its instruction `k`; `l`: what has arrived, but hasn't been written yet -/
inductive K (T : Task) : Nat → List Nat → Prop
  | c0 : T.len = 0 → K T 0 []
  | c5 : T.len = 0 → T.v.st.g 0 = 1 → K T 5 []
  | c10 : T.len = 0 → T.v.st.g 0 = 1 → T.v.st.g 5 = 6291456 → K T 10 []
  | c15 : T.len = 0 → T.v.st.g 0 = 1 → T.v.st.g 5 = 6291456 → T.v.st.g 4 = 1 → K T 15 []
  | c17 : T.len = 0 → T.v.st.g 5 = 6291456 → (T.v.st.g 0 = 0 → Has T.v) → K T 17 []
  | c20 : T.len = 0 → T.v.st.g 5 = 6291456 → (Machine.Cond.ne.holds T.v.st.fl = false → Has T.v) → K T 20 []
  | c22 : T.len = 0 → T.v.st.g 5 = 6291456 → Has T.v → K T 22 []
  | c25 : T.len = 0 → Has T.v → T.v.st.g 1 = 6291456 → K T 25 []
  | c30 : T.len = 0 → Own T.v → K T 30 []
  | c33 : T.len = 0 → Own T.v → word T.v = 256 → K T 33 []
  | c38 : T.len = 0 → Own T.v → word T.v = 256 → T.v.st.g 0 = 2 → K T 38 []
  | c41 : T.len = 0 → Own T.v → word T.v = 256 → T.v.st.g 0 = 2 → T.v.st.g 5 = 6291456 → K T 41 []
  | c46 : T.len = 0 → Own T.v → word T.v = 256 → T.v.st.g 0 = 2 → T.v.st.g 5 = 6291456 → T.v.st.g 4 = 1 → K T 46 []
  | c48 {l} : Own T.v → Waits T l → K T 48 l
  | c51 {l} : Own T.v → Waits T l → (T.v.st.g 5 = 256 ∨ (T.v.st.g 5).toNat < 256 ∧ T.len = 0 ∧ l = [(T.v.st.g 5).toNat]) → K T 51 l
  | c58 {l} : Own T.v → Waits T l → (Machine.Cond.a.holds T.v.st.fl = true ∨ Machine.Cond.a.holds T.v.st.fl = false ∧ (T.v.st.g 5).toNat < 256 ∧ T.len = 0 ∧ l = [(T.v.st.g 5).toNat]) → K T 58 l
  | c60 : Own T.v → T.len = 0 → (T.v.st.g 5).toNat < 256 → K T 60 [(T.v.st.g 5).toNat]
  | c65 : Own T.v → T.len = 0 → (T.v.st.g 5).toNat < 256 → T.v.st.g 0 = 7 → K T 65 [(T.v.st.g 5).toNat]
  | c67 : Own T.v → T.len = 0 → K T 67 []
  | c69 {l} : Own T.v → Waits T l → K T 69 l
  | c74 {l} : Own T.v → Waits T l → T.v.st.g 0 = 10 → K T 74 l
  | c76 {l} : Own T.v → Waits T l → K T 76 l
/-- two processes: `q` with the first program, whose window is always closed, and `c` -/
def pair (q : Nat) (v : View) (c : Nat) (T : Task) : Net := fun x => if x = q then some ⟨v, 0, 0⟩ else if x = c then some T else none
/-- **The invariant** -/
inductive Inv (q : Nat) (es : List Io) : Net → Prop
  | one {v k} : Code v PB pb → (∀ j x, cb[j]? = some x → (v.st.mem (W (4198400 + j))).toNat = x) → v.ip = W (PB + k) → P v none k [] → read es = [] → written es = [] → Inv q es (alone q v)
  | two {v k c T n lp lc} : c ≠ q → Code v PB pb → v.ip = W (PB + k) → P v (some c) k lp → Code T.v CB cb → T.v.ip = W (CB + n) → K T n lc → read es = written es ++ lc ++ lp → Inv q es (pair q v c T)

/-! ## Part 3. Small facts -/
theorem alone_put {q : Nat} {v v' : View} : (alone q v).put q (some ⟨v', 0, 0⟩) = alone q v' := funext fun x => by unfold Net.put alone; split <;> rfl
theorem pair_first {q : Nat} {v v' : View} {c : Nat} {T : Task} : (pair q v c T).put q (some ⟨v', 0, 0⟩) = pair q v' c T := funext fun x => by unfold Net.put pair; split <;> rfl
theorem pair_second {q : Nat} {v : View} {c : Nat} {T T' : Task} (ne : c ≠ q) : (pair q v c T).put c (some T') = pair q v c T' := funext fun x => by
  unfold Net.put pair
  by_cases h : x = c
  · subst h; rw [if_pos rfl, if_neg ne, if_pos rfl]
  · rw [if_neg h, if_neg h, if_neg h]
theorem alone_second {q : Nat} {v : View} {c : Nat} {T : Task} (ne : c ≠ q) : (alone q v).put c (some T) = pair q v c T := funext fun x => by
  unfold Net.put pair alone
  by_cases h : x = c
  · subst h; rw [if_pos rfl, if_neg ne, if_pos rfl]
  · rw [if_neg h, if_neg h]
theorem pair_q {q : Nat} {v : View} {c : Nat} {T : Task} : pair q v c T q = some ⟨v, 0, 0⟩ := if_pos rfl
theorem pair_c {q : Nat} {v : View} {c : Nat} {T : Task} (ne : c ≠ q) : pair q v c T c = some T := (if_neg ne).trans (if_pos rfl)
theorem ip_add {b a : Nat} : W (b + a) + 2 = W (b + (a + 2)) := OneCpu.W_add _ 2
/-- eight bytes that have been stored, as a number again -/
theorem word_store {m : Word → BitVec 8} {v : Nat} (h : v < 2 ^ 64) : rdN (wrN m 8 (W D) v) 8 (W D) = v := by
  have e : ∀ j, j < 8 → wrN m 8 (W D) v (W (D + j)) = BitVec.ofNat 8 (v / 256 ^ j) := fun j l => by
    have : (W (D + j) - W D).toNat = j := by rw [← OneCpu.W_add, BitVec.add_comm, BitVec.add_sub_cancel, OneCpu.W_nat (by omega)]
    unfold wrN; rw [this, if_pos l]
  simp only [rdN, show W D + 1 = W (D + 1) from OneCpu.W_add D 1, show ∀ j, W (D + j) + 1 = W (D + (j + 1)) from fun j => OneCpu.W_add (D + j) 1]
  rw [show W D = W (D + 0) from rfl, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]
  simp only [BitVec.toNat_ofNat]
  omega
/-- the code isn't in the page with the word -/
theorem code_store {v v' : View} {b x : Nat} {l : List Nat} (C : Code v b l) (hb : b + l.length ≤ D) (a : Word) (ha : a = W D) (e : v'.st.mem = wrN v.st.mem 8 a x) (ex : v'.ex = v.ex) : Code v' b l := fun j y h => by
  have hD : D = 6291456 := rfl
  obtain ⟨c1, c2⟩ := C j y h
  have lt := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨by rw [ex]; exact c1, ?_⟩
  rw [e, ha]; unfold wrN
  rw [if_neg]; exact c2
  have h1 := OneCpu.W_nat (show b + j < 2 ^ 64 by omega)
  have h2 := OneCpu.W_nat (show D < 2 ^ 64 by omega)
  rw [BitVec.toNat_sub, h1, h2]; omega
theorem cmp15 (x : Word) : Machine.Cond.a.holds (Machine.subFlags (n := 64) x 15) = true ↔ 16 ≤ x.toNat := by
  unfold Machine.Cond.holds Machine.subFlags
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
  have k : (15 : Word).toNat = 15 := rfl
  constructor
  · intro ⟨a, b⟩
    have : x.toNat ≠ 15 := fun e => b (BitVec.eq_of_toNat_eq e)
    omega
  · intro h; exact ⟨by omega, fun e => by rw [e] at h; exact absurd h (by decide)⟩
/-- `test rax, rax` -/
theorem test0 (x : Word) : (Machine.Cond.e.holds (Machine.andFlags (n := 64) x x) = true ↔ x = 0) ∧ (Machine.Cond.ne.holds (Machine.andFlags (n := 64) x x) = false ↔ x = 0) := by
  unfold Machine.Cond.holds Machine.andFlags
  simp [BitVec.and_self]
/-- a page of zeros at the address of the word -/
theorem page_has {v : View} : Has (v.page (D / 4096) true) := by
  have hD : D = 6291456 := rfl
  have k : ∀ f : Word → Bool, (∀ j, j < 8 → f (W (D + j)) = true) → may f 8 (W D) = true := fun f h => OneCpu.may_W 8 D h
  have e : ∀ j, j < 8 → (W (D + j)).toNat / 4096 = D / 4096 := fun j l => by rw [OneCpu.W_nat (by omega)]; omega
  exact ⟨k _ fun j l => if_pos (e j l), k _ fun j l => if_pos (e j l)⟩
theorem code_page {v : View} {b : Nat} {l : List Nat} {w : Bool} (C : Code v b l) (hb : b + l.length ≤ D) : Code (v.page (D / 4096) w) b l := fun j y h => by
  have hD : D = 6291456 := rfl
  obtain ⟨c1, c2⟩ := C j y h
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have n : ¬ (W (b + j)).toNat / 4096 = D / 4096 := by rw [OneCpu.W_nat (by omega)]; omega
  exact ⟨(if_neg n).trans c1, by
    show (if _ then _ else _ : BitVec 8).toNat = y
    rw [if_neg n]; exact c2⟩
theorem not_true {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all
theorem lt16 {c : Nat} (h : c < 16) : (W c).toNat = c := OneCpu.W_nat (by omega)
/-- a word that has been sent -/
theorem word_got {v v' : View} : word (got v v' D D 1) = word v' := OneCpu.rdN_congr 8 D fun j l => by
  have hD : D = 6291456 := rfl
  have e : (W (D + j)).toNat = D + j := OneCpu.W_nat (by omega)
  show (if D ≤ (W (D + j)).toNat ∧ (W (D + j)).toNat < D + 8 * 1 then v'.st.mem (W (D + ((W (D + j)).toNat - D))) else _) = _
  rw [e, if_pos (by omega), Nat.add_sub_cancel_left]
theorem code_got {v v' : View} {b : Nat} {l : List Nat} (C : Code v b l) (hb : b + l.length ≤ D) : Code (got v v' D D 1) b l := fun j y h => by
  have hD : D = 6291456 := rfl
  obtain ⟨c1, c2⟩ := C j y h
  have lt := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨c1, ?_⟩
  show (if D ≤ (W (b + j)).toNat ∧ (W (b + j)).toNat < D + 8 * 1 then _ else _ : BitVec 8).toNat = y
  rw [if_neg (by rw [OneCpu.W_nat (by omega)]; omega)]; exact c2
/-- **A message comes in**, wherever the second program is while its window is open -/
theorem K.mail {T : Task} {n : Nat} {l : List Nat} (h : K T n l) (o : 1 ≤ T.len) : l = [] ∧ T.at_ = D ∧ Has T.v ∧ ∀ v, word v < 256 → K ⟨got T.v v D D 1, 0, 0⟩ n [word v] := by
  have w : ∀ {l}, Waits T l → l = [] ∧ T.at_ = D := fun h => by
    rcases h with ⟨_, a, _, b⟩ | ⟨a, _⟩
    · exact ⟨b, a⟩
    · omega
  have w' : ∀ v, word v < 256 → Waits ⟨got T.v v D D 1, 0, 0⟩ [word v] := fun v h => .inr ⟨rfl, by rw [word_got]; exact h, by rw [word_got]⟩
  cases h with
  | c48 O h => exact ⟨(w h).1, (w h).2, O.1, fun v g => .c48 O (w' v g)⟩
  | c51 O h a => exact ⟨(w h).1, (w h).2, O.1, fun v g => .c51 O (w' v g) (.inl (a.resolve_right fun x => by omega))⟩
  | c58 O h a => exact ⟨(w h).1, (w h).2, O.1, fun v g => .c58 O (w' v g) (.inl (a.resolve_right fun x => by omega))⟩
  | c69 O h => exact ⟨(w h).1, (w h).2, O.1, fun v g => .c69 O (w' v g)⟩
  | c74 O h a => exact ⟨(w h).1, (w h).2, O.1, fun v g => .c74 O (w' v g) a⟩
  | c76 O h => exact ⟨(w h).1, (w h).2, O.1, fun v g => .c76 O (w' v g)⟩
  | _ => omega

/-! ## Part 4. Every step keeps the invariant -/
section
variable {q c k n : Nat} {v : View} {T : Task} {es e : List Io} {N' : Net} {lp lc : List Nat}
theorem Inv.lone (C : Code v PB pb) (I : ∀ j x, cb[j]? = some x → (v.st.mem (W (4198400 + j))).toNat = x) (ip : v.ip = W (PB + k)) (h : P v none k []) (r1 : read es = []) (r2 : written es = []) (g : Step (alone q v) q e N') : Inv q (es ++ e) N' := by
  have t : alone q v q = some ⟨v, 0, 0⟩ := if_pos rfl
  have go : ∀ {v' : View} {k}, Code v' PB pb → v'.st.mem = v.st.mem → v'.ip = W (PB + k) → P v' none k [] → Inv q (es ++ []) (alone q v') := fun a m b c => by
    rw [List.append_nil]; exact .one a (fun j x h => by rw [m]; exact I j x h) b c r1 r2
  have two : v.ip + 2 = W (PB + (k + 2)) := by rw [ip]; exact ip_add
  cases h with
  | a0 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 0 rfl ip); cases x
    rw [alone_put]; exact go C rfl rfl (.a5 rfl)
  | a5 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 1 rfl ip); cases x
    rw [alone_put]; exact go C rfl rfl (.a10 h rfl)
  | a10 h1 h2 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 2 rfl ip); cases x
    rw [alone_put]; exact go C rfl rfl (.a15 h1 h2 rfl)
  | a15 h1 h2 h0 =>
    -- it starts the second program
    obtain ⟨rfl, ⟨i, i16, no, _, rfl⟩ | ⟨a, a1, a2, rfl⟩⟩ := g.call0 t (C.calls ip rfl rfl) h0
    · have ne : i ≠ q := fun e => by rw [e, t] at no; cases no
      rw [alone_put, alone_second ne, List.append_nil]
      have a5 : arg v 5 = CB := by unfold arg; rw [h1]; rfl
      have a4 : arg v 4 = 4198400 := by unfold arg; rw [h2]; rfl
      refine .two (n := 0) (k := 17) ne C two (.b17 rfl i16) (fun j x h => ?_) (by show W (arg v 5) = _; rw [a5]) (.c0 rfl) (by rw [r1, r2]; rfl)
      have lt := (List.getElem?_eq_some_iff.1 h).1
      have lt : j < 78 := lt
      have e1 : (W (CB + j)).toNat = CB + j := OneCpu.W_nat (by unfold CB; omega)
      show decide ((W (CB + j)).toNat / 4096 = arg v 5 / 4096) = true ∧ (if (W (CB + j)).toNat / 4096 = arg v 5 / 4096 then v.st.mem (W (arg v 4 / 4096 * 4096 + (W (CB + j)).toNat % 4096)) else 0 : BitVec 8).toNat = x
      have p : (CB + j) / 4096 = CB / 4096 := by unfold CB; omega
      rw [e1, a5, a4, if_pos p, decide_eq_true p, show 4198400 / 4096 * 4096 + (CB + j) % 4096 = 4198400 + j by unfold CB; omega]
      exact ⟨rfl, I j x h⟩
    · rw [alone_put]; exact go C rfl two (.a17 a1)
  | a17 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 3 rfl ip); cases x
    rw [alone_put]; exact go C rfl rfl (.a21 (by have := (cmp15 (v.st.g 0)).2 h; simpa [St.get] using this))
  | a21 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 4 rfl ip); cases x
    rw [alone_put]; exact go C rfl (if_pos h) .a0
theorem Inv.first (ne : c ≠ q) (C : Code v PB pb) (ip : v.ip = W (PB + k)) (h : P v (some c) k lp) (C2 : Code T.v CB cb) (ip2 : T.v.ip = W (CB + n)) (h2 : K T n lc) (r : read es = written es ++ lc ++ lp) (g : Step (pair q v c T) q e N') : Inv q (es ++ e) N' := by
  have t : pair q v c T q = some ⟨v, 0, 0⟩ := pair_q
  -- the first program does something by itself
  have go : ∀ {v' : View} {k l}, Code v' PB pb → v'.ip = W (PB + k) → P v' (some c) k l → l = lp → Inv q (es ++ []) (pair q v' c T) := fun a b d e => by
    rw [List.append_nil]; exact .two ne a b d C2 ip2 h2 (e ▸ r)
  have two : v.ip + 2 = W (PB + (k + 2)) := by rw [ip]; exact ip_add
  cases h with
  | b17 h0 lt =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 3 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b21 h0 lt (not_true fun f => by have := (cmp15 (v.st.g 0)).1 (by simpa [St.get] using f); rw [h0, lt16 lt] at this; omega)) rfl
  | b21 h0 lt f =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 4 rfl ip); cases x
    rw [pair_first]; exact go C (if_neg (by rw [f]; decide)) (.b23 h0 lt) rfl
  | b23 h0 lt =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 5 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b26 (by simp [St.put, St.get, h0]) lt) rfl
  | b26 h1 lt =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 6 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b31 h1 lt rfl) rfl
  | b31 h1 lt h0 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 7 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b36 h1 lt h0 rfl) rfl
  | b36 h1 lt h0 h5 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 8 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b41 h1 lt h0 h5 rfl) rfl
  | b41 h1 lt h0 h5 h4 =>
    have a5 : arg v 5 = D := by unfold arg; rw [h5]; rfl
    obtain ⟨rfl, ⟨_, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call1 t (C.calls ip rfl rfl) h0
    · rw [pair_first, show arg (Task.mk v 0 0).v 5 = D from a5, show ((Task.mk v 0 0).v.st.g 4 != 0) = true by rw [show (Task.mk v 0 0).v.st.g 4 = 1 from h4]; decide]
      exact go (code_page (v := v.back 0) C (by decide)) two (.b43 h1 lt fun _ => page_has) rfl
    · rw [pair_first]; exact go C two (.b43 h1 lt fun h => absurd h a0) rfl
  | b43 h1 lt h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 9 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b46 h1 lt fun f => h ((test0 (v.st.g 0)).2.1 (by simpa [St.get] using f))) rfl
  | b46 h1 lt h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 10 rfl ip); cases x
    rw [pair_first]
    by_cases f : Machine.Cond.ne.holds v.st.fl = true
    · exact go C (if_pos f) (.b26 h1 lt) rfl
    · exact go C (if_neg f) (.b48 h1 lt (h (not_true f))) rfl
  | b48 h1 lt H =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 11 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b53 h1 lt H rfl) rfl
  | b53 h1 lt H h0 =>
    -- a character comes in
    obtain ⟨x, rfl, rfl⟩ := g.call8 t (C.calls ip rfl rfl) h0
    rw [pair_first]
    refine .two ne C two (.b55 h1 lt H) C2 ip2 h2 ?_
    rw [read_app, written_app, r, List.append_nil]
    show _ ++ List.filterMap _ [_] = _ ++ [] ++ _ ++ char x
    rw [List.append_nil]; unfold char
    by_cases c : x.toNat < 256
    · rw [if_pos c]; exact congrArg _ (List.filterMap_cons_some (if_pos c))
    · rw [if_neg c]; exact congrArg _ (List.filterMap_cons_none (if_neg c))
  | b55 h1 lt H =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 12 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b62 h1 lt H (by have := Solo.Parrot.flag (v.st.g 5); simpa [St.get] using this)) rfl
  | b62 h1 lt H f =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 13 rfl ip); cases x
    rw [pair_first]
    by_cases c : 256 ≤ (v.st.g 5).toNat
    · exact go C (if_pos (f.2 c)) (.b94 h1 lt H) (if_neg (by omega)).symm
    · exact go C (if_neg fun h => c (f.1 h)) (.b64 h1 lt H (by show (v.st.g 5).toNat < 256; omega)) (if_pos (by omega)).symm
  | b64 h1 lt H l =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 14 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b69 h1 lt H l rfl) rfl
  | b69 h1 lt H l h4 =>
    -- the character goes into its word
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 15 rfl ip)
    have ad : (⟨some 4, none, 0⟩ : Machine.Addr).at v.st = W D := by show v.st.g 4 + (0 + 0) = _; rw [h4]; rfl
    have x : (if may v.wr 8 ((⟨some 4, none, 0⟩ : Machine.Addr).at v.st) = true then _ else _) = _ := x
    rw [ad, if_pos H.2] at x
    cases x
    rw [pair_first]
    have wd : word ({ v with st := { v.st with mem := wrN v.st.mem 8 (W D) (v.st.g 5).toNat }, ip := W (PB + 72) } : View) = (v.st.g 5).toNat := word_store (v.st.g 5).isLt
    refine go (code_store C (by decide) _ rfl rfl rfl) rfl (.b72 h1 lt H (by rw [wd]; exact l) h4) (by rw [wd])
  | b72 h1 lt H l h4 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 16 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b75 h1 lt H l h4 (by simp [St.put, St.get, h1])) rfl
  | b75 h1 lt H l h4 h5 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 17 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b80 h1 lt H l h4 h5 rfl) rfl
  | b80 h1 lt H l h4 h5 h3 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 18 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b85 h1 lt H l h4 h5 h3 rfl) rfl
  | b85 h1 lt H l h4 h5 h3 h0 =>
    -- the message
    have a5 : arg v 5 = c := by unfold arg; rw [h5]; exact lt16 lt
    have a4 : arg v 4 = D := by unfold arg; rw [h4]; rfl
    have a3 : arg v 3 = 1 := by unfold arg; rw [h3]; rfl
    obtain ⟨rfl, ⟨j, a, l1, ans, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call3 t (C.calls ip rfl rfl) h0 (T := ⟨v, 0, 0⟩) (R := T) (by show arg v 5 ≠ q; rw [a5]; exact ne) (by show pair q v c T (arg v 5) = _; rw [a5]; exact pair_c ne)
    · have l1 : arg v 3 ≤ T.len := l1
      have ans : a = 0 ∧ j = arg v 3 ∨ a ≠ 0 ∧ j < arg v 3 ∧ (v.rd (W (arg v 4 + 8 * j)) = false ∨ T.v.wr (W (T.at_ + 8 * j)) = false) := ans
      rw [a3] at l1 ans; rw [a4] at ans
      obtain ⟨rfl, ta, H2, m⟩ := h2.mail l1
      -- it can be sent: both may use their words
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ j = 1 := by
        rcases ans with h | ⟨_, jl, h⟩
        · exact h
        · obtain rfl : j = 0 := by omega
          rw [ta] at h
          rcases h with h | h
          · have := Solo.may_at H.1 0 (by decide); rw [OneCpu.W_add] at this; exact absurd (this.symm.trans h) (by decide)
          · have := Solo.may_at H2.2 0 (by decide); rw [OneCpu.W_add] at this; exact absurd (this.symm.trans h) (by decide)
      rw [pair_first, show arg (Task.mk v 0 0).v 5 = c from a5, pair_second ne, show arg (Task.mk v 0 0).v 4 = D from a4, ta, List.append_nil]
      exact .two ne C two (.b87 h1 lt H h4 (.inl ⟨rfl, rfl⟩)) (code_got C2 (by decide)) ip2 (m v l) (by rw [r, List.append_nil, List.append_nil])
    · rw [pair_first]; exact go C two (.b87 h1 lt H h4 (.inr ⟨a0, l, rfl⟩)) rfl
  | b87 h1 lt H h4 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 19 rfl ip); cases x
    rw [pair_first]
    have f := (test0 (v.st.g 0)).1
    refine go C rfl (.b90 h1 lt H h4 ?_) rfl
    rcases h with ⟨h, a⟩ | ⟨h, a⟩
    · exact .inl ⟨by simpa [St.get] using f.2 h, a⟩
    · exact .inr ⟨not_true fun x => h (f.1 (by simpa [St.get] using x)), a⟩
  | b90 h1 lt H h4 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 20 rfl ip); cases x
    rw [pair_first]
    rcases h with ⟨f, rfl⟩ | ⟨f, l, rfl⟩
    · exact go C (if_pos f) (.b48 h1 lt H) rfl
    · exact go C (if_neg (by rw [f]; decide)) (.b92 h1 lt H l h4) rfl
  | b92 h1 lt H l h4 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 21 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b72 h1 lt H l h4) rfl
  | b94 h1 lt H =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 22 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b99 h1 lt H rfl) rfl
  | b99 h1 lt H h0 =>
    obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (C.calls ip rfl rfl) h0
    rw [pair_first]; exact go C two (.b101 h1 lt H) rfl
  | b101 h1 lt H =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (pnext C 23 rfl ip); cases x
    rw [pair_first]; exact go C rfl (.b48 h1 lt H) rfl
theorem Inv.second (ne : c ≠ q) (C : Code v PB pb) (ip : v.ip = W (PB + k)) (h : P v (some c) k lp) (C2 : Code T.v CB cb) (ip2 : T.v.ip = W (CB + n)) (h2 : K T n lc) (r : read es = written es ++ lc ++ lp) (g : Step (pair q v c T) c e N') : Inv q (es ++ e) N' := by
  have t : pair q v c T c = some T := pair_c ne
  have go : ∀ {T' : Task} {n l}, Code T'.v CB cb → T'.v.ip = W (CB + n) → K T' n l → l = lc → Inv q (es ++ []) (pair q v c T') := fun a b d e => by
    rw [List.append_nil]; exact .two ne C ip h a b d (e ▸ r)
  have two : T.v.ip + 2 = W (CB + (n + 2)) := by rw [ip2]; exact ip_add
  cases h2 with
  | c0 z =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 0 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c5 z rfl) rfl
  | c5 z h0 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 1 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c10 z h0 rfl) rfl
  | c10 z h0 h5 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 2 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c15 z h0 h5 rfl) rfl
  | c15 z h0 h5 h4 =>
    have a5 : arg T.v 5 = D := by unfold arg; rw [h5]; rfl
    obtain ⟨rfl, ⟨_, rfl⟩ | ⟨a, a0, rfl⟩⟩ := g.call1 t (C2.calls ip2 rfl rfl) h0
    · rw [pair_second ne, a5, show (T.v.st.g 4 != 0) = true by rw [h4]; decide]
      exact go (code_page (v := T.v.back 0) C2 (by decide)) two (.c17 z h5 fun _ => page_has) rfl
    · rw [pair_second ne]; exact go C2 two (.c17 z h5 fun h => absurd h a0) rfl
  | c17 z h5 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 3 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c20 z h5 fun f => h ((test0 (T.v.st.g 0)).2.1 (by simpa [St.get] using f))) rfl
  | c20 z h5 h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 4 rfl ip2); cases x
    rw [pair_second ne]
    by_cases f : Machine.Cond.ne.holds T.v.st.fl = true
    · exact go C2 (if_pos f) (.c0 z) rfl
    · exact go C2 (if_neg f) (.c22 z h5 (h (not_true f))) rfl
  | c22 z h5 H =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 5 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c25 z H (by simp [St.put, St.get, h5])) rfl
  | c25 z H h1 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 6 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c30 z ⟨H, h1, rfl⟩) rfl
  | c30 z O =>
    -- 256 goes into its word: nothing has come
    obtain ⟨H, h1, hc⟩ := O
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 7 rfl ip2)
    have ad : (⟨some 1, none, 0⟩ : Machine.Addr).at T.v.st = W D := by show T.v.st.g 1 + (0 + 0) = _; rw [h1]; rfl
    have x : (if may T.v.wr 8 ((⟨some 1, none, 0⟩ : Machine.Addr).at T.v.st) = true then _ else _) = _ := x
    rw [ad, if_pos H.2] at x
    cases x
    rw [pair_second ne]
    refine go (code_store C2 (by decide) _ rfl rfl rfl) rfl (.c33 z ⟨H, h1, hc⟩ ?_) rfl
    show rdN (wrN T.v.st.mem 8 (W D) (T.v.st.g 2).toNat) 8 (W D) = 256
    rw [word_store (T.v.st.g 2).isLt, hc]; rfl
  | c33 z O w =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 8 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c38 z O w rfl) rfl
  | c38 z O w h0 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 9 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c41 z O w h0 (by simp [St.put, St.get, O.2.1])) rfl
  | c41 z O w h0 h5 =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 10 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c46 z O w h0 h5 rfl) rfl
  | c46 z O w h0 h5 h4 =>
    -- it opens its window
    have a5 : arg T.v 5 = D := by unfold arg; rw [h5]; rfl
    have a4 : arg T.v 4 = 1 := by unfold arg; rw [h4]; rfl
    obtain ⟨rfl, rfl⟩ := g.call2 t (C2.calls ip2 rfl rfl) h0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
    rw [pair_second ne, a5, a4]
    exact go (T' := ⟨T.v.back 0, D, 1⟩) C2 two (.c48 O (.inl ⟨rfl, rfl, w, rfl⟩)) rfl
  | c48 O w =>
    -- it looks at its word
    obtain ⟨H, h1, hc⟩ := O
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 11 rfl ip2)
    have ad : (⟨some 1, none, 0⟩ : Machine.Addr).at T.v.st = W D := by show T.v.st.g 1 + (0 + 0) = _; rw [h1]; rfl
    have x : (if may T.v.rd 8 ((⟨some 1, none, 0⟩ : Machine.Addr).at T.v.st) = true then _ else _) = _ := x
    rw [ad, if_pos H.1] at x
    cases x
    rw [pair_second ne]
    refine go C2 rfl (.c51 ⟨H, h1, hc⟩ w ?_) rfl
    have k : ∀ x : Nat, word T.v = x → (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W D)))).setWidth 64 = W x := fun x h => by unfold word at h; rw [h]; simp [Machine.extend]
    rcases w with ⟨_, _, w, _⟩ | ⟨z, lt, rfl⟩
    · exact .inl (k _ w)
    · have e : (W (word T.v)).toNat = word T.v := OneCpu.W_nat (by omega)
      refine .inr ⟨?_, z, ?_⟩
      · exact (congrArg BitVec.toNat (k _ rfl)).trans e ▸ lt
      · exact congrArg (fun x => [x]) ((congrArg BitVec.toNat (k _ rfl)).trans e).symm
  | c51 O w h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 12 rfl ip2); cases x
    rw [pair_second ne]
    have f : Machine.Cond.a.holds (Machine.subFlags (St.get T.v.st 64 5) (BitVec.setWidth 64 (255 : Word))) = true ↔ 256 ≤ (T.v.st.g 5).toNat := by have := Solo.Parrot.flag (T.v.st.g 5); simpa [St.get] using this
    refine go C2 rfl (.c58 O w ?_) rfl
    rcases h with h | ⟨h, a⟩
    · exact .inl (f.2 (by rw [h]; decide))
    · exact .inr ⟨not_true fun x => by have := f.1 x; omega, h, a⟩
  | c58 O w h =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 13 rfl ip2); cases x
    rw [pair_second ne]
    rcases h with f | ⟨f, l, z, rfl⟩
    · exact go C2 (if_pos f) (.c69 O w) rfl
    · exact go C2 (if_neg (by rw [f]; decide)) (.c60 O z l) rfl
  | c60 O z l =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 14 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c65 O z l rfl) rfl
  | c65 O z l h0 =>
    -- it writes the character
    obtain ⟨rfl, rfl⟩ := g.call7 t (C2.calls ip2 rfl rfl) h0
    rw [pair_second ne]
    refine .two ne C ip h (T := { T with v := T.v.back 0 }) C2 two (.c67 O z) ?_
    rw [read_app, written_app, r, Nat.mod_eq_of_lt l]
    show _ ++ [] = _ ++ [_] ++ [] ++ _
    rw [List.append_nil, List.append_nil]
  | c67 O z =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 15 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c30 z O) rfl
  | c69 O w =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 16 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c74 O w rfl) rfl
  | c74 O w h0 =>
    obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (C2.calls ip2 rfl rfl) h0
    rw [pair_second ne]; exact go C2 two (.c76 O w) rfl
  | c76 O w =>
    obtain ⟨rfl, any, st, ip', x, rfl⟩ := g.op t (cnext C2 17 rfl ip2); cases x
    rw [pair_second ne]; exact go C2 rfl (.c48 O w) rfl
/-- **Every step keeps the invariant**, whoever makes it -/
theorem Inv.step {N : Net} {x : Nat} (I : Inv q es N) (g : Step N x e N') : Inv q (es ++ e) N' := by
  obtain ⟨T0, t⟩ := g.there
  cases I with
  | one C I ip h r1 r2 =>
    obtain rfl : x = q := Classical.byContradiction fun n => by unfold alone at t; rw [if_neg n] at t; cases t
    exact Inv.lone C I ip h r1 r2 g
  | @two v k c T n lp lc ne C ip h C2 ip2 h2 r =>
    by_cases a : x = q
    · subst a; exact Inv.first ne C ip h C2 ip2 h2 r g
    by_cases b : x = c
    · subst b; exact Inv.second ne C ip h C2 ip2 h2 r g
    · unfold pair at t; rw [if_neg a, if_neg b] at t; cases t
end

/-! ## Part 5. What follows -/
theorem low {b k : Nat} {v : View} (ip : v.ip = W (b + k)) (h : b + k + 2 < 2 ^ 47) : v.ip.toNat < 2 ^ 47 ∧ (v.ip + 2).toNat < 2 ^ 47 := by
  rw [ip, show (2 : Word) = W 2 from rfl, OneCpu.W_add, OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)]; omega
theorem known_op {v : View} {o : Op} {n : Word} (l : v.ip.toNat < 2 ^ 47) (h : v.next = some (o, n)) (e : ∀ any, (exec ⟨v.rd, v.wr, any⟩ n o v.st).isSome) : v.Known := ⟨l, .inl ⟨_, _, h, e⟩⟩
theorem P.known {v : View} {c : Option Nat} {k : Nat} {l : List Nat} (h : P v c k l) (C : Code v PB pb) (ip : v.ip = W (PB + k)) : v.Known := by
  cases h with
  | a0 => exact known_op (low ip (by decide)).1 (pnext C 0 rfl ip) fun _ => rfl
  | a5 => exact known_op (low ip (by decide)).1 (pnext C 1 rfl ip) fun _ => rfl
  | a10 => exact known_op (low ip (by decide)).1 (pnext C 2 rfl ip) fun _ => rfl
  | a17 => exact known_op (low ip (by decide)).1 (pnext C 3 rfl ip) fun _ => rfl
  | a21 => exact known_op (low ip (by decide)).1 (pnext C 4 rfl ip) fun _ => rfl
  | b17 => exact known_op (low ip (by decide)).1 (pnext C 3 rfl ip) fun _ => rfl
  | b21 => exact known_op (low ip (by decide)).1 (pnext C 4 rfl ip) fun _ => rfl
  | b23 => exact known_op (low ip (by decide)).1 (pnext C 5 rfl ip) fun _ => rfl
  | b26 => exact known_op (low ip (by decide)).1 (pnext C 6 rfl ip) fun _ => rfl
  | b31 => exact known_op (low ip (by decide)).1 (pnext C 7 rfl ip) fun _ => rfl
  | b36 => exact known_op (low ip (by decide)).1 (pnext C 8 rfl ip) fun _ => rfl
  | b43 => exact known_op (low ip (by decide)).1 (pnext C 9 rfl ip) fun _ => rfl
  | b46 => exact known_op (low ip (by decide)).1 (pnext C 10 rfl ip) fun _ => rfl
  | b48 => exact known_op (low ip (by decide)).1 (pnext C 11 rfl ip) fun _ => rfl
  | b55 => exact known_op (low ip (by decide)).1 (pnext C 12 rfl ip) fun _ => rfl
  | b62 => exact known_op (low ip (by decide)).1 (pnext C 13 rfl ip) fun _ => rfl
  | b64 => exact known_op (low ip (by decide)).1 (pnext C 14 rfl ip) fun _ => rfl
  | b72 => exact known_op (low ip (by decide)).1 (pnext C 16 rfl ip) fun _ => rfl
  | b75 => exact known_op (low ip (by decide)).1 (pnext C 17 rfl ip) fun _ => rfl
  | b80 => exact known_op (low ip (by decide)).1 (pnext C 18 rfl ip) fun _ => rfl
  | b87 => exact known_op (low ip (by decide)).1 (pnext C 19 rfl ip) fun _ => rfl
  | b90 => exact known_op (low ip (by decide)).1 (pnext C 20 rfl ip) fun _ => rfl
  | b92 => exact known_op (low ip (by decide)).1 (pnext C 21 rfl ip) fun _ => rfl
  | b94 => exact known_op (low ip (by decide)).1 (pnext C 22 rfl ip) fun _ => rfl
  | b101 => exact known_op (low ip (by decide)).1 (pnext C 23 rfl ip) fun _ => rfl
  | b69 _ _ H _ h4 =>
    refine known_op (low ip (by decide)).1 (pnext C 15 rfl ip) fun any => ?_
    show (if may v.wr 8 (v.st.g 4 + (0 + 0)) = true then _ else _ : Option (St × Word)).isSome = true
    rw [show v.st.g 4 + (0 + 0) = W D by rw [h4]; rfl, if_pos H.2]; rfl
  | a15 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | b41 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | b53 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | b85 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | b99 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
theorem K.known {T : Task} {k : Nat} {l : List Nat} (h : K T k l) (C : Code T.v CB cb) (ip : T.v.ip = W (CB + k)) : T.v.Known := by
  cases h with
  | c0 => exact known_op (low ip (by decide)).1 (cnext C 0 rfl ip) fun _ => rfl
  | c5 => exact known_op (low ip (by decide)).1 (cnext C 1 rfl ip) fun _ => rfl
  | c10 => exact known_op (low ip (by decide)).1 (cnext C 2 rfl ip) fun _ => rfl
  | c17 => exact known_op (low ip (by decide)).1 (cnext C 3 rfl ip) fun _ => rfl
  | c20 => exact known_op (low ip (by decide)).1 (cnext C 4 rfl ip) fun _ => rfl
  | c22 => exact known_op (low ip (by decide)).1 (cnext C 5 rfl ip) fun _ => rfl
  | c25 => exact known_op (low ip (by decide)).1 (cnext C 6 rfl ip) fun _ => rfl
  | c33 => exact known_op (low ip (by decide)).1 (cnext C 8 rfl ip) fun _ => rfl
  | c38 => exact known_op (low ip (by decide)).1 (cnext C 9 rfl ip) fun _ => rfl
  | c41 => exact known_op (low ip (by decide)).1 (cnext C 10 rfl ip) fun _ => rfl
  | c51 => exact known_op (low ip (by decide)).1 (cnext C 12 rfl ip) fun _ => rfl
  | c58 => exact known_op (low ip (by decide)).1 (cnext C 13 rfl ip) fun _ => rfl
  | c60 => exact known_op (low ip (by decide)).1 (cnext C 14 rfl ip) fun _ => rfl
  | c67 => exact known_op (low ip (by decide)).1 (cnext C 15 rfl ip) fun _ => rfl
  | c69 => exact known_op (low ip (by decide)).1 (cnext C 16 rfl ip) fun _ => rfl
  | c76 => exact known_op (low ip (by decide)).1 (cnext C 17 rfl ip) fun _ => rfl
  | c30 _ O =>
    refine known_op (low ip (by decide)).1 (cnext C 7 rfl ip) fun any => ?_
    show (if may T.v.wr 8 (T.v.st.g 1 + (0 + 0)) = true then _ else _ : Option (St × Word)).isSome = true
    rw [show T.v.st.g 1 + (0 + 0) = W D by rw [O.2.1]; rfl, if_pos O.1.2]; rfl
  | c48 O =>
    refine known_op (low ip (by decide)).1 (cnext C 11 rfl ip) fun any => ?_
    show (if may T.v.rd 8 (T.v.st.g 1 + (0 + 0)) = true then _ else _ : Option (St × Word)).isSome = true
    rw [show T.v.st.g 1 + (0 + 0) = W D by rw [O.2.1]; rfl, if_pos O.1.1]; rfl
  | c15 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | c46 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | c65 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
  | c74 => exact ⟨(low ip (by decide)).1, .inr ⟨C.calls ip rfl rfl, (low ip (by decide)).2⟩⟩
theorem Inv.known {q : Nat} {es : List Io} {N : Net} (I : Inv q es N) : N.Known := fun x T t => by
  cases I with
  | one C _ ip h =>
    unfold alone at t; split at t
    · cases t; exact h.known C ip
    · cases t
  | two ne C ip h C2 ip2 h2 _ =>
    unfold pair at t; split at t
    · cases t; exact h.known C ip
    split at t
    · cases t; exact h2.known C2 ip2
    · cases t
section
variable {q : Nat} {v : View} {es : List Io} {N : Net} (C : Code v PB pb) (I : ∀ j x, cb[j]? = some x → (v.st.mem (W (4198400 + j))).toNat = x) (ip : v.ip = W PB)
include C I ip
theorem inv (g : Steps (alone q v) es N) : Inv q es N := always (I := Inv q) (.one C I ip .a0 rfl rfl) (fun _ _ _ _ _ i g => i.step g) g
/-- **Neither program ever does anything that is forbidden, or unknown** in `Many.lean`, wherever the first one's 103 bytes may be executed at 0x400000, and the second one's 78 are at 0x401000, whatever else is in memory and in the registers -/
theorem safe : Safe (alone q v) := fun _ _ g => (inv C I ip g).known
/-- **What the first one reads, the second one writes**: at every moment what has been read is what has been written, in the same order, and at most two characters more: one that the first program has, and one that the second one has -/
theorem relays (g : Steps (alone q v) es N) : ∃ l, read es = written es ++ l ∧ l.length ≤ 2 := by
  have p : ∀ {v c k l}, P v c k l → l.length ≤ 1 := fun {v c k l} h => by
    cases h with
    | b55 => unfold char; split <;> simp
    | b62 => unfold char; split <;> simp
    | b87 _ _ _ _ h => rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    | b90 _ _ _ _ h => rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    | _ => simp
  have w : ∀ {T l}, Waits T l → l.length ≤ 1 := fun h => by rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  have k : ∀ {T n l}, K T n l → l.length ≤ 1 := fun {T n l} h => by
    cases h <;> first | (simp; done) | exact w ‹_›
  cases inv C I ip g with
  | one _ _ _ _ a b => exact ⟨[], by rw [a, b]; rfl, by simp⟩
  | two _ _ _ h _ _ h2 r =>
    have := p h; have := k h2
    exact ⟨_, by rw [r, List.append_assoc], by rw [List.length_append]; omega⟩
end
/-- on the wire of the serial port only characters are seen; that changes nothing here -/
theorem on_wire {es : List Io} {l : List Nat} (e : read es = written es ++ l) : read (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) = written (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) ++ l := by
  have r : ∀ es, read (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) = read es := fun es => by
    unfold Solo.Parrot.read; rw [List.filterMap_filterMap]; congr 1; funext x
    cases x with
    | inp x => unfold MIR.Calls.Paging.Process.Trap.Entry.Port.onWire; dsimp only; split <;> simp_all
    | _ => rfl
  have w : ∀ es, written (es.filterMap MIR.Calls.Paging.Process.Trap.Entry.Port.onWire) = (written es).map (· % 256) := fun es => by
    unfold Solo.Parrot.written; rw [List.filterMap_filterMap, List.map_filterMap]; congr 1; funext x
    cases x with
    | inp x => unfold MIR.Calls.Paging.Process.Trap.Entry.Port.onWire; dsimp only; split <;> rfl
    | _ => rfl
  have lt : ∀ c, c ∈ read es → c < 256 := fun c m => by
    obtain ⟨x, _, h⟩ := List.mem_filterMap.1 m
    cases x with
    | inp x => dsimp only at h; split at h <;> cases h; assumption
    | _ => cases h
  rw [r, w, e]
  refine congrArg (· ++ l) ((List.map_id _).symm.trans (List.map_congr_left fun c m => (Nat.mod_eq_of_lt (lt c ?_)).symm))
  rw [e]; exact List.mem_append.2 (.inl m)
/-- the image `img`, 64-bit words, has the first program at its beginning, and the second one at the beginning of its second page -/
def In (img : Nat → Nat) : Prop := (∀ j x, pb[j]? = some x → img (j / 8) / 256 ^ (j % 8) % 256 = x) ∧ ∀ j x, cb[j]? = some x → img (512 + j / 8) / 256 ^ (j % 8) % 256 = x
/-- **So the first process has them** -/
theorem first_code {img : Nat → Nat} (h : In img) : Code (Solo.first img) PB pb ∧ (∀ j x, cb[j]? = some x → ((Solo.first img).st.mem (W (4198400 + j))).toNat = x) ∧ (Solo.first img).ip = W PB := by
  have s : ∀ i a, i < 65536 → a ≠ .write → Solo.imageAt img (W (PB + i)).toNat a = some (img (i / 8)) := fun i a l n => by
    have v : (W (PB + i)).toNat = 4194304 + i := OneCpu.W_nat (by unfold PB; omega)
    unfold Solo.imageAt
    rw [v, if_pos ⟨by omega, by omega, n⟩, show ((4194304 + i) / 4096 - 4194304 / 4096) * 512 + (4194304 + i) % 4096 / 8 = i / 8 by omega]
  have m : ∀ i, i < 65536 → ((Solo.first img).st.mem (W (PB + i))).toNat = img (i / 8) / 256 ^ (i % 8) % 256 := fun i l => by
    show (Solo.byteOf (Solo.imageAt img _ .read) (W (PB + i))).toNat = _
    rw [s i .read l nofun]
    unfold Solo.byteOf
    dsimp only
    rw [OneCpu.W_nat (by unfold PB; omega), BitVec.toNat_ofNat, show (PB + i) % 8 = i % 8 by unfold PB; omega]
  refine ⟨fun j x e => ?_, fun j x e => ?_, rfl⟩
  · have l : j < 103 := (List.getElem?_eq_some_iff.1 e).1
    refine ⟨?_, (m j (by omega)).trans (h.1 j x e)⟩
    show (Solo.imageAt img _ .exec).isSome = true
    rw [s j .exec (by omega) nofun]; rfl
  · have l : j < 78 := (List.getElem?_eq_some_iff.1 e).1
    have := m (4096 + j) (by omega)
    rw [show PB + (4096 + j) = 4198400 + j by unfold PB; omega, show (4096 + j) / 8 = 512 + j / 8 by omega, show (4096 + j) % 8 = j % 8 by omega] at this
    exact this.trans (h.2 j x e)

/-! ## Part 6. There is a run for every text -/
section
variable {c q x : Nat} {v : View} {T : Task}
/-- the first program at its instruction `k`, when it has its page and the number of the second one -/
def At1 (c : Nat) (v : View) (k : Nat) : Prop := Code v PB pb ∧ v.ip = W (PB + k) ∧ v.st.g 1 = W c ∧ Has v
/-- the second program at its instruction `k`, when it has its page -/
def At2 (v : View) (k : Nat) : Prop := Code v CB cb ∧ v.ip = W (CB + k) ∧ Own v
/-- **both wait**: the first one for a character, the second one for a message -/
def Ready (c : Nat) (v : View) (T : Task) : Prop := At1 c v 48 ∧ At2 T.v 48 ∧ T.len = 1 ∧ T.at_ = D ∧ word T.v = 256
theorem same {v v' : View} {b : Nat} {l : List Nat} (C : Code v b l) (h : v'.st.mem = v.st.mem) (e : v'.ex = v.ex) : Code v' b l := fun j y g => by rw [h, e]; exact C j y g
def noflags : Flags := ⟨false, false, false, false⟩
/-- an instruction, as a step -/
theorem does {v : View} {es : List Io} {v0 : View} {o : Op} {n : Word} {st : St} {ip : Word} (s : Solo.Steps v0 es v) (h : v.next = some (o, n)) (e : exec ⟨v.rd, v.wr, noflags⟩ n o v.st = some (st, ip)) : Solo.Steps v0 es { v with st := st, ip := ip } := by
  have := s.snoc (.op h e); rwa [List.append_nil] at this
theorem doesP {v v0 v1 : View} {es : List Io} (s : Solo.Steps v0 es v) (C : Code v1 PB pb) (i : Nat) {k n : Nat} {o : Op} {st : St} {ip' : Word} (h : pt[i]? = some (k, o, n)) (m : v.st.mem = v1.st.mem) (x : v.ex = v1.ex) (ip : v.ip = W (PB + k)) (e : exec ⟨v.rd, v.wr, noflags⟩ (W (PB + n)) o v.st = some (st, ip')) :
    Solo.Steps v0 es { v with st := st, ip := ip' } := does s (pnext (same C m x) i h ip) e
theorem doesK {v v0 v1 : View} {es : List Io} (s : Solo.Steps v0 es v) (C : Code v1 CB cb) (i : Nat) {k n : Nat} {o : Op} {st : St} {ip' : Word} (h : ct[i]? = some (k, o, n)) (m : v.st.mem = v1.st.mem) (x : v.ex = v1.ex) (ip : v.ip = W (CB + k)) (e : exec ⟨v.rd, v.wr, noflags⟩ (W (CB + n)) o v.st = some (st, ip')) :
    Solo.Steps v0 es { v with st := st, ip := ip' } := does s (cnext (same C m x) i h ip) e
/-- the steps of one process, among all -/
theorem lift {N : Net} {q a n : Nat} {v v' : View} {es : List Io} (s : Solo.Steps v es v') : N q = some ⟨v, a, n⟩ → Steps N es (N.put q (some ⟨v', a, n⟩)) := by
  induction s with
  | nil => intro h; rw [put_self h]; exact .nil
  | @snoc l v1 e v2 _ g ih =>
    intro h
    have := (ih h).snoc (.own (q := q) put_same g)
    rwa [put_put] at this
theorem small {x : Nat} (h : x < 256) : (W x).toNat = x := OneCpu.W_nat (by omega)
theorem ja_no {x : Nat} (h : x < 256) : ¬ Machine.Cond.a.holds (Machine.subFlags (((W x).setWidth 64).setWidth 64) ((255 : Word).setWidth 64)) = true := fun f => by
  have := (Solo.Parrot.flag (W x)).1 (by simpa using f); rw [small h] at this; omega
/-- the first program reads `x`, and is about to send it -/
theorem reads (h : At1 c v 48) (lx : x < 256) (lt : c < 16) : ∃ v', Solo.Steps v [.inp x] v' ∧ At1 c v' 85 ∧ word v' = x ∧ v'.st.g 4 = 6291456 ∧ v'.st.g 5 = W c ∧ v'.st.g 3 = 1 ∧ v'.st.g 0 = 3 := by
  obtain ⟨C, ip, h1, H⟩ := h
  have s1 := doesP .nil C 11 rfl rfl rfl ip rfl
  have s2 := s1.snoc (.inp (W x) ((same C rfl rfl).calls (k := 53) rfl rfl rfl) rfl)
  rw [List.nil_append, small lx] at s2
  have s3 := doesP s2 C 12 rfl rfl rfl ((congrArg (· + 2) (rfl : _ = W (PB + 53))).trans ip_add) rfl
  have s4 := doesP s3 C 13 rfl rfl rfl rfl (congrArg (fun a => some (_, a)) (if_neg (ja_no lx)))
  have s5 := doesP s4 C 14 rfl rfl rfl rfl rfl
  have s6 := doesP s5 C 15 rfl rfl rfl rfl (if_pos H.2)
  have C6 := code_store C (by decide) (W D) rfl (x := (W x).toNat) (v' := { v with st := { v.st with mem := wrN v.st.mem 8 (W D) (W x).toNat } }) rfl rfl
  have s7 := doesP s6 C6 16 rfl rfl rfl rfl rfl
  have s8 := doesP s7 C6 17 rfl rfl rfl rfl rfl
  have s9 := doesP s8 C6 18 rfl rfl rfl rfl rfl
  refine ⟨_, s9, ⟨same C6 rfl rfl, rfl, h1, H⟩, (word_store (W x).isLt).trans (small lx), rfl, ?_, rfl, rfl⟩
  show ((v.st.g 1).setWidth 64).setWidth 64 = W c
  rw [h1]; simp
/-- after the message it is where it was -/
theorem sent (h : At1 c v 85) : ∃ v', Solo.Steps (v.back 0) [] v' ∧ At1 c v' 48 := by
  obtain ⟨C, ip, h1, H⟩ := h
  have s1 := doesP (v := v.back 0) .nil C 19 rfl rfl rfl (by show v.ip + 2 = _; rw [ip]; exact ip_add) rfl
  have s2 := doesP s1 C 20 rfl rfl rfl rfl (congrArg (fun a => some (_, a)) (if_pos ((test0 _).1.2 (by rfl))))
  exact ⟨_, s2, C, rfl, h1, H⟩
/-- the second program writes 256 into its word, and is about to open its window -/
theorem opening (h : At2 v 30) : ∃ v', Solo.Steps v [] v' ∧ At2 v' 46 ∧ word v' = 256 ∧ v'.st.g 0 = 2 ∧ v'.st.g 5 = 6291456 ∧ v'.st.g 4 = 1 := by
  obtain ⟨C, ip, H, h1, hc⟩ := h
  have ad : v.st.g 1 + (0 + 0) = W D := by rw [h1]; rfl
  have s1 := doesK .nil C 7 rfl rfl rfl ip (show (if may v.wr 8 (v.st.g 1 + (0 + 0)) = true then _ else _) = _ by rw [ad]; exact if_pos H.2)
  have C1 := code_store C (by decide) (W D) rfl (x := (v.st.g 2).toNat) (v' := { v with st := { v.st with mem := wrN v.st.mem 8 (W D) (v.st.g 2).toNat } }) rfl rfl
  have C1 := same C1 (v' := { v with st := { v.st with mem := wrN v.st.mem 8 (v.st.g 1 + (0 + 0)) (v.st.g 2).toNat } }) (congrArg (fun a => wrN v.st.mem 8 a _) ad) rfl
  have s2 := doesK s1 C1 8 rfl rfl rfl rfl rfl
  have s3 := doesK s2 C1 9 rfl rfl rfl rfl rfl
  have s4 := doesK s3 C1 10 rfl rfl rfl rfl rfl
  refine ⟨_, s4, ⟨same C1 rfl rfl, rfl, H, h1, hc⟩, ?_, rfl, ?_, rfl⟩
  · show rdN (wrN v.st.mem 8 (v.st.g 1 + (0 + 0)) (v.st.g 2).toNat) 8 (W D) = 256
    rw [ad, word_store (v.st.g 2).isLt, hc]; rfl
  show ((v.st.g 1).setWidth 64).setWidth 64 = _
  rw [h1]; rfl
/-- the second program finds `x` in its word, and writes it -/
theorem writes (h : At2 v 48) (w : word v = x) (lx : x < 256) : ∃ v', Solo.Steps v [.out x] v' ∧ At2 v' 30 := by
  obtain ⟨C, ip, H, h1, hc⟩ := h
  have ad : v.st.g 1 + (0 + 0) = W D := by rw [h1]; rfl
  have s1 := doesK .nil C 11 rfl rfl rfl ip (show (if may v.rd 8 (v.st.g 1 + (0 + 0)) = true then some (v.st.put 5 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (v.st.g 1 + (0 + 0))))), W (CB + 51)) else _) = _ by rw [ad]; exact if_pos H.1)
  have e : Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W D))) = W x := by unfold word at w; rw [w]; simp [Machine.extend]
  rw [e] at s1
  have s2 := doesK s1 C 12 rfl rfl rfl rfl rfl
  have s3 := doesK s2 C 13 rfl rfl rfl rfl (congrArg (fun a => some (_, a)) (if_neg (ja_no lx)))
  have s4 := doesK s3 C 14 rfl rfl rfl rfl rfl
  have s5 := s4.snoc (.out ((same C rfl rfl).calls (k := 65) rfl rfl rfl) rfl)
  have s6 := doesK s5 C 15 rfl rfl rfl ((congrArg (· + 2) (rfl : _ = W (CB + 65))).trans ip_add) rfl
  have e5 : ∀ {v'}, Solo.Steps v ([] ++ [Io.out ((W x).toNat % 256)]) v' → Solo.Steps v [.out x] v' := fun h => by rw [small lx, Nat.mod_eq_of_lt lx] at h; exact h
  exact ⟨_, e5 s6, same C rfl rfl, rfl, H, h1, hc⟩
/-- it opens its window, and waits -/
theorem opens (ne : c ≠ q) {T : Task} (z : T.len = 0) (h : At2 T.v 30) : ∃ T', Steps (pair q v c T) [] (pair q v c T') ∧ At2 T'.v 48 ∧ T'.len = 1 ∧ T'.at_ = D ∧ word T'.v = 256 := by
  obtain ⟨v1, s1, ⟨C, ip, O⟩, w, h0, h5, h4⟩ := opening h
  have a5 : arg v1 5 = D := by unfold arg; rw [h5]; rfl
  have a4 : arg v1 4 = 1 := by unfold arg; rw [h4]; rfl
  have l1 := lift s1 (N := pair q v c T) (q := c) (a := T.at_) (n := T.len) (pair_c ne)
  rw [pair_second ne] at l1
  have o := Step.opens (N := pair q v c ⟨v1, T.at_, T.len⟩) (q := c) (pair_c ne) (C.calls ip rfl rfl) h0 (by show arg v1 5 < _; rw [a5]; decide) (by show arg v1 5 % 8 = 0; rw [a5]; decide) (by show arg v1 4 ≤ _; rw [a4]; decide)
  rw [pair_second ne, show arg (Task.mk v1 T.at_ T.len).v 5 = D from a5, show arg (Task.mk v1 T.at_ T.len).v 4 = 1 from a4] at o
  exact ⟨_, l1.snoc o, ⟨C, by show v1.ip + 2 = _; rw [ip]; exact ip_add, O⟩, rfl, rfl, w⟩
/-- **A character goes through**: when both wait, and `x` is typed, there are steps in which it is read, sent and written, and both wait again -/
theorem Ready.carry (R : Ready c v T) (ne : c ≠ q) (lx : x < 256) (lt : c < 16) : ∃ v' T', Ready c v' T' ∧ Steps (pair q v c T) [.inp x, .out x] (pair q v' c T') := by
  obtain ⟨A, ⟨C2, ip2, O⟩, n1, a1, w⟩ := R
  obtain ⟨v1, s1, B, wx, h4, h5, h3, h0⟩ := reads A lx lt
  have a5 : arg v1 5 = c := by unfold arg; rw [h5]; exact lt16 lt
  have a4 : arg v1 4 = D := by unfold arg; rw [h4]; rfl
  have a3 : arg v1 3 = 1 := by unfold arg; rw [h3]; rfl
  have l1 := lift s1 (N := pair q v c T) (q := q) pair_q
  rw [pair_first] at l1
  have bytes : ∀ {p : Word → Bool}, may p 8 (W D) = true → ∀ i, i < 8 → p (W (D + i)) = true := fun h i l => by have := Solo.may_at h i l; rwa [OneCpu.W_add] at this
  have o := Step.sends (N := pair q v1 c T) (q := q) (T := ⟨v1, 0, 0⟩) (R := T) (j := 1) (a := 0) pair_q (B.1.calls B.2.1 rfl rfl) h0 (by show arg v1 5 ≠ q; rw [a5]; exact ne) (by show pair q v1 c T (arg v1 5) = _; rw [a5]; exact pair_c ne)
    (by show arg v1 4 < _; rw [a4]; decide) (by show arg v1 4 % 8 = 0; rw [a4]; decide) (by show 0 < arg v1 3; rw [a3]; decide) (by show arg v1 3 ≤ _; rw [a3, n1]; exact Nat.le_refl _) (by decide) (.inl ⟨rfl, by show 1 = arg v1 3; rw [a3]⟩)
    (fun i hi => ⟨by show v1.rd (W (arg v1 4 + i)) = true; rw [a4]; exact bytes B.2.2.2.1 i hi, by rw [a1]; exact bytes O.1.2 i hi⟩)
  rw [pair_first, show arg (Task.mk v1 0 0).v 5 = c from a5, pair_second ne, show arg (Task.mk v1 0 0).v 4 = D from a4, a1] at o
  obtain ⟨v2, s2, B2⟩ := sent B
  have l2 := lift s2 (N := pair q (v1.back 0) c ⟨got T.v v1 D D 1, 0, 0⟩) (q := q) pair_q
  rw [pair_first] at l2
  obtain ⟨v3, s3, B3⟩ := writes (v := got T.v v1 D D 1) ⟨code_got C2 (by decide), ip2, O⟩ (word_got.trans wx) lx
  have l3 := lift s3 (N := pair q v2 c ⟨got T.v v1 D D 1, 0, 0⟩) (q := c) (pair_c ne)
  rw [pair_second ne] at l3
  obtain ⟨T4, l4, a, b, d, e⟩ := opens (q := q) (v := v2) ne (T := ⟨v3, 0, 0⟩) rfl B3
  exact ⟨v2, T4, ⟨B2, a, b, d, e⟩, (((l1.snoc o).trans l2).trans l3).trans l4⟩
/-- the first program gets its page -/
theorem prepares (C : Code v PB pb) (ip : v.ip = W (PB + 17)) (h0 : v.st.g 0 = W c) (lt : c < 16) (no : ∀ a : Word, a.toNat / 4096 = D / 4096 → v.rd a = false) : ∃ v', Solo.Steps v [] v' ∧ At1 c v' 48 := by
  have s1 := doesP .nil C 3 rfl rfl rfl ip rfl
  have s2 := doesP s1 C 4 rfl rfl rfl rfl (congrArg (fun a => some (_, a)) (if_neg fun f => by have := (cmp15 (v.st.g 0)).1 (by simpa [St.get] using f); rw [h0, lt16 lt] at this; omega))
  have s3 := doesP s2 C 5 rfl rfl rfl rfl rfl
  have s4 := doesP s3 C 6 rfl rfl rfl rfl rfl
  have s5 := doesP s4 C 7 rfl rfl rfl rfl rfl
  have s6 := doesP s5 C 8 rfl rfl rfl rfl rfl
  have s7 := s6.snoc (.page ((same C rfl rfl).calls (k := 41) rfl rfl rfl) rfl (show (6291456 : Word).toNat < 2 ^ 47 by decide) fun a h => no a h)
  rw [List.append_nil] at s7
  have C7 := code_page (w := true) C (by decide)
  have s8 := doesP s7 C7 9 rfl rfl rfl ((congrArg (· + 2) (rfl : _ = W (PB + 41))).trans ip_add) rfl
  have s9 := doesP s8 C7 10 rfl rfl rfl rfl (congrArg (fun a => some (_, a)) (if_neg fun f => by have := (test0 0).2.2 rfl; exact absurd (this.symm.trans f) (by decide)))
  refine ⟨_, s9, same C7 rfl rfl, rfl, ?_, page_has⟩
  show ((v.st.g 0).setWidth 64).setWidth 64 = W c
  rw [h0]; simp
/-- the second one, too -/
theorem prepares2 (C : Code v CB cb) (ip : v.ip = W (CB + 0)) (no : ∀ a : Word, a.toNat / 4096 = D / 4096 → v.rd a = false) : ∃ v', Solo.Steps v [] v' ∧ At2 v' 30 := by
  have s1 := doesK .nil C 0 rfl rfl rfl ip rfl
  have s2 := doesK s1 C 1 rfl rfl rfl rfl rfl
  have s3 := doesK s2 C 2 rfl rfl rfl rfl rfl
  have s4 := s3.snoc (.page ((same C rfl rfl).calls (k := 15) rfl rfl rfl) rfl (show (6291456 : Word).toNat < 2 ^ 47 by decide) fun a h => no a h)
  rw [List.append_nil] at s4
  have C4 := code_page (w := true) C (by decide)
  have s5 := doesK s4 C4 3 rfl rfl rfl ((congrArg (· + 2) (rfl : _ = W (CB + 15))).trans ip_add) rfl
  have s6 := doesK s5 C4 4 rfl rfl rfl rfl (congrArg (fun a => some (_, a)) (if_neg fun f => by have := (test0 0).2.2 rfl; exact absurd (this.symm.trans f) (by decide)))
  have s7 := doesK s6 C4 5 rfl rfl rfl rfl rfl
  have s8 := doesK s7 C4 6 rfl rfl rfl rfl rfl
  exact ⟨_, s8, same C4 rfl rfl, rfl, page_has, rfl, rfl⟩
/-- **Both get ready** -/
theorem readies (C : Code v PB pb) (I : ∀ j x, cb[j]? = some x → (v.st.mem (W (4198400 + j))).toNat = x) (ip : v.ip = W PB) (r1 : ∀ a : Word, a.toNat / 4096 = 1025 → v.rd a = true) (no : ∀ a : Word, a.toNat / 4096 = D / 4096 → v.rd a = false) (ne : c ≠ q) (lt : c < 16) :
    ∃ v' T', Ready c v' T' ∧ Steps (alone q v) [] (pair q v' c T') := by
  have t : ∀ {v : View}, alone q v q = some ⟨v, 0, 0⟩ := fun {v} => if_pos rfl
  obtain ⟨v3, s3, C3, ip3, g5, g4, g0, m, rd⟩ : ∃ v3, Solo.Steps v [] v3 ∧ Code v3 PB pb ∧ v3.ip = W (PB + 15) ∧ v3.st.g 5 = 5242880 ∧ v3.st.g 4 = 4198400 ∧ v3.st.g 0 = 0 ∧ v3.st.mem = v.st.mem ∧ v3.rd = v.rd := by
    have s1 := doesP .nil C 0 rfl rfl rfl (ip : v.ip = W (PB + 0)) rfl
    have s2 := doesP s1 C 1 rfl rfl rfl rfl rfl
    have s3 := doesP s2 C 2 rfl rfl rfl rfl rfl
    exact ⟨_, s3, same C rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a5 : arg v3 5 = CB := by unfold arg; rw [g5]; rfl
  have a4 : arg v3 4 = 4198400 := by unfold arg; rw [g4]; rfl
  have l1 := lift s3 (N := alone q v) t
  rw [alone_put] at l1
  have o := l1.snoc (.starts (T := ⟨v3, 0, 0⟩) (i := c) t (C3.calls ip3 rfl rfl) g0 lt (if_neg ne) (by show arg v3 5 < _; rw [a5]; decide) fun a h => by
    have h : a.toNat / 4096 = arg v3 4 / 4096 := h
    rw [a4] at h; show v3.rd a = true; rw [rd]; exact r1 a h)
  rw [alone_put, alone_second ne, show arg (Task.mk v3 0 0).v 5 = CB from a5, show arg (Task.mk v3 0 0).v 4 = 4198400 from a4] at o
  obtain ⟨v1, p1, A⟩ := prepares (v := v3.back (W c)) (c := c) C3 (by show v3.ip + 2 = _; rw [ip3]; exact ip_add) (by simp [Solo.View.back, St.put]) lt (fun a h => by show v3.rd a = false; rw [rd]; exact no a h)
  have l2 := o.trans (lift p1 pair_q)
  rw [pair_first] at l2
  have C2 : Code (newborn v3 CB 1025) CB cb := fun j x h => by
    have lt := (List.getElem?_eq_some_iff.1 h).1
    have lt : j < 78 := lt
    have e1 : (W (CB + j)).toNat = CB + j := OneCpu.W_nat (by unfold CB; omega)
    show decide ((W (CB + j)).toNat / 4096 = CB / 4096) = true ∧ (if (W (CB + j)).toNat / 4096 = CB / 4096 then v3.st.mem (W (1025 * 4096 + (W (CB + j)).toNat % 4096)) else 0 : BitVec 8).toNat = x
    have p : (CB + j) / 4096 = CB / 4096 := by unfold CB; omega
    rw [e1, if_pos p, decide_eq_true p, m, show 1025 * 4096 + (CB + j) % 4096 = 4198400 + j by unfold CB; omega]
    exact ⟨rfl, I j x h⟩
  obtain ⟨v2, p2, B⟩ := prepares2 C2 rfl fun a h => decide_eq_false fun g => by rw [h] at g; exact absurd g (by decide)
  have l3 := l2.trans (lift p2 (pair_c ne))
  rw [pair_second ne] at l3
  obtain ⟨T3, l4, a, b, d, e⟩ := opens (q := q) (v := v1) ne (T := ⟨v2, 0, 0⟩) rfl B
  exact ⟨v1, T3, ⟨A, a, b, d, e⟩, l3.trans l4⟩
/-- what happens when the characters `xs` are typed, one after the other -/
def echo (xs : List Nat) : List Io := xs.flatMap fun x => [.inp x, .out x]
theorem Ready.carries (ne : c ≠ q) (lt : c < 16) : ∀ (xs : List Nat) {v T}, (∀ x ∈ xs, x < 256) → Ready c v T → ∃ v' T', Ready c v' T' ∧ Steps (pair q v c T) (echo xs) (pair q v' c T')
  | [], v, T, _, R => ⟨v, T, R, .nil⟩
  | x :: xs, v, T, l, R => by
    obtain ⟨v1, T1, R1, s1⟩ := R.carry (q := q) ne (l x (List.mem_cons_self ..)) lt
    obtain ⟨v2, T2, R2, s2⟩ := Ready.carries ne lt xs (fun y m => l y (List.mem_cons_of_mem _ m)) R1
    exact ⟨v2, T2, R2, s1.trans s2⟩
end
/-- **Whatever is typed can go through**: for every image that contains the two programs, and every text, there are steps in which exactly this text is read, and exactly this text is written; `c` is the number that the second process gets -/
theorem can {img : Nat → Nat} (h : In img) {q c : Nat} (ne : c ≠ q) (lt : c < 16) (xs : List Nat) (l : ∀ x ∈ xs, x < 256) : ∃ N, Steps (alone q (Solo.first img)) (echo xs) N := by
  obtain ⟨C, I, ip⟩ := first_code h
  obtain ⟨v, T, R, s⟩ := readies C I ip (fun a e => by
      show (Solo.imageAt img a.toNat .read).isSome = true
      unfold Solo.imageAt; rw [if_pos ⟨by omega, by omega, nofun⟩]; rfl) (fun a e => by
      show (Solo.imageAt img a.toNat .read).isSome = false
      have : a.toNat / 4096 = 1536 := e
      unfold Solo.imageAt; rw [if_neg (by omega)]; rfl) ne lt
  obtain ⟨v', T', _, s'⟩ := R.carries (q := q) ne lt xs l
  exact ⟨_, s.trans s'⟩
theorem echo_read (xs : List Nat) (l : ∀ x ∈ xs, x < 256) : read (echo xs) = xs ∧ written (echo xs) = xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, b⟩ := ih fun y m => l y (List.mem_cons_of_mem _ m)
    have e : echo (x :: xs) = [.inp x, .out x] ++ echo xs := rfl
    rw [e, read_app, written_app, a, b]
    have := l x (List.mem_cons_self ..)
    exact ⟨by show List.filterMap _ [_, _] ++ _ = _; simp [this], rfl⟩
end Many.Relay
#print axioms Many.Relay.safe
#print axioms Many.Relay.relays
#print axioms Many.Relay.first_code
#print axioms Many.Relay.can
