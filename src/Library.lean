-- SPDX-License-Identifier: Apache-2.0
/-
  A library for compiled programs on the kernel: functions for characters, messages, new processes and the end, verified on the machine of `Many.lean`, for any number of processes.

  In `Piped.lean` a compiled program knows only `con_get` and `con_put`, and the bytes around it decide what these do.  Here the program itself calls the services of the kernel, so that it can talk to several others, start them, and end.  In Rust:

    extern "C" {
        fn con_get() -> i32;                    // a character; sleeps until there is one
        fn con_put(c: u8);                      // writes a character
        fn msg_recv() -> u32;                   // opens the window and sleeps until a message has come
        fn msg_send(to: u32, w: u32) -> u32;    // 0: the message `w` has arrived at the process `to`; else its window wasn't open, or it isn't there
        fn proc_start(page: u32) -> u32;        // a new process with a copy of this page of the image, counted from 0; below 16 it is its number, else there is none
        fn proc_exit();                         // the process is over
        fn msg_take() -> u32;                   // as `msg_recv`, and nobody can keep it from getting the next message: a message that says nothing is ignored, and the window is open again
        fn msg_from() -> u32;                   // who has sent the last message: the kernel's answer; 16 if there was none
        fn knock(to: u32) -> u32;               // knocks at the process `to`, which wakes it; never refused: 0, or 4 if nobody is there
        fn knocks() -> u32;                     // who has knocked since it asked the last time, bit `c` for the process `c`; sleeps until somebody has
        fn msg_only(c: u32) -> u32;             // from now on only the process `c` may send it messages; 16 or more: everybody may.  0, or 4 if nobody is there
        fn msg_wait(n: u32) -> u32;             // opens the window, looks up to `n` times whether a message has come, with a turn for the others before each look, and closes it; 2^32 - 1: nothing has come
    }

  The same 444 bytes are around every program: a jump in front of it, at 0x400000, and behind it, at 0x400e00:

    start: mov  $1, %eax              # a page for messages       recv:  mov  $0x420000, %edi
           mov  $0x420000, %edi                                          mov  $-1, %rax
           mov  $1, %esi                                                 mov  %rax, (%rdi)       # nothing has come
           int  $128                                                     mov  $1, %esi
           test %rax, %rax                                               mov  $2, %eax
           jne  start                                                    int  $128               # open the window
    data:  mov  $1, %eax              # a page for data and stack look:  mov  (%rdi), %rax
           mov  $0x410000, %edi                                          cmp  $-1, %rax
           mov  $1, %esi                                                 je   nap
           int  $128                                                     ret
           test %rax, %rax                                        nap:   mov  $10, %eax          # sleep until a message has come
           jne  data                                                     int  $128
           mov  $0x410ff8, %esp                                          jmp  look
           jmp  main                  # 0x400048                  send:  mov  %esi, %eax
    get:   mov  $8, %eax                                                 mov  $0x420000, %esi
           int  $128                                                     mov  %rax, (%rsi)       # the word
           cmp  $255, %rdi                                               mov  %edi, %edi
           ja   wait                                                     mov  $1, %edx
           mov  %rdi, %rax                                               mov  $3, %eax
           ret                                                           int  $128
    wait:  mov  $10, %eax                                                ret
           int  $128                                              begin: mov  %edi, %esi
           jmp  get                                                      shl  $12, %rsi
    put:   mov  $7, %eax                                                 add  $0x400000, %rsi
           int  $128                                                     mov  $0x400000, %edi
           ret                                                           mov  $0, %eax
                                                                         int  $128
                                                                         ret
                                                                  exit:  mov  $6, %eax
                                                                         int  $128
    take:  mov  $0x420000, %edi
           mov  $-1, %rax
           mov  %rax, (%rdi)          # nothing has come                 cmp  $16, %rax          # nobody?
    open:  mov  $1, %esi                                                 je   rest
           mov  $2, %eax                                                 mov  (%rdi), %rax
           int  $128                  # open the window                  cmp  $-1, %rax
    rest:  mov  $10, %eax                                                je   open               # a message that says nothing
           int  $128                  # sleep                            ret
           mov  $11, %eax                                         from:  mov  $11, %eax
           int  $128                  # who has used the window?         int  $128
                                                                         ret
    knock: mov  %edi, %edi                                        hear:  mov  $13, %eax
           mov  $12, %eax                                                int  $128               # who has knocked?
           int  $128                                                     test %rax, %rax
           ret                                                           je   doze
                                                                         ret
                                                                  doze:  mov  $10, %eax          # sleep
                                                                         int  $128
                                                                         jmp  hear
    only:  mov  %edi, %edi                                        more:  test %rdx, %rdx
           mov  $14, %eax                                                je   stop               # it has looked `n` times
           int  $128                                                     sub  $1, %rdx
           ret                                                           mov  $11, %eax
    wait:  mov  %edi, %edx                                               int  $128               # the others get their turns
           mov  $0x420000, %edi                                          mov  (%rdi), %rax
           mov  $-1, %rax                                                cmp  $-1, %rax
           mov  %rax, (%rdi)          # nothing has come                 je   more
           mov  $1, %esi                                          stop:  mov  $0, %esi
           mov  $2, %eax                                                 mov  $2, %eax
           int  $128                  # open the window                  int  $128               # close it
                                                                         mov  (%rdi), %rax      # a message may have come just before that
                                                                         ret

    Part 1  the bytes                                 Part 5  the invariant of a process, and that every step of `Many.lean` is one of part 3
    Part 2  what is asked of compiled code (`Able`)   Part 6  what follows
    Part 3  the machine of calls (`CStep`)            Part 7  the image
    Part 4  ways through the bytes

  Part 3 is a machine without instructions, registers and memory: a process is the list of the calls that its compiled code has made, and its window.  Programs that work together can be verified there, from what is known of the calls of each (`Mutex.lean`).
  It is for programs that know each other, and don't call `msg_take`, `msg_from`, `knock`, `knocks`, `msg_only` and `msg_wait` (`Ready.plain`).  For these six, and for programs among strangers, there is `Mixed.lean`.
  Main theorems: `Ready.calls`: what any number of processes do together, each with one of `K` compiled programs, and started by each other, is what the machine of calls says.  `Ready.safe`: no process ever does anything forbidden or unknown.
  Nothing is known here about a compiler; `asm/GuestLib.lean` proves `Able` for programs that the verified compiler has made.
-/
import Piped
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Library
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Near Returned backTo dat top mainA exec_any)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Decode (decode)
open Many.Relay (test0 not_true lt16)
open Many.Piped (M sk Dressed dress Loop AskP word Rich Rts P1 P2 nb On ip2 arg_W page_is back0 rts_back rts_page at_reg w32 mail_off word_got ext_wd)

/-! ## Part 1. The bytes -/
/-- the 72 bytes in front of a compiled program, and the 372 bytes at 3584 -/
def head : List Nat := [233, 251, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tail : List Nat := [184, 1, 0, 0, 0, 191, 0, 0, 66, 0, 190, 1, 0, 0, 0, 205, 128, 72, 133, 192, 117, 234, 184, 1, 0, 0, 0, 191, 0, 0, 65, 0, 190, 1, 0, 0, 0, 205, 128, 72, 133, 192, 117, 234, 188, 248, 15, 65, 0, 233, 18, 242, 255, 255,
  184, 8, 0, 0, 0, 205, 128, 72, 129, 255, 255, 0, 0, 0, 119, 4, 72, 137, 248, 195, 184, 10, 0, 0, 0, 205, 128, 235, 227,
  184, 7, 0, 0, 0, 205, 128, 195,
  191, 0, 0, 66, 0, 72, 199, 192, 255, 255, 255, 255, 72, 137, 7, 190, 1, 0, 0, 0, 184, 2, 0, 0, 0, 205, 128, 72, 139, 7, 72, 131, 248, 255, 116, 1, 195, 184, 10, 0, 0, 0, 205, 128, 235, 237,
  137, 240, 190, 0, 0, 66, 0, 72, 137, 6, 137, 255, 186, 1, 0, 0, 0, 184, 3, 0, 0, 0, 205, 128, 195,
  137, 254, 72, 193, 230, 12, 72, 129, 198, 0, 0, 64, 0, 191, 0, 0, 64, 0, 184, 0, 0, 0, 0, 205, 128, 195,
  184, 6, 0, 0, 0, 205, 128,
  191, 0, 0, 66, 0, 72, 199, 192, 255, 255, 255, 255, 72, 137, 7, 190, 1, 0, 0, 0, 184, 2, 0, 0, 0, 205, 128, 184, 10, 0, 0, 0, 205, 128, 184, 11, 0, 0, 0, 205, 128, 72, 131, 248, 16, 116, 236, 72, 139, 7, 72, 131, 248, 255, 116, 215, 195,
  184, 11, 0, 0, 0, 205, 128, 195,
  137, 255, 184, 12, 0, 0, 0, 205, 128, 195,
  184, 13, 0, 0, 0, 205, 128, 72, 133, 192, 116, 1, 195, 184, 10, 0, 0, 0, 205, 128, 235, 234,
  137, 255, 184, 14, 0, 0, 0, 205, 128, 195,
  137, 250, 191, 0, 0, 66, 0, 72, 199, 192, 255, 255, 255, 255, 72, 137, 7, 190, 1, 0, 0, 0, 184, 2, 0, 0, 0, 205, 128, 72, 133, 210, 116, 20, 72, 131, 234, 1, 184, 11, 0, 0, 0, 205, 128, 72, 139, 7, 72, 131, 248, 255, 116, 231,
  190, 0, 0, 0, 0, 184, 2, 0, 0, 0, 205, 128, 72, 139, 7, 195]
/-- the word that says that no message has come: all bits are 1.  A message is a number below 2^32 -/
abbrev none_ : Nat := 2 ^ 64 - 1
/-- the instructions, but for `int 128`: where, what, and where the next one is -/
def tl : List (Nat × Op × Nat) := [(0, .jmp (W (base + 3584)), 5),
  (3584, .imm .l 0 1, 3589), (3589, .imm .l 5 (W M), 3594), (3594, .imm .l 4 1, 3599), (3601, .test .q 0 0, 3604), (3604, .jcc .ne (W (base + 3584)), 3606),
  (3606, .imm .l 0 1, 3611), (3611, .imm .l 5 (W dat), 3616), (3616, .imm .l 4 1, 3621), (3623, .test .q 0 0, 3626), (3626, .jcc .ne (W (base + 3606)), 3628), (3628, .imm .l 7 (W (top - 8)), 3633), (3633, .jmp (W (base + 72)), 3638),
  (3638, .imm .l 0 8, 3643), (3645, .cmpi .q 5 255, 3652), (3652, .jcc .a (W (base + 3658)), 3654), (3654, .mov .q 0 5, 3657), (3657, .ret, 3658), (3658, .imm .l 0 10, 3663), (3665, .jmp (W (base + 3638)), 3667),
  (3667, .imm .l 0 7, 3672), (3674, .ret, 3675),
  (3675, .imm .l 5 (W M), 3680), (3680, .imm .q 0 (W none_), 3687), (3687, .store .q ⟨some 5, none, 0⟩ 0, 3690), (3690, .imm .l 4 1, 3695), (3695, .imm .l 0 2, 3700),
  (3702, .load .q false 0 ⟨some 5, none, 0⟩, 3705), (3705, .cmpi .q 0 (W none_), 3709), (3709, .jcc .e (W (base + 3712)), 3711), (3711, .ret, 3712), (3712, .imm .l 0 10, 3717), (3719, .jmp (W (base + 3702)), 3721),
  (3721, .mov .l 0 4, 3723), (3723, .imm .l 4 (W M), 3728), (3728, .store .q ⟨some 4, none, 0⟩ 0, 3731), (3731, .mov .l 5 5, 3733), (3733, .imm .l 3 1, 3738), (3738, .imm .l 0 3, 3743), (3745, .ret, 3746),
  (3746, .mov .l 4 5, 3748), (3748, .sh .shl .q 4 12, 3752), (3752, .bini .add .q 4 (W base), 3759), (3759, .imm .l 5 (W base), 3764), (3764, .imm .l 0 0, 3769), (3771, .ret, 3772),
  (3772, .imm .l 0 6, 3777),
  (3779, .imm .l 5 (W M), 3784), (3784, .imm .q 0 (W none_), 3791), (3791, .store .q ⟨some 5, none, 0⟩ 0, 3794), (3794, .imm .l 4 1, 3799), (3799, .imm .l 0 2, 3804), (3806, .imm .l 0 10, 3811), (3813, .imm .l 0 11, 3818), (3820, .cmpi .q 0 16, 3824),
  (3824, .jcc .e (W (base + 3806)), 3826), (3826, .load .q false 0 ⟨some 5, none, 0⟩, 3829), (3829, .cmpi .q 0 (W none_), 3833), (3833, .jcc .e (W (base + 3794)), 3835), (3835, .ret, 3836),
  (3836, .imm .l 0 11, 3841), (3843, .ret, 3844),
  (3844, .mov .l 5 5, 3846), (3846, .imm .l 0 12, 3851), (3853, .ret, 3854),
  (3854, .imm .l 0 13, 3859), (3861, .test .q 0 0, 3864), (3864, .jcc .e (W (base + 3867)), 3866), (3866, .ret, 3867), (3867, .imm .l 0 10, 3872), (3874, .jmp (W (base + 3854)), 3876),
  (3876, .mov .l 5 5, 3878), (3878, .imm .l 0 14, 3883), (3885, .ret, 3886),
  (3886, .mov .l 3 5, 3888), (3888, .imm .l 5 (W M), 3893), (3893, .imm .q 0 (W none_), 3900), (3900, .store .q ⟨some 5, none, 0⟩ 0, 3903), (3903, .imm .l 4 1, 3908), (3908, .imm .l 0 2, 3913),
  (3915, .test .q 3 3, 3918), (3918, .jcc .e (W (base + 3940)), 3920), (3920, .bini .sub .q 3 1, 3924), (3924, .imm .l 0 11, 3929), (3931, .load .q false 0 ⟨some 5, none, 0⟩, 3934), (3934, .cmpi .q 0 (W none_), 3938), (3938, .jcc .e (W (base + 3915)), 3940),
  (3940, .imm .l 4 0, 3945), (3945, .imm .l 0 2, 3950), (3952, .load .q false 0 ⟨some 5, none, 0⟩, 3955), (3955, .ret, 3956)]
/-- the table is right: decoded from the bytes -/
theorem tl_right : ∀ e ∈ tl, e.1 < 4096 ∧ decode (fun j => if j < 15 then sk head tail (e.1 + j) else none) (W (base + e.1)) = some (.x (.op e.2.1), e.2.2 - e.1) ∧ e.1 ≤ e.2.2 := by decide +kernel
theorem cl {l : List Nat} (D : Dressed head tail l) (i : Nat) {k n : Nat} {o : Op} (h : tl[i]? = some (k, o, n)) : codeL l (W (base + k)) = some (o, W (base + n)) := by
  obtain ⟨a, b, c⟩ := tl_right _ (List.mem_of_getElem? h)
  have := D.code a b
  rwa [show k + (n - k) = n by dsimp only at c; omega] at this

/-! ## Part 2. What is asked of compiled code -/
/-- **The functions of the library** -/
inductive Fn | get | put | recv | send | start | exit | take | whom | knock | hear | only | wait
  deriving DecidableEq, Repr
/-- where they are -/
def Fn.adr : Fn → Nat | .get => base + 3638 | .put => base + 3667 | .recv => base + 3675 | .send => base + 3721 | .start => base + 3746 | .exit => base + 3772 | .take => base + 3779 | .whom => base + 3836 | .knock => base + 3844 | .hear => base + 3854 | .only => base + 3876 | .wait => base + 3886
/-- how many arguments they have: in edi and esi -/
def Fn.ar : Fn → Nat | .get => 0 | .put => 1 | .recv => 0 | .send => 2 | .start => 1 | .exit => 0 | .take => 0 | .whom => 0 | .knock => 1 | .hear => 0 | .only => 1 | .wait => 1
/-- what they may answer.  (`exit` never does; compiled code is ready for an answer all the same) -/
def Fn.can : Fn → Nat → Prop | .get, r => r < 256 | .put, r => r = 0 | .recv, r => r < 2 ^ 32 | .send, r => r < 100 | .start, r => r < 100 | .exit, r => r = 0 | .take, r => r < 2 ^ 32 | .whom, r => r < 17 | .knock, r => r = 0 ∨ r = 4 | .hear, r => r < 2 ^ 16 | .only, r => r = 0 ∨ r = 4 | .wait, r => r < 2 ^ 32
/-- the functions that the machine of part 3 has -/
def Fn.plain : Fn → Bool | .take => false | .whom => false | .knock => false | .hear => false | .only => false | .wait => false | _ => true
/-- every function may answer 0 -/
theorem Fn.zero (f : Fn) : f.can 0 := by cases f <;> first | exact (rfl : 0 = 0) | exact (by decide : 0 < 256) | exact (by decide : 0 < 2 ^ 32) | exact (by decide : 0 < 100) | exact (by decide : 0 < 17) | exact (.inl rfl : 0 = 0 ∨ 0 = 4) | exact (by decide : 0 < 2 ^ 16)
/-- **A call**: which function, its arguments, numbers below 2^32 (0 if there is none), and the answer -/
structure Call where
  fn : Fn
  a : Nat
  b : Nat
  r : Nat
  deriving DecidableEq, Repr
/-- the number in the lower half of a register -/
def low (x : Word) : Nat := x.toNat % 2 ^ 32
/-- a call, as the logic writes it -/
def evOf (c : Call) : MIR.Ev := match c.fn with
  | .get => ("con_get", [], (c.r : Int)) | .put => ("con_put", [(c.a : Int)], 0) | .recv => ("msg_recv", [], (c.r : Int))
  | .send => ("msg_send", [(c.a : Int), (c.b : Int)], (c.r : Int)) | .start => ("proc_start", [(c.a : Int)], (c.r : Int)) | .exit => ("proc_exit", [], 0) | .take => ("msg_take", [], (c.r : Int)) | .whom => ("msg_from", [], (c.r : Int))
  | .knock => ("knock", [(c.a : Int)], (c.r : Int)) | .hear => ("knocks", [], (c.r : Int))
  | .only => ("msg_only", [(c.a : Int)], (c.r : Int)) | .wait => ("msg_wait", [(c.a : Int)], (c.r : Int))
def evs (A : List Call) : List MIR.Ev := A.map evOf
/-- the call of `f` in the state `s`, with the answer `r` -/
def Fn.call (f : Fn) (s : St) (r : Nat) : Call := ⟨f, if 1 ≤ f.ar then low (s.g 5) else 0, if 2 ≤ f.ar then low (s.g 4) else 0, r⟩
/-- **Compiled code in the bytes `l`**, as `Body` in `Hosted.lean`, but for all functions of the library: it reads and writes only where `rd` and `wr` say, in the page of its data and its stack; `B A z`: it can be in the state `z`, after the calls `A` -/
structure Able (l : List Nat) (rd wr : Word → Bool) (B : List Call → St × Word → Prop) : Prop where
  rd_ : ∀ a, rd a = true → a.toNat / 4096 = dat / 4096
  wr_ : ∀ a, wr a = true → a.toNat / 4096 = dat / 4096
  /-- it can begin when the page is full of zeros, with rsp at its last word -/
  init : ∀ s : St, s.g Machine.rsp = W (top - 8) → (∀ j, j < 4096 → s.mem (W (dat + j)) = 0) → B [] (s, W mainA)
  /-- every way leads to a call, with a return address where it should be -/
  go : ∀ {A z}, B A z → Ways rd wr (codeL l) (fun y => B A y ∧ (∃ f : Fn, y.2 = W f.adr) ∧ may rd 8 (y.1.g Machine.rsp) = true) z
  /-- and goes on after every answer: the lower half of rax; the upper half may be anything -/
  ans : ∀ {A s s'} (f : Fn) {v : Word}, B A (s, W f.adr) → f.can (low v) → Returned s s' v → B (A ++ [f.call s (low v)]) (s', backTo s)
theorem Fn.can_lt : ∀ {f : Fn} {r : Nat}, f.can r → r < 2 ^ 32
  | .get, _, h => Nat.lt_trans h (by decide) | .put, _, h => by cases h; decide | .recv, _, h => h | .send, _, h => Nat.lt_trans h (by decide) | .start, _, h => Nat.lt_trans h (by decide) | .exit, _, h => by cases h; decide
  | .take, _, h => h | .whom, _, h => Nat.lt_trans h (by decide) | .knock, _, h => by rcases h with rfl | rfl <;> decide
  | .hear, _, h => Nat.lt_trans h (by decide) | .only, _, h => by rcases h with rfl | rfl <;> decide
  | .wait, _, h => h
theorem low_W {r : Nat} (h : r < 2 ^ 64) : low (W r) = r % 2 ^ 32 := by unfold low; rw [OneCpu.W_nat h]
/-- ... with an answer that is a number of 32 bits -/
theorem Able.call {l : List Nat} {rd wr : Word → Bool} {B : List Call → St × Word → Prop} (H : Able l rd wr B) {A : List Call} {s s' : St} (f : Fn) {r : Nat} (b : B A (s, W f.adr)) (ok : f.can r) (R : Returned s s' (W r)) : B (A ++ [f.call s r]) (s', backTo s) := by
  have lt := Fn.can_lt ok
  have e : low (W r) = r := (low_W (by omega)).trans (Nat.mod_eq_of_lt lt)
  have := H.ans f b (v := W r) (by rw [e]; exact ok) R
  rwa [e] at this
/-- a compiled program: its bytes, what it may read and write, and its states -/
structure Prog where
  l : List Nat
  rd : Word → Bool
  wr : Word → Bool
  B : List Call → St × Word → Prop
/-- **`K` compiled programs for the first `K` pages of an image**, each between the bytes of part 1; and they start only processes with one of them -/
structure Ready (K : Nat) (p : Nat → Prog) : Prop where
  pos : 0 < K
  le : K ≤ 16
  dressed : ∀ {k}, k < K → Dressed head tail (p k).l
  able : ∀ {k}, k < K → Able (p k).l (p k).rd (p k).wr (p k).B
  page : ∀ {k A z}, k < K → (p k).B A (z, W Fn.start.adr) → low (z.g 5) < K
  /-- they don't call the six functions that the machine of part 3 doesn't have -/
  plain : ∀ {k A z} {f : Fn}, k < K → (p k).B A (z, W f.adr) → f.plain = true

/-! ## Part 3. The machine of calls -/
/-- the window of a process: closed; open, and nothing has come; or a message has come that the program hasn't looked at -/
inductive Box | shut | open_ | full (w : Nat)
  deriving DecidableEq, Repr
/-- **A process, seen from its calls**: the number `k` of its program; whether it has the whole image (the first process) or only the page of its program; its calls so far; and its window -/
structure Actor where
  k : Nat
  whole : Bool
  A : List Call
  box : Box
/-- all processes, by their numbers -/
abbrev Crew := Nat → Option Actor
def Crew.set (C : Crew) (q : Nat) (X : Option Actor) : Crew := fun x => if x = q then X else C x
/-- it has made one more call, and its window is closed -/
def Actor.did (X : Actor) (c : Call) : Actor := { X with A := X.A ++ [c], box := .shut }
/-- which program is in the page `y` of the memory of this process, counted from 0x400000 -/
def shelf (K : Nat) (X : Actor) (y : Nat) : Option Nat := if X.whole then (if y < K then some y else none) else if y = 0 then some X.k else none
/-- **One step**: the process `q` makes a call, or something that can't be seen from its calls.  `i` is what is read in it, and `o` what is written.  `Poss k A`: after the calls `A` there is a state in which the program `k` can be -/
inductive CStep (K : Nat) (Poss : Nat → List Call → Prop) (C : Crew) (q : Nat) : List Nat → List Nat → Crew → Prop
  | stay : CStep K Poss C q [] [] C
  | got {X c} : C q = some X → X.box = .shut → c < 256 → Poss X.k (X.A ++ [⟨.get, 0, 0, c⟩]) → CStep K Poss C q [c] [] (C.set q (some (X.did ⟨.get, 0, 0, c⟩)))
  | put {X n} : C q = some X → X.box = .shut → n < 2 ^ 32 → Poss X.k (X.A ++ [⟨.put, n, 0, 0⟩]) → CStep K Poss C q [] [n % 256] (C.set q (some (X.did ⟨.put, n, 0, 0⟩)))
  /-- `recv` begins: the window is open.  It may end with any message -/
  | opens {X} : C q = some X → X.box = .shut → (∀ w, w < 2 ^ 32 → Poss X.k (X.A ++ [⟨.recv, 0, 0, w⟩])) → CStep K Poss C q [] [] (C.set q (some { X with box := .open_ }))
  /-- ... and ends with the message that has come -/
  | hears {X w} : C q = some X → X.box = .full w → w < 2 ^ 32 → Poss X.k (X.A ++ [⟨.recv, 0, 0, w⟩]) → CStep K Poss C q [] [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩)))
  /-- a message arrives exactly if the window of the other process is open -/
  | sends {X Y to w} : C q = some X → X.box = .shut → to ≠ q → C to = some Y → Y.box = .open_ → w < 2 ^ 32 → Poss X.k (X.A ++ [⟨.send, to, w, 0⟩]) →
      CStep K Poss C q [] [] ((C.set q (some (X.did ⟨.send, to, w, 0⟩))).set to (some { Y with box := .full w }))
  | sends_not {X to w r} : C q = some X → X.box = .shut → (to = q ∨ ∀ Y, C to = some Y → Y.box ≠ .open_) → w < 2 ^ 32 → r ≠ 0 → r < 100 → Poss X.k (X.A ++ [⟨.send, to, w, r⟩]) → CStep K Poss C q [] [] (C.set q (some (X.did ⟨.send, to, w, r⟩)))
  /-- a new process, with a number that is free -/
  | starts {X y j i} : C q = some X → X.box = .shut → shelf K X y = some j → C i = none → i < 16 → Poss X.k (X.A ++ [⟨.start, y, 0, i⟩]) →
      CStep K Poss C q [] [] ((C.set q (some (X.did ⟨.start, y, 0, i⟩))).set i (some ⟨j, false, [], .shut⟩))
  | starts_not {X y r} : C q = some X → X.box = .shut → 16 ≤ r → r < 100 → Poss X.k (X.A ++ [⟨.start, y, 0, r⟩]) → CStep K Poss C q [] [] (C.set q (some (X.did ⟨.start, y, 0, r⟩)))
  /-- it is over, and its number is free -/
  | exits {X} : C q = some X → X.box = .shut → Poss X.k (X.A ++ [⟨.exit, 0, 0, 0⟩]) → CStep K Poss C q [] [] (C.set q none)
/-- any number of steps, what has been read and what has been written -/
inductive CSteps (K : Nat) (Poss : Nat → List Call → Prop) (C : Crew) : List Nat → List Nat → Crew → Prop
  | nil : CSteps K Poss C [] [] C
  | snoc {I O C1 q i o C2} : CSteps K Poss C I O C1 → CStep K Poss C1 q i o C2 → CSteps K Poss C (I ++ i) (O ++ o) C2
/-- it matters only which calls are possible -/
theorem CStep.imp {K : Nat} {Poss Poss' : Nat → List Call → Prop} (h : ∀ {k A}, Poss k A → Poss' k A) {C C' : Crew} {q : Nat} {i o : List Nat} (g : CStep K Poss C q i o C') : CStep K Poss' C q i o C' := by
  cases g with
  | stay => exact .stay
  | got a b c d => exact .got a b c (h d)
  | put a b c d => exact .put a b c (h d)
  | opens a b c => exact .opens a b fun w l => h (c w l)
  | hears a b c d => exact .hears a b c (h d)
  | sends a b c d e f g => exact .sends a b c d e f (h g)
  | sends_not a b c d e f g => exact .sends_not a b c d e f (h g)
  | starts a b c d e f => exact .starts a b c d e (h f)
  | starts_not a b c d e => exact .starts_not a b c d (h e)
  | exits a b c => exact .exits a b (h c)
theorem CSteps.imp {K : Nat} {Poss Poss' : Nat → List Call → Prop} (h : ∀ {k A}, Poss k A → Poss' k A) {C C' : Crew} {I O : List Nat} (g : CSteps K Poss C I O C') : CSteps K Poss' C I O C' := by
  induction g with
  | nil => exact .nil
  | snoc _ g ih => exact ih.snoc (g.imp h)
/-- the first process, alone, with the first program and the whole image -/
def one (q : Nat) : Crew := fun x => if x = q then some ⟨0, true, [], .shut⟩ else none
/-- **An invariant** of all processes and of what has been read and written -/
theorem CSteps.always {K Poss} {C0 : Crew} {J : List Nat → List Nat → Crew → Prop} (i : J [] [] C0) (k : ∀ I O C q i o C', J I O C → CStep K Poss C q i o C' → J (I ++ i) (O ++ o) C') : ∀ {I O C}, CSteps K Poss C0 I O C → J I O C := fun h => by
  induction h with
  | nil => exact i
  | snoc _ g ih => exact k _ _ _ _ _ _ _ ih g
section
variable {C : Crew} {q x : Nat} {X Y : Option Actor}
theorem set_same : C.set q X q = X := if_pos rfl
theorem set_ne (h : x ≠ q) : C.set q X x = C x := if_neg h
end

/-! ## Part 4. Ways through the library -/
section
variable {rd wr rd' wr' : Word → Bool} {l : List Nat} {P Q : St × Word → Prop} {B : List Call → St × Word → Prop}
/-- a program with its pages may use that of its data and its stack, where its compiled code may, and that for messages -/
theorem rich (H : Able l rd wr B) {v s : View} (R : Rts v (P2 s)) : Rich rd wr v.rd v.wr := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  rw [show v.rd = _ from R.1, show v.wr = _ from R.2.1]
  exact ⟨fun a h => if_pos (H.rd_ a h), fun a h => if_pos (H.wr_ a h), fun a h => ⟨(if_neg (by omega)).trans (if_pos h), (if_neg (by omega)).trans (if_pos h)⟩⟩
/-- the function that was called in the state `z` returns: what `ret` does -/
theorem ret_ways (H : Able l rd wr B) (R : Rich rd wr rd' wr') {k n : Nat} {st z : St} {v : Word} (c : codeL l (W (base + k)) = some (.ret, W (base + n))) (ax : st.g 0 = v) (N : Near st z) (m : may rd 8 (z.g Machine.rsp) = true)
    (go : ∀ s', Returned z s' v → Ways rd' wr' (codeL l) Q (s', backTo z)) : Ways rd' wr' (codeL l) Q (st, W (base + k)) := by
  refine .one c fun _ => ⟨(st.put Machine.rsp (st.g Machine.rsp + 8), backTo z), ?_, go _ ⟨?_, ?_, fun r n => ?_, N.mem⟩⟩
  · dsimp only [exec]
    rw [if_pos (by rw [N.sp]; exact Solo.Hosted.may_more R.r m)]
    unfold backTo; rw [N.sp]
    exact congrArg (fun x => some (_, BitVec.ofNat 64 x)) (Solo.Hosted.rd_near N H.rd_ m)
  · rw [Solo.Hosted.g_put, if_neg (by decide)]; exact ax
  · rw [Solo.Hosted.g_put, if_pos rfl, BitVec.setWidth_eq, N.sp]
  · exact (if_neg (Solo.Hosted.saved_ne n).2.2).trans (N.g r n)
/-- at the system call of the function `f`, which was called in the state `z` -/
def Due (z : St) (y : St × Word) : Fn → Prop
  | .get => y.2 = W (base + 3643) ∧ y.1.g 0 = 8 ∨ y.2 = W (base + 3663) ∧ y.1.g 0 = 10
  | .put => y.2 = W (base + 3672) ∧ y.1.g 0 = 7 ∧ y.1.g 5 = z.g 5
  | .recv => y.2 = W (base + 3700) ∧ y.1.g 0 = 2 ∧ y.1.g 5 = W M ∧ y.1.g 4 = 1 ∧ word y.1.mem = none_
  | .send => y.2 = W (base + 3743) ∧ y.1.g 0 = 3 ∧ y.1.g 5 = W (low (z.g 5)) ∧ y.1.g 4 = W M ∧ y.1.g 3 = 1 ∧ word y.1.mem = low (z.g 4)
  | .start => y.2 = W (base + 3769) ∧ y.1.g 0 = 0 ∧ y.1.g 5 = W base ∧ y.1.g 4 = W (base + 4096 * low (z.g 5))
  | .exit => y.2 = W (base + 3777) ∧ y.1.g 0 = 6
  | .take => y.2 = W (base + 3804) ∧ y.1.g 0 = 2 ∧ y.1.g 5 = W M ∧ y.1.g 4 = 1 ∧ word y.1.mem = none_
  | .whom => y.2 = W (base + 3841) ∧ y.1.g 0 = 11
  | .knock => y.2 = W (base + 3851) ∧ y.1.g 0 = 12 ∧ y.1.g 5 = W (low (z.g 5))
  | .hear => y.2 = W (base + 3859) ∧ y.1.g 0 = 13 ∨ y.2 = W (base + 3872) ∧ y.1.g 0 = 10
  | .only => y.2 = W (base + 3883) ∧ y.1.g 0 = 14 ∧ y.1.g 5 = W (low (z.g 5))
  | .wait => y.2 = W (base + 3913) ∧ y.1.g 0 = 2 ∧ y.1.g 5 = W M ∧ y.1.g 4 = 1 ∧ y.1.g 3 = W (low (z.g 5)) ∧ word y.1.mem = none_
/-- **A program at its next system call**, after the calls `A` -/
def AtCall (rd : Word → Bool) (B : List Call → St × Word → Prop) (A : List Call) (y : St × Word) : Prop := ∃ z f, B A (z, W (Fn.adr f)) ∧ may rd 8 (z.g Machine.rsp) = true ∧ Near y.1 z ∧ Due z y f
theorem low_lt (x : Word) : low x < 2 ^ 32 := Nat.mod_lt _ (by decide)
theorem low_put {s : St} {d r : Reg} : (s.put d (s.get 32 r)).g d = W (low (s.g r)) := by
  rw [Solo.Hosted.g_put, if_pos rfl]; exact BitVec.eq_of_toNat_eq (by simp [St.get, low, OneCpu.W])
theorem exec_shl {E : Env} {n : Word} {d : Reg} {k : Nat} {s : St} (h : k < 64) : exec E n (.sh .shl .q d k) s = some ({ s.put d (s.g d <<< k) with fl := E.any }, n) := by
  simp only [exec, Machine.Sh.on, St.get, BitVec.setWidth_eq, Nat.mod_eq_of_lt h]
theorem exec_addi {E : Env} {n c : Word} {d : Reg} {s : St} : exec E n (.bini .add .q d c) s = some ({ s.put d (s.g d + c) with fl := E.any }, n) := by
  simp only [exec, Machine.Bin.on, St.get, BitVec.setWidth_eq]
theorem get_put {n : Nat} {s : St} {d : Reg} {v : BitVec n} : (s.put d v).g d = v.setWidth 64 := if_pos rfl
/-- the address of a page of the image, from its number -/
theorem page_calc {n b : Nat} (h : n < 2 ^ 32) (hb : b < 2 ^ 32) : W n <<< 12 + W b = W (b + 4096 * n) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, OneCpu.W_nat (by omega), OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)]
  omega
/-- **From every state of the compiled code** to the next system call -/
theorem to_call (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {A : List Call} {z : St × Word} (b : B A z) : Ways rd' wr' (codeL l) (AtCall rd B A) z := by
  refine ((H.go b).more R.r R.w).imp fun ⟨s, a⟩ ⟨b, ⟨f, h⟩, m⟩ => ?_
  dsimp only at h; subst h
  have hM : M = 4325376 := rfl
  cases f with
  | get => exact .one (cl D 13 rfl) fun _ => ⟨_, rfl, .here ⟨s, .get, b, m, (Near.refl s).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩
  | put => exact .one (cl D 20 rfl) fun _ => ⟨_, rfl, .here ⟨s, .put, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl, rfl⟩⟩
  | recv =>
    refine .one (cl D 22 rfl) fun _ => ⟨_, rfl, .one (cl D 23 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
    refine Piped.Ways.store (a := M) (cl D 24 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cl D 25 rfl) fun _ => ⟨_, rfl, .one (cl D 26 rfl) fun _ => ⟨_, rfl, .here ⟨s, .recv, b, m, ?_, rfl, rfl, rfl, rfl, ?_⟩⟩⟩
    · exact ((((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide) |>.other (mail_off (.inl rfl))).set 4 _ (by decide)).set 0 _ (by decide)
    · exact (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans rfl
  | send =>
    refine .one (cl D 33 rfl) fun _ => ⟨_, rfl, .one (cl D 34 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
    refine Piped.Ways.store (a := M) (cl D 35 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cl D 36 rfl) fun _ => ⟨_, rfl, .one (cl D 37 rfl) fun _ => ⟨_, rfl, .one (cl D 38 rfl) fun _ => ⟨_, rfl, .here ⟨s, .send, b, m, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩⟩⟩⟩
    · exact (((((Near.refl s).set 0 _ (by decide)).set 4 _ (by decide) |>.other (mail_off (.inl rfl))).set 5 _ (by decide)).set 3 _ (by decide)).set 0 _ (by decide)
    · exact low_put (d := 5)
    · refine (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans ?_
      have e := congrArg BitVec.toNat (low_put (s := s) (d := 0) (r := 4))
      exact e.trans (OneCpu.W_nat (by have := low_lt (s.g 4); omega))
  | start =>
    have lt := low_lt (s.g 5)
    have e := low_put (s := s) (d := 4) (r := 5)
    have N4 := (Near.refl s).set 4 (s.get 32 5) (by decide)
    refine .one (cl D 40 rfl) fun _ => ⟨_, rfl, ?_⟩
    dsimp only [Machine.Width.bits]
    generalize s.put 4 (s.get 32 5) = s1 at e N4
    refine .one (cl D 41 rfl) fun _ => ⟨_, exec_shl (by decide), .one (cl D 42 rfl) fun _ => ⟨_, exec_addi, ?_⟩⟩
    refine .one (cl D 43 rfl) fun _ => ⟨_, rfl, .one (cl D 44 rfl) fun _ => ⟨_, rfl, .here ⟨s, .start, b, m, ?_, rfl, rfl, rfl, ?_⟩⟩⟩
    · exact (((((N4.set 4 _ (by decide)).fl _).set 4 _ (by decide)).fl _).set 5 _ (by decide)).set 0 _ (by decide)
    · dsimp only
      rw [Solo.Hosted.g_put, if_neg (by decide), Solo.Hosted.g_put, if_neg (by decide)]
      dsimp only
      rw [get_put, get_put, e, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact page_calc lt (by decide)
  | exit => exact .one (cl D 46 rfl) fun _ => ⟨_, rfl, .here ⟨s, .exit, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl⟩⟩
  | take =>
    refine .one (cl D 47 rfl) fun _ => ⟨_, rfl, .one (cl D 48 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
    refine Piped.Ways.store (a := M) (cl D 49 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cl D 50 rfl) fun _ => ⟨_, rfl, .one (cl D 51 rfl) fun _ => ⟨_, rfl, .here ⟨s, .take, b, m, ?_, rfl, rfl, rfl, rfl, ?_⟩⟩⟩
    · exact ((((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide) |>.other (mail_off (.inl rfl))).set 4 _ (by decide)).set 0 _ (by decide)
    · exact (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans rfl
  | whom => exact .one (cl D 60 rfl) fun _ => ⟨_, rfl, .here ⟨s, .whom, b, m, (Near.refl s).set 0 _ (by decide), rfl, rfl⟩⟩
  | knock => exact .one (cl D 62 rfl) fun _ => ⟨_, rfl, .one (cl D 63 rfl) fun _ => ⟨_, rfl, .here ⟨s, .knock, b, m, ((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide), rfl, rfl, low_put (d := 5)⟩⟩⟩
  | hear => exact .one (cl D 65 rfl) fun _ => ⟨_, rfl, .here ⟨s, .hear, b, m, (Near.refl s).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩
  | only => exact .one (cl D 71 rfl) fun _ => ⟨_, rfl, .one (cl D 72 rfl) fun _ => ⟨_, rfl, .here ⟨s, .only, b, m, ((Near.refl s).set 5 _ (by decide)).set 0 _ (by decide), rfl, rfl, low_put (d := 5)⟩⟩⟩
  | wait =>
    refine .one (cl D 74 rfl) fun _ => ⟨_, rfl, .one (cl D 75 rfl) fun _ => ⟨_, rfl, .one (cl D 76 rfl) fun _ => ⟨_, rfl, ?_⟩⟩⟩
    refine Piped.Ways.store (a := M) (cl D 77 rfl) rfl (R.may_ (by decide)).2 ?_
    refine .one (cl D 78 rfl) fun _ => ⟨_, rfl, .one (cl D 79 rfl) fun _ => ⟨_, rfl, .here ⟨s, .wait, b, m, ?_, rfl, rfl, rfl, rfl, low_put (d := 3), ?_⟩⟩⟩
    · exact (((((Near.refl s).set 3 _ (by decide)).set 5 _ (by decide)).set 0 _ (by decide) |>.other (mail_off (.inl rfl))).set 4 _ (by decide)).set 0 _ (by decide)
    · exact (OneCpu.wd_same (by decide) (BitVec.isLt _)).trans rfl
/-- after the call `c`, when the function has returned -/
theorem back_on (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {k n : Nat} {st z : St} {A : List Call} (f : Fn) {r : Nat} (c : codeL l (W (base + k)) = some (.ret, W (base + n))) (b : B A (z, W f.adr)) (ax : st.g 0 = W r) (N : Near st z) (m : may rd 8 (z.g Machine.rsp) = true) (ok : f.can r) :
    Ways rd' wr' (codeL l) (AtCall rd B (A ++ [f.call z r])) (st, W (base + k)) :=
  ret_ways H R c ax N m fun _ h => to_call D H R (H.call f b ok h)
section
variable (D : Dressed head tail l) (H : Able l rd wr B) {v : View} (ri : Rich rd wr v.rd v.wr) {A : List Call} {y : St} (m : may rd 8 (y.g Machine.rsp) = true) (N : Near v.st y)
include D H ri m N
/-- a character has come -/
theorem after_get (b : B A (y, W Fn.get.adr)) (ip : v.ip = W (base + 3643)) {x : Word} (l' : x.toNat < 256) : On l (AtCall rd B (A ++ [⟨.get, 0, 0, x.toNat⟩])) { v.back 0 with st := (v.back 0).st.put 5 x } := by
  have x5 : ((v.back 0).st.put 5 x).g 5 = x := BitVec.setWidth_eq x
  have N' : Near ((v.back 0).st.put 5 x) y := (N.set 0 (0 : Word) (by decide)).set 5 x (by decide)
  have fl := Solo.Parrot.flag x
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 14 rfl) fun _ => ⟨_, rfl, .one (cl D 15 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by have := fl.1 (by simpa [St.get, St.put] using f); omega]
  refine .one (cl D 16 rfl) fun _ => ⟨_, rfl, back_on D H ri .get (cl D 17 rfl) b ?_ ((N'.fl _).set 0 _ (by decide)) m l'⟩
  show ((((v.back 0).st.put 5 x).g 5).setWidth 64).setWidth 64 = _
  rw [x5, BitVec.setWidth_eq, BitVec.setWidth_eq, OneCpu.W_to]
/-- a character has been written -/
theorem after_put (b : B A (y, W Fn.put.adr)) (ip : v.ip = W (base + 3672)) : On l (AtCall rd B (A ++ [⟨.put, low (y.g 5), 0, 0⟩])) (v.back 0) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_on D H ri .put (cl D 21 rfl) b rfl (N.set 0 (0 : Word) (by decide)) m rfl
/-- the kernel has answered to a message -/
theorem after_send (b : B A (y, W Fn.send.adr)) (ip : v.ip = W (base + 3743)) {a : Word} (l' : a.toNat < 100) : On l (AtCall rd B (A ++ [⟨.send, low (y.g 5), low (y.g 4), a.toNat⟩])) (v.back a) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_on D H ri .send (cl D 39 rfl) b ((back0 a).trans (OneCpu.W_to a).symm) (N.set 0 a (by decide)) m l'
/-- ... or to the question for a new process -/
theorem after_start (b : B A (y, W Fn.start.adr)) (ip : v.ip = W (base + 3769)) {n : Nat} (l' : n < 100) : On l (AtCall rd B (A ++ [⟨.start, low (y.g 5), 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_on D H ri .start (cl D 45 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
/-- the kernel has said who has sent the last message -/
theorem after_whom (b : B A (y, W Fn.whom.adr)) (ip : v.ip = W (base + 3841)) {n : Nat} (l' : n < 17) : On l (AtCall rd B (A ++ [⟨.whom, 0, 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_on D H ri .whom (cl D 61 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
/-- the kernel has answered to a knock -/
theorem after_knock (b : B A (y, W Fn.knock.adr)) (ip : v.ip = W (base + 3851)) {n : Nat} (l' : n = 0 ∨ n = 4) : On l (AtCall rd B (A ++ [⟨.knock, low (y.g 5), 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_on D H ri .knock (cl D 64 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
/-- the kernel has answered to what the program has said about its window -/
theorem after_only (b : B A (y, W Fn.only.adr)) (ip : v.ip = W (base + 3883)) {n : Nat} (l' : n = 0 ∨ n = 4) : On l (AtCall rd B (A ++ [⟨.only, low (y.g 5), 0, n⟩])) (v.back (W n)) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact back_on D H ri .only (cl D 73 rfl) b (back0 _) (N.set 0 (W n) (by decide)) m l'
/-- somebody has knocked -/
theorem after_hear (b : B A (y, W Fn.hear.adr)) (ip : v.ip = W (base + 3859)) {n : Nat} (n0 : n ≠ 0) (l' : n < 2 ^ 16) : On l (AtCall rd B (A ++ [⟨.hear, 0, 0, n⟩])) (v.back (W n)) := by
  have N' : Near (v.back (W n)).st y := N.set 0 (W n) (by decide)
  have k0 : (v.back (W n)).st.g 0 = W n := back0 _
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 66 rfl) fun _ => ⟨_, rfl, .one (cl D 67 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by
    have f := (test0 ((v.back (W n)).st.g 0)).1.1 (by simpa [St.get] using f)
    have := congrArg BitVec.toNat (k0.symm.trans f)
    rw [OneCpu.W_nat (by omega)] at this
    exact n0 this]
  exact back_on D H ri .hear (cl D 68 rfl) b k0 (N'.fl _) m l'
/-- nobody has: it goes to sleep, and asks again -/
theorem after_doze (b : B A (y, W Fn.hear.adr)) (ip : v.ip = W (base + 3859)) : On l (AtCall rd B A) (v.back (W 0)) := by
  have N' : Near (v.back (W 0)).st y := N.set 0 (W 0) (by decide)
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 66 rfl) fun _ => ⟨_, rfl, .one (cl D 67 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_pos (by simpa [St.get] using (test0 ((v.back (W 0)).st.g 0)).1.2 (back0 _))]
  exact .one (cl D 69 rfl) fun _ => ⟨_, rfl, .here ⟨y, .hear, b, m, (N'.fl _).set 0 _ (by decide), .inr ⟨rfl, rfl⟩⟩⟩
omit H ri in
/-- it has slept, and asks again -/
theorem after_nap (b : B A (y, W Fn.hear.adr)) (ip : v.ip = W (base + 3872)) (a : Word) : On l (AtCall rd B A) (v.back a) := by
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  exact .one (cl D 70 rfl) fun _ => ⟨_, rfl, .one (cl D 65 rfl) fun _ => ⟨_, rfl, .here ⟨y, .hear, b, m, (N.set 0 a (by decide)).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩⟩
/-- a message has come, and the program has looked at its word -/
theorem after_recv (b : B A (y, W Fn.recv.adr)) {n : Nat} (wo : word v.st.mem = n) (lt : n < 2 ^ 32) : On l (AtCall rd B (A ++ [⟨.recv, 0, 0, n⟩])) { v with st := v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M)))), ip := W (base + 3705) } := by
  have k0 : (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))).g 0 = W n := ext_wd wo
  have N' : Near (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))) y := N.set 0 _ (by decide)
  refine .one (cl D 28 rfl) fun _ => ⟨_, rfl, .one (cl D 29 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by
    have f : (((v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))).g 0).setWidth 64 == (W none_).setWidth 64) = true := f
    rw [k0, beq_iff_eq, BitVec.setWidth_eq, BitVec.setWidth_eq] at f
    have := congrArg BitVec.toNat f
    rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by decide)] at this
    have hn : none_ = 18446744073709551615 := rfl
    omega]
  exact back_on D H ri .recv (cl D 30 rfl) b k0 (N'.fl _) m lt
end
/-- the two questions for pages -/
theorem loops (D : Dressed head tail l) : Loop l 3584 M ∧ Loop l 3606 dat :=
  ⟨⟨cl D 1 rfl, cl D 2 rfl, cl D 3 rfl, cl D 4 rfl, cl D 5 rfl, D.has _ _ (by decide +kernel), D.has _ _ (by decide +kernel)⟩, ⟨cl D 6 rfl, cl D 7 rfl, cl D 8 rfl, cl D 9 rfl, cl D 10 rfl, D.has _ _ (by decide +kernel), D.has _ _ (by decide +kernel)⟩⟩
/-- the page for data and stack has come: the stack is empty, and the compiled code begins -/
theorem begins (D : Dressed head tail l) (H : Able l rd wr B) (R : Rich rd wr rd' wr') {s : St} (z : ∀ a : Word, a.toNat / 4096 = dat / 4096 → s.mem a = 0) : Ways rd' wr' (codeL l) (AtCall rd B []) (s, W (base + 3628)) := by
  refine .one (cl D 11 rfl) fun _ => ⟨_, rfl, .one (cl D 12 rfl) fun _ => ⟨_, rfl, to_call D H R (H.init _ ?_ fun j h => z _ ?_)⟩⟩
  · exact (show ((W (top - 8)).setWidth 32).setWidth 64 = W (top - 8) by decide)
  · rw [OneCpu.W_nat (by unfold dat; omega)]; unfold dat; omega
/-- there is a state after these calls -/
theorem has_state {A : List Call} {z : St × Word} (w : Ways rd' wr' (codeL l) (AtCall rd B A) z) : ∃ z, B A z := by
  induction w with
  | here h => obtain ⟨_, _, b, _⟩ := h; exact ⟨_, b⟩
  | step a _ ih => obtain ⟨y, a⟩ := a; exact ih y a
end

/-! ## Part 5. What is true of a process, always -/
section
variable {K : Nat} {p : Nat → Prog} {S0 : View}
/-- where a process begins: the rights that it has then -/
def org (S0 : View) (X : Actor) : View := if X.whole then S0 else nb S0
/-- the programs that it has in its memory, for itself and for others -/
def Codes (K : Nat) (p : Nat → Prog) (X : Actor) (v : View) : Prop := ∀ y j, shelf K X y = some j → Code v (base + 4096 * y) (p j).l
/-- its window: open, and its word says that nothing has come; or closed, and its word is the message -/
def Mail (T : Task) : Box → Prop
  | .shut => False
  | .open_ => T.len = 1 ∧ T.at_ = M ∧ word T.v.st.mem = none_
  | .full w => T.len = 0 ∧ word T.v.st.mem = w ∧ w < 2 ^ 32
/-- the six places where it is while it waits -/
def Place (v : View) : Prop := v.ip = W (base + 3702) ∨ v.ip = W (base + 3705) ∧ v.st.g 0 = W none_ ∨ v.ip = W (base + 3709) ∧ Machine.Cond.e.holds v.st.fl = true ∨ v.ip = W (base + 3712) ∨ v.ip = W (base + 3717) ∧ v.st.g 0 = 10 ∨ v.ip = W (base + 3719)
/-- **A process and its calls**: it is on its way to the questions for its two pages; or it runs, and is on its way to its next call; or it waits for a message -/
inductive Life (p : Nat → Prog) (S0 : View) (T : Task) (X : Actor) : Prop
  | mail : T.len = 0 → X.A = [] → X.box = .shut → Rts T.v (org S0 X) → On (p X.k).l (AskP 3584 M fun _ => True) T.v → Life p S0 T X
  | data : T.len = 0 → X.A = [] → X.box = .shut → Rts T.v (P1 (org S0 X)) → On (p X.k).l (AskP 3606 dat fun _ => True) T.v → Life p S0 T X
  | run : T.len = 0 → X.box = .shut → Rts T.v (P2 (org S0 X)) → On (p X.k).l (AtCall (p X.k).rd (p X.k).B X.A) T.v → Life p S0 T X
  | waits {z} : Rts T.v (P2 (org S0 X)) → (p X.k).B X.A (z, W Fn.recv.adr) → may (p X.k).rd 8 (z.g Machine.rsp) = true → Near T.v.st z → T.v.st.g 5 = W M → Place T.v → Mail T X.box → Life p S0 T X
structure Good (K : Nat) (p : Nat → Prog) (S0 : View) (T : Task) (X : Actor) : Prop where
  k : X.k < K
  /-- everybody may use its window: these programs never ask for anything else (service 14) -/
  all : T.only = 16
  own : shelf K X 0 = some X.k
  codes : Codes K p X T.v
  life : Life p S0 T X
/-- **All processes are the ones that the calls say** -/
def Matches (K : Nat) (p : Nat → Prog) (S0 : View) (N : Net) (C : Crew) : Prop := ∀ x, (N x = none ∧ C x = none) ∨ ∃ T X, N x = some T ∧ C x = some X ∧ Good K p S0 T X
abbrev Poss (p : Nat → Prog) (k : Nat) (A : List Call) : Prop := ∃ z, (p k).B A z
section
variable {N : Net} {C : Crew} {q : Nat} {T : Task} {X : Actor}
theorem Matches.put (h : Matches K p S0 N C) (g : Good K p S0 T X) : Matches K p S0 (N.put q (some T)) (C.set q (some X)) := fun x => by
  by_cases e : x = q
  · subst e; exact .inr ⟨T, X, put_same, set_same, g⟩
  · rw [put_ne e, set_ne e]; exact h x
theorem Matches.gone (h : Matches K p S0 N C) : Matches K p S0 (N.put q none) (C.set q none) := fun x => by
  by_cases e : x = q
  · subst e; exact .inl ⟨put_same, set_same⟩
  · rw [put_ne e, set_ne e]; exact h x
theorem Matches.stay (h : Matches K p S0 N C) (c : C q = some X) (g : Good K p S0 T X) : Matches K p S0 (N.put q (some T)) C := by
  have := h.put (q := q) g
  rwa [show C.set q (some X) = C from funext fun x => by unfold Crew.set; split; (rename_i e; rw [e, c]); rfl] at this
theorem Matches.at (h : Matches K p S0 N C) (t : N q = some T) : ∃ X, C q = some X ∧ Good K p S0 T X := by
  rcases h q with ⟨a, _⟩ | ⟨T', X, a, b, g⟩
  · rw [a] at t; cases t
  · cases a.symm.trans t; exact ⟨X, b, g⟩
end
/-- **One instruction** of a process that is on its way to `Q`, or it is there -/
theorem way_op {N N' : Net} {q : Nat} {T : Task} {e : List Io} {l : List Nat} {Q : St × Word → Prop} (t : N q = some T) (C : Code T.v base l) (w : On l Q T.v) (g : Step N q e N') :
    Q (T.v.st, T.v.ip) ∨ e = [] ∧ ∃ st ip, N' = N.put q (some { T with v := { T.v with st := st, ip := ip } }) ∧ (∀ a, T.v.wr a = false → st.mem a = T.v.st.mem a) ∧ On l Q { T.v with st := st, ip := ip } := by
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
      refine .inr ⟨rfl, st, ip, rfl, fun a h => Classical.byContradiction fun ne => ?_, k _ (.go c x)⟩
      cases h.symm.trans (Solo.exec_where x ne)
/-- **Nobody may write where the programs are** -/
theorem shelf_ro (ro : ∀ a, S0.wr a = false) {X : Actor} {v : View} (R : Rts v (org S0 X) ∨ Rts v (P1 (org S0 X)) ∨ Rts v (P2 (org S0 X))) {a : Word} (h : a.toNat / 4096 < 1040) : v.wr a = false := by
  have hd : dat / 4096 = 1040 := rfl
  have hM : M / 4096 = 1056 := rfl
  have o : ∀ a, (org S0 X).wr a = false := fun a => by unfold org; split; exact ro a; rfl
  rcases R with ⟨_, R, _⟩ | ⟨_, R, _⟩ | ⟨_, R, _⟩ <;> rw [R]
  · exact o _
  · exact (if_neg (by omega)).trans (o _)
  · exact (if_neg (by omega)).trans ((if_neg (by omega)).trans (o _))
theorem shelf_lt (le : K ≤ 16) {X : Actor} {y j : Nat} (h : shelf K X y = some j) : y < 16 := by
  unfold shelf at h; split at h
  · split at h
    · omega
    · cases h
  · split at h
    · omega
    · cases h
/-- the programs stay where they are, if the bytes below the page for data do -/
theorem Codes.keep (Y : Ready K p) {X : Actor} (k : ∀ y j, shelf K X y = some j → j < K) {v v' : View} (C : Codes K p X v) (h : ∀ a : Word, a.toNat / 4096 < 1040 → v'.ex a = v.ex a ∧ v'.st.mem a = v.st.mem a) : Codes K p X v' := fun y j s i x e => by
  have hb : base = 4194304 := rfl
  have y16 := shelf_lt Y.le s
  have l := (Y.dressed (k y j s)).len
  have lt := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨a, b⟩ := h (W (base + 4096 * y + i)) (by rw [OneCpu.W_nat (by omega)]; omega)
  rw [a, b]; exact C y j s i x e
theorem shelf_k {X : Actor} (h : X.k < K) {y j : Nat} (s : shelf K X y = some j) : j < K := by
  unfold shelf at s; split at s
  · split at s <;> cases s; assumption
  · split at s <;> cases s; exact h
/-! ### System calls that `Many.lean` has no lemma for, or a weaker one -/
section
variable {N N' : Net} {q : Nat} {T : Task} {e : List Io}
/-- closes the cases in which rax has another number -/
local macro "other_ " t:ident c:ident r:ident : tactic => `(tactic| (first
  | (cases Option.some.inj ($t |>.symm.trans ‹N q = some _›); first
      | exact absurd (($r).symm.trans ‹_›) (by decide)
      | (exfalso; have h := ‹16 < arg _ 0›; unfold arg at h; rw [$r:ident] at h; revert h; decide)
      | (rename_i h _; exact absurd (View.calls_next $c) (by rw [h]; nofun))
      | (rename_i h; exact absurd (View.calls_next $c) (by rw [h]; nofun)))))
/-- 6: it is over -/
theorem _root_.Many.Step.call6 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 6) : e = [] ∧ N' = N.put q none := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | quits => exact ⟨rfl, rfl⟩
  | _ => other_ t c r
/-- 3, a message of one word, from the page for messages to that of the process `d`: it arrives exactly if that one has its window open -/
theorem _root_.Many.Step.word {d : Nat} (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 3) (z : T.len = 0) (a5 : arg T.v 5 = d) (a4 : arg T.v 4 = M) (a3 : arg T.v 3 = 1) (rd : ∀ i, i < 8 → T.v.rd (W (M + i)) = true)
    (al : ∀ R, N d = some R → R.only = 16) (to : ∀ R, N d = some R → R.len = 0 ∨ R.len = 1 ∧ R.at_ = M ∧ ∀ i, i < 8 → R.v.wr (W (M + i)) = true) :
    e = [] ∧ ((∃ R, d ≠ q ∧ N d = some R ∧ R.len = 1 ∧ N' = (N.put q (some { T with v := T.v.back 0 })).put d (some ⟨got R.v T.v M M 1, q + 1, 0, R.only⟩)) ∨
      ∃ a : Word, a ≠ 0 ∧ a.toNat < 100 ∧ (d = q ∨ ∀ R, N d = some R → R.len = 0) ∧ N' = N.put q (some { T with v := T.v.back a })) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | @sends T' R j a t' _ _ ne to' _ _ _ b _ _ h =>
    cases t.symm.trans t'
    rw [a5] at ne to' ⊢
    rw [a3] at b h; rw [a4] at h ⊢
    rcases to _ to' with z | ⟨o, m, w⟩
    · omega
    · rw [m] at h ⊢
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ j = 1 := by
        rcases h with h | ⟨_, jl, h⟩
        · exact h
        · obtain rfl : j = 0 := by omega
          rcases h with h | h
          · exact absurd ((rd 0 (by decide)).symm.trans h) (by decide)
          · exact absurd ((w 0 (by decide)).symm.trans h) (by decide)
      exact ⟨rfl, .inl ⟨R, ne, to', o, rfl⟩⟩
  | @sends_not T' a t' _ _ h n l =>
    cases t.symm.trans t'
    refine ⟨rfl, .inr ⟨a, n, l, ?_, rfl⟩⟩
    rw [a5] at h
    refine .inr fun R hR => ?_
    have h := h R hR
    rw [a4, a3] at h
    rcases to R hR with z | ⟨o, _⟩
    · exact z
    · rcases h with h | h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · cases h
      · omega
      · exact absurd h (Task.bars_all (al R hR) q)
  | itself t' _ _ _ _ h => cases t.symm.trans t'; rw [a3] at h; omega
  | _ => other_ t c r
end
/-! ### Every step -/
theorem returns (s : St) (v : Word) : ∃ s', Returned s s' v :=
  ⟨{ s with g := fun r => if r = 0 then v else if r = Machine.rsp then s.g Machine.rsp + 8 else s.g r }, ⟨rfl, rfl, fun r m => by show (if r = 0 then v else if r = Machine.rsp then _ else _) = _; rw [if_neg (Solo.Hosted.saved_ne m).1, if_neg (Solo.Hosted.saved_ne m).2.2], fun _ _ => rfl⟩⟩
theorem Good.code {T : Task} {X : Actor} (G : Good K p S0 T X) : Code T.v base (p X.k).l := G.codes 0 X.k G.own
theorem page_off {v : View} {P : Nat} (h : 1040 ≤ P) {w : Bool} (a : Word) (l : a.toNat / 4096 < 1040) : (v.page P w).ex a = v.ex a ∧ (v.page P w).st.mem a = v.st.mem a := ⟨if_neg (by omega), if_neg (by omega)⟩
/-- it has its page for messages -/
theorem Good.page1 (Y : Ready K p) {T : Task} {X : Actor} (G : Good K p S0 T X) (z : T.len = 0) (a : X.A = []) (b : X.box = .shut) (R : Rts T.v (org S0 X)) (h : AskP 3584 M (fun _ => True) (T.v.st, T.v.ip)) : Good K p S0 ⟨(T.v.back 0).page (M / 4096) true, T.at_, T.len, T.only⟩ X := by
  refine ⟨G.k, G.all, G.own, Codes.keep Y (fun y j => shelf_k G.k) G.codes (page_off (v := T.v.back 0) (by decide)), .data z a b (rts_page (rts_back R)) ?_⟩
  show Ways _ _ _ _ (_, T.v.ip + 2)
  rw [ip2 h.1]
  exact (loops (Y.dressed G.k)).1.out rfl fun fl => (loops (Y.dressed G.k)).2.into (by decide) trivial
/-- ... and that for data and stack, and its compiled code begins -/
theorem Good.page2 (Y : Ready K p) {T : Task} {X : Actor} (G : Good K p S0 T X) (z : T.len = 0) (a : X.A = []) (b : X.box = .shut) (R : Rts T.v (P1 (org S0 X))) (h : AskP 3606 dat (fun _ => True) (T.v.st, T.v.ip)) : Good K p S0 ⟨(T.v.back 0).page (dat / 4096) true, T.at_, T.len, T.only⟩ X := by
  have R' : Rts ((T.v.back 0).page (dat / 4096) true) (P2 (org S0 X)) := rts_page (rts_back R)
  refine ⟨G.k, G.all, G.own, Codes.keep Y (fun y j => shelf_k G.k) G.codes (page_off (v := T.v.back 0) (by decide)), .run z b R' ?_⟩
  show Ways _ _ _ _ (_, T.v.ip + 2)
  rw [ip2 h.1, a]
  exact (loops (Y.dressed G.k)).2.out rfl fun fl => begins (Y.dressed G.k) (Y.able G.k) (rich (Y.able G.k) R') fun a e => if_pos e
/-- **A new process** with a copy of a page that has a program -/
theorem Good.born (Y : Ready K p) {T : Task} {X : Actor} (G : Good K p S0 T X) {y j : Nat} (sj : shelf K X y = some j) : Good K p S0 ⟨newborn T.v base (1024 + y), 0, 0, 16⟩ ⟨j, false, [], .shut⟩ := by
  have hb : base = 4194304 := rfl
  have jK := shelf_k G.k sj
  have Dj := Y.dressed jK
  have cd := G.codes _ _ sj
  have y16 := shelf_lt Y.le sj
  refine ⟨jK, rfl, rfl, fun y' j' s' => ?_, .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ ?_⟩
  · have s' : (if y' = 0 then some j else none) = some j' := s'
    split at s' <;> cases s'
    rename_i y0; subst y0
    intro i x e
    have lt : i < (p j).l.length := (List.getElem?_eq_some_iff.1 e).1
    have := Dj.len
    have e1 : (W (base + 4096 * 0 + i)).toNat = base + i := by rw [OneCpu.W_nat (by omega)]; omega
    have q1 : (base + i) / 4096 = base / 4096 := by omega
    show decide ((W (base + 4096 * 0 + i)).toNat / 4096 = base / 4096) = true ∧ (if (W (base + 4096 * 0 + i)).toNat / 4096 = base / 4096 then T.v.st.mem (W ((1024 + y) * 4096 + (W (base + 4096 * 0 + i)).toNat % 4096)) else 0 : BitVec 8).toNat = x
    rw [e1, if_pos q1, decide_eq_true q1, show (1024 + y) * 4096 + (base + i) % 4096 = base + 4096 * y + i by omega]
    exact ⟨rfl, (cd i x e).2⟩
  · exact .one (cl Dj 0 rfl) fun _ => ⟨_, rfl, (loops Dj).1.into (by decide) trivial⟩
/-- the window of a process is closed, or has one word in its page for messages, where it may write -/
theorem Good.win (Y : Ready K p) {T : Task} {X : Actor} (G : Good K p S0 T X) : T.len = 0 ∧ X.box ≠ .open_ ∨ X.box = .open_ ∧ T.len = 1 ∧ T.at_ = M ∧ ∀ i, i < 8 → T.v.wr (W (M + i)) = true := by
  have hM : M = 4325376 := rfl
  cases G.life with
  | mail z _ b => exact .inl ⟨z, by rw [b]; nofun⟩
  | data z _ b => exact .inl ⟨z, by rw [b]; nofun⟩
  | run z b => exact .inl ⟨z, by rw [b]; nofun⟩
  | waits R _ _ _ _ _ w =>
    generalize X.box = b at w
    cases b with
    | shut => exact w.elim
    | open_ => exact .inr ⟨rfl, w.1, w.2.1, fun i l => ((rich (Y.able G.k) R).m _ (by rw [OneCpu.W_nat (by omega)]; omega)).2⟩
    | full _ => exact .inl ⟨w.1, nofun⟩
/-- **A message comes in** -/
theorem Good.mailed {s : Nat} (Y : Ready K p) {T : Task} {X : Actor} (G : Good K p S0 T X) (o : X.box = .open_) {v : View} (lt : word v.st.mem < 2 ^ 32) : Good K p S0 ⟨got T.v v M M 1, s + 1, 0, T.only⟩ { X with box := .full (word v.st.mem) } := by
  have hM : M = 4325376 := rfl
  have hd : dat / 4096 = 1040 := rfl
  refine ⟨G.k, G.all, G.own, Codes.keep Y (fun y j => shelf_k G.k) G.codes fun a l => ⟨rfl, if_neg (by omega)⟩, ?_⟩
  cases G.life with
  | mail _ _ b => rw [o] at b; cases b
  | data _ _ b => rw [o] at b; cases b
  | run _ b => rw [o] at b; cases b
  | waits R b m N g5 pl w => exact .waits R b m (N.other fun x e => if_neg (by omega)) g5 pl ⟨rfl, word_got, lt⟩
section
variable {N N' : Net} {C : Crew} {q : Nat} {e : List Io} (Y : Ready K p) (ro : ∀ a, S0.wr a = false) (m : Matches K p S0 N C)
include Y ro m
/-- **Every step of the machine with processes is one of the machine of calls** -/
theorem Matches.step (g : Step N q e N') : ∃ C', CStep K (Poss p) C q (read e) (written e) C' ∧ Matches K p S0 N' C' := by
  obtain ⟨T, t⟩ := g.there
  obtain ⟨X, c, G⟩ := m.at t
  have D := Y.dressed G.k
  have H := Y.able G.k
  have C0 := G.code
  have hM : M = 4325376 := rfl
  have hd : dat = 4259840 := rfl
  have hb : base = 4194304 := rfl
  have kk : ∀ y j, shelf K X y = some j → j < K := fun y j => shelf_k G.k
  -- nothing that can be seen
  have quiet : ∀ {T' : Task}, Good K p S0 T' X → ∃ C', CStep K (Poss p) C q [] [] C' ∧ Matches K p S0 (N.put q (some T')) C' := fun G' => ⟨C, .stay, m.stay c G'⟩
  -- an instruction on the way
  have op_ : ∀ {st : St} {ip : Word}, (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → (∀ a, T.v.wr a = false → st.mem a = T.v.st.mem a) → Codes K p X { T.v with st := st, ip := ip } :=
    fun R k => Codes.keep Y kk G.codes fun a l => ⟨rfl, k a (shelf_ro ro R l)⟩
  cases G.life with
  | mail z a b R w =>
    rcases way_op t C0 w g with h | ⟨rfl, st, ip, rfl, k, w'⟩
    · obtain ⟨rfl, ⟨_, rfl⟩ | ⟨v, a0, rfl⟩⟩ := g.call1 t (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) h.2.1
      · rw [page_is h (by decide)]
        exact quiet (G.page1 Y z a b R h)
      · refine quiet (T' := ⟨T.v.back v, _, _, _⟩) ⟨G.k, G.all, G.own, G.codes, .mail z a b (rts_back R) ?_⟩
        show Ways _ _ _ _ (_, T.v.ip + 2)
        rw [ip2 h.1]
        exact (loops D).1.again (by decide) trivial (by rw [show (T.v.back v).st.g 0 = v from BitVec.setWidth_eq v]; exact a0)
    · exact quiet ⟨G.k, G.all, G.own, op_ (.inl R) k, .mail z a b R w'⟩
  | data z a b R w =>
    rcases way_op t C0 w g with h | ⟨rfl, st, ip, rfl, k, w'⟩
    · obtain ⟨rfl, ⟨_, rfl⟩ | ⟨v, a0, rfl⟩⟩ := g.call1 t (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) h.2.1
      · rw [page_is h (by decide)]
        exact quiet (G.page2 Y z a b R h)
      · refine quiet (T' := ⟨T.v.back v, _, _, _⟩) ⟨G.k, G.all, G.own, G.codes, .data z a b (rts_back R) ?_⟩
        show Ways _ _ _ _ (_, T.v.ip + 2)
        rw [ip2 h.1]
        exact (loops D).2.again (by decide) trivial (by rw [show (T.v.back v).st.g 0 = v from BitVec.setWidth_eq v]; exact a0)
    · exact quiet ⟨G.k, G.all, G.own, op_ (.inr (.inl R)) k, .data z a b R w'⟩
  | run z b R w =>
    have ri := rich H R
    rcases way_op t C0 w g with ⟨y, f, B, r8, Nr, h⟩ | ⟨rfl, st, ip, rfl, k, w'⟩
    · -- a call has been made
      have did : ∀ {v : View} {n at_ : Nat} {c : Call}, n = 0 → Rts v (P2 (org S0 X)) → Codes K p X v → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [c])) v → Good K p S0 ⟨v, at_, n, T.only⟩ (X.did c) := fun z R C w => ⟨G.k, G.all, G.own, C, .run z rfl R w⟩
      cases f with
      | get =>
        rcases h with ⟨ip, g0⟩ | ⟨ip, g0⟩ <;> dsimp only at Nr ip g0
        · obtain ⟨x, rfl, rfl⟩ := g.call8 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
          have x5 : ((T.v.back 0).st.put 5 x).g 5 = x := BitVec.setWidth_eq x
          have N' : Near ((T.v.back 0).st.put 5 x) y := (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)).set 5 x (by decide)
          have fl := Solo.Parrot.flag x
          by_cases l : x.toNat < 256
          · have w' := after_get D H ri r8 Nr B ip l
            rw [show read [.inp x.toNat] = [x.toNat] from List.filterMap_cons_some (if_pos l)]
            exact ⟨_, .got c b l (has_state w'), m.put (did z R G.codes w')⟩
          · rw [show read [.inp x.toNat] = [] from List.filterMap_cons_none (if_neg l)]
            refine quiet (T' := ⟨{ T.v.back 0 with st := (T.v.back 0).st.put 5 x }, _, _, _⟩) ⟨G.k, G.all, G.own, G.codes, .run z b R ?_⟩
            show Ways _ _ _ _ (_, T.v.ip + 2)
            rw [ip2 ip]
            refine .one (cl D 14 rfl) fun _ => ⟨_, rfl, .one (cl D 15 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
            dsimp only
            rw [if_pos (by have := fl.2 (by omega); simpa [St.get, St.put] using this)]
            exact .one (cl D 18 rfl) fun _ => ⟨_, rfl, .here ⟨y, .get, B, r8, (N'.fl _).set 0 _ (by decide), .inr ⟨rfl, rfl⟩⟩⟩
        · obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
          refine quiet (T' := ⟨T.v.back a, _, _, _⟩) ⟨G.k, G.all, G.own, G.codes, .run z b R ?_⟩
          show Ways _ _ _ _ (_, T.v.ip + 2)
          rw [ip2 ip]
          exact .one (cl D 19 rfl) fun _ => ⟨_, rfl, .one (cl D 13 rfl) fun _ => ⟨_, rfl, .here ⟨y, .get, B, r8, (Solo.Hosted.Near.set Nr 0 a (by decide)).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩⟩
      | put =>
        obtain ⟨ip, g0, g5⟩ := h
        dsimp only at Nr ip g0 g5
        obtain ⟨rfl, rfl⟩ := g.call7 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        have w' := after_put D H ri r8 Nr B ip
        have : CStep K (Poss p) C q [] [low (y.g 5) % 256] _ := .put c b (low_lt (y.g 5)) (has_state w')
        rw [show low (y.g 5) % 256 = (T.v.st.g 5).toNat % 256 by rw [g5]; unfold low; omega] at this
        exact ⟨_, this, m.put (did z R G.codes w')⟩
      | recv =>
        obtain ⟨ip, g0, g5, g4, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 wo
        have a5 : arg T.v 5 = M := arg_W g5 (by decide)
        have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
        obtain ⟨rfl, rfl⟩ := g.call2 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
        rw [a5, a4]
        exact ⟨_, .opens c b fun w l => (let ⟨_, r'⟩ := returns y (W w); ⟨_, H.call .recv B l r'⟩), m.put (T := ⟨T.v.back 0, M, 1, T.only⟩) ⟨G.k, G.all, G.own, G.codes, .waits R B r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 (.inl (ip2 ip)) ⟨rfl, rfl, wo⟩⟩⟩
      | send =>
        obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 g3 wo
        have l5 := low_lt (y.g 5)
        have l4 := low_lt (y.g 4)
        have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
        have a4 : arg T.v 4 = M := arg_W g4 (by decide)
        have a3 : arg T.v 3 = 1 := by unfold arg; rw [g3]; rfl
        have w' : ∀ a : Word, a.toNat < 100 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.send, low (y.g 5), low (y.g 4), a.toNat⟩])) (T.v.back a) := fun a l => after_send D H ri r8 Nr B ip l
        obtain ⟨rfl, ⟨Rr, ne, to, o, rfl⟩ | ⟨a, a0, l, no, rfl⟩⟩ := g.word t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 z a5 a4 a3 (fun i l => (ri.m _ (by rw [OneCpu.W_nat (by omega)]; omega)).1) (fun _ to => let ⟨_, _, G2⟩ := m.at to; G2.all) fun Rr to => by
            obtain ⟨Z, _, G2⟩ := m.at to
            rcases G2.win Y with ⟨z, _⟩ | ⟨_, h⟩
            · exact .inl z
            · exact .inr h
        · obtain ⟨Z, c2, G2⟩ := m.at to
          have bo : Z.box = .open_ := by
            rcases G2.win Y with ⟨z, _⟩ | ⟨h, _⟩
            · omega
            · exact h
          have G3 := G2.mailed (s := q) Y bo (v := T.v) (by rw [wo]; exact l4)
          rw [wo] at G3
          exact ⟨_, .sends c b ne c2 bo l4 (has_state (w' 0 (by decide))), (m.put (q := q) (T := ⟨T.v.back 0, T.at_, T.len, T.only⟩) (did z R G.codes (w' 0 (by decide)))).put G3⟩
        · refine ⟨_, .sends_not c b ?_ l4 (fun h => a0 (BitVec.eq_of_toNat_eq h)) l (has_state (w' a l)), m.put (did z R G.codes (w' a l))⟩
          refine no.imp id fun no Z c2 o => ?_
          rcases m (low (y.g 5)) with ⟨_, n⟩ | ⟨T2, Z', t2, c3, G2⟩
          · rw [c2] at n; cases n
          · cases c2.symm.trans c3
            have := no _ t2
            rcases G2.win Y with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact h o
            · omega
      | start =>
        obtain ⟨ip, g0, g5, g4⟩ := h
        dsimp only at Nr ip g0 g5 g4
        have lK := Y.page G.k B
        have K16 := Y.le
        have a5 : arg T.v 5 = base := arg_W g5 (by decide)
        have a4 : arg T.v 4 = base + 4096 * low (y.g 5) := arg_W g4 (by omega)
        have pg : (base + 4096 * low (y.g 5)) / 4096 = 1024 + low (y.g 5) := by omega
        have w' : ∀ n, n < 100 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.start, low (y.g 5), 0, n⟩])) (T.v.back (W n)) := fun n l => after_start D H ri r8 Nr B ip l
        obtain ⟨rfl, ⟨i, i16, no, rd, rfl⟩ | ⟨a, a1, a2, rfl⟩⟩ := g.call0 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        · -- it is a page that it has: so there is a program
          obtain ⟨j, sj⟩ : ∃ j, shelf K X (low (y.g 5)) = some j := by
            by_cases nw : X.whole = true
            · exact ⟨_, by unfold shelf; rw [if_pos nw, if_pos lK]⟩
            · by_cases y0 : low (y.g 5) = 0
              · exact ⟨_, by unfold shelf; rw [if_neg nw, if_pos y0]⟩
              · exfalso
                have := rd (W (base + 4096 * low (y.g 5))) (by rw [a4, OneCpu.W_nat (by omega)])
                rw [show T.v.rd = _ from R.1] at this
                have e : (W (base + 4096 * low (y.g 5))).toNat / 4096 = 1024 + low (y.g 5) := by rw [OneCpu.W_nat (by omega)]; exact pg
                have : (if (W (base + 4096 * low (y.g 5))).toNat / 4096 = dat / 4096 then true else if (W (base + 4096 * low (y.g 5))).toNat / 4096 = M / 4096 then true else (org S0 X).rd (W (base + 4096 * low (y.g 5)))) = true := this
                rw [if_neg (by omega), if_neg (by omega)] at this
                unfold org at this
                rw [if_neg nw] at this
                have := of_decide_eq_true this
                omega
          have cn : C i = none := by
            rcases m i with ⟨_, h⟩ | ⟨_, _, h, _⟩
            · exact h
            · rw [no] at h; cases h
          have NG := G.born Y sj
          rw [← pg, ← a4, ← a5] at NG
          exact ⟨_, .starts c b sj cn i16 (has_state (w' i (by omega))), (m.put (q := q) (T := ⟨T.v.back (W i), T.at_, T.len, T.only⟩) (did z R G.codes (w' i (by omega)))).put NG⟩
        · have := w' a.toNat a2
          rw [OneCpu.W_to] at this
          exact ⟨_, .starts_not c b a1 a2 (has_state this), m.put (did z R G.codes this)⟩
      | exit =>
        obtain ⟨ip, g0⟩ := h
        dsimp only at Nr ip g0
        obtain ⟨rfl, rfl⟩ := g.call6 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        obtain ⟨s', r'⟩ := returns y (W 0)
        exact ⟨_, .exits c b ⟨_, H.call .exit B rfl r'⟩, m.gone⟩
      | take => exact absurd (Y.plain (f := .take) G.k B) (by decide)
      | whom => exact absurd (Y.plain (f := .whom) G.k B) (by decide)
      | knock => exact absurd (Y.plain (f := .knock) G.k B) (by decide)
      | hear => exact absurd (Y.plain (f := .hear) G.k B) (by decide)
      | only => exact absurd (Y.plain (f := .only) G.k B) (by decide)
      | wait => exact absurd (Y.plain (f := .wait) G.k B) (by decide)
    · exact quiet ⟨G.k, G.all, G.own, op_ (.inr (.inr R)) k, .run z b R w'⟩
  | @waits y R B r8 Nr g5 pl w =>
    have ri := rich H R
    -- what follows when there is a message, or none
    have on_ : ∀ {v : View}, Rts v (P2 (org S0 X)) → Codes K p X v → Near v.st y → v.st.g 5 = W M → Place v → v.st.mem = T.v.st.mem → Good K p S0 ⟨v, T.at_, T.len, T.only⟩ X := fun R C N g5 pl e => ⟨G.k, G.all, G.own, C, .waits R B r8 N g5 pl (by
      generalize X.box = b at w ⊢
      cases b with
      | shut => exact w
      | open_ => exact ⟨w.1, w.2.1, e ▸ w.2.2⟩
      | full _ => exact ⟨w.1, e ▸ w.2.1, w.2.2⟩)⟩
    rcases pl with ip | ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, g0⟩ | ip
    · -- it looks at its word
      obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C0 (by rw [ip]; exact cl D 27 rfl))
      have lk : exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + 3705)) (.load .q false 0 ⟨some 5, none, 0⟩) T.v.st = some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W M)))), W (base + 3705)) := by
        show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st)))), W (base + 3705)) else none) = _
        rw [at_reg g5, if_pos (ri.may_ (a := M) (by decide)).1]
      cases lk.symm.trans x'
      cases eb : X.box with
      | shut => rw [eb] at w; exact w.elim
      | open_ =>
        rw [eb] at w
        exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.inr (.inl ⟨rfl, ext_wd w.2.2⟩)) rfl)
      | full n =>
        rw [eb] at w
        obtain ⟨z, wo, lt⟩ := w
        have w' := after_recv D H ri r8 Nr B wo lt
        exact ⟨_, .hears c eb lt (has_state w'), m.put ⟨G.k, G.all, G.own, G.codes, .run z rfl R w'⟩⟩
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C0 (by rw [ip]; exact cl D 28 rfl)); cases x'
      exact quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 (.inr (.inr (.inl ⟨rfl, by
        show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
        rw [g0]; exact beq_self_eq_true _⟩))) rfl)
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C0 (by rw [ip]; exact cl D 29 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.inr (.inr (.inr (.inl (if_pos f))))) rfl)
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C0 (by rw [ip]; exact cl D 31 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) rfl)
    · obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
      exact quiet (on_ (v := T.v.back a) R G.codes (Solo.Hosted.Near.set Nr 0 a (by decide)) g5 (.inr (.inr (.inr (.inr (.inr (ip2 ip)))))) rfl)
    · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.op t (codeL_next C0 (by rw [ip]; exact cl D 32 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.inl rfl) rfl)
end

/-! ## Part 6. What follows -/
/-- where the first process begins: with the `K` programs in the first pages of its image, and it may write nowhere -/
structure Starts (K : Nat) (p : Nat → Prog) (S0 : View) : Prop where
  code : ∀ {k}, k < K → Code S0 (base + 4096 * k) (p k).l
  ip : S0.ip = W base
  ro : ∀ a, S0.wr a = false
section
variable {N : Net} {q : Nat} {es : List Io} (Y : Ready K p) (S : Starts K p S0)
include Y S
/-- at the beginning there is one process, with the first program -/
theorem Ready.begun : Matches K p S0 (alone q S0) (one q) := fun x => by
  by_cases h : x = q
  · subst h
    refine .inr ⟨_, _, if_pos rfl, if_pos rfl, Y.pos, rfl, if_pos Y.pos, fun y j s => ?_, .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ ?_⟩
    · have s : (if y < K then some y else none) = some j := s
      split at s <;> cases s
      rename_i l; exact S.code l
    · unfold On; dsimp only; rw [S.ip]
      exact .one (cl (Y.dressed Y.pos) 0 rfl) fun _ => ⟨_, rfl, (loops (Y.dressed Y.pos)).1.into (by decide) trivial⟩
  · exact .inl ⟨if_neg h, if_neg h⟩
/-- **What any number of compiled programs do together is what the machine of calls says**: for all steps of the machine of `Many.lean` there are steps of that one, in which the same is read and written, and which lead to the same processes -/
theorem Ready.calls (g : Steps (alone q S0) es N) : ∃ C, CSteps K (Poss p) (one q) (read es) (written es) C ∧ Matches K p S0 N C := by
  refine Many.always (I := fun es N => ∃ C, CSteps K (Poss p) (one q) (read es) (written es) C ∧ Matches K p S0 N C) ⟨_, .nil, Y.begun S⟩ (fun es N q e N' ⟨C, s, m⟩ g => ?_) g
  obtain ⟨C', c, m'⟩ := m.step Y S.ro g
  exact ⟨C', by rw [read_app, written_app]; exact s.snoc c, m'⟩
omit S in
theorem Good.known {T : Task} {X : Actor} (G : Good K p S0 T X) : T.v.Known := by
  have D := Y.dressed G.k
  have C := G.code
  have hb : base = 4194304 := rfl
  have c : ∀ {k}, k < 4094 → T.v.ip = W (base + k) → sk head tail k = some 0xcd → sk head tail (k + 1) = some 0x80 → ∃ k, k < 4094 ∧ T.v.ip = W (base + k) ∧ T.v.calls := fun lt ip e0 e1 => ⟨_, lt, ip, D.calls C ip e0 e1⟩
  cases G.life with
  | mail _ _ _ _ w => exact Piped.On.known D.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | data _ _ _ _ w => exact Piped.On.known D.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | run _ _ _ w =>
    refine Piped.On.known D.len C w fun ⟨z, f, _, _, _, h⟩ => ?_
    cases f with
    | get => rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ <;> exact c (by decide) ip (by decide +kernel) (by decide +kernel)
    | hear => rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ <;> exact c (by decide) ip (by decide +kernel) (by decide +kernel)
    | _ => exact c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | waits R _ _ _ g5 pl =>
    have op : ∀ {k n : Nat} {o : Op}, k < 4096 → T.v.ip = W (base + k) → codeL (p X.k).l (W (base + k)) = some (o, W (base + n)) → (∀ any, (exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + n)) o T.v.st).isSome) → T.v.Known := fun lt ip c e =>
      ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inl ⟨_, _, codeL_next C (by rw [ip]; exact c), e⟩⟩
    rcases pl with ip | ⟨ip, _⟩ | ⟨ip, _⟩ | ip | ⟨ip, _⟩ | ip
    · refine op (by decide) ip (cl D 27 rfl) fun any => ?_
      show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some _ else none).isSome = true
      rw [at_reg g5, if_pos ((rich (Y.able G.k) R).may_ (a := M) (by decide)).1]; rfl
    · exact op (by decide) ip (cl D 28 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 29 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 31 rfl) fun _ => rfl
    · obtain ⟨k, lt, ip, cc⟩ := c (by decide) ip (by decide +kernel) (by decide +kernel)
      exact ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inr ⟨cc, by rw [ip2 ip, OneCpu.W_nat (by omega)]; omega⟩⟩
    · exact op (by decide) ip (cl D 32 rfl) fun _ => rfl
/-- **No process ever does anything that is forbidden, or unknown** in `Many.lean` -/
theorem Ready.safe : Safe (alone q S0) := fun _ _ g x T t => by
  obtain ⟨_, _, m⟩ := Y.calls S g
  obtain ⟨_, _, G⟩ := m.at t
  exact G.known Y
end
end

/-! ## Part 7. The image -/
/-- the image `img`, 64-bit words, has the bytes `l k` at the beginning of its page `k`, for the first `K` pages -/
def In (K : Nat) (l : Nat → List Nat) (img : Nat → Nat) : Prop := ∀ k, k < K → ∀ j x, (l k)[j]? = some x → img ((4096 * k + j) / 8) / 256 ^ ((4096 * k + j) % 8) % 256 = x
/-- a word made of eight bytes -/
def word8 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => f a % 256 + 256 * word8 f n (a + 1)
theorem word8_lt (f : Nat → Nat) : ∀ n a, word8 f n a < 256 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, a => by unfold word8; have := word8_lt f n (a + 1); rw [Nat.pow_succ]; omega
theorem word8_at (f : Nat → Nat) : ∀ n a j, j < n → word8 f n a / 256 ^ j % 256 = f (a + j) % 256
  | n + 1, a, 0, _ => by show (f a % 256 + 256 * word8 f n (a + 1)) / 256 ^ 0 % 256 = f a % 256; rw [Nat.pow_zero, Nat.div_one]; omega
  | n + 1, a, j + 1, h => by
    unfold word8
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul, show (f a % 256 + 256 * word8 f n (a + 1)) / 256 = word8 f n (a + 1) by omega, word8_at f n (a + 1) j (by omega), show a + 1 + j = a + (j + 1) by omega]
/-- there are such images, with zeros in all other places -/
theorem there_is {K : Nat} {l : Nat → List Nat} (h : ∀ k, k < K → (l k).length ≤ 4096 ∧ (l k).all (fun x => decide (x < 256)) = true) : ∃ img, In K l img ∧ ∀ i, img i < 2 ^ 64 := by
  refine ⟨fun i => word8 (fun a => (l (a / 4096)).getD (a % 4096) 0) 8 (8 * i), fun k lt j x e => ?_, fun i => word8_lt _ 8 _⟩
  obtain ⟨a, b⟩ := h k lt
  have lj := (List.getElem?_eq_some_iff.1 e).1
  have := of_decide_eq_true (List.all_eq_true.1 b x (List.mem_of_getElem? e))
  dsimp only
  rw [word8_at _ 8 _ _ (by omega), show 8 * ((4096 * k + j) / 8) + (4096 * k + j) % 8 = 4096 * k + j by omega, show (4096 * k + j) / 4096 = k by omega, show (4096 * k + j) % 4096 = j by omega, List.getD_eq_getElem?_getD, e]
  exact Nat.mod_eq_of_lt this
/-- **So the first process begins with them** -/
theorem first_starts {K : Nat} {p : Nat → Prog} (Y : Ready K p) {img : Nat → Nat} (h : In K (fun k => (p k).l) img) : Starts K p (Solo.first img) := by
  have hb : base = 4194304 := rfl
  have s : ∀ i a, i < 65536 → a ≠ .write → Solo.imageAt img (W (base + i)).toNat a = some (img (i / 8)) := fun i a l n => by
    have v : (W (base + i)).toNat = 4194304 + i := OneCpu.W_nat (by omega)
    unfold Solo.imageAt
    rw [v, if_pos ⟨by omega, by omega, n⟩, show ((4194304 + i) / 4096 - 4194304 / 4096) * 512 + (4194304 + i) % 4096 / 8 = i / 8 by omega]
  refine ⟨fun {k} lt j x e => ?_, rfl, fun a => ?_⟩
  · have l := (List.getElem?_eq_some_iff.1 e).1
    have := (Y.dressed lt).len
    have := Y.le
    rw [show base + 4096 * k + j = base + (4096 * k + j) by omega]
    constructor
    · show (Solo.imageAt img _ .exec).isSome = true
      rw [s _ .exec (by omega) nofun]; rfl
    · show (Solo.byteOf (Solo.imageAt img _ .read) (W (base + (4096 * k + j)))).toNat = _
      rw [s _ .read (by omega) nofun]
      unfold Solo.byteOf
      dsimp only
      rw [OneCpu.W_nat (by omega), BitVec.toNat_ofNat, show (base + (4096 * k + j)) % 8 = (4096 * k + j) % 8 by omega]
      exact h k lt j x e
  · show (Solo.imageAt img _ .write).isSome = false
    unfold Solo.imageAt; rw [if_neg (by rintro ⟨_, _, h⟩; exact h rfl)]; rfl
end Many.Library
#print axioms Many.Library.Ready.calls
#print axioms Many.Library.Ready.safe
#print axioms Many.Library.first_starts
