-- SPDX-License-Identifier: Apache-2.0
/-
  Core MIR to Clight: the translation.

  Each local is a C temporary of its own type.  Integers are widened to 64 bits for arithmetic and
  cast back.  Blocks become labelled statements, jumps become gotos.  Checked arithmetic yields two
  temporaries, the value and the overflow flag.

  An enum that is held by value has one temporary for the discriminant and one for each field of each
  variant (its slots).  As an argument it is passed as so many scalars.  As a result, the discriminant
  is returned and the slots are written to a buffer on the caller's stack, whose address is a hidden
  first argument.  A function has such a buffer only if one of its locals needs it.  The translation returns `none` on anything outside
  its subset; nothing is dropped silently.

  Clight itself (syntax and semantics) is CompCert's, as ported in CompCert4Lean.
-/
import Calls
import CompCert4Lean.Cfrontend.ClightDeterm
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt posOfNat posToNat positive Z intOfZ)
open CompCert4Lean.Common.AST (ident cc_default)
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
open CompCert4Lean.Cfrontend.Cop

/-- machine words holding the integer `n` -/
def I (n : Int) : CompCert4Lean.Lib.Integers.int := CompCert4Lean.Lib.Integers.Int.repr (zOfInt n)
def L (n : Int) : CompCert4Lean.Lib.Integers.int64 := CompCert4Lean.Lib.Integers.Int64.repr (zOfInt n)

/-! ## Types -/

/-- types of locals; `ovf t` is the pair (value, overflow flag) that checked arithmetic returns -/
inductive Ty
  | int (t : ITy) | bool | ptr (T : Ty) | ovf (t : ITy) | unit
  | arr (T : Ty) (n : Nat)    -- `[T; n]`, only behind a pointer; `T` may be an array or a structure
  -- structures, only behind a pointer: the list of the field types (written with `struct` below)
  | fnil | fcons (T Ts : Ty)
  -- enums, only by value: type of the discriminant, then the variants, each with its discriminant
  -- and field types (written with `enum` below)
  | enm (t : ITy) (V : Ty) | vnil | vcons (d : Int) (Fs Vs : Ty)
  deriving DecidableEq, Repr
/-- a structure with these field types -/
def struct (Ts : List Ty) : Ty := Ts.foldr .fcons .fnil
/-- an enum with these variants -/
def enum (t : ITy) (V : List (Int × List Ty)) : Ty := .enm t (V.foldr (fun v Vs => .vcons v.1 (struct v.2) Vs) .vnil)
/-- the types of the fields of a variant -/
def flds : Ty → List Ty
  | .fcons T Ts => T :: flds Ts | _ => []
/-- the fields of all variants, one after another; none for other types -/
def slots : Ty → List Ty
  | .enm _ V => slots V | .vcons _ Fs V => flds Fs ++ slots V | _ => []
/-- where the fields of the variant with discriminant `d` start among the slots, and their types -/
def vari : Ty → Int → Nat → Option (Nat × List Ty)
  | .vcons d' Fs V, d, n => if d' = d then some (n, flds Fs) else vari V d (n + (flds Fs).length)
  | _, _, _ => none
/-- bytes that a scalar takes -/
def esz : Ty → Nat
  | .int t => t.bits / 8 | .bool => 1 | _ => 8

def okI (t : ITy) : Bool := t.bits = 8 || t.bits = 16 || t.bits = 32 || t.bits = 64
/-- types that consist of several cells: arrays and structures -/
def comp : Ty → Bool
  | .arr _ _ | .fnil | .fcons _ _ => true | _ => false
def isF : Ty → Bool
  | .fnil | .fcons _ _ => true | _ => false
/-- types that a pointer can point to -/
def okT : Ty → Bool
  | .int t => okI t | .bool => true | .ptr T => okT T | .arr T _ => okT T
  | .fnil => true | .fcons T Ts => okT T && isF Ts && okT Ts
  | _ => false
/-- types that a register or a memory cell can hold -/
def scal : Ty → Bool
  | .int t => okI t | .bool => true | .ptr T => okT T | _ => false
/-- enums that a local can hold: the fields are scalars -/
def okE : Ty → Bool
  | .enm t V => okI t && (slots V).all scal | _ => false
def sgn (b : Bool) : signedness := if b then .Signed else .Unsigned
def cI (t : ITy) : type :=
  if t.bits = 8 then .Tint .I8 (sgn t.sg) noattr
  else if t.bits = 16 then .Tint .I16 (sgn t.sg) noattr
  else if t.bits = 32 then .Tint .I32 (sgn t.sg) noattr
  else .Tlong (sgn t.sg) noattr
def cB : type := .Tint .I8 .Unsigned noattr
def cT : Ty → type
  | .int t => cI t | .bool => cB | .ptr T => .Tpointer (cT T) noattr | .ovf t => cI t | .unit => .Tvoid
  -- a pointer to an array is a pointer to its first element
  | .arr T _ => cT T
  -- a pointer to a structure is a pointer to bytes
  | .fnil | .fcons _ _ => cB
  -- the discriminant
  | .enm t _ => cI t
  | .vnil | .vcons _ _ _ => .Tvoid
def isPtr : Ty → Bool
  | .ptr _ => true | _ => false
def isg : Ty → Bool
  | .int t => t.sg | _ => false
/-- 64-bit integers, signed or not -/
def cL (sg : Bool) : type := .Tlong (sgn sg) noattr
def cC : type := .Tint .I32 .Signed noattr

/-! ## Layout of structures: C's rules, which are also those of Rust's `repr(C)` -/

/-- alignment -/
def al : Ty → Nat
  | .arr T _ => al T | .fnil => 1 | .fcons T Ts => max (al T) (al Ts) | T => esz T
/-- `d` rounded up to a multiple of `a` -/
def rnd (d a : Nat) : Nat := (d + a - 1) / a * a
/-- the end of something of type `T` placed at offset `d` (for fields: from offset `d` on) -/
def en : Ty → Nat → Nat
  | .arr T n, d => d + (if comp T then rnd (en T 0) (al T) else esz T) * n
  | .fnil, d => d
  | .fcons T Ts, d => en Ts (rnd d (al T) + rnd (en T 0) (al T))
  | T, d => d + esz T
def size (T : Ty) : Nat := rnd (en T 0) (al T)
/-- the scalars that `T` consists of, in the order of the Core MIR cells, with their byte offsets -/
def lay : Ty → Nat → List (Nat × Ty)
  | .arr T n, d =>
    if comp T then (List.range n).flatMap fun i => (lay T 0).map fun p => (d + rnd (en T 0) (al T) * i + p.1, p.2)
    else (List.range n).map fun i => (d + esz T * i, T)
  | .fnil, _ => []
  | .fcons T Ts, d => (lay T 0).map (fun p => (rnd d (al T) + p.1, p.2)) ++ lay Ts (rnd d (al T) + rnd (en T 0) (al T))
  | T, d => [(d, T)]
/-- how many (see `lay_len`; computed without the list, because a kernel has more than 100000) -/
def cells : Ty → Nat
  | .arr T n => if comp T then n * cells T else n
  | .fnil => 0 | .fcons T Ts => cells T + cells Ts | _ => 1
theorem lay_len : ∀ (T : Ty) (d : Nat), (lay T d).length = cells T
  | .arr T n, d => by
    unfold lay cells; split
    · rw [List.length_flatMap]; simp [lay_len T, Function.comp_def, List.map_const']
    · simp
  | .fnil, _ => rfl
  | .fcons T Ts, d => by simp [lay, cells, lay_len T, lay_len Ts]
  | .int _, _ => rfl | .bool, _ => rfl | .ptr _, _ => rfl | .ovf _, _ => rfl | .unit, _ => rfl
  | .enm _ _, _ => rfl | .vnil, _ => rfl | .vcons _ _ _, _ => rfl
/-- the byte offset of the field of type `F` at cell `c` of the fields `S`, which start at offset `d` -/
def fieldE : Ty → Ty → Nat → Nat → Option Nat
  | .fcons T Ts, F, c, d =>
    if c = 0 ∧ T = F then some (rnd d (al T))
    else if cells T ≤ c then fieldE Ts F (c - cells T) (rnd d (al T) + rnd (en T 0) (al T))
    else none
  | _, _, _, _ => none

/-! ## Names -/

def pos (n : Nat) : ident := posOfNat (n + 1)
/-- the temporary for local `x`; a second one holds the overflow flag -/
def tid (x : Nat) (flag : Bool) : ident := pos (4 * x + if flag then 1 else 0)
def triN : Nat → Nat | 0 => 0 | n + 1 => triN n + (n + 1)
/-- the temporary for slot `j` of local `x` -/
def sid (x j : Nat) : ident := pos (4 * (triN (x + j) + j) + 2)
/-- the hidden parameter: where the slots of the result go -/
def rid : ident := pos 3
/-- the stack variable for the slots of results; not the name of any function (checked at calls) -/
def bid : ident :=
  let f : positive → positive := fun p => .xO (.xO (.xO (.xO (.xO (.xO (.xO (.xO p)))))))
  f (f (f (f (f .xH))))
def lab (l : Nat) : Clight.label := pos l

/-! ## Operands and right-hand sides -/

abbrev Env := List Ty
def opE (Γ : Env) (T : Ty) : Opnd → Option expr
  | .copy x => if Γ[x]? = some T ∧ scal T then some (.Etempvar (tid x false) (cT T)) else none
  | .fld x b =>
    match Γ[x]? with
    | some (.ovf t) =>
      if okI t ∧ T = (if b then .bool else .int t) then some (.Etempvar (tid x b) (cT T)) else none
    | _ => none
  | .const (.int n) =>
    match T with
    | .int t =>
      if okI t ∧ t.In n then
        some (if t.bits = 64 then .Econst_long (L n) (cI t) else .Econst_int (I n) (cI t))
      else none
    | _ => none
  | .const (.bool b) => if T = .bool then some (.Econst_int (I (if b then 1 else 0)) cB) else none
  | .vfld x d i =>
    match Γ[x]? with
    | some (.enm t V) =>
      match vari V d 0 with
      | some (off, Fs) => if Fs[i]? = some T ∧ okE (.enm t V) ∧ scal T then some (.Etempvar (sid x (off + i)) (cT T)) else none
      | none => none
    | _ => none
  | _ => none
/-- the type of an operand where nothing else determines it -/
def tyO (Γ : Env) : Opnd → Option Ty
  | .copy x => Γ[x]?
  | .fld x b => match Γ[x]? with | some (.ovf t) => some (if b then .bool else .int t) | _ => none
  | .const (.int n) => some (.int (if 0 ≤ n then u64 else i64))
  | .const (.bool _) => some .bool
  | .vfld x d i => match Γ[x]? with | some (.enm _ V) => (vari V d 0).bind fun p => p.2[i]? | _ => none
  | _ => none
/-- widen to 64 bits -/
def wid (T : Ty) (e : expr) : expr := .Ecast e (cL (isg T))
def bin (op : binary_operation) (sg : Bool) (a b : expr) : expr := .Ebinop op a b (cL sg)
def cmp (op : binary_operation) (a b : expr) : expr := .Ebinop op a b cC
def lit (sg : Bool) (n : Int) : expr := .Econst_long (L n) (cL sg)

def arOp : Op → Option binary_operation
  | .add => some .Oadd | .sub => some .Osub | .mul => some .Omul | .div => some .Odiv | .rem => some .Omod
  | .and => some .Oand | .or => some .Oor | .xor => some .Oxor
  | _ => none
def shOp : Op → Option binary_operation
  | .shl => some .Oshl | .shr => some .Oshr | _ => none
def cmOp : Op → Option binary_operation
  | .eq => some .Oeq | .ne => some .One | .lt => some .Olt | .le => some .Ole | .gt => some .Ogt
  | .ge => some .Oge | _ => none
/-- Boolean operators, on 0/1 -/
def bbE (op : Op) (a b : expr) : Option expr :=
  match op with
  | .and => some (cmp .Oeq (bin .Oadd false a b) (lit false 2))
  | .or => some (cmp .One (bin .Oadd false a b) (lit false 0))
  | .xor => some (cmp .One a b)
  | .eq => some (cmp .Oeq a b)
  | .ne => some (cmp .One a b)
  | _ => none

/-- a shift amount, of any integer type, reduced modulo the size of `t` as in MIR -/
def amtE (Γ : Env) (t : ITy) (b : Opnd) : Option expr :=
  match tyO Γ b with
  | some (.int t2) => (opE Γ (.int t2) b).map fun e => bin .Oand t2.sg (wid (.int t2) e) (lit t2.sg (t.bits - 1))
  | _ => none
/-- a right-hand side of scalar type `T` -/
def rvE (Γ : Env) (T : Ty) : Rv → Option expr
  | .use o => opE Γ T o
  | .bin op t a b =>
    match T with
    | .int t' =>
      if t' = t ∧ okI t then
        match shOp op with
        | some c =>
          match opE Γ (.int t) a, amtE Γ t b with
          | some ea, some eb => some (.Ecast (bin c t.sg (wid (.int t) ea) eb) (cI t))
          | _, _ => none
        | none =>
          match arOp op, opE Γ (.int t) a, opE Γ (.int t) b with
          | some c, some ea, some eb =>
            some (.Ecast (bin c t.sg (wid (.int t) ea) (wid (.int t) eb)) (cI t))
          | _, _, _ => none
      else none
    | .bool =>
      match cmOp op, opE Γ (.int t) a, opE Γ (.int t) b with
      | some c, some ea, some eb => some (.Ecast (cmp c (wid (.int t) ea) (wid (.int t) eb)) cB)
      | _, _, _ =>
        match opE Γ .bool a, opE Γ .bool b with
        | some ea, some eb => (bbE op (wid .bool ea) (wid .bool eb)).map fun e => .Ecast e cB
        | _, _ => none
    | _ => none
  | .ovf .. => none
  | .not o =>
    if T = .bool then
      (opE Γ .bool o).map fun e => .Ecast (cmp .Oeq (wid .bool e) (lit false 0)) cB
    else none
  | .cast t o =>
    match tyO Γ o with
    | some S =>
      if T = .int t ∧ okI t ∧ isPtr S = false then (opE Γ S o).map fun e => .Ecast (wid S e) (cI t) else none
    | none => none
  | .load p =>
    if Γ[p]? = some (.ptr T) ∧ scal T then
      some (.Ederef (.Etempvar (tid p false) (cT (.ptr T))) (cT T))
    else none
  | .elem p i n =>
    match T with
    | .ptr E =>
      if Γ[p]? = some (.ptr (.arr E n)) ∧ scal E then
        (opE Γ (.int u64) i).map fun e =>
          .Ebinop .Oadd (.Etempvar (tid p false) (cT (.ptr (.arr E n)))) (wid (.int u64) e) (cT (.ptr E))
      else none
    | _ => none
  | .elemK p i n c =>
    match T with
    | .ptr E =>
      if Γ[p]? = some (.ptr (.arr E n)) ∧ comp E ∧ c = cells E then
        (opE Γ (.int u64) i).map fun e =>
          .Ecast (.Ebinop .Oadd (.Ecast (.Etempvar (tid p false) (cT (.ptr (.arr E n)))) (.Tpointer cB noattr))
            (bin .Omul false (wid (.int u64) e) (lit false (size E))) (.Tpointer cB noattr)) (cT (.ptr E))
      else none
    | _ => none
  | .field p k =>
    match T, Γ[p]? with
    | .ptr F, some (.ptr S) =>
      if okT F then
        (fieldE S F k 0).map fun d =>
          .Ecast (.Ebinop .Oadd (.Etempvar (tid p false) (cT (.ptr S))) (lit false d) (.Tpointer cB noattr)) (cT (.ptr F))
      else none
    | _, _ => none
  | .mk .. => none
  | .disc x =>
    match Γ[x]? with
    | some (.enm t V) => if T = .int t ∧ okE (.enm t V) then some (.Etempvar (tid x false) (cI t)) else none
    | _ => none

/-- Did `a op b` overflow?  `a` and `b` are already 64 bits wide.  Signed 64-bit multiplication is
    not supported. -/
def flagE (op : Op) (t : ITy) (a b : expr) : Option expr :=
  let r := fun c => wid (.int t) (.Ecast (bin c t.sg a b) (cI t))
  match op with
  | .add => some (cmp .One (cmp .Olt b (lit t.sg 0)) (cmp .Olt (r .Oadd) a))
  | .sub => some (cmp .One (cmp .Ogt b (lit t.sg 0)) (cmp .Olt (r .Osub) a))
  | .mul =>
    if t.bits ≤ 32 then some (cmp .One (r .Omul) (bin .Omul t.sg a b))
    else if t.sg then none
    else some (cmp .Ogt a (bin .Odiv false (lit false (2 ^ 64 - 1))
      (bin .Oadd false b (cmp .Oeq b (lit false 0)))))
  | _ => none
def uses (x : Nat) : Opnd → Bool
  | .copy y => x = y | .fld y _ => x = y | .const _ => false | .vfld y _ _ => x = y

/-! ## Enums by value -/
def pB : type := .Tpointer cB noattr
/-- what an unused slot holds -/
def zeroE : Ty → expr
  | .int t => if t.bits = 64 then .Econst_long (L 0) (cI t) else .Econst_int (I 0) (cI t)
  | .bool => .Econst_int (I 0) cB
  | T => .Econst_long (L 0) (cT T)
/-- the slots of local `y` from number `j` on -/
def slotE (y : Nat) : Nat → List Ty → List expr
  | _, [] => [] | j, T :: Ts => .Etempvar (sid y j) (cT T) :: slotE y (j + 1) Ts
def fldsE (Γ : Env) : List Ty → List Opnd → Option (List expr)
  | [], [] => some []
  | T :: Ts, o :: os =>
    match opE Γ T o, fldsE Γ Ts os with | some e, some es => some (e :: es) | _, _ => none
  | _, _ => none
/-- a right-hand side of enum type: discriminant and slots -/
def aggE (Γ : Env) (t : ITy) (V : Ty) : Rv → Option (expr × List expr)
  | .use (.copy y) => if Γ[y]? = some (.enm t V) then some (.Etempvar (tid y false) (cI t), slotE y 0 (slots V)) else none
  | .mk d os =>
    match vari V d 0 with
    | some (off, Fs) =>
      match fldsE Γ Fs os with
      | some es =>
        if t.In d then
          some (if t.bits = 64 then .Econst_long (L d) (cI t) else .Econst_int (I d) (cI t),
            ((slots V).take off).map zeroE ++ es ++ ((slots V).drop (off + Fs.length)).map zeroE)
        else none
      | none => none
    | none => none
  | _ => none
def usesR (x : Nat) : Rv → Bool
  | .use o => uses x o | .mk _ os => os.any (uses x) | _ => true
/-- assign the slots of `x` -/
def setS (x : Nat) : Nat → List expr → statement
  | _, [] => .Sskip | j, e :: es => .Ssequence (.Sset (sid x j) e) (setS x (j + 1) es)
/-- the place of slot `j` in the buffer that `p` points to: 8 bytes for each -/
def slotP (p : expr) (j : Nat) (T : Ty) : expr :=
  .Ederef (.Ecast (.Ebinop .Oadd p (lit false (8 * j : Nat)) pB) (.Tpointer (cT T) noattr)) (cT T)
/-- write the slots of `_0` to the buffer -/
def storeS : Nat → List Ty → statement
  | _, [] => .Sskip
  | j, T :: Ts => .Ssequence (.Sassign (slotP (.Etempvar rid pB) j T) (.Etempvar (sid 0 j) (cT T))) (storeS (j + 1) Ts)
/-- how many slots the buffer of a function needs -/
def bufN (Γ : Env) : Nat := Γ.foldr (fun T n => max (slots T).length n) 0
def bufT (N : Nat) : type := .Tarray (cL false) (zOfInt N) noattr
def bufE (N : Nat) : expr := .Eaddrof (.Evar bid (bufT N)) pB
/-- the slots in the function's own buffer -/
def loadE (N : Nat) : Nat → List Ty → List expr
  | _, [] => [] | j, T :: Ts => slotP (bufE N) j T :: loadE N (j + 1) Ts
/-- after a call with a result of type `R`: read the slots from the buffer, then jump -/
def aftE (N : Nat) (R : Ty) (d l : Nat) : statement :=
  if slots R = [] then .Sgoto (lab l) else .Ssequence (setS d 0 (loadE N 0 (slots R))) (.Sgoto (lab l))

/-! ## Statements and terminators -/

def stmtE (Γ : Env) : Stmt → Option statement
  | .set x (.ovf op t a b) =>
    if Γ[x]? = some (.ovf t) ∧ okI t ∧ uses x a = false ∧ uses x b = false then
      match arOp op, opE Γ (.int t) a, opE Γ (.int t) b with
      | some c, some ea, some eb =>
        (flagE op t (wid (.int t) ea) (wid (.int t) eb)).map fun f =>
          .Ssequence (.Sset (tid x false) (.Ecast (bin c t.sg (wid (.int t) ea) (wid (.int t) eb)) (cI t)))
            (.Sset (tid x true) (.Ecast f cB))
      | _, _, _ => none
    else none
  | .set x r =>
    match Γ[x]? with
    | some .unit => match r with | .use (.const .unit) => some .Sskip | _ => none
    | some (.enm t V) =>
      if okE (.enm t V) ∧ usesR x r = false then
        (aggE Γ t V r).map fun p => .Ssequence (.Sset (tid x false) p.1) (setS x 0 p.2)
      else none
    | some T => if scal T then (rvE Γ T r).map (.Sset (tid x false)) else none
    | none => none
  | .store p o =>
    match Γ[p]? with
    | some (.ptr T) =>
      if scal T then
        (opE Γ T o).map (.Sassign (.Ederef (.Etempvar (tid p false) (cT (.ptr T))) (cT T)))
      else none
    | _ => none
  | .dead _ => some .Sskip

/-- what a caller knows about a function -/
structure Sig where
  id : ident
  params : List Ty
  ret : Ty
abbrev Sigs := String → Option Sig
/-- an argument: one scalar, or discriminant and slots -/
def argE (Γ : Env) (T : Ty) (o : Opnd) : Option (List expr) :=
  if scal T then (opE Γ T o).map ([·])
  else match T, o with
    | .enm t V, .copy y => if okE (.enm t V) then (aggE Γ t V (.use (.copy y))).map fun p => p.1 :: p.2 else none
    | _, _ => none
def opsE (Γ : Env) : List Ty → List Opnd → Option (List expr)
  | [], [] => some []
  | T :: Ts, o :: os =>
    match argE Γ T o, opsE Γ Ts os with
    | some e, some es => some (e ++ es)
    | _, _ => none
  | _, _ => none
/-- the C types that a value of type `T` is passed as -/
def cTs (T : Ty) : List type := cT T :: (slots T).map cT
/-- `P` is the statement executed on a panic -/
def switchE (P : statement) (sg : Bool) (e : expr) (other : Option Nat) : List (Int × Nat) → Option statement
  | [] => some (match other with | some l => .Sgoto (lab l) | none => P)
  | (m, l) :: ts =>
    if (if sg then i64 else u64).In m then
      (switchE P sg e other ts).map (.Sifthenelse (cmp .Oeq e (lit sg m)) (.Sgoto (lab l)))
    else none
/-- the hidden parameter for a result of type `R` -/
def hidT (R : Ty) : List type := if slots R = [] then [] else [pB]
def fnTy (g : Sig) : type := .Tfunction (hidT g.ret ++ g.params.flatMap cTs) (cT g.ret) cc_default
def termE (P : statement) (Sg : Sigs) (Γ : Env) (R : Ty) : Term → Option statement
  | .goto l => some (.Sgoto (lab l))
  | .switch o ts other =>
    match tyO Γ o with
    | some T =>
      if isPtr T = false then
        match opE Γ T o with
        | some e => switchE P (isg T) (wid T e) other ts
        | none => none
      else none
    | none => none
  | .ret =>
    if R = .unit then some (.Sreturn none)
    else if Γ[0]? = some R ∧ scal R then some (.Sreturn (some (.Etempvar (tid 0 false) (cT R))))
    else if Γ[0]? = some R ∧ okE R then
      some (.Ssequence (storeS 0 (slots R)) (.Sreturn (some (.Etempvar (tid 0 false) (cT R)))))
    else none
  | .assert o e l =>
    (opE Γ .bool o).map fun c =>
      if e then .Sifthenelse c (.Sgoto (lab l)) P else .Sifthenelse c P (.Sgoto (lab l))
  | .call f as d _ l =>
    match Sg f with
    | some g =>
      if Γ[d]? = some g.ret ∧ g.id ≠ bid then
        match opsE Γ g.params as with
        | some es =>
          some (.Ssequence
            (.Scall (if g.ret = .unit then none else some (tid d false)) (.Evar g.id (fnTy g))
              ((if slots g.ret = [] then [] else [bufE (bufN Γ)]) ++ es))
            (aftE (bufN Γ) g.ret d l))
        | none => none
      else none
    | none => none
  | .unreachable => some P
def seqE (Γ : Env) (t : statement) : List Stmt → Option statement
  | [] => some t
  | s :: ss =>
    match stmtE Γ s, seqE Γ t ss with
    | some a, some b => some (.Ssequence a b)
    | _, _ => none
def blockE (P : statement) (Sg : Sigs) (Γ : Env) (R : Ty) (b : Block) : Option statement :=
  match termE P Sg Γ R b.2 with | some t => seqE Γ t b.1 | none => none
def bodyE (P : statement) (Sg : Sigs) (Γ : Env) (R : Ty) : Nat → Prog → Option statement
  | _, [] => some .Sskip
  | l, b :: bs =>
    match blockE P Sg Γ R b, bodyE P Sg Γ R (l + 1) bs with
    | some a, some r => some (.Ssequence (.Slabel (lab l) a) r)
    | _, _ => none

/-! ## Is the return value initialized?

Core MIR lets a function return without having set `_0`.  Clight doesn't, for a function that
returns a value.  A dataflow analysis finds, for each block, whether `_0` is set on entry; only its
result is checked, by `initOK`. -/

def initS : Stmt → Bool → Bool
  | .set 0 _, _ => true
  | .dead 0, _ => false
  | _, b => b
def initSs (ss : List Stmt) (b : Bool) : Bool := ss.foldl (fun b s => initS s b) b
/-- blocks that a terminator can continue at, and whether `_0` is set there -/
def succs (b : Bool) : Term → List (Nat × Bool)
  | .goto l => [(l, b)]
  | .switch _ ts other => (other.map fun l => (l, b)).toList ++ ts.map fun p => (p.2, b)
  | .assert _ _ l => [(l, b)]
  | .call _ _ d _ l => [(l, b || d == 0)]
  | _ => []
def initB (A : List Bool) (R : Ty) (l : Nat) (b : Block) : Bool :=
  let i := initSs b.1 (A.getD l false)
  (match b.2 with | .ret => R = .unit || i | _ => true) &&
    (succs i b.2).all fun p => !A.getD p.1 false || p.2
def initOK (A : List Bool) (R : Ty) (P : Prog) : Bool :=
  !A.getD 0 false && P.zipIdx.all fun p => initB A R p.2 p.1
def initStep (P : Prog) (A : List Bool) : List Bool :=
  A.zipIdx.map fun (a, l) => a && l != 0 && P.zipIdx.all fun (b, k) =>
    (succs (initSs b.1 (A.getD k false)) b.2).all fun p => p.1 != l || p.2
def initIter (P : Prog) : Nat → List Bool → List Bool
  | 0, A => A
  | n + 1, A => initIter P n (initStep P A)
def initA (P : Prog) : List Bool := initIter P (P.length + 1) (P.map fun _ => true)

/-! ## Functions and modules -/

structure TFn where
  fn : Fn
  /-- types of the locals `_0, _1, ...`; `_0` is the return place -/
  tys : List Ty
abbrev TModule := List (String × TFn)
def TModule.erase (M : TModule) : Module := M.map fun p => (p.1, p.2.fn)
def TFn.params (F : TFn) : List Ty := (F.tys.drop 1).take F.fn.nargs
def TFn.ret (F : TFn) : Ty := F.tys.getD 0 .unit

def slotD (x : Nat) : Nat → List Ty → List (ident × type)
  | _, [] => [] | j, T :: Ts => (sid x j, cT T) :: slotD x (j + 1) Ts
def tempsOf (x : Nat) : Ty → List (ident × type)
  | .ovf t => [(tid x false, cI t), (tid x true, cB)]
  | .unit => []
  | T => (tid x false, cT T) :: slotD x 0 (slots T)
def paramsE : Nat → List Ty → List (ident × type)
  | _, [] => []
  | x, T :: Ts => (tid x false, cT T) :: (slotD x 0 (slots T) ++ paramsE (x + 1) Ts)
def hidP (R : Ty) : List (ident × type) := if slots R = [] then [] else [(rid, pB)]
/-- types that a parameter or a result can have -/
def valT (T : Ty) : Bool := scal T || okE T
def temps (F : TFn) : List (ident × type) :=
  (F.tys.zipIdx.filter fun p => p.2 = 0 || F.fn.nargs < p.2).flatMap fun p => tempsOf p.2 p.1
def fnE (P : statement) (Sg : Sigs) (F : TFn) : Option function :=
  if F.params.length = F.fn.nargs ∧ F.params.all valT ∧ (F.ret = .unit ∨ valT F.ret) ∧
      F.tys ≠ [] ∧ bufN F.tys < 2 ^ 32 ∧ initOK (initA F.fn.body) F.ret F.fn.body then
    (bodyE P Sg F.tys F.ret 0 F.fn.body).map fun b =>
      { fn_return := cT F.ret, fn_callconv := cc_default, fn_params := hidP F.ret ++ paramsE 1 F.params,
        fn_vars := if bufN F.tys = 0 then [] else [(bid, bufT (bufN F.tys))], fn_temps := temps F, fn_body := b }
  else none
/-- function number `i` of the module is called `fid i` -/
def fid (i : Nat) : ident := pos i
def sigsFrom : Nat → TModule → Sigs
  | _, [], _ => none
  | i, (f, F) :: M, g => if g == f then some ⟨fid i, F.params, F.ret⟩ else sigsFrom (i + 1) M g
def fnsE (P : statement) (Sg : Sigs) : TModule → Option (List function)
  | [] => some []
  | (_, F) :: M =>
    match fnE P Sg F, fnsE P Sg M with | some f, some fs => some (f :: fs) | _, _ => none
/-- **The translation of a module.** -/
def compile (P : statement) (M : TModule) : Option (List function) := fnsE P (sigsFrom 0 M) M

/-- what a kernel does on a panic: stop here for ever -/
def halt : statement := .Sloop .Sskip .Sskip

/-- The compiler's back end insists that every program declares its fifteen run-time helpers for
    64-bit integers; CompCert's C front end adds them, and so do we.  On x86-64 none is called for
    integer code.  They take the function numbers that follow the program's own. -/
def helpers : List (String × List type × type) :=
  let d := Tfloat .F64 noattr; let s := Tfloat .F32 noattr
  let l := Tlong .Signed noattr; let i := Tint .I32 .Signed noattr
  [("dtos", [d], l), ("dtou", [d], l), ("stod", [l], d), ("utod", [l], d), ("stof", [l], s), ("utof", [l], s),
   ("sdiv", [l, l], l), ("udiv", [l, l], l), ("smod", [l, l], l), ("umod", [l, l], l),
   ("shl", [l, i], l), ("shr", [l, i], l), ("sar", [l, i], l), ("umulh", [l, l], l), ("smulh", [l, l], l)]
open CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String in
def cstr (s : String) : string := s.toUTF8.toList.foldr .String .EmptyString
def helpersE : Nat → List (String × List type × type) → List (ident × CompCert4Lean.Common.AST.globdef Clight.fundef type)
  | _, [] => []
  | i, (n, a, r) :: hs => (fid i, .Gfun (.External
      (.EF_runtime (cstr ("__compcert_i64_" ++ n)) (signature_of_type a r cc_default)) a r cc_default)) :: helpersE (i + 1) hs
def defsE : Nat → List function → List (ident × CompCert4Lean.Common.AST.globdef Clight.fundef type)
  | i, [] => helpersE i helpers
  | i, f :: fs => (fid i, .Gfun (.Internal f)) :: defsE (i + 1) fs
/-- the translated functions as a Clight program; `main` is function number `m` -/
def progE (fs : List function) (m : Nat) : Clight.program :=
  { prog_defs := defsE 0 fs, prog_public := (List.range fs.length).map fid, prog_main := fid m,
    prog_types := [], prog_comp_env := _, prog_comp_env_eq := rfl }
end MIR.Cl
