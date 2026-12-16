module

/-!
# C0 Abstract Syntax Tree

Untyped surface AST for the C99-subset C0 language,
supporting fixed-width scalars, pointers, structs (with LSB-first bitfields, fixed arrays,
and optional trailing flexible arrays), tagged-word unions,
multi-return tuples (`C0_RET2`..`C0_RET4` and `(T0, ...) = fn(...)`),
`static inline` and external functions, structured loops, forward `goto`, non-fallthrough `switch`,
`c0_assume`, `check`, and `assert`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

public section

mutual
  /-- Surface C0 types. -/
  inductive C0Type : Type
    | void
    | bool
    | int (signed : Bool) (bits : Nat)
    | f32
    | f64
    | v4f64
    | v8f64
    | ptr (elem : C0Type)
    | fnPtr (ret : C0Type) (params : List C0Type)
    | array (elem : C0Type) (len : Option Nat)
    | structRef (name : String)
    | unionRef (name : String)
    | typedefRef (name : String)
    | anonAggregate (isUnion : Bool) (fields : List FieldDecl)
    | tuple (elems : List C0Type)

  /-- A field inside a `struct` or `union`, optionally a bitfield `: width`. -/
  structure FieldDecl : Type where
    name : Option String
    ty : C0Type
    bitWidth : Option Nat := none
end

@[expose, reducible] def C0Type.u8 : C0Type := .int false 8
@[expose, reducible] def C0Type.u16 : C0Type := .int false 16
@[expose, reducible] def C0Type.u32 : C0Type := .int false 32
@[expose, reducible] def C0Type.u64 : C0Type := .int false 64
@[expose, reducible] def C0Type.i8 : C0Type := .int true 8
@[expose, reducible] def C0Type.i16 : C0Type := .int true 16
@[expose, reducible] def C0Type.i32 : C0Type := .int true 32
@[expose, reducible] def C0Type.i64 : C0Type := .int true 64

/-- Integer literal suffix in C99. -/
inductive IntSuffix : Type
  | none | u | l | ul | ll | ull

/-- Unary operators. -/
inductive UnaryOp : Type
  | neg | pos | bitnot | lognot | deref | addrOf

/-- Binary operators. -/
inductive BinOp : Type
  | add | sub | mul | div | mod
  | bitand | bitor | bitxor | shl | shr
  | eq | ne | lt | le | gt | ge
  | logand | logor

/-- Surface C0 expressions (pure except short-circuiting and calls). -/
inductive Expr : Type
  | intLit (val : Int) (suffix : IntSuffix := .none) (isDecimal : Bool := true)
  | floatLit (bits : UInt64)
  | boolLit (b : Bool)
  | null
  | var (name : String)
  | cast (ty : C0Type) (e : Expr)
  | sizeofTy (ty : C0Type)
  | sizeofExpr (e : Expr)
  | offsetof (ty : C0Type) (fld : String)
  | unary (op : UnaryOp) (e : Expr)
  | binary (op : BinOp) (lhs rhs : Expr)
  | ternary (cond thn els : Expr)
  | field (e : Expr) (fld : String)
  | arrow (e : Expr) (fld : String)
  | index (arr idx : Expr)
  | call (fn : String) (args : List Expr)
  | callInd (callee : Expr) (args : List Expr)

/-- Assignable lvalues (locals or memory locations). -/
inductive LVal : Type
  | var (name : String)
  | deref (ptr : Expr)
  | arrow (ptr : Expr) (fld : String)
  | index (arr idx : Expr)
  | dot (base : LVal) (fld : String)

/-- Local variable initializer (`= expr` or `= {0}`). -/
inductive InitVal : Type
  | expr (e : Expr)
  | zeroInit

/-- Output target in a multi-return call statement (`decl`, assignable `lval`, or `_` `discard`). -/
inductive CallTarget : Type
  | decl (ty : C0Type) (name : String)
  | lval (lv : LVal)
  | discard

set_option genCtorIdx true in
set_option genSizeOf true in
set_option genSizeOfSpec true in
mutual
  /-- An ordered `switch` arm (`case`/`default` labels + body; falls through unless exited). -/
  structure SwitchArm : Type where
    vals : List Int
    hasDefault : Bool := false
    body : List Stmt

  /-- Surface C0 statements. -/
  inductive Stmt : Type
    | empty
    | block (stmts : List Stmt)
    | decl (ty : C0Type) (name : String) (init : InitVal)
    | assign (lhs : LVal) (op : Option BinOp) (rhs : Expr)
    | incDec (lhs : LVal) (isInc : Bool)
    | callStmt (lhs : List CallTarget) (fn : String) (args : List Expr)
    | callIndStmt (lhs : List CallTarget) (callee : Expr) (args : List Expr)
    | ifStmt (cond : Expr) (thn : Stmt) (els : Option Stmt)
    | whileStmt (cond : Expr) (body : Stmt)
    | doWhileStmt (body : Stmt) (cond : Expr)
    | forStmt (init : Option Stmt) (cond : Option Expr) (step : Option Stmt) (body : Stmt)
    | switchStmt (scrut : Expr) (arms : List SwitchArm)
    | breakStmt
    | continueStmt
    | retStmt (vals : List Expr)
    | gotoStmt (label : String)
    | labelStmt (label : String) (stmt : Stmt)
    | assumeStmt (cond : Expr)
    | checkStmt (cond : Expr) (line : Nat)
    | assertStmt (cond : Expr) (line : Nat)
    | staticAssertStmt (cond : Expr) (msg : String)
end

/-- Named `struct` or `union` definition. -/
structure StructDecl : Type where
  name : String
  isUnion : Bool
  fields : List FieldDecl

/-- Function signature (prototype / extern declaration). -/
structure FnSig : Type where
  retTy : C0Type
  name : String
  params : List (C0Type × Option String)

/-- Pragmas supported by C0: upstream provenance, fidelity tag, extension tag,
or bounded loop justification. -/
inductive C0Pragma : Type
  | upstream (loc : String) (fnName : Option String := none)
  | fidelity
  | extension
  | bounded (reason : String)

/-- Function definition. -/
structure FnDef : Type where
  isStatic : Bool := false
  isInline : Bool := false
  retTy : C0Type
  name : String
  params : List (C0Type × String)
  body : List Stmt
  upstreamLoc : Option String := none
  upstreamFn : Option String := none
  isFidelity : Bool := false
  isExtension : Bool := false
  boundedReasons : List String := []
  boundedLoops : List (Nat × String) := []

/-- Initializer for a top-level read-only `static const` C0 array table. -/
inductive ConstTableInit : Type
  | exprs (items : List Expr)
  | strLit (s : String)

/-- Top-level inline `static const` lookup table declaration (`T tbl[N] = {...};`). -/
structure ConstTableDecl : Type where
  elemTy : C0Type
  name : String
  lenExpr : Option Expr := none
  init : ConstTableInit

/-- Top-level `call_table` jump-table declaration:
`call_table tbl : (T_1, ..., T_n) -> (R_1, ..., R_k) = { f_0, ..., f_{m-1} };` -/
structure CallTableDecl : Type where
  name : String
  paramTys : List C0Type
  retTy : C0Type
  targets : List String

/-- Internal callee-name prefix encoding `tbl[idx](args)` in `Expr.call` / `Stmt.callStmt`
(with `idx` prepended to `args`), keeping `Expr` and `Stmt` constructor sets unchanged. -/
@[expose] def callTableCalleePrefix : String := "__c0_call_table__"

/-- Encode a `call_table` name as an `Expr.call` / `Stmt.callStmt` callee tag. -/
@[expose] def mkCallTableCallee (tbl : String) : String :=
  callTableCalleePrefix ++ tbl

/-- Decode a `call_table` name from an `Expr.call` / `Stmt.callStmt` callee tag, if encoded. -/
@[expose] def parseCallTableCallee? (fn : String) : Option String :=
  if fn.startsWith callTableCalleePrefix then
    some (String.ofList (fn.toList.drop callTableCalleePrefix.length))
  else
    none

/-- Smart constructor for `tbl[idx](args)` in expression position. -/
@[expose] def Expr.callTable (tbl : String) (idx : Expr) (args : List Expr) : Expr :=
  .call (mkCallTableCallee tbl) (idx :: args)

/-- Smart constructor for `[lhs =] tbl[idx](args);` in statement position. -/
@[expose] def Stmt.callTableStmt (lhs : List CallTarget) (tbl : String) (idx : Expr)
    (args : List Expr) : Stmt :=
  .callStmt lhs (mkCallTableCallee tbl) (idx :: args)

/-- Initializer value for a top-level `static const` C0 struct / fn-ptr / array declaration
(emitted into `.rodata` or `.data.rel.ro` when containing function/rodata pointers). -/
inductive ConstInitVal : Type
  | expr (e : Expr)
  | strLit (s : String)
  | brace (items : List (Option String × ConstInitVal))

/-- Top-level `static const` struct, function-pointer, or array declaration. -/
structure ConstStructDecl : Type where
  ty : C0Type
  name : String
  init : ConstInitVal
  lenExpr : Option Expr := none
  isGlobal : Bool := false

/-- Top-level C0 declaration. -/
inductive Decl : Type
  | typedef (name : String) (ty : C0Type)
  | structDef (sd : StructDecl)
  | fnDecl (sig : FnSig)
  | fnDef (fn : FnDef)
  | enumConsts (items : List (String × Int))
  | constTable (td : ConstTableDecl)
  | constStruct (sd : ConstStructDecl)
  | staticAssert (cond : Expr) (msg : String)
  | pragma (p : C0Pragma)

/-- Parsed C0 translation unit. -/
structure TranslationUnit : Type where
  decls : List Decl
  callTables : List CallTableDecl := []

@[expose] def evalConstBitOp (op : BinOp) (va vb : Int) : Int :=
  if va >= 0 && vb >= 0 then
    BinOp.casesOn op
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.land va.toNat vb.toNat))
      (Int.ofNat (Nat.lor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
      (Int.ofNat (Nat.xor va.toNat vb.toNat)) (Int.ofNat (Nat.xor va.toNat vb.toNat))
  else
    let ba := BitVec.ofInt 64 va
    let bb := BitVec.ofInt 64 vb
    let x := (ba ^^^ bb).toInt
    BinOp.casesOn op x x x x x (ba &&& bb).toInt (ba ||| bb).toInt x x x x x x x x x x x

/-- Evaluate a binary operator on compile-time integer constant values. -/
@[expose] def evalConstBinOp (op : BinOp) (va vb : Int) : Except String Int :=
  BinOp.casesOn op
    (pure (va + vb))
    (pure (va - vb))
    (pure (va * vb))
    (if vb == 0 then throw "division by zero in constant expression" else pure (Int.tdiv va vb))
    (if vb == 0 then throw "modulo by zero in constant expression" else pure (Int.tmod va vb))
    (pure (evalConstBitOp .bitand va vb))
    (pure (evalConstBitOp .bitor va vb))
    (pure (evalConstBitOp .bitxor va vb))
    (if vb < 0 then throw "negative shift in constant expression"
      else pure (va * Int.ofNat (2 ^ vb.toNat)))
    (if vb < 0 then throw "negative shift in constant expression"
      else pure (va / Int.ofNat (2 ^ vb.toNat)))
    (pure (if va == vb then 1 else 0))
    (pure (if va != vb then 1 else 0))
    (pure (if va < vb then 1 else 0))
    (pure (if va <= vb then 1 else 0))
    (pure (if va > vb then 1 else 0))
    (pure (if va >= vb then 1 else 0))
    (pure (if va != 0 && vb != 0 then 1 else 0))
    (pure (if va != 0 || vb != 0 then 1 else 0))

/-- Typed compile-time integer value carrying C99/C++ signedness and bit-width. -/
structure ConstInt : Type where
  isBool : Bool := false
  signed : Bool := true
  bits : Nat := 32
  val : Int

@[expose] def normConstSignedBits (signed : Bool) (bits : Nat) (v : Int) : Int :=
  if bits == 0 then v
  else if signed then (BitVec.ofInt bits v).toInt
  else Int.ofNat (BitVec.ofInt bits v).toNat

@[expose] def constIntOfSignedBits (signed : Bool) (bits : Nat) (v : Int) : ConstInt :=
  { isBool := false, signed, bits, val := normConstSignedBits signed bits v }

@[expose] def constIntOfBool (b : Bool) : ConstInt :=
  { isBool := true, signed := false, bits := 1, val := if b then 1 else 0 }

@[expose] def constIntOfLit (v : Int) (suf : IntSuffix) (isDec : Bool) : ConstInt :=
  let noneRes :=
    if isDec then
      if v >= -(2 ^ 31 : Int) && v < (2 ^ 31 : Int) then constIntOfSignedBits true 32 v
      else if v >= -(2 ^ 63 : Int) && v < (2 ^ 63 : Int) then constIntOfSignedBits true 64 v
      else constIntOfSignedBits false 64 v
    else
      if v >= -(2 ^ 31 : Int) && v < (2 ^ 31 : Int) then constIntOfSignedBits true 32 v
      else if v >= 0 && v < (2 ^ 32 : Int) then constIntOfSignedBits false 32 v
      else if v >= -(2 ^ 63 : Int) && v < (2 ^ 63 : Int) then constIntOfSignedBits true 64 v
      else constIntOfSignedBits false 64 v
  let uRes :=
    if v >= 0 && v < (2 ^ 32 : Int) then constIntOfSignedBits false 32 v
    else constIntOfSignedBits false 64 v
  let lRes :=
    if !isDec && v > (2 ^ 63 - 1 : Int) then constIntOfSignedBits false 64 v
    else constIntOfSignedBits true 64 v
  let ulRes := constIntOfSignedBits false 64 v
  IntSuffix.casesOn suf noneRes uRes lRes ulRes lRes ulRes

@[expose] def ConstInt.promote (c : ConstInt) : ConstInt :=
  if c.isBool || c.bits < 32 then constIntOfSignedBits true 32 c.val else c

@[expose] def usualArithSignedBits (s1 : Bool) (n1 : Nat) (s2 : Bool) (n2 : Nat) : Bool × Nat :=
  let (ps1, pn1) := if n1 < 32 then (true, 32) else (s1, n1)
  let (ps2, pn2) := if n2 < 32 then (true, 32) else (s2, n2)
  if ps1 == ps2 then (ps1, Nat.max pn1 pn2)
  else if !ps1 && pn1 >= pn2 then (false, pn1)
  else if !ps2 && pn2 >= pn1 then (false, pn2)
  else if ps1 && pn1 > pn2 then (true, pn1)
  else (false, pn2)

@[expose] def constIntCastC0 (ty : C0Type) (v : Int) : Except String ConstInt :=
  let bad := throw "unsupported cast target in integer constant expression"
  C0Type.casesOn ty bad
    (pure (constIntOfBool (v != 0)))
    (fun s w =>
      if w == 8 || w == 16 || w == 32 || w == 64 then pure (constIntOfSignedBits s w v)
      else throw s!"unsupported integer width {w} in constant cast")
    bad bad bad bad
    (fun _ => pure (constIntOfSignedBits false 64 v))
    (fun _ _ => pure (constIntOfSignedBits false 64 v))
    (fun _ _ => bad) (fun _ => bad) (fun _ => bad)
    (fun nm => throw s!"unresolved typedef '{nm}' in constant cast")
    (fun _ _ => bad) (fun _ => bad)

@[expose] def checkConstIntRange (signed : Bool) (bits : Nat) (v : Int) (opDesc : String) :
    Except String ConstInt :=
  if !signed || bits == 0 then
    pure (constIntOfSignedBits signed bits v)
  else
    let minV : Int := -(Int.ofNat (2 ^ (bits - 1)))
    let maxV : Int := Int.ofNat (2 ^ (bits - 1)) - 1
    if v < minV || v > maxV then
      throw s!"signed integer overflow in constant expression ({opDesc}: {v} out of i{bits} range)"
    else
      pure { isBool := false, signed := true, bits, val := v }

@[expose] def evalConstIntUnary (op : UnaryOp) (c : ConstInt) : Except String ConstInt :=
  let bad := throw "unsupported unary operator in constant expression"
  UnaryOp.casesOn op
    (let p := c.promote; checkConstIntRange p.signed p.bits (-p.val) "unary '-'")
    (pure c.promote)
    (let p := c.promote
     let bv := ~~~(BitVec.ofInt p.bits p.val)
     let rv := if p.signed then bv.toInt else Int.ofNat bv.toNat
     pure { isBool := false, signed := p.signed, bits := p.bits, val := rv })
    (pure (constIntOfSignedBits true 32 (if c.val == 0 then 1 else 0)))
    bad bad

@[expose] def evalConstIntBinary (op : BinOp) (ca cb : ConstInt) : Except String ConstInt :=
  let pa := ca.promote
  let pb := cb.promote
  let shlRes :=
    if pb.val < 0 || pb.val >= Int.ofNat pa.bits then
      throw s!"shift count {pb.val} out of range [0, {pa.bits}) in constant expression"
    else if pa.signed then
      if pa.val < 0 then
        throw s!"signed left shift of negative value {pa.val} in constant expression"
      else
        checkConstIntRange true pa.bits (pa.val * Int.ofNat (2 ^ pb.val.toNat)) "'<<'"
    else
      let bv := (BitVec.ofInt pa.bits pa.val) <<< pb.val.toNat
      pure { isBool := false, signed := false, bits := pa.bits, val := Int.ofNat bv.toNat }
  let shrRes :=
    if pb.val < 0 || pb.val >= Int.ofNat pa.bits then
      throw s!"shift count {pb.val} out of range [0, {pa.bits}) in constant expression"
    else
      let rv :=
        if pa.signed then ((BitVec.ofInt pa.bits pa.val).sshiftRight pb.val.toNat).toInt
        else Int.ofNat ((BitVec.ofNat pa.bits pa.val.toNat) >>> pb.val.toNat).toNat
      pure { isBool := false, signed := pa.signed, bits := pa.bits, val := rv }
  let ua := usualArithSignedBits pa.signed pa.bits pb.signed pb.bits
  let cs := ua.1
  let cw := ua.2
  let va := normConstSignedBits cs cw pa.val
  let vb := normConstSignedBits cs cw pb.val
  let mkBvRes (bv : BitVec cw) : Except String ConstInt :=
    pure { isBool := false, signed := cs, bits := cw
           val := if cs then bv.toInt else Int.ofNat bv.toNat }
  let mkBool32 (b : Bool) : Except String ConstInt :=
    pure (constIntOfSignedBits true 32 (if b then 1 else 0))
  BinOp.casesOn op
    (checkConstIntRange cs cw (va + vb) "'+'")
    (checkConstIntRange cs cw (va - vb) "'-'")
    (checkConstIntRange cs cw (va * vb) "'*'")
    (if vb == 0 then throw "division by zero in constant expression"
      else if cs && cw > 0 && vb == -1 && va == -(Int.ofNat (2 ^ (cw - 1))) then
        throw s!"signed integer overflow in constant expression ('/' on i{cw} min / -1)"
      else pure (constIntOfSignedBits cs cw (Int.tdiv va vb)))
    (if vb == 0 then throw "modulo by zero in constant expression"
      else if cs && cw > 0 && vb == -1 && va == -(Int.ofNat (2 ^ (cw - 1))) then
        throw s!"signed integer overflow in constant expression ('%' on i{cw} min % -1)"
      else pure (constIntOfSignedBits cs cw (Int.tmod va vb)))
    (mkBvRes (BitVec.ofInt cw va &&& BitVec.ofInt cw vb))
    (mkBvRes (BitVec.ofInt cw va ||| BitVec.ofInt cw vb))
    (mkBvRes (BitVec.ofInt cw va ^^^ BitVec.ofInt cw vb))
    shlRes shrRes
    (mkBool32 (va == vb)) (mkBool32 (va != vb))
    (mkBool32 (va < vb)) (mkBool32 (va <= vb))
    (mkBool32 (va > vb)) (mkBool32 (va >= vb))
    (mkBool32 (va != 0 && vb != 0)) (mkBool32 (va != 0 || vb != 0))

@[expose] def inferConstExprSignedBits (lookupConst : String → Option Int)
    (e : Expr) : Option (Bool × Nat) :=
  Expr.casesOn e
    (fun v suf isDec => let c := constIntOfLit v suf isDec; some (c.signed, c.bits))
    (fun _ => none)
    (fun _ => some (false, 1))
    none
    (fun nm => (lookupConst nm).map fun v =>
      let c := constIntOfLit v .none true; (c.signed, c.bits))
    (fun ty _ =>
      C0Type.casesOn ty none (some (false, 1)) (fun s w => some (s, w))
        none none none none (fun _ => some (false, 64)) (fun _ _ => some (false, 64))
        (fun _ _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
        (fun _ _ => none) (fun _ => none))
    (fun _ => some (false, 64))
    (fun _ => some (false, 64))
    (fun _ _ => some (false, 64))
    (fun op sub =>
      let prom (_ : Unit) := (inferConstExprSignedBits lookupConst sub).map fun p =>
        if p.2 < 32 then (true, 32) else p
      UnaryOp.casesOn op (prom ()) (prom ()) (prom ()) (some (true, 32)) none none)
    (fun op a b =>
      let sh (_ : Unit) := (inferConstExprSignedBits lookupConst a).map fun p =>
        if p.2 < 32 then (true, 32) else p
      let arith (_ : Unit) :=
        (inferConstExprSignedBits lookupConst a).bind fun p1 =>
          (inferConstExprSignedBits lookupConst b).map fun p2 =>
            usualArithSignedBits p1.1 p1.2 p2.1 p2.2
      let cmp := some (true, 32)
      BinOp.casesOn op (arith ()) (arith ()) (arith ()) (arith ()) (arith ()) (arith ())
        (arith ()) (arith ()) (sh ()) (sh ())
        cmp cmp cmp cmp cmp cmp cmp cmp)
    (fun _ t e =>
      (inferConstExprSignedBits lookupConst t).bind fun p1 =>
        (inferConstExprSignedBits lookupConst e).map fun p2 =>
          usualArithSignedBits p1.1 p1.2 p2.1 p2.2)
    (fun _ _ => none)
    (fun _ _ => none)
    (fun _ _ => none)
    (fun _ _ => none)
    (fun _ _ => none)
termination_by structural e

@[expose] def evalConstIntTypedWith (lookupConst : String → Option Int)
    (onSpecial : Expr → Except String Int) (e : Expr) : Except String ConstInt :=
  let onLeaf (orig : Expr) : Except String ConstInt := do
    let v ← onSpecial orig
    if v >= 0 && v < (2 ^ 64 : Int) then pure (constIntOfSignedBits false 64 v)
    else pure (constIntOfLit v .none true)
  Expr.casesOn e
    (fun v suf isDec => pure (constIntOfLit v suf isDec))
    (fun b => onLeaf (.floatLit b))
    (fun b => pure (constIntOfBool b))
    (onLeaf .null)
    (fun nm =>
      match lookupConst nm with
      | some v => pure (constIntOfLit v .none true)
      | none => throw s!"unknown constant '{nm}' in integer constant expression")
    (fun ty sub => do
      let c ← evalConstIntTypedWith lookupConst onSpecial sub
      constIntCastC0 ty c.val)
    (fun ty => onLeaf (.sizeofTy ty))
    (fun sub => onLeaf (.sizeofExpr sub))
    (fun ty fld => onLeaf (.offsetof ty fld))
    (fun op sub => do
      let c ← evalConstIntTypedWith lookupConst onSpecial sub
      evalConstIntUnary op c)
    (fun op a b =>
      let evalStd (_ : Unit) : Except String ConstInt := do
        let ca ← evalConstIntTypedWith lookupConst onSpecial a
        let cb ← evalConstIntTypedWith lookupConst onSpecial b
        evalConstIntBinary op ca cb
      let evalAnd (_ : Unit) : Except String ConstInt := do
        let ca ← evalConstIntTypedWith lookupConst onSpecial a
        if ca.val == 0 then pure (constIntOfSignedBits true 32 0)
        else do
          let cb ← evalConstIntTypedWith lookupConst onSpecial b
          pure (constIntOfSignedBits true 32 (if cb.val != 0 then 1 else 0))
      let evalOr (_ : Unit) : Except String ConstInt := do
        let ca ← evalConstIntTypedWith lookupConst onSpecial a
        if ca.val != 0 then pure (constIntOfSignedBits true 32 1)
        else do
          let cb ← evalConstIntTypedWith lookupConst onSpecial b
          pure (constIntOfSignedBits true 32 (if cb.val != 0 then 1 else 0))
      BinOp.casesOn op (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ())
        (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ()) (evalStd ())
        (evalStd ()) (evalStd ()) (evalStd ()) (evalAnd ()) (evalOr ()))
    (fun c t e => do
      let vc ← evalConstIntTypedWith lookupConst onSpecial c
      let (res, otherE) ←
        if vc.val != 0 then pure (← evalConstIntTypedWith lookupConst onSpecial t, e)
        else pure (← evalConstIntTypedWith lookupConst onSpecial e, t)
      match inferConstExprSignedBits lookupConst otherE with
      | some p =>
        let pr := res.promote
        let ua := usualArithSignedBits pr.signed pr.bits p.1 p.2
        pure (constIntOfSignedBits ua.1 ua.2 pr.val)
      | none => pure res)
    (fun sub fld => onLeaf (.field sub fld))
    (fun sub fld => onLeaf (.arrow sub fld))
    (fun a i => onLeaf (.index a i))
    (fun fn args => onLeaf (.call fn args))
    (fun cal args => onLeaf (.callInd cal args))
termination_by structural e

/-- Shared integer constant-expression evaluator parameterized by constant lookup and
layout-dependent leaf evaluation (`sizeof`, `offsetof`). -/
@[expose] def evalConstIntWith (lookupConst : String → Option Int)
    (onSpecial : Expr → Except String Int) (e : Expr) : Except String Int := do
  pure (← evalConstIntTypedWith lookupConst onSpecial e).val

end

/-! ## Compact Structural `Inhabited`, `BEq`, and `Repr` Instances (Opaque Bodies) -/

private def listBeq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listBeq eq as bs
  | _, _ => false

private def optBeq {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => eq a b
  | _, _ => false

public def IntSuffix.beq (a b : IntSuffix) : Bool :=
  let tag (x : IntSuffix) : UInt8 := IntSuffix.casesOn x 0 1 2 3 4 5
  tag a == tag b

public def UnaryOp.beq (a b : UnaryOp) : Bool :=
  let tag (x : UnaryOp) : UInt8 := UnaryOp.casesOn x 0 1 2 3 4 5
  tag a == tag b

public def BinOp.beq (a b : BinOp) : Bool :=
  let tag (x : BinOp) : UInt8 :=
    BinOp.casesOn x 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17
  tag a == tag b

public instance instInhabitedIntSuffix : Inhabited IntSuffix := ⟨.none⟩
public instance instInhabitedUnaryOp : Inhabited UnaryOp := ⟨.neg⟩
public instance instInhabitedBinOp : Inhabited BinOp := ⟨.add⟩
public instance instInhabitedC0Type : Inhabited C0Type := ⟨.void⟩
public instance instInhabitedFieldDecl : Inhabited FieldDecl := ⟨{ name := none, ty := .void }⟩
public instance instInhabitedExpr : Inhabited Expr := ⟨.null⟩
public instance instInhabitedLVal : Inhabited LVal := ⟨.var ""⟩
public instance instInhabitedInitVal : Inhabited InitVal := ⟨.zeroInit⟩
public instance instInhabitedCallTarget : Inhabited CallTarget := ⟨.discard⟩
public instance instInhabitedSwitchArm : Inhabited SwitchArm := ⟨{ vals := [], body := [] }⟩
public instance instInhabitedStmt : Inhabited Stmt := ⟨.empty⟩
public instance instInhabitedStructDecl : Inhabited StructDecl :=
  ⟨{ name := "", isUnion := false, fields := [] }⟩
public instance instInhabitedFnSig : Inhabited FnSig :=
  ⟨{ retTy := .void, name := "", params := [] }⟩
public instance instInhabitedC0Pragma : Inhabited C0Pragma := ⟨.fidelity⟩
public instance instInhabitedFnDef : Inhabited FnDef :=
  ⟨{ retTy := .void, name := "", params := [], body := [] }⟩
public instance instInhabitedConstTableInit : Inhabited ConstTableInit := ⟨.strLit ""⟩
public instance instInhabitedConstTableDecl : Inhabited ConstTableDecl :=
  ⟨{ elemTy := .void, name := "", init := .strLit "" }⟩
public instance instInhabitedCallTableDecl : Inhabited CallTableDecl :=
  ⟨{ name := "", paramTys := [], retTy := .void, targets := [] }⟩
public instance instInhabitedConstInitVal : Inhabited ConstInitVal := ⟨.strLit ""⟩
public instance instInhabitedConstStructDecl : Inhabited ConstStructDecl :=
  ⟨{ ty := .void, name := "", init := .strLit "" }⟩
public instance instInhabitedDecl : Inhabited Decl := ⟨.pragma .fidelity⟩
public instance instInhabitedTranslationUnit : Inhabited TranslationUnit := ⟨{ decls := [] }⟩
public instance instInhabitedConstInt : Inhabited ConstInt := ⟨{ val := 0 }⟩

public instance instBEqIntSuffix : BEq IntSuffix := ⟨IntSuffix.beq⟩
public instance instBEqUnaryOp : BEq UnaryOp := ⟨UnaryOp.beq⟩
public instance instBEqBinOp : BEq BinOp := ⟨BinOp.beq⟩

mutual
public def C0Type.beq (a b : C0Type) : Bool :=
  match a, b with
  | .void, .void | .bool, .bool | .f32, .f32 | .f64, .f64
  | .v4f64, .v4f64 | .v8f64, .v8f64 => true
  | .int s1 b1, .int s2 b2 => s1 == s2 && b1 == b2
  | .ptr e1, .ptr e2 => C0Type.beq e1 e2
  | .fnPtr r1 p1, .fnPtr r2 p2 => C0Type.beq r1 r2 && beqC0TypeList p1 p2
  | .array e1 l1, .array e2 l2 => C0Type.beq e1 e2 && l1 == l2
  | .structRef n1, .structRef n2 => n1 == n2
  | .unionRef n1, .unionRef n2 => n1 == n2
  | .typedefRef n1, .typedefRef n2 => n1 == n2
  | .anonAggregate u1 f1, .anonAggregate u2 f2 => u1 == u2 && beqFieldDeclList f1 f2
  | .tuple e1, .tuple e2 => beqC0TypeList e1 e2
  | _, _ => false
termination_by structural a

private def beqC0TypeList (a b : List C0Type) : Bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => C0Type.beq x y && beqC0TypeList xs ys
  | _, _ => false
termination_by structural a

public def FieldDecl.beq (a b : FieldDecl) : Bool :=
  match a, b with
  | ⟨n1, t1, w1⟩, ⟨n2, t2, w2⟩ => n1 == n2 && C0Type.beq t1 t2 && w1 == w2
termination_by structural a

private def beqFieldDeclList (a b : List FieldDecl) : Bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => FieldDecl.beq x y && beqFieldDeclList xs ys
  | _, _ => false
termination_by structural a
end

public instance instBEqC0Type : BEq C0Type := ⟨C0Type.beq⟩
public instance instBEqFieldDecl : BEq FieldDecl := ⟨FieldDecl.beq⟩

mutual
public def Expr.beq (a b : Expr) : Bool :=
  match a, b with
  | .intLit v1 s1 d1, .intLit v2 s2 d2 => v1 == v2 && IntSuffix.beq s1 s2 && d1 == d2
  | .floatLit b1, .floatLit b2 => b1 == b2
  | .boolLit b1, .boolLit b2 => b1 == b2
  | .null, .null => true
  | .var n1, .var n2 => n1 == n2
  | .cast t1 e1, .cast t2 e2 => C0Type.beq t1 t2 && Expr.beq e1 e2
  | .sizeofTy t1, .sizeofTy t2 => C0Type.beq t1 t2
  | .sizeofExpr e1, .sizeofExpr e2 => Expr.beq e1 e2
  | .offsetof t1 f1, .offsetof t2 f2 => C0Type.beq t1 t2 && f1 == f2
  | .unary o1 e1, .unary o2 e2 => UnaryOp.beq o1 o2 && Expr.beq e1 e2
  | .binary o1 l1 r1, .binary o2 l2 r2 =>
    BinOp.beq o1 o2 && Expr.beq l1 l2 && Expr.beq r1 r2
  | .ternary c1 t1 e1, .ternary c2 t2 e2 =>
    Expr.beq c1 c2 && Expr.beq t1 t2 && Expr.beq e1 e2
  | .field e1 f1, .field e2 f2 => Expr.beq e1 e2 && f1 == f2
  | .arrow e1 f1, .arrow e2 f2 => Expr.beq e1 e2 && f1 == f2
  | .index a1 i1, .index a2 i2 => Expr.beq a1 a2 && Expr.beq i1 i2
  | .call f1 a1, .call f2 a2 => f1 == f2 && beqExprList a1 a2
  | .callInd c1 a1, .callInd c2 a2 => Expr.beq c1 c2 && beqExprList a1 a2
  | _, _ => false
termination_by structural a

private def beqExprList (a b : List Expr) : Bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Expr.beq x y && beqExprList xs ys
  | _, _ => false
termination_by structural a
end

public instance instBEqExpr : BEq Expr := ⟨Expr.beq⟩

public def LVal.beq (a b : LVal) : Bool :=
  match a, b with
  | .var n1, .var n2 => n1 == n2
  | .deref p1, .deref p2 => Expr.beq p1 p2
  | .arrow p1 f1, .arrow p2 f2 => Expr.beq p1 p2 && f1 == f2
  | .index a1 i1, .index a2 i2 => Expr.beq a1 a2 && Expr.beq i1 i2
  | .dot b1 f1, .dot b2 f2 => LVal.beq b1 b2 && f1 == f2
  | _, _ => false
termination_by structural a

public instance instBEqLVal : BEq LVal := ⟨LVal.beq⟩

public def InitVal.beq (a b : InitVal) : Bool :=
  match a, b with
  | .expr e1, .expr e2 => Expr.beq e1 e2
  | .zeroInit, .zeroInit => true
  | _, _ => false

public instance instBEqInitVal : BEq InitVal := ⟨InitVal.beq⟩

public def CallTarget.beq (a b : CallTarget) : Bool :=
  match a, b with
  | .decl t1 n1, .decl t2 n2 => C0Type.beq t1 t2 && n1 == n2
  | .lval l1, .lval l2 => LVal.beq l1 l2
  | .discard, .discard => true
  | _, _ => false

public instance instBEqCallTarget : BEq CallTarget := ⟨CallTarget.beq⟩

mutual
public def SwitchArm.beq (a b : SwitchArm) : Bool :=
  match a, b with
  | ⟨v1, d1, b1⟩, ⟨v2, d2, b2⟩ => v1 == v2 && d1 == d2 && beqStmtList b1 b2
termination_by structural a

private def beqSwitchArmList (a b : List SwitchArm) : Bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => SwitchArm.beq x y && beqSwitchArmList xs ys
  | _, _ => false
termination_by structural a

private def beqStmtOpt (a b : Option Stmt) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => Stmt.beq x y
  | _, _ => false
termination_by structural a

private def beqStmtList (a b : List Stmt) : Bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Stmt.beq x y && beqStmtList xs ys
  | _, _ => false
termination_by structural a

public def Stmt.beq (a b : Stmt) : Bool :=
  match a, b with
  | .empty, .empty | .breakStmt, .breakStmt | .continueStmt, .continueStmt => true
  | .block s1, .block s2 => beqStmtList s1 s2
  | .decl t1 n1 i1, .decl t2 n2 i2 => C0Type.beq t1 t2 && n1 == n2 && InitVal.beq i1 i2
  | .assign l1 o1 r1, .assign l2 o2 r2 => LVal.beq l1 l2 && o1 == o2 && Expr.beq r1 r2
  | .incDec l1 b1, .incDec l2 b2 => LVal.beq l1 l2 && b1 == b2
  | .callStmt l1 f1 a1, .callStmt l2 f2 a2 =>
    listBeq CallTarget.beq l1 l2 && f1 == f2 && beqExprList a1 a2
  | .callIndStmt l1 c1 a1, .callIndStmt l2 c2 a2 =>
    listBeq CallTarget.beq l1 l2 && Expr.beq c1 c2 && beqExprList a1 a2
  | .ifStmt c1 t1 e1, .ifStmt c2 t2 e2 =>
    Expr.beq c1 c2 && Stmt.beq t1 t2 && beqStmtOpt e1 e2
  | .whileStmt c1 b1, .whileStmt c2 b2 => Expr.beq c1 c2 && Stmt.beq b1 b2
  | .doWhileStmt b1 c1, .doWhileStmt b2 c2 => Stmt.beq b1 b2 && Expr.beq c1 c2
  | .forStmt i1 c1 s1 b1, .forStmt i2 c2 s2 b2 =>
    beqStmtOpt i1 i2 && optBeq Expr.beq c1 c2 && beqStmtOpt s1 s2 && Stmt.beq b1 b2
  | .switchStmt s1 a1, .switchStmt s2 a2 => Expr.beq s1 s2 && beqSwitchArmList a1 a2
  | .retStmt v1, .retStmt v2 => beqExprList v1 v2
  | .gotoStmt l1, .gotoStmt l2 => l1 == l2
  | .labelStmt l1 s1, .labelStmt l2 s2 => l1 == l2 && Stmt.beq s1 s2
  | .assumeStmt c1, .assumeStmt c2 => Expr.beq c1 c2
  | .checkStmt c1 l1, .checkStmt c2 l2 => Expr.beq c1 c2 && l1 == l2
  | .assertStmt c1 l1, .assertStmt c2 l2 => Expr.beq c1 c2 && l1 == l2
  | .staticAssertStmt c1 m1, .staticAssertStmt c2 m2 => Expr.beq c1 c2 && m1 == m2
  | _, _ => false
termination_by structural a
end

public instance instBEqSwitchArm : BEq SwitchArm := ⟨SwitchArm.beq⟩
public instance instBEqStmt : BEq Stmt := ⟨Stmt.beq⟩

public def StructDecl.beq (a b : StructDecl) : Bool :=
  a.name == b.name && a.isUnion == b.isUnion && listBeq FieldDecl.beq a.fields b.fields

public instance instBEqStructDecl : BEq StructDecl := ⟨StructDecl.beq⟩

public def FnSig.beq (a b : FnSig) : Bool :=
  C0Type.beq a.retTy b.retTy && a.name == b.name &&
    listBeq (fun x y => C0Type.beq x.1 y.1 && x.2 == y.2) a.params b.params

public instance instBEqFnSig : BEq FnSig := ⟨FnSig.beq⟩

public def C0Pragma.beq (a b : C0Pragma) : Bool :=
  match a, b with
  | .upstream l1 f1, .upstream l2 f2 => l1 == l2 && f1 == f2
  | .fidelity, .fidelity | .extension, .extension => true
  | .bounded r1, .bounded r2 => r1 == r2
  | _, _ => false

public instance instBEqC0Pragma : BEq C0Pragma := ⟨C0Pragma.beq⟩

public def FnDef.beq (a b : FnDef) : Bool :=
  a.isStatic == b.isStatic && a.isInline == b.isInline && C0Type.beq a.retTy b.retTy &&
  a.name == b.name && listBeq (fun x y => C0Type.beq x.1 y.1 && x.2 == y.2) a.params b.params &&
  listBeq Stmt.beq a.body b.body && a.upstreamLoc == b.upstreamLoc &&
  a.upstreamFn == b.upstreamFn && a.isFidelity == b.isFidelity &&
  a.isExtension == b.isExtension && a.boundedReasons == b.boundedReasons &&
  a.boundedLoops == b.boundedLoops

public instance instBEqFnDef : BEq FnDef := ⟨FnDef.beq⟩

public def ConstTableInit.beq (a b : ConstTableInit) : Bool :=
  match a, b with
  | .exprs x, .exprs y => listBeq Expr.beq x y
  | .strLit x, .strLit y => x == y
  | _, _ => false

public instance instBEqConstTableInit : BEq ConstTableInit := ⟨ConstTableInit.beq⟩

public def ConstTableDecl.beq (a b : ConstTableDecl) : Bool :=
  C0Type.beq a.elemTy b.elemTy && a.name == b.name &&
    optBeq Expr.beq a.lenExpr b.lenExpr && ConstTableInit.beq a.init b.init

public instance instBEqConstTableDecl : BEq ConstTableDecl := ⟨ConstTableDecl.beq⟩

public def CallTableDecl.beq (a b : CallTableDecl) : Bool :=
  a.name == b.name && listBeq C0Type.beq a.paramTys b.paramTys &&
    C0Type.beq a.retTy b.retTy && a.targets == b.targets

public instance instBEqCallTableDecl : BEq CallTableDecl := ⟨CallTableDecl.beq⟩

mutual
public def ConstInitVal.beq (a b : ConstInitVal) : Bool :=
  match a, b with
  | .expr x, .expr y => Expr.beq x y
  | .strLit x, .strLit y => x == y
  | .brace x, .brace y => beqConstInitList x y
  | _, _ => false
termination_by structural a

private def beqConstInitList (a b : List (Option String × ConstInitVal)) : Bool :=
  match a, b with
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 => k1 == k2 && ConstInitVal.beq v1 v2 && beqConstInitList r1 r2
  | _, _ => false
termination_by structural a
end

public instance instBEqConstInitVal : BEq ConstInitVal := ⟨ConstInitVal.beq⟩

public def ConstStructDecl.beq (a b : ConstStructDecl) : Bool :=
  C0Type.beq a.ty b.ty && a.name == b.name && ConstInitVal.beq a.init b.init &&
    optBeq Expr.beq a.lenExpr b.lenExpr && a.isGlobal == b.isGlobal

public instance instBEqConstStructDecl : BEq ConstStructDecl := ⟨ConstStructDecl.beq⟩

public def Decl.beq (a b : Decl) : Bool :=
  match a, b with
  | .typedef n1 t1, .typedef n2 t2 => n1 == n2 && C0Type.beq t1 t2
  | .structDef x, .structDef y => StructDecl.beq x y
  | .fnDecl x, .fnDecl y => FnSig.beq x y
  | .fnDef x, .fnDef y => FnDef.beq x y
  | .enumConsts x, .enumConsts y => x == y
  | .constTable x, .constTable y => ConstTableDecl.beq x y
  | .constStruct x, .constStruct y => ConstStructDecl.beq x y
  | .staticAssert c1 m1, .staticAssert c2 m2 => Expr.beq c1 c2 && m1 == m2
  | .pragma x, .pragma y => C0Pragma.beq x y
  | _, _ => false

public instance instBEqDecl : BEq Decl := ⟨Decl.beq⟩

public def TranslationUnit.beq (a b : TranslationUnit) : Bool :=
  listBeq Decl.beq a.decls b.decls && listBeq CallTableDecl.beq a.callTables b.callTables

public instance instBEqTranslationUnit : BEq TranslationUnit := ⟨TranslationUnit.beq⟩

public def ConstInt.beq (a b : ConstInt) : Bool :=
  a.isBool == b.isBool && a.signed == b.signed && a.bits == b.bits && a.val == b.val

public instance instBEqConstInt : BEq ConstInt := ⟨ConstInt.beq⟩

public def IntSuffix.reprPrec (s : IntSuffix) (_ : Nat) : Std.Format :=
  .text (IntSuffix.casesOn s "none" "u" "l" "ul" "ll" "ull")

public def UnaryOp.reprPrec (o : UnaryOp) (_ : Nat) : Std.Format :=
  .text (UnaryOp.casesOn o "neg" "pos" "bitnot" "lognot" "deref" "addrOf")

public def BinOp.reprPrec (o : BinOp) (_ : Nat) : Std.Format :=
  .text (BinOp.casesOn o "add" "sub" "mul" "div" "mod" "bitand" "bitor" "bitxor" "shl" "shr"
    "eq" "ne" "lt" "le" "gt" "ge" "logand" "logor")

mutual
private def fmtC0Type : C0Type → String
  | .void => "void"
  | .bool => "bool"
  | .int s b => (if s then "i" else "u") ++ toString b
  | .f32 => "f32"
  | .f64 => "f64"
  | .v4f64 => "v4f64"
  | .v8f64 => "v8f64"
  | .ptr e => s!"ptr({fmtC0Type e})"
  | .fnPtr r ps => s!"fnPtr({fmtC0TypeList ps} -> {fmtC0Type r})"
  | .array e l => s!"array({fmtC0Type e}, {l})"
  | .structRef n => s!"struct {n}"
  | .unionRef n => s!"union {n}"
  | .typedefRef n => s!"typedef {n}"
  | .anonAggregate u fs => (if u then "union{" else "struct{") ++ fmtFieldList fs ++ "}"
  | .tuple es => s!"tuple({fmtC0TypeList es})"

private def fmtC0TypeList : List C0Type → String
  | [] => ""
  | [x] => fmtC0Type x
  | x :: xs => fmtC0Type x ++ ", " ++ fmtC0TypeList xs

private def fmtFieldDecl : FieldDecl → String
  | ⟨n, ty, _⟩ => s!"{n.getD "_"}:{fmtC0Type ty}"

private def fmtFieldList : List FieldDecl → String
  | [] => ""
  | [x] => fmtFieldDecl x
  | x :: xs => fmtFieldDecl x ++ "; " ++ fmtFieldList xs
end

private def fmtIntSuffix (s : IntSuffix) : String :=
  IntSuffix.casesOn s "" "u" "l" "ul" "ll" "ull"

private def fmtUnaryOp (o : UnaryOp) : String :=
  UnaryOp.casesOn o "neg" "pos" "bitnot" "lognot" "deref" "addrOf"

private def fmtBinOp (o : BinOp) : String :=
  BinOp.casesOn o "add" "sub" "mul" "div" "mod" "bitand" "bitor" "bitxor" "shl" "shr"
    "eq" "ne" "lt" "le" "gt" "ge" "logand" "logor"

mutual
private def fmtExpr : Expr → String
  | .intLit v s _ => s!"{v}{fmtIntSuffix s}"
  | .floatLit b => s!"float({b})"
  | .boolLit b => toString b
  | .null => "null"
  | .var n => n
  | .cast t e => s!"({fmtC0Type t}){fmtExpr e}"
  | .sizeofTy t => s!"sizeof({fmtC0Type t})"
  | .sizeofExpr e => s!"sizeof({fmtExpr e})"
  | .offsetof t f => s!"offsetof({fmtC0Type t}, {f})"
  | .unary o e => s!"{fmtUnaryOp o}({fmtExpr e})"
  | .binary o l r => s!"{fmtBinOp o}({fmtExpr l}, {fmtExpr r})"
  | .ternary c t e => s!"({fmtExpr c} ? {fmtExpr t} : {fmtExpr e})"
  | .field e f => s!"{fmtExpr e}.{f}"
  | .arrow e f => s!"{fmtExpr e}->{f}"
  | .index a i => s!"{fmtExpr a}[{fmtExpr i}]"
  | .call f as => s!"{f}({fmtExprList as})"
  | .callInd c as => s!"({fmtExpr c})({fmtExprList as})"

private def fmtExprList : List Expr → String
  | [] => ""
  | [x] => fmtExpr x
  | x :: xs => fmtExpr x ++ ", " ++ fmtExprList xs
end

private def fmtLVal : LVal → String
  | .var n => n
  | .deref p => s!"*{fmtExpr p}"
  | .arrow p f => s!"{fmtExpr p}->{f}"
  | .index a i => s!"{fmtExpr a}[{fmtExpr i}]"
  | .dot b f => s!"{fmtLVal b}.{f}"

private def fmtInitVal : InitVal → String
  | .expr e => fmtExpr e
  | .zeroInit => "{0}"

private def fmtCallTarget : CallTarget → String
  | .decl t n => s!"{fmtC0Type t} {n}"
  | .lval l => fmtLVal l
  | .discard => "_"

private def fmtStmt (s : Stmt) : String :=
  Stmt.casesOn s "empty" (fun _ => "block{...}")
    (fun t n _ => s!"decl({fmtC0Type t} {n})")
    (fun l _ r => s!"assign({fmtLVal l}, {fmtExpr r})")
    (fun l b => s!"incDec({fmtLVal l}, {b})")
    (fun _ f _ => s!"callStmt({f})")
    (fun _ c _ => s!"callIndStmt({fmtExpr c})")
    (fun c _ _ => s!"if({fmtExpr c})")
    (fun c _ => s!"while({fmtExpr c})")
    (fun _ c => s!"doWhile({fmtExpr c})")
    (fun _ _ _ _ => "for(...)")
    (fun e _ => s!"switch({fmtExpr e})")
    "break" "continue"
    (fun vs => s!"return({fmtExprList vs})")
    (fun l => s!"goto {l}")
    (fun l _ => s!"label {l}")
    (fun c => s!"assume({fmtExpr c})")
    (fun c l => s!"check({fmtExpr c}@{l})")
    (fun c l => s!"assert({fmtExpr c}@{l})")
    (fun c m => s!"static_assert({fmtExpr c}, {m})")

private def fmtConstInitVal : ConstInitVal → String
  | .expr e => fmtExpr e
  | .strLit s => s!"\"{s}\""
  | .brace _ => "{...}"

private def fmtPragma : C0Pragma → String
  | .upstream l f => s!"upstream({l}, {f})"
  | .fidelity => "fidelity"
  | .extension => "extension"
  | .bounded r => s!"bounded({r})"

private def fmtDecl : Decl → String
  | .typedef n t => s!"typedef {n} = {fmtC0Type t}"
  | .structDef sd => s!"{(if sd.isUnion then "union " else "struct ") ++ sd.name}"
  | .fnDecl sg => s!"fnDecl {sg.name}"
  | .fnDef fn => s!"fnDef {fn.name}"
  | .enumConsts xs => s!"enum({xs.length})"
  | .constTable td => s!"constTable {td.name}"
  | .constStruct sd => s!"constStruct {sd.name}"
  | .staticAssert c m => s!"staticAssert({fmtExpr c}, {m})"
  | .pragma p => s!"pragma({fmtPragma p})"

public def C0Type.reprPrec (x : C0Type) (_ : Nat) : Std.Format := .text (fmtC0Type x)
public def FieldDecl.reprPrec (x : FieldDecl) (_ : Nat) : Std.Format := .text (fmtFieldDecl x)
public def Expr.reprPrec (x : Expr) (_ : Nat) : Std.Format := .text (fmtExpr x)
public def LVal.reprPrec (x : LVal) (_ : Nat) : Std.Format := .text (fmtLVal x)
public def InitVal.reprPrec (x : InitVal) (_ : Nat) : Std.Format := .text (fmtInitVal x)
public def CallTarget.reprPrec (x : CallTarget) (_ : Nat) : Std.Format := .text (fmtCallTarget x)
public def SwitchArm.reprPrec (a : SwitchArm) (_ : Nat) : Std.Format :=
  .text s!"SwitchArm({a.vals}, def={a.hasDefault}, n={a.body.length})"
public def Stmt.reprPrec (x : Stmt) (_ : Nat) : Std.Format := .text (fmtStmt x)
public def StructDecl.reprPrec (s : StructDecl) (_ : Nat) : Std.Format :=
  .text s!"{(if s.isUnion then "union " else "struct ") ++ s.name}"
public def FnSig.reprPrec (s : FnSig) (_ : Nat) : Std.Format :=
  .text s!"FnSig({s.name} -> {fmtC0Type s.retTy})"
public def C0Pragma.reprPrec (x : C0Pragma) (_ : Nat) : Std.Format := .text (fmtPragma x)
public def FnDef.reprPrec (f : FnDef) (_ : Nat) : Std.Format :=
  .text s!"FnDef({f.name} -> {fmtC0Type f.retTy})"
public def ConstTableInit.reprPrec (x : ConstTableInit) (_ : Nat) : Std.Format :=
  .text (match x with | .exprs es => s!"exprs({es.length})" | .strLit s => s!"\"{s}\"")
public def ConstTableDecl.reprPrec (t : ConstTableDecl) (_ : Nat) : Std.Format :=
  .text s!"ConstTable({t.name} : {fmtC0Type t.elemTy})"
public def CallTableDecl.reprPrec (t : CallTableDecl) (_ : Nat) : Std.Format :=
  .text s!"CallTable({t.name} -> {fmtC0Type t.retTy})"
public def ConstInitVal.reprPrec (x : ConstInitVal) (_ : Nat) : Std.Format :=
  .text (fmtConstInitVal x)
public def ConstStructDecl.reprPrec (s : ConstStructDecl) (_ : Nat) : Std.Format :=
  .text s!"ConstStruct({s.name} : {fmtC0Type s.ty})"
public def Decl.reprPrec (x : Decl) (_ : Nat) : Std.Format := .text (fmtDecl x)
public def TranslationUnit.reprPrec (u : TranslationUnit) (_ : Nat) : Std.Format :=
  .text s!"TranslationUnit({String.intercalate ", " (u.decls.map fmtDecl)})"
public def ConstInt.reprPrec (c : ConstInt) (_ : Nat) : Std.Format :=
  .text s!"ConstInt(b={c.isBool}, s={c.signed}, w={c.bits}, v={c.val})"

public instance instReprIntSuffix : Repr IntSuffix := ⟨IntSuffix.reprPrec⟩
public instance instReprUnaryOp : Repr UnaryOp := ⟨UnaryOp.reprPrec⟩
public instance instReprBinOp : Repr BinOp := ⟨BinOp.reprPrec⟩
public instance instReprC0Type : Repr C0Type := ⟨C0Type.reprPrec⟩
public instance instReprFieldDecl : Repr FieldDecl := ⟨FieldDecl.reprPrec⟩
public instance instReprExpr : Repr Expr := ⟨Expr.reprPrec⟩
public instance instReprLVal : Repr LVal := ⟨LVal.reprPrec⟩
public instance instReprInitVal : Repr InitVal := ⟨InitVal.reprPrec⟩
public instance instReprCallTarget : Repr CallTarget := ⟨CallTarget.reprPrec⟩
public instance instReprSwitchArm : Repr SwitchArm := ⟨SwitchArm.reprPrec⟩
public instance instReprStmt : Repr Stmt := ⟨Stmt.reprPrec⟩
public instance instReprStructDecl : Repr StructDecl := ⟨StructDecl.reprPrec⟩
public instance instReprFnSig : Repr FnSig := ⟨FnSig.reprPrec⟩
public instance instReprC0Pragma : Repr C0Pragma := ⟨C0Pragma.reprPrec⟩
public instance instReprFnDef : Repr FnDef := ⟨FnDef.reprPrec⟩
public instance instReprConstTableInit : Repr ConstTableInit := ⟨ConstTableInit.reprPrec⟩
public instance instReprConstTableDecl : Repr ConstTableDecl := ⟨ConstTableDecl.reprPrec⟩
public instance instReprCallTableDecl : Repr CallTableDecl := ⟨CallTableDecl.reprPrec⟩
public instance instReprConstInitVal : Repr ConstInitVal := ⟨ConstInitVal.reprPrec⟩
public instance instReprConstStructDecl : Repr ConstStructDecl := ⟨ConstStructDecl.reprPrec⟩
public instance instReprDecl : Repr Decl := ⟨Decl.reprPrec⟩
public instance instReprTranslationUnit : Repr TranslationUnit := ⟨TranslationUnit.reprPrec⟩
public instance instReprConstInt : Repr ConstInt := ⟨ConstInt.reprPrec⟩

end LeanQbe.T.Frontend.C0
