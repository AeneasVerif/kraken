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

public section

namespace LeanQbe.T.Frontend.C0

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
    deriving BEq, Inhabited

  /-- A field inside a `struct` or `union`, optionally a bitfield `: width`. -/
  structure FieldDecl : Type where
    name : Option String
    ty : C0Type
    bitWidth : Option Nat := none
    deriving BEq, Inhabited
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
  deriving BEq, Inhabited

/-- Unary operators. -/
inductive UnaryOp : Type
  | neg | pos | bitnot | lognot | deref | addrOf
  deriving BEq, Inhabited

/-- Binary operators. -/
inductive BinOp : Type
  | add | sub | mul | div | mod
  | bitand | bitor | bitxor | shl | shr
  | eq | ne | lt | le | gt | ge
  | logand | logor
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Assignable lvalues (locals or memory locations). -/
inductive LVal : Type
  | var (name : String)
  | deref (ptr : Expr)
  | arrow (ptr : Expr) (fld : String)
  | index (arr idx : Expr)
  | dot (base : LVal) (fld : String)
  deriving BEq, Inhabited

/-- Local variable initializer (`= expr` or `= {0}`). -/
inductive InitVal : Type
  | expr (e : Expr)
  | zeroInit
  deriving BEq, Inhabited

/-- Output target in a multi-return call statement (`decl`, assignable `lval`, or `_` `discard`). -/
inductive CallTarget : Type
  | decl (ty : C0Type) (name : String)
  | lval (lv : LVal)
  | discard
  deriving BEq, Inhabited

mutual
  /-- An ordered `switch` arm (`case`/`default` labels + body; falls through unless exited). -/
  structure SwitchArm : Type where
    vals : List Int
    hasDefault : Bool := false
    body : List Stmt
    deriving BEq, Inhabited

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
    deriving BEq, Inhabited
end

/-- Named `struct` or `union` definition. -/
structure StructDecl : Type where
  name : String
  isUnion : Bool
  fields : List FieldDecl
  deriving BEq, Inhabited

/-- Function signature (prototype / extern declaration). -/
structure FnSig : Type where
  retTy : C0Type
  name : String
  params : List (C0Type × Option String)
  deriving BEq, Inhabited

/-- Pragmas supported by C0: upstream provenance, fidelity tag, extension tag,
or bounded loop justification. -/
inductive C0Pragma : Type
  | upstream (loc : String) (fnName : Option String := none)
  | fidelity
  | extension
  | bounded (reason : String)
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Initializer for a top-level read-only `static const` C0 array table. -/
inductive ConstTableInit : Type
  | exprs (items : List Expr)
  | strLit (s : String)
  deriving BEq, Inhabited

/-- Top-level inline `static const` lookup table declaration (`T tbl[N] = {...};`). -/
structure ConstTableDecl : Type where
  elemTy : C0Type
  name : String
  lenExpr : Option Expr := none
  init : ConstTableInit
  deriving BEq, Inhabited

/-- Top-level `call_table` jump-table declaration:
`call_table tbl : (T_1, ..., T_n) -> (R_1, ..., R_k) = { f_0, ..., f_{m-1} };` -/
structure CallTableDecl : Type where
  name : String
  paramTys : List C0Type
  retTy : C0Type
  targets : List String
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Top-level `static const` struct, function-pointer, or array declaration. -/
structure ConstStructDecl : Type where
  ty : C0Type
  name : String
  init : ConstInitVal
  lenExpr : Option Expr := none
  isGlobal : Bool := false
  deriving BEq, Inhabited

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
  deriving BEq, Inhabited

/-- Parsed C0 translation unit. -/
structure TranslationUnit : Type where
  decls : List Decl
  callTables : List CallTableDecl := []
  deriving BEq, Inhabited

@[expose] def evalConstBitOp (op : BinOp) (va vb : Int) : Int :=
  if va >= 0 && vb >= 0 then
    match op with
    | .bitand => Int.ofNat (Nat.land va.toNat vb.toNat)
    | .bitor => Int.ofNat (Nat.lor va.toNat vb.toNat)
    | _ => Int.ofNat (Nat.xor va.toNat vb.toNat)
  else
    let ba := BitVec.ofInt 64 va
    let bb := BitVec.ofInt 64 vb
    match op with
    | .bitand => (ba &&& bb).toInt
    | .bitor => (ba ||| bb).toInt
    | _ => (ba ^^^ bb).toInt

/-- Evaluate a binary operator on compile-time integer constant values. -/
@[expose] def evalConstBinOp (op : BinOp) (va vb : Int) : Except String Int :=
  match op with
  | .add => pure (va + vb)
  | .sub => pure (va - vb)
  | .mul => pure (va * vb)
  | .div =>
    if vb == 0 then throw "division by zero in constant expression"
    else pure (Int.tdiv va vb)
  | .mod =>
    if vb == 0 then throw "modulo by zero in constant expression"
    else pure (Int.tmod va vb)
  | .shl =>
    if vb < 0 then throw "negative shift in constant expression"
    else pure (va * Int.ofNat (2 ^ vb.toNat))
  | .shr =>
    if vb < 0 then throw "negative shift in constant expression"
    else pure (va / Int.ofNat (2 ^ vb.toNat))
  | .bitand | .bitor | .bitxor => pure (evalConstBitOp op va vb)
  | .eq => pure (if va == vb then 1 else 0)
  | .ne => pure (if va != vb then 1 else 0)
  | .lt => pure (if va < vb then 1 else 0)
  | .le => pure (if va <= vb then 1 else 0)
  | .gt => pure (if va > vb then 1 else 0)
  | .ge => pure (if va >= vb then 1 else 0)
  | .logand => pure (if va != 0 && vb != 0 then 1 else 0)
  | .logor => pure (if va != 0 || vb != 0 then 1 else 0)

/-- Typed compile-time integer value carrying C99/C++ signedness and bit-width. -/
structure ConstInt : Type where
  isBool : Bool := false
  signed : Bool := true
  bits : Nat := 32
  val : Int
  deriving BEq, Inhabited, Repr

@[expose] def normConstSignedBits (signed : Bool) (bits : Nat) (v : Int) : Int :=
  if bits == 0 then v
  else if signed then (BitVec.ofInt bits v).toInt
  else Int.ofNat (BitVec.ofInt bits v).toNat

@[expose] def constIntOfSignedBits (signed : Bool) (bits : Nat) (v : Int) : ConstInt :=
  { isBool := false, signed, bits, val := normConstSignedBits signed bits v }

@[expose] def constIntOfBool (b : Bool) : ConstInt :=
  { isBool := true, signed := false, bits := 1, val := if b then 1 else 0 }

@[expose] def constIntOfLit (v : Int) (suf : IntSuffix) (isDec : Bool) : ConstInt :=
  match suf with
  | .ull | .ul => constIntOfSignedBits false 64 v
  | .ll | .l =>
    if !isDec && v > (2 ^ 63 - 1 : Int) then constIntOfSignedBits false 64 v
    else constIntOfSignedBits true 64 v
  | .u =>
    if v >= 0 && v < (2 ^ 32 : Int) then constIntOfSignedBits false 32 v
    else constIntOfSignedBits false 64 v
  | .none =>
    if isDec then
      if v >= -(2 ^ 31 : Int) && v < (2 ^ 31 : Int) then constIntOfSignedBits true 32 v
      else if v >= -(2 ^ 63 : Int) && v < (2 ^ 63 : Int) then constIntOfSignedBits true 64 v
      else constIntOfSignedBits false 64 v
    else
      if v >= -(2 ^ 31 : Int) && v < (2 ^ 31 : Int) then constIntOfSignedBits true 32 v
      else if v >= 0 && v < (2 ^ 32 : Int) then constIntOfSignedBits false 32 v
      else if v >= -(2 ^ 63 : Int) && v < (2 ^ 63 : Int) then constIntOfSignedBits true 64 v
      else constIntOfSignedBits false 64 v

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
  match ty with
  | .bool => pure (constIntOfBool (v != 0))
  | .int s w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then pure (constIntOfSignedBits s w v)
    else throw s!"unsupported integer width {w} in constant cast"
  | .ptr _ | .fnPtr _ _ => pure (constIntOfSignedBits false 64 v)
  | .typedefRef nm => throw s!"unresolved typedef '{nm}' in constant cast"
  | _ => throw "unsupported cast target in integer constant expression"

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
  match op with
  | .pos => pure c.promote
  | .neg =>
    let p := c.promote
    checkConstIntRange p.signed p.bits (-p.val) "unary '-'"
  | .bitnot =>
    let p := c.promote
    let bv := ~~~(BitVec.ofInt p.bits p.val)
    let rv := if p.signed then bv.toInt else Int.ofNat bv.toNat
    pure { isBool := false, signed := p.signed, bits := p.bits, val := rv }
  | .lognot =>
    pure (constIntOfSignedBits true 32 (if c.val == 0 then 1 else 0))
  | _ => throw "unsupported unary operator in constant expression"

@[expose] def evalConstIntBinary (op : BinOp) (ca cb : ConstInt) : Except String ConstInt :=
  match op with
  | .shl =>
    let pa := ca.promote
    let pb := cb.promote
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
  | .shr =>
    let pa := ca.promote
    let pb := cb.promote
    if pb.val < 0 || pb.val >= Int.ofNat pa.bits then
      throw s!"shift count {pb.val} out of range [0, {pa.bits}) in constant expression"
    else
      let rv :=
        if pa.signed then ((BitVec.ofInt pa.bits pa.val).sshiftRight pb.val.toNat).toInt
        else Int.ofNat ((BitVec.ofNat pa.bits pa.val.toNat) >>> pb.val.toNat).toNat
      pure { isBool := false, signed := pa.signed, bits := pa.bits, val := rv }
  | _ =>
    let pa := ca.promote
    let pb := cb.promote
    let (cs, cw) := usualArithSignedBits pa.signed pa.bits pb.signed pb.bits
    let va := normConstSignedBits cs cw pa.val
    let vb := normConstSignedBits cs cw pb.val
    match op with
    | .add => checkConstIntRange cs cw (va + vb) "'+'"
    | .sub => checkConstIntRange cs cw (va - vb) "'-'"
    | .mul => checkConstIntRange cs cw (va * vb) "'*'"
    | .div =>
      if vb == 0 then throw "division by zero in constant expression"
      else if cs && cw > 0 && vb == -1 && va == -(Int.ofNat (2 ^ (cw - 1))) then
        throw s!"signed integer overflow in constant expression ('/' on i{cw} min / -1)"
      else pure (constIntOfSignedBits cs cw (Int.tdiv va vb))
    | .mod =>
      if vb == 0 then throw "modulo by zero in constant expression"
      else if cs && cw > 0 && vb == -1 && va == -(Int.ofNat (2 ^ (cw - 1))) then
        throw s!"signed integer overflow in constant expression ('%' on i{cw} min % -1)"
      else pure (constIntOfSignedBits cs cw (Int.tmod va vb))
    | .bitand =>
      let bv := BitVec.ofInt cw va &&& BitVec.ofInt cw vb
      pure { isBool := false, signed := cs, bits := cw
             val := if cs then bv.toInt else Int.ofNat bv.toNat }
    | .bitor =>
      let bv := BitVec.ofInt cw va ||| BitVec.ofInt cw vb
      pure { isBool := false, signed := cs, bits := cw
             val := if cs then bv.toInt else Int.ofNat bv.toNat }
    | .bitxor =>
      let bv := BitVec.ofInt cw va ^^^ BitVec.ofInt cw vb
      pure { isBool := false, signed := cs, bits := cw
             val := if cs then bv.toInt else Int.ofNat bv.toNat }
    | .eq => pure (constIntOfSignedBits true 32 (if va == vb then 1 else 0))
    | .ne => pure (constIntOfSignedBits true 32 (if va != vb then 1 else 0))
    | .lt => pure (constIntOfSignedBits true 32 (if va < vb then 1 else 0))
    | .le => pure (constIntOfSignedBits true 32 (if va <= vb then 1 else 0))
    | .gt => pure (constIntOfSignedBits true 32 (if va > vb then 1 else 0))
    | .ge => pure (constIntOfSignedBits true 32 (if va >= vb then 1 else 0))
    | .logand => pure (constIntOfSignedBits true 32 (if va != 0 && vb != 0 then 1 else 0))
    | .logor => pure (constIntOfSignedBits true 32 (if va != 0 || vb != 0 then 1 else 0))
    | .shl | .shr => pure (constIntOfSignedBits cs cw va)

@[expose] partial def inferConstExprSignedBits (lookupConst : String → Option Int) :
    Expr → Option (Bool × Nat)
  | .intLit v suf isDec =>
    let c := constIntOfLit v suf isDec
    some (c.signed, c.bits)
  | .boolLit _ => some (false, 1)
  | .var nm =>
    (lookupConst nm).map fun v =>
      let c := constIntOfLit v .none true
      (c.signed, c.bits)
  | .cast .bool _ => some (false, 1)
  | .cast (.int s w) _ => some (s, w)
  | .cast (.ptr _) _ | .cast (.fnPtr _ _) _ => some (false, 64)
  | .sizeofTy _ | .sizeofExpr _ | .offsetof _ _ => some (false, 64)
  | .unary .lognot _ => some (true, 32)
  | .unary .pos sub | .unary .neg sub | .unary .bitnot sub =>
    (inferConstExprSignedBits lookupConst sub).map fun (s, w) =>
      if w < 32 then (true, 32) else (s, w)
  | .binary op a b =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => some (true, 32)
    | .shl | .shr =>
      (inferConstExprSignedBits lookupConst a).map fun (s, w) =>
        if w < 32 then (true, 32) else (s, w)
    | _ =>
      match inferConstExprSignedBits lookupConst a, inferConstExprSignedBits lookupConst b with
      | some (s1, w1), some (s2, w2) => some (usualArithSignedBits s1 w1 s2 w2)
      | _, _ => none
  | .ternary _ t e =>
    match inferConstExprSignedBits lookupConst t, inferConstExprSignedBits lookupConst e with
    | some (s1, w1), some (s2, w2) => some (usualArithSignedBits s1 w1 s2 w2)
    | _, _ => none
  | _ => none

@[expose] partial def evalConstIntTypedWith (lookupConst : String → Option Int)
    (onSpecial : Expr → Except String Int) : Expr → Except String ConstInt
  | .intLit v suf isDec => pure (constIntOfLit v suf isDec)
  | .boolLit b => pure (constIntOfBool b)
  | .var nm =>
    match lookupConst nm with
    | some v => pure (constIntOfLit v .none true)
    | none => throw s!"unknown constant '{nm}' in integer constant expression"
  | .cast ty e => do
    let c ← evalConstIntTypedWith lookupConst onSpecial e
    constIntCastC0 ty c.val
  | .unary op e => do
    let c ← evalConstIntTypedWith lookupConst onSpecial e
    evalConstIntUnary op c
  | .binary .logand a b => do
    let ca ← evalConstIntTypedWith lookupConst onSpecial a
    if ca.val == 0 then pure (constIntOfSignedBits true 32 0)
    else do
      let cb ← evalConstIntTypedWith lookupConst onSpecial b
      pure (constIntOfSignedBits true 32 (if cb.val != 0 then 1 else 0))
  | .binary .logor a b => do
    let ca ← evalConstIntTypedWith lookupConst onSpecial a
    if ca.val != 0 then pure (constIntOfSignedBits true 32 1)
    else do
      let cb ← evalConstIntTypedWith lookupConst onSpecial b
      pure (constIntOfSignedBits true 32 (if cb.val != 0 then 1 else 0))
  | .binary op a b => do
    let ca ← evalConstIntTypedWith lookupConst onSpecial a
    let cb ← evalConstIntTypedWith lookupConst onSpecial b
    evalConstIntBinary op ca cb
  | .ternary c t e => do
    let vc ← evalConstIntTypedWith lookupConst onSpecial c
    let (chosen, otherE) := if vc.val != 0 then (t, e) else (e, t)
    let res ← evalConstIntTypedWith lookupConst onSpecial chosen
    match inferConstExprSignedBits lookupConst otherE with
    | some (os, ow) =>
      let pr := res.promote
      let (cs, cw) := usualArithSignedBits pr.signed pr.bits os ow
      pure (constIntOfSignedBits cs cw pr.val)
    | none => pure res
  | e => do
    let v ← onSpecial e
    if v >= 0 && v < (2 ^ 64 : Int) then pure (constIntOfSignedBits false 64 v)
    else pure (constIntOfLit v .none true)

/-- Shared integer constant-expression evaluator parameterized by constant lookup and
layout-dependent leaf evaluation (`sizeof`, `offsetof`). -/
@[expose] partial def evalConstIntWith (lookupConst : String → Option Int)
    (onSpecial : Expr → Except String Int) (e : Expr) : Except String Int := do
  pure (← evalConstIntTypedWith lookupConst onSpecial e).val


section ReprInstances
open LeanQbe.T.Frontend.C0
deriving instance Repr for C0Type, FieldDecl, IntSuffix, UnaryOp, BinOp,
  Expr, LVal, InitVal, CallTarget, SwitchArm, Stmt, StructDecl, FnSig,
  C0Pragma, FnDef, ConstTableInit, ConstTableDecl, CallTableDecl,
  ConstInitVal, ConstStructDecl, Decl, TranslationUnit
end ReprInstances

end LeanQbe.T.Frontend.C0
