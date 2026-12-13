module

public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C0 Lowering Core IR, Monad, Type & Memory Helpers (`LowerBase`)

Shared lowered IR (`LVar`, `LArg`, `LOp`, `LExpr`, `LFn`, `LModule`, `FnShape`), lowering state/ctx
(`LowerCtx`, `LowerState`, `LowerM`), local environment helpers, C0 scalar/aggregate type lowering
and ABI checks (`checkMultiRetAbi`), memory/bitfield read/write helpers, and `promoteExitCalls`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-! ## Lowered IR (`LExpr` / `LFn`) & `#c0_shape` Metadata -/

structure LVar : Type where
  id : Nat
  name : String
  ty : Ty
  deriving Repr, BEq, Inhabited

inductive LArg : Type
  | var (id : Nat) (ty : Ty)
  | imm (t : Ty) (v : Val t)
  deriving Repr, Inhabited

def LArg.ty : LArg → Ty
  | .var _ t => t
  | .imm t _ => t

structure LOp : Type where
  rs : List Ty
  sig : List Ty
  code : OpCode sig rs
  args : List LArg

inductive LExpr : Type
  | let_ (op : LOp) (binders : List LVar) (k : LExpr)
  | load (t : Ty) (addr : LArg) (binder : LVar) (k : LExpr)
  | store (t : Ty) (val addr : LArg) (k : LExpr)
  | call (f : Sym) (as bs : List Ty) (args : List LArg) (binders : List LVar) (k : LExpr)
  | jnz (c : LArg) (t e : LExpr)
  | jump (lblId : Nat) (ts : List Ty) (args : List LArg)
  | ret (rs : List Ty) (args : List LArg)
  | exit (f : Sym) (as : List Ty) (args : List LArg)
  | hlt
  | group (blocks : List (Nat × List LVar × LExpr)) (k : LExpr)
  | callTable (tbl : CallTable) (as bs : List Ty) (idx : LArg) (args : List LArg)
      (binders : List LVar) (k : LExpr)
  | roAddr (sym : Sym) (binder : LVar) (k : LExpr)
  | fnAddr (sym : Sym) (binder : LVar) (k : LExpr)
  | callInd (as bs : List Ty) (fp : LArg) (args : List LArg) (binders : List LVar) (k : LExpr)
  | stackalloc (size align : Nat) (ptr : LVar) (doneLbl : Nat) (outs : List LVar)
      (body : LExpr) (k : LExpr)

structure GroupShape : Type where
  kind : String
  label : String
  params : List (String × Ty)
  deriving Repr, BEq, Inhabited

structure FnShape : Type where
  name : String
  params : List (String × Ty)
  rets : List Ty
  groups : List GroupShape
  deriving Repr, BEq, Inhabited

def FnShape.format (s : FnShape) : String :=
  let ps := String.intercalate ", " (s.params.map fun (nm, t) => s!"{nm} : {repr t}")
  let rs := String.intercalate ", " (s.rets.map fun t => s!"{repr t}")
  let gs := s.groups.map fun g =>
    let gps := String.intercalate ", " (g.params.map fun (nm, t) => s!"{nm} : {repr t}")
    s!"  {g.kind} @{g.label} ({gps})"
  s!"fn {s.name}({ps}) -> [{rs}]" ++
    (if gs.isEmpty then "" else "\n" ++ String.intercalate "\n" gs)

structure LFn : Type where
  name : Sym
  params : List LVar
  rs : List Ty
  body : LExpr
  shape : FnShape

structure LModule : Type where
  fns : List LFn
  externs : List Extern
  exits : List Sym
  callTables : List CallTable := []
  rodata : List RodataDef := []

/-- Byte width of one element of a `ResolvedConstTable` (`1` for `bool`/`i8`/`u8`,
`2`/`4`/`8` for 16/32/64-bit integer elements). -/
def ResolvedConstTable.elemBytes (tbl : ResolvedConstTable) : Nat :=
  if tbl.isBool then 1 else tbl.elemBits / 8

/-- Convert a resolved C0 `static const` byte/word/bool table into a PIC little-endian
`RodataDef` aligned to its element byte width (`1`/`2`/`4`/`8`). -/
def ResolvedConstTable.toRodataDef (tbl : ResolvedConstTable) (isGlobal : Bool := false) :
    RodataDef :=
  let eb := tbl.elemBytes
  let bs := tbl.vals.foldl (fun acc v =>
    (List.range eb).foldl (fun bAcc k =>
      bAcc.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xFF))) acc) ByteArray.empty
  RodataDef.ofBytes tbl.name bs (max 1 eb) isGlobal

/-- Resolved top-level `static const` struct / fn-ptr / relocatable array object lowered into
`LModule.rodata` (`.rodata` or `.data.rel.ro`). -/
structure ResolvedConstStruct : Type where
  name : String
  ty : C0Type
  rodata : RodataDef
  deriving Inhabited

/-- Resolved top-level `call_table` signature and target list for C0 lowering. -/
structure ResolvedCallTable : Type where
  tbl : CallTable
  paramTys : List C0Type
  retTy : C0Type
  asTys : List Ty
  bsTys : List Ty
  deriving Repr, Inhabited

/-! ## Lowering Monad & Environment -/

inductive VarVal : Type
  | scalar (c0ty : C0Type) (arg : LArg)
  | mem (c0ty : C0Type) (ptr : LArg)
  | pair16 (c0ty : C0Type) (lo hi : LArg)
  | tup (elems : List (C0Type × LArg))
  deriving Repr

structure EnvEntry : Type where
  declId : Nat
  name : String
  val : VarVal
  deriving Repr

abbrev LocalEnv := List EnvEntry

structure JumpTarget : Type where
  lblId : Nat
  vars : List (Nat × String × C0Type × Ty)
  overrideJump : Option (LocalEnv → Except String LExpr) := none

structure LowerCtx : Type where
  layout : LayoutEnv
  fns : Std.HashMap String FnDef
  externs : Std.HashMap String FnSig
  enums : Std.HashMap String Int := {}
  constTables : Std.HashMap String ResolvedConstTable := {}
  constStructs : Std.HashMap String ResolvedConstStruct := {}
  rodataTables : Bool := false
  callTables : Std.HashMap String ResolvedCallTable := {}
  exits : List Sym := []
  inlineStack : List String := []
  assertAsCheck : Bool := false
  flattenElseIf : Bool := false
  balancedSwitch : Bool := true
  breakTarget : Option JumpTarget := none
  contTarget : Option JumpTarget := none
  contInlineStep : Option Stmt := none
  gotoTargets : Std.HashMap String JumpTarget := {}
  retCont : Option (List (C0Type × LArg) → Except String LExpr) := none
  retTy : C0Type := .void
  fnMutatedParams : Std.HashMap String (List Bool) := {}
  roRetFns : Std.HashSet String := {}

structure LowerState : Type where
  nextVar : Nat := 0
  nextLbl : Nat := 0
  nextDecl : Nat := 0
  groups : List GroupShape := []
  roLVarIds : Std.HashSet Nat := {}
  roDeclIds : Std.HashSet Nat := {}
  paramLVarToIdx : Std.HashMap Nat Nat := {}
  paramDeclToIdx : Std.HashMap Nat Nat := {}
  mutatedParamIdxs : Std.HashSet Nat := {}
  returnsRo : Bool := false

abbrev LowerM := StateT LowerState (Except String)

def freshDeclId : LowerM Nat := do
  let st ← get
  set { st with nextDecl := st.nextDecl + 1 }
  pure st.nextDecl

def freshLVar (name : String) (t : Ty) : LowerM LVar := do
  let st ← get
  set { st with nextVar := st.nextVar + 1 }
  pure { id := st.nextVar, name, ty := t }

def freshLblId : LowerM Nat := do
  let st ← get
  set { st with nextLbl := st.nextLbl + 1 }
  pure st.nextLbl

def recordGroup (kind label : String) (ps : List LVar) : LowerM Unit :=
  modify fun st =>
    { st with groups := st.groups ++ [{ kind, label, params := ps.map fun v => (v.name, v.ty) }] }

def lookupEnv? (env : LocalEnv) (nm : String) : Option EnvEntry :=
  env.reverse.find? fun e => e.name == nm

def lookupEnvById? (env : LocalEnv) (id : Nat) : Option EnvEntry :=
  env.find? fun e => e.declId == id

def updateEnvById (env : LocalEnv) (id : Nat) (v : VarVal) : LocalEnv :=
  env.map fun e => if e.declId == id then { e with val := v } else e

def updateEnv (env : LocalEnv) (nm : String) (v : VarVal) : LocalEnv :=
  match lookupEnv? env nm with
  | some e => updateEnvById env e.declId v
  | none => env

def snapshotArgs (env : LocalEnv) (vars : List (Nat × String × C0Type × Ty)) :
    Except String (List LArg) :=
  vars.mapM fun (id, nm, _, t) =>
    match lookupEnvById? env id with
    | some { val := .scalar _ a, .. } =>
      if a.ty == t then pure a else throw s!"internal type mismatch on join var '{nm}'"
    | some { val := .pair16 _ lo hi, .. } =>
      let a := if nm.endsWith "__p16_lo" then lo else hi
      if a.ty == t then pure a else throw s!"internal type mismatch on join var '{nm}'"
    | _ => throw s!"local '{nm}' not in scope at jump"

def emitJumpTarget (env : LocalEnv) (tgt : JumpTarget) : Except String LExpr :=
  match tgt.overrideJump with
  | some fn => fn env
  | none => do
    let args ← snapshotArgs env tgt.vars
    pure (.jump tgt.lblId (tgt.vars.map (·.2.2.2)) args)

def zeroImmForTy : Ty → LArg
  | .bool => .imm .bool false
  | .bits n => .imm (.bits n) (0#n)
  | .float .s => .imm f32 0#32
  | .float .d => .imm f64 0#64
  | _ => .imm i64 0#64

def allocJoinVars (vars : List (Nat × String × C0Type × Ty)) : LowerM (List LVar) :=
  vars.mapM fun (_, nm, _, t) => freshLVar nm t

def rebindJoinVars (env : LocalEnv) (vars : List (Nat × String × C0Type × Ty))
    (lvs : List LVar) : LocalEnv :=
  (vars.zip lvs).foldl (fun e ((id, nm, c0t, _), lv) =>
    match lookupEnvById? e id with
    | some { val := .pair16 _ lo hi, .. } =>
      let nv := LArg.var lv.id lv.ty
      if nm.endsWith "__p16_lo" then updateEnvById e id (.pair16 c0t nv hi)
      else updateEnvById e id (.pair16 c0t lo nv)
    | _ => updateEnvById e id (.scalar c0t (.var lv.id lv.ty))) env

def selectJoinVars (env : LocalEnv) (mutated : Std.HashSet String) :
    Except String (List (Nat × String × C0Type × Ty)) := do
  let mut res : List (Nat × String × C0Type × Ty) := []
  for e in env do
    if mutated.contains e.name then
      if (lookupEnv? env e.name).map (·.declId) == some e.declId then
        match e.val with
        | .scalar c0ty a => res := res ++ [(e.declId, e.name, c0ty, a.ty)]
        | .pair16 c0ty _ _ =>
          res := res ++ [
            (e.declId, s!"{e.name}__p16_lo", c0ty, i64),
            (e.declId, s!"{e.name}__p16_hi", c0ty, i64)]
        | .mem _ _ => pure ()
        | .tup _ => throw s!"tuple variable '{e.name}' cannot be carried across join/loop"
  pure res

/-! ## C0 Type System, Promotions, and Conversions -/

def isSignedInt : C0Type → Bool
  | .int s _ => s
  | _ => false

def intBitWidth : C0Type → Nat
  | .bool => 1
  | .int _ n => n
  | _ => 0

def lowerScalarTy (env : LayoutEnv) (ty : C0Type) : Except String Ty := do
  match ← resolveType env ty with
  | .bool => pure .bool
  | .int _ n => pure (.bits n)
  | .f32 => pure f32
  | .f64 => pure f64
  | .v4f64 => pure (Ty.vec 2 f64)
  | .v8f64 => pure (Ty.vec 3 f64)
  | .ptr _ | .fnPtr _ _ => pure i64
  | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
    let lay ← getAggregateLayout env ty
    if lay.size == 1 || lay.size == 2 || lay.size == 4 || lay.size == 8 then
      pure (.bits (8 * lay.size))
    else throw s!"aggregate of size {lay.size} cannot be passed by value in C0"
  | t => throw s!"type {repr t} has no scalar T lowering"

private partial def checkIntOnlyFields16B (env : LayoutEnv)
    (fields : List (String × FieldLoc)) (fuel : Nat) : Except String Bool := do
  if fuel == 0 then return false
  for (_, loc) in fields do
    match loc with
    | .regular _ fty _ =>
      let rf ← resolveType env fty
      match rf with
      | .bool | .int _ _ | .ptr _ | .fnPtr _ _ => pure ()
      | .structRef _ | .anonAggregate false _ =>
        let subLay ← getAggregateLayout env rf
        if !(← checkIntOnlyFields16B env subLay.fields (fuel - 1)) then
          return false
      | _ => return false
    | .bitfield _ _ _ _ dty =>
      let rd ← resolveType env dty
      match rd with
      | .bool | .int _ _ => pure ()
      | _ => return false
  return true

/-- True if `ty` is a 16-byte integer/pointer-only struct (`size == 16`, `align ≤ 8`, non-empty,
recursively free of `f64`/`v4f64`/`v8f64`/arrays/unions) eligible for SysV/AAPCS64 2-register
`[i64, i64]` pass/return-by-value ABI. -/
def isTwoRegStruct16B (env : LayoutEnv) (ty : C0Type) (fuel : Nat := 16) :
    Except String Bool := do
  if fuel == 0 then return false
  let rty ← resolveType env ty
  match rty with
  | .structRef _ | .anonAggregate false _ =>
    let lay ← getAggregateLayout env rty
    if lay.size != 16 || lay.align > 8 || lay.fields.isEmpty then
      return false
    checkIntOnlyFields16B env lay.fields fuel
  | _ => return false

def lowerParamTys (env : LayoutEnv) (ty : C0Type) : Except String (List Ty) := do
  if ← isTwoRegStruct16B env ty then
    pure [i64, i64]
  else
    pure [← lowerScalarTy env ty]

def lowerRetTys (env : LayoutEnv) (ty : C0Type) : Except String (List Ty) := do
  match ← resolveType env ty with
  | .void => pure []
  | .tuple ts =>
    let flat ← ts.flatMapM fun t => do
      let rt ← resolveType env t
      if rt == .f32 || rt == .f64 || rt == .v4f64 || rt == .v8f64 then
        throw
          "f32/f64/v4f64/v8f64 is not supported in multi-return tuples (unsupported by target ABIs)"
      lowerParamTys env rt
    if flat.length > 7 then
      throw s!"multi-return arity {flat.length} exceeds dual-arch ABI limit of 7 return registers"
    pure flat
  | t =>
    if ← isTwoRegStruct16B env t then pure [i64, i64]
    else pure [← lowerScalarTy env t]

/-- Validate dual-arch SysV/AAPCS64 ABI bounds (`|args| ≤ 6`, `|rets| ≤ 7`, no `f64`) on
multi-return and 16-byte struct-by-value functions and external declarations. -/
def checkMultiRetAbi (env : LayoutEnv) (fnName : String)
    (paramTys : List C0Type) (retTy : C0Type) : Except String Unit := do
  let flatAs ← paramTys.flatMapM (lowerParamTys env)
  let rs ← lowerRetTys env retTy
  let mut has16B := false
  for pt in paramTys do
    if ← isTwoRegStruct16B env pt then has16B := true
  match ← resolveType env retTy with
  | .tuple ts =>
    for t in ts do
      if ← isTwoRegStruct16B env t then has16B := true
  | r =>
    if ← isTwoRegStruct16B env r then has16B := true
  let gprCount := (flatAs.filter fun | .bool | .bits _ => true | _ => false).length
  if has16B && gprCount > 6 then
    throw (s!"function '{fnName}' with 16-byte struct ABI requires {gprCount} GPR arguments, " ++
      "exceeding 6-register SysV/AAPCS64 ABI limit")
  if rs.length > 1 then
    if flatAs.length > 6 then
      throw (s!"multi-return function '{fnName}' has {flatAs.length} arguments, " ++
        "exceeding dual-arch ABI limit of 6")
    for pt in paramTys do
      if (← resolveType env pt) == .f32 || (← resolveType env pt) == .f64 ||
          (← resolveType env pt) == .v4f64 || (← resolveType env pt) == .v8f64 then
        throw (s!"f32/f64/v4f64/v8f64 param is not supported in multi-return fn '{fnName}' " ++
          "(unsupported by target ABIs)")

def emitOp (rs sig : List Ty) (code : OpCode sig rs) (args : List LArg) (nm : String)
    (k : List LArg → LowerM LExpr) : LowerM LExpr := do
  let binders ← rs.mapM (freshLVar nm)
  let body ← k (binders.map fun v => LArg.var v.id v.ty)
  pure (.let_ ⟨rs, sig, code, args⟩ binders body)

def emitOp1 (r : Ty) (sig : List Ty) (code : OpCode sig [r]) (args : List LArg)
    (nm : String := "t") (k : LArg → LowerM LExpr) : LowerM LExpr :=
  emitOp [r] sig code args nm fun | [o] => k o | _ => pure .hlt

def isRoLArg (st : LowerState) : LArg → Bool
  | .var id _ => st.roLVarIds.contains id
  | _ => false

def markLArgRo (a : LArg) : LowerM Unit :=
  if let .var id _ := a then
    modify fun st => { st with roLVarIds := st.roLVarIds.insert id }
  else pure ()

def propagateRoOnly (src dst : LArg) : LowerM Unit := do
  let st ← get
  if isRoLArg st src then
    markLArgRo dst

def propagateRo (src dst : LArg) : LowerM Unit := do
  let st ← get
  if isRoLArg st src then
    markLArgRo dst
  if let (.var sid _, .var did _) := (src, dst) then
    if let some pIdx := st.paramLVarToIdx.get? sid then
      modify fun s => { s with paramLVarToIdx := s.paramLVarToIdx.insert did pIdx }

def emitRoAddr (sym : Sym) (nm : String := "ro") (k : LArg → LowerM LExpr) : LowerM LExpr := do
  let b ← freshLVar nm i64
  modify fun st => { st with roLVarIds := st.roLVarIds.insert b.id }
  let rest ← k (.var b.id i64)
  pure (.roAddr sym b rest)

def emitFnAddr (sym : Sym) (nm : String := "fp") (k : LArg → LowerM LExpr) : LowerM LExpr := do
  let b ← freshLVar nm i64
  let rest ← k (.var b.id i64)
  pure (.fnAddr sym b rest)

def emitLoad (t : Ty) (addr : LArg) (nm : String := "ld")
    (k : LArg → LowerM LExpr) : LowerM LExpr := do
  let b ← freshLVar nm t
  let rest ← k (.var b.id t)
  pure (.load t addr b rest)

def emitStore (t : Ty) (val addr : LArg) (k : LowerM LExpr) : LowerM LExpr := do
  let rest ← k
  pure (.store t val addr rest)

/-- Max byte size zero-initialized via straight-line word stores (larger buffers emit a loop). -/
@[expose] def zeroMemInlineMax : Nat := 256

/-- Step byte width (`8`, `4`, `2`, or `1`) for `emitZeroMemStraight`. -/
@[expose] def zeroStepWidth (rem : Nat) : Nat :=
  if 8 ≤ rem then 8 else if 4 ≤ rem then 4 else if 2 ≤ rem then 2 else 1

/-- Pure straight-line zero-store builder over `[ptr + off, ptr + off + rem)` (8/4/2/1B stores). -/
@[expose] def emitZeroMemStraight (ptr : LArg) (off rem nextVar : Nat)
    (k : LExpr) : LExpr × Nat :=
  if _ : rem = 0 then
    (k, nextVar)
  else
    let w := zeroStepWidth rem
    let nv1 := if off == 0 then nextVar else nextVar + 1
    let (rest, nv2) := emitZeroMemStraight ptr (off + w) (rem - w) nv1 k
    let addr : LArg := if off == 0 then ptr else .var nextVar i64
    let st : LExpr :=
      match w with
      | 8 => .store i64 (.imm i64 0#64) addr rest
      | 4 => .store i32 (.imm i32 0#32) addr rest
      | 2 => .store i16 (.imm i16 0#16) addr rest
      | _ => .store i8 (.imm i8 0#8) addr rest
    if off == 0 then
      (st, nv2)
    else
      let v : LVar := { id := nextVar, name := "zoff", ty := i64 }
      let op : LOp := ⟨[i64], [i64, i64], .add i64, [ptr, .imm i64 (BitVec.ofNat 64 off)]⟩
      (.let_ op [v] st, nv2)
termination_by rem
decreasing_by
  simp only [zeroStepWidth]
  repeat (first | omega | split)

/-- Pure loop zero-store builder over `[ptr, ptr + size)` for buffers larger than `256` bytes. -/
@[expose] def emitZeroMemLoop (ptr : LArg) (size nextVar nextLbl : Nat)
    (k : LExpr) : LExpr × Nat × Nat :=
  let lpLbl := nextLbl
  let iVar : LVar := { id := nextVar, name := "zi", ty := i64 }
  let cVar : LVar := { id := nextVar + 1, name := "zcmp", ty := .bool }
  let aVar : LVar := { id := nextVar + 2, name := "zaddr", ty := i64 }
  let nVar : LVar := { id := nextVar + 3, name := "zinext", ty := i64 }
  let cmpOp : LOp := ⟨[.bool], [i64, i64], .cmp .ult i64,
    [.var iVar.id i64, .imm i64 (BitVec.ofNat 64 size)]⟩
  let addAddr : LOp := ⟨[i64], [i64, i64], .add i64, [ptr, .var iVar.id i64]⟩
  let addNext : LOp := ⟨[i64], [i64, i64], .add i64, [.var iVar.id i64, .imm i64 1#64]⟩
  let step : LExpr :=
    .let_ addAddr [aVar]
      (.store i8 (.imm i8 0#8) (.var aVar.id i64)
        (.let_ addNext [nVar]
          (.jump lpLbl [i64] [.var nVar.id i64])))
  let lpBody : LExpr := .let_ cmpOp [cVar] (.jnz (.var cVar.id .bool) step k)
  (.group [(lpLbl, [iVar], lpBody)] (.jump lpLbl [i64] [.imm i64 0#64]),
    nextVar + 4, nextLbl + 1)

/-- Pure `LExpr` zero-initialization builder over `[ptr, ptr + size)`. -/
@[expose] def emitZeroMemLExpr (ptr : LArg) (size nextVar nextLbl : Nat)
    (k : LExpr) : LExpr × Nat × Nat :=
  if size ≤ zeroMemInlineMax then
    let (e, nv') := emitZeroMemStraight ptr 0 size nextVar k
    (e, nv', nextLbl)
  else
    emitZeroMemLoop ptr size nextVar nextLbl k

/-- Zero-initialize `[ptr, ptr + size)` in `LowerM` before lowering continuation `k`. -/
@[expose] def emitZeroMem (ptr : LArg) (size : Nat) (k : LowerM LExpr) : LowerM LExpr := do
  let st0 ← get
  if size ≤ zeroMemInlineMax then
    let (_, nv1) := emitZeroMemStraight ptr 0 size st0.nextVar .hlt
    set { st0 with nextVar := nv1 }
    let kExpr ← k
    pure (emitZeroMemLExpr ptr size st0.nextVar st0.nextLbl kExpr).1
  else
    let iVar : LVar := { id := st0.nextVar, name := "zi", ty := i64 }
    set { st0 with nextVar := st0.nextVar + 4, nextLbl := st0.nextLbl + 1 }
    recordGroup "zero_init" s!"zi_{st0.nextLbl}" [iVar]
    let kExpr ← k
    pure (emitZeroMemLExpr ptr size st0.nextVar st0.nextLbl kExpr).1

def emitF64ToU64Sat (d : LArg) (k : LArg → LowerM LExpr) : LowerM LExpr := do
  let joinLbl ← freshLblId
  let resVar ← freshLVar "sat" i64
  recordGroup "sat_join" s!"sat_{joinLbl}" [resVar]
  let joinBody ← k (.var resVar.id i64)
  emitOp1 .bool [f64, f64] (.fcmp .ge f64) [d, .imm f64 0#64] "ge0" fun c0 => do
    let two64Bits : BitVec 64 := BitVec.ofNat 64 0x43f0000000000000
    let maxU64 : BitVec 64 := BitVec.allOnes 64
    let inRangeBody ← emitOp1 .bool [f64, f64] (.fcmp .lt f64) [d, .imm f64 two64Bits] "lt2p64"
      fun c1 => do
      let convBody ← emitOp1 i64 [f64] (.fptoui .d 64) [d] "f2u" fun u =>
        pure (.jump joinLbl [i64] [u])
      pure (.jnz c1 convBody (.jump joinLbl [i64] [.imm i64 maxU64]))
    pure (.group [(joinLbl, [resVar], joinBody)]
      (.jnz c0 inRangeBody (.jump joinLbl [i64] [.imm i64 0#64])))

def convertVal (env : LayoutEnv) (srcTy dstTy : C0Type) (a : LArg)
    (k : LArg → LowerM LExpr) (isNullConst : Bool := false) : LowerM LExpr := do
  let src ← MonadExcept.ofExcept (resolveType env srcTy)
  let dst ← MonadExcept.ofExcept (resolveType env dstTy)
  if src == dst then return ← k a
  match src, dst with
  | .fnPtr _ _, .fnPtr _ _ =>
    throw s!"incompatible function pointer conversion from {repr src} to {repr dst}"
  | .ptr _, .fnPtr _ _ | .int _ _, .fnPtr _ _ =>
    if isNullConst then k (.imm i64 0#64)
    else throw s!"cannot convert {repr src} to function pointer {repr dst}"
  | .fnPtr _ _, .bool =>
    emitOp1 .bool [i64, i64] (.cmp .ne i64) [a, .imm i64 0#64] "ptr_b" k
  | .fnPtr _ _, .ptr _ | .fnPtr _ _, .int _ _ | .bool, .fnPtr _ _ =>
    throw s!"cannot convert between function pointer and {repr src}/{repr dst}"
  | .ptr _, .ptr _
  | .ptr _, .int _ 64 | .int _ 64, .ptr _ => k a
  | .ptr _, .bool =>
    emitOp1 .bool [i64, i64] (.cmp .ne i64) [a, .imm i64 0#64] "ptr_b" k
  | .ptr _, .int _ n =>
    if n < 64 then emitOp1 (.bits n) [i64] (.trunc 64 n) [a] "ptr_tr" k else k a
  | .int s m, .ptr _ =>
    if m == 64 then k a
    else if s then emitOp1 i64 [.bits m] (.sext m 64) [a] "sx_p" k
    else emitOp1 i64 [.bits m] (.zext m 64) [a] "zx_p" k
  | .bool, .ptr _ => emitOp1 i64 [.bool] (.ofBool 64) [a] "b_p" k
  | .bool, .int _ n => emitOp1 (.bits n) [.bool] (.ofBool n) [a] "b_i" k
  | .int _ m, .bool =>
    emitOp1 .bool [.bits m, .bits m] (.cmp .ne (.bits m)) [a, .imm (.bits m) (0#m)] "i_b" k
  | .f64, .bool => emitOp1 .bool [f64, f64] (.fcmp .ne f64) [a, .imm f64 0#64] "f_b" k
  | .bool, .f64 =>
    emitOp1 i32 [.bool] (.ofBool 32) [a] "b_i32" fun ai =>
      emitOp1 f64 [i32] (.uitofp 32 .d) [ai] "i_f" k
  | .int s m, .int _ n =>
    if m == n then k a
    else if m < n then
      if s then emitOp1 (.bits n) [.bits m] (.sext m n) [a] "sx" k
      else emitOp1 (.bits n) [.bits m] (.zext m n) [a] "zx" k
    else emitOp1 (.bits n) [.bits m] (.trunc m n) [a] "tr" k
  | .int s m, .f64 =>
    if s then emitOp1 f64 [.bits m] (.sitofp m .d) [a] "si2f" k
    else emitOp1 f64 [.bits m] (.uitofp m .d) [a] "ui2f" k
  | .f64, .int s n =>
    if !s && n == 64 then emitF64ToU64Sat a k
    else if s then emitOp1 (.bits n) [f64] (.fptosi .d n) [a] "f2si" k
    else emitOp1 (.bits n) [f64] (.fptoui .d n) [a] "f2ui" k
  | _, _ =>
    let ts ← MonadExcept.ofExcept (lowerScalarTy env src)
    let td ← MonadExcept.ofExcept (lowerScalarTy env dst)
    if ts == td then k a
    else throw s!"unsupported conversion from {repr src} to {repr dst}"

/-- Pack an already-validated scalar or function-pointer `LArg` of type `srcTy` into a
`bits`-wide unsigned bit-container for register aggregate field packing. -/
def scalarValToBits (env : LayoutEnv) (srcTy : C0Type) (bits : Nat) (cv : LArg)
    (k : LArg → LowerM LExpr) : LowerM LExpr := do
  match ← MonadExcept.ofExcept (resolveType env srcTy) with
  | .fnPtr _ _ =>
    if bits == 64 then k cv
    else convertVal env (.ptr .void) (.int false bits) cv k
  | .f64 =>
    emitOp1 i64 [f64] (.bitcast f64 i64 rfl) [cv] "f2b" fun b64 =>
      if bits == 64 then k b64
      else convertVal env (.int false 64) (.int false bits) b64 k
  | rty => convertVal env rty (.int false bits) cv k

def coerceIntLit (v : Int) (suf : IntSuffix) (isDec : Bool := true) : C0Type × LArg :=
  let ty := intLitType v suf isDec
  let w := intBitWidth ty
  (ty, .imm (.bits w) (BitVec.ofInt w v))

/-! ## Memory & Bitfield Read/Write Helpers -/

def addOffset (base : LArg) (off : Nat) (k : LArg → LowerM LExpr) : LowerM LExpr := do
  if off == 0 then k base
  else emitOp1 i64 [i64, i64] (.add i64) [base, .imm i64 (BitVec.ofNat 64 off)] "off" fun res => do
    propagateRo base res
    k res

def loadMemScalar (env : LayoutEnv) (ty : C0Type) (addr : LArg)
    (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
  let rt ← MonadExcept.ofExcept (resolveType env ty)
  match rt with
  | .bool =>
    emitLoad i8 addr "ldb" fun b =>
      emitOp1 .bool [i8, i8] (.cmp .ne i8) [b, .imm i8 0#8] "b" (k .bool)
  | .array inner _ =>
    propagateRo addr addr
    k (.ptr inner) addr
  | _ =>
    let lt ← MonadExcept.ofExcept (lowerScalarTy env rt)
    emitLoad lt addr "ld" fun v => do
      if rt matches .ptr _ then propagateRoOnly addr v
      k rt v

def storeMemScalar (env : LayoutEnv) (dstTy srcTy : C0Type) (addr rhs : LArg)
    (k : LowerM LExpr) (isNullConst : Bool := false) : LowerM LExpr := do
  let rd ← MonadExcept.ofExcept (resolveType env dstTy)
  convertVal env srcTy rd rhs (isNullConst := isNullConst) fun cv =>
    match rd with
    | .bool => emitOp1 i8 [.bool] (.ofBool 8) [cv] "stb" fun b8 => emitStore i8 b8 addr k
    | _ => do
      let lt ← MonadExcept.ofExcept (lowerScalarTy env rd)
      emitStore lt cv addr k

def extractBitsFromWord (env : LayoutEnv) (wordVal : LArg) (wordBits bitOff width : Nat)
    (declTy : C0Type) (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
  let unitTy := Ty.bits wordBits
  let afterShift := fun shifted => do
    let afterMask := fun masked => do
      let rdecl ← MonadExcept.ofExcept (resolveType env declTy)
      if rdecl == .bool then
        emitOp1 .bool [unitTy, unitTy] (.cmp .ne unitTy) [masked, .imm unitTy (0#wordBits)]
          "bfb" (k .bool)
      else
        let outTy ← MonadExcept.ofExcept (bitfieldValueType env rdecl width)
        if isSignedInt rdecl && width < wordBits then
          let sh := wordBits - width
          emitOp1 unitTy [unitTy, unitTy] (.shl unitTy)
            [masked, .imm unitTy (BitVec.ofNat wordBits sh)] "bfs1" fun s1 =>
            emitOp1 unitTy [unitTy, unitTy] (.ashr unitTy)
              [s1, .imm unitTy (BitVec.ofNat wordBits sh)] "bfs2" fun sx =>
              convertVal env (.int true wordBits) outTy sx (k outTy)
        else convertVal env (.int false wordBits) outTy masked (k outTy)
    if width == wordBits then afterMask shifted
    else
      let mask : BitVec wordBits := BitVec.ofNat wordBits ((1 <<< width) - 1)
      emitOp1 unitTy [unitTy, unitTy] (.and unitTy) [shifted, .imm unitTy mask] "bfm" afterMask
  if bitOff == 0 then afterShift wordVal
  else
    emitOp1 unitTy [unitTy, unitTy] (.lshr unitTy)
      [wordVal, .imm unitTy (BitVec.ofNat wordBits bitOff)] "bfs" afterShift

def inferTy (ctx : LowerCtx) (env : LocalEnv) (e : Expr)
    (decayArray : Bool := true) (forSizeof : Bool := false) : Except String C0Type :=
  let isFnSym (nm : String) : Bool :=
    (lookupEnv? env nm).isNone && !ctx.callTables.contains nm &&
      !ctx.constTables.contains nm && !ctx.constStructs.contains nm &&
      !ctx.enums.contains nm && (ctx.fns.contains nm || ctx.externs.contains nm)
  let lookupVar (nm : String) : Except String C0Type :=
    match lookupEnv? env nm with
    | some { val := .scalar t _, .. } | some { val := .mem t _, .. }
    | some { val := .pair16 t _ _, .. } => pure t
    | some { val := .tup _, .. } => throw s!"tuple variable '{nm}' cannot be used as scalar"
    | none =>
      if ctx.callTables.contains nm then
        throw s!"call_table '{nm}' cannot be used as a scalar value"
      else if let some tbl := ctx.constTables.get? nm then
        pure (.array tbl.elemTy (some tbl.vals.length))
      else if let some cs := ctx.constStructs.get? nm then
        pure cs.ty
      else if let some v := ctx.enums.get? nm then
        pure (intLitType v .none true)
      else if let some fd := ctx.fns.get? nm then
        pure (.fnPtr fd.retTy (fd.params.map (·.1)))
      else if let some sg := ctx.externs.get? nm then
        pure (.fnPtr sg.retTy (sg.params.map (·.1)))
      else throw s!"unbound local '{nm}'"
  let lookupFnRet (fn : String) : Except String C0Type := do
    if let some tblNm := parseCallTableCallee? fn then
      if let some ct := ctx.callTables.get? tblNm then pure ct.retTy
      else throw s!"unknown call_table '{tblNm}'"
    else if let some ent := lookupEnv? env fn then
      let vty ← match ent.val with
        | .scalar t _ | .mem t _ | .pair16 t _ _ => pure t
        | .tup _ => throw s!"tuple variable '{fn}' cannot be called"
      match ← resolveType ctx.layout vty with
      | .fnPtr ret _ => pure ret
      | t => throw s!"cannot call local '{fn}' of non-function-pointer type {repr t}"
    else if let some cs := ctx.constStructs.get? fn then
      match ← resolveType ctx.layout cs.ty with
      | .fnPtr ret _ => pure ret
      | t => throw s!"cannot call constant '{fn}' of non-function-pointer type {repr t}"
    else if let some fd := ctx.fns.get? fn then pure fd.retTy
    else if let some sg := ctx.externs.get? fn then pure sg.retTy
    else throw s!"unknown function '{fn}'"
  inferExprType ctx.layout lookupVar lookupFnRet e decayArray forSizeof isFnSym

def loadFieldFromAddr (env : LayoutEnv) (baseAddr : LArg) (byteOff : Nat)
    (loc : FieldLoc) (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
  match loc with
  | .regular fOff fty _ =>
    addOffset baseAddr (byteOff + fOff) fun addr => loadMemScalar env fty addr k
  | .bitfield unitOff unitBytes localBitOff width declTy =>
    let unitBits := unitBytes * 8
    addOffset baseAddr (byteOff + unitOff) fun addr =>
      emitLoad (.bits unitBits) addr "ldbf" fun raw =>
        extractBitsFromWord env raw unitBits localBitOff width declTy k

def storeFieldToAddr (env : LayoutEnv) (baseAddr : LArg) (byteOff : Nat)
    (loc : FieldLoc) (rhsTy : C0Type) (rhs : LArg) (k : LowerM LExpr)
    (isNullConst : Bool := false) : LowerM LExpr := do
  match loc with
  | .regular fOff fty _ =>
    addOffset baseAddr (byteOff + fOff) fun addr =>
      storeMemScalar env fty rhsTy addr rhs k (isNullConst := isNullConst)
  | .bitfield unitOff unitBytes localBitOff width declTy =>
    let unitBits := unitBytes * 8
    let unitTy := Ty.bits unitBits
    let rdecl ← MonadExcept.ofExcept (resolveType env declTy)
    convertVal env rhsTy rdecl rhs fun cv =>
      convertVal env rdecl (.int false unitBits) cv fun uval => do
        let valMask : BitVec unitBits := BitVec.ofNat unitBits ((1 <<< width) - 1)
        let maskedStep := fun mv => do
          let shiftedStep := fun sv => do
            addOffset baseAddr (byteOff + unitOff) fun addr =>
              if width == unitBits && localBitOff == 0 then emitStore unitTy sv addr k
              else emitLoad unitTy addr "ldold" fun old => do
                let clearMask : BitVec unitBits :=
                  ~~~(BitVec.ofNat unitBits (((1 <<< width) - 1) <<< localBitOff))
                emitOp1 unitTy [unitTy, unitTy] (.and unitTy) [old, .imm unitTy clearMask]
                  "clr" fun cleared =>
                  emitOp1 unitTy [unitTy, unitTy] (.or unitTy) [cleared, sv] "upd" fun updated =>
                    emitStore unitTy updated addr k
          if localBitOff == 0 then shiftedStep mv
          else
            emitOp1 unitTy [unitTy, unitTy] (.shl unitTy)
              [mv, .imm unitTy (BitVec.ofNat unitBits localBitOff)] "bfshl" shiftedStep
        if width == unitBits then maskedStep uval
        else
          emitOp1 unitTy [unitTy, unitTy] (.and unitTy) [uval, .imm unitTy valMask] "bfvm"
            maskedStep

def resolveFieldChain (env : LayoutEnv) (ty : C0Type) :
    List String → Except String (Nat × FieldLoc)
  | [] => throw "empty field chain"
  | [fld] => do pure (0, ← lookupField env ty fld)
  | fld :: rest => do
    match ← lookupField env ty fld with
    | .regular off subTy _ =>
      let (off', loc) ← resolveFieldChain env subTy rest
      pure (off + off', loc)
    | .bitfield _ _ _ _ _ => throw s!"cannot access field inside bitfield '{fld}'"

def collectFieldChain : Expr → List String → Expr × List String
  | .field base fld, acc => collectFieldChain base (fld :: acc)
  | root, acc => (root, acc)

def cmpOpOf (op : BinOp) (signed : Bool) : Except String CmpOp :=
  match op with
  | .eq => pure .eq | .ne => pure .ne
  | .lt => pure (if signed then .slt else .ult)
  | .le => pure (if signed then .sle else .ule)
  | .gt => pure (if signed then .sgt else .ugt)
  | .ge => pure (if signed then .sge else .uge)
  | _ => throw s!"not a comparison op: {repr op}"

/-- Binary operators that propagate `.rodata` pointer taint across integer arithmetic,
bitwise, and shift operations. -/
@[expose] def roPreservingBinOp : BinOp → Bool
  | .add | .sub | .mul | .div | .mod
  | .bitand | .bitor | .bitxor | .shl | .shr => true
  | _ => false

/-- Value-returning C0 built-in intrinsics whose outputs propagate `.rodata` taint from any
argument. -/
@[expose] def roPreservingIntrinsic : String → Bool
  | "c0_rotl32" | "c0_rotr32" | "c0_rotl64" | "c0_rotr64"
  | "c0_clz32" | "c0_clz64" | "c0_ctz32" | "c0_ctz64"
  | "c0_popcnt32" | "c0_popcnt64"
  | "c0_addc64" | "c0_subb64" | "c0_umul128"
  | "c0_f64_to_bits" | "c0_bits_to_f64"
  | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
  | "c0_f64_min" | "c0_f64_max" | "c0_f64_to_u64_sat"
  | "c0_v4f64_splat" | "c0_v4f64_loadu" | "c0_v4f64_loadu_f32"
  | "c0_v4f64_add" | "c0_v4f64_sub" | "c0_v4f64_mul" | "c0_v4f64_fma"
  | "c0_v4f64_abs" | "c0_v4f64_hsum"
  | "c0_v8f64_splat" | "c0_v8f64_loadu"
  | "c0_v8f64_add" | "c0_v8f64_sub" | "c0_v8f64_mul" | "c0_v8f64_fma"
  | "c0_v8f64_abs" | "c0_v8f64_hsum" => true
  | _ => false

/-- True if statement `s` contains any `goto` statement. -/
partial def stmtHasAnyGoto : Stmt → Bool
  | .gotoStmt _ => true
  | .block ss => ss.any stmtHasAnyGoto
  | .ifStmt _ t e => stmtHasAnyGoto t || (e.map stmtHasAnyGoto |>.getD false)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasAnyGoto b
  | .forStmt init _ step b =>
    (init.map stmtHasAnyGoto |>.getD false) ||
      (step.map stmtHasAnyGoto |>.getD false) || stmtHasAnyGoto b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasAnyGoto
  | .labelStmt _ inner => stmtHasAnyGoto inner
  | _ => false

private partial def stmtHasAnyLabelRec : Stmt → Bool
  | .labelStmt _ _ => true
  | .block ss => ss.any stmtHasAnyLabelRec
  | .ifStmt _ t e => stmtHasAnyLabelRec t || (e.map stmtHasAnyLabelRec |>.getD false)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasAnyLabelRec b
  | .forStmt init _ step b =>
    (init.map stmtHasAnyLabelRec |>.getD false) ||
      (step.map stmtHasAnyLabelRec |>.getD false) || stmtHasAnyLabelRec b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasAnyLabelRec
  | _ => false

/-- Loop-back-edge version of `stmtMutatedLocals true` that refuses to suppress mutations via
`stmtAlwaysExitsLoop` whenever `s` contains a `goto` (preventing loop-carried SSA var drops). -/
partial def stmtMutatedLocalsBackEdge (inNestedBreakScope : Bool) (s : Stmt) :
    Std.HashSet String :=
  if !stmtHasContinue s && !stmtHasAnyGoto s && stmtAlwaysExitsLoop inNestedBreakScope s then
    {}
  else match s with
  | .ifStmt _ t e =>
    setUnion (stmtMutatedLocalsBackEdge inNestedBreakScope t)
      (e.map (stmtMutatedLocalsBackEdge inNestedBreakScope) |>.getD {})
  | .whileStmt _ b | .doWhileStmt b _ => stmtMutatedLocalsBackEdge true b
  | .forStmt init _ step b =>
    let mi := init.map (stmtMutatedLocalsBackEdge true) |>.getD {}
    let ms := step.map (stmtMutatedLocalsBackEdge true) |>.getD {}
    setUnion mi (setUnion ms (stmtMutatedLocalsBackEdge true b))
  | .switchStmt _ arms =>
    arms.foldl (fun acc a =>
      a.body.foldl (fun acc' st =>
        setUnion acc' (stmtMutatedLocalsBackEdge true st)) acc) {}
  | .block ss =>
    let rec go : List Stmt → Std.HashSet String → Std.HashSet String
      | [], acc => acc
      | st :: rest, acc =>
        let acc' := setUnion acc (stmtMutatedLocalsBackEdge inNestedBreakScope st)
        if !stmtHasContinue st && !stmtHasAnyGoto st &&
            stmtAlwaysExitsLoop inNestedBreakScope st &&
            !(rest.any stmtHasAnyLabelRec) then acc'
        else go rest acc'
    go ss {}
  | .labelStmt _ st => stmtMutatedLocalsBackEdge inNestedBreakScope st
  | _ => stmtMutatedLocals false inNestedBreakScope s

/-! ## Exit-Call Promotion -/

mutual
/-- Promote calls to designated exit symbols into `.exit` terminators. -/
@[expose] def promoteExitCalls (exits : List Sym) : LExpr → LExpr
  | .let_ op bs k => .let_ op bs (promoteExitCalls exits k)
  | .roAddr sym b k => .roAddr sym b (promoteExitCalls exits k)
  | .fnAddr sym b k => .fnAddr sym b (promoteExitCalls exits k)
  | .callInd as bs fp args binders k =>
    .callInd as bs fp args binders (promoteExitCalls exits k)
  | .load t a b k => .load t a b (promoteExitCalls exits k)
  | .store t v a k => .store t v a (promoteExitCalls exits k)
  | .call f as bs args binders k =>
    if exits.contains f then .exit f as args
    else .call f as bs args binders (promoteExitCalls exits k)
  | .jnz c t e => .jnz c (promoteExitCalls exits t) (promoteExitCalls exits e)
  | .jump l ts args => .jump l ts args
  | .ret rs args => .ret rs args
  | .exit f as args => .exit f as args
  | .hlt => .hlt
  | .group blks k => .group (promoteExitBlocks exits blks) (promoteExitCalls exits k)
  | .callTable tbl as bs idx args binders k =>
    .callTable tbl as bs idx args binders (promoteExitCalls exits k)
  | .stackalloc sz al ptr doneLbl outs body k =>
    .stackalloc sz al ptr doneLbl outs (promoteExitCalls exits body) (promoteExitCalls exits k)

/-- Promote exit calls inside a list of lowered `group` blocks. -/
@[expose] def promoteExitBlocks (exits : List Sym) :
    List (Nat × List LVar × LExpr) → List (Nat × List LVar × LExpr)
  | [] => []
  | (l, ps, b) :: rest => (l, ps, promoteExitCalls exits b) :: promoteExitBlocks exits rest
end

end LeanQbe.T.Frontend.C0
