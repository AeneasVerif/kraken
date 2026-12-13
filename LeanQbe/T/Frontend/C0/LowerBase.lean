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

/-- Parameter-relative access path (`paramIdx` followed by `.`-separated field segments across
dereferences) tracked by `RoWritePass` and stored in `RoFnSummary`. -/
structure RoParamPath : Type where
  paramIdx : Nat
  segs : List (List String)
  pendingAddr : Bool := false
  overflow : Bool := false
  widenSibling : Bool := false
  typePun : Bool := false
  deriving Repr, BEq, Hashable, Inhabited

def roMaxDerefDepth : Nat := 4

def roCapFlds (fs : List String) : List String := fs.take 4

def roAppendFldsNoCycle (a b : List String) : List String := (a ++ b).take 4

def roDedup (xs : List String) : List String :=
  (xs.foldl (fun (acc : Std.HashSet String × List String) s =>
    if acc.1.contains s then acc else (acc.1.insert s, s :: acc.2)) ({}, [])).2.reverse

def roUnionPSet {α : Type} [BEq α] [Hashable α]
    (a b : Std.HashSet α) : Std.HashSet α :=
  b.fold (fun acc x => acc.insert x) a

def roStripPrefix? (pfx xs : List String) : Option (List String) :=
  if pfx.length ≤ xs.length && xs.take pfx.length == pfx then
    some (xs.drop pfx.length)
  else none

def roPathAppendField (segs : List (List String)) (fld : String) : List (List String) :=
  match segs.reverse with
  | [] => [[fld]]
  | last :: initRev => (initRev.reverse) ++ [roAppendFldsNoCycle last [fld]]

def roPathAppendFields (p : List (List String) × Bool × Bool) (flds : List String)
    (skip : Bool := false) : List (List String) × Bool × Bool :=
  if skip || flds.isEmpty then p
  else (flds.foldl roPathAppendField p.1, p.2.1, p.2.2)

def roPathDeref (p : List (List String) × Bool × Bool) : List (List String) × Bool × Bool :=
  if p.2.1 then (p.1, false, p.2.2)
  else if p.1.length ≥ roMaxDerefDepth then (p.1, false, true)
  else (p.1 ++ [[]], false, p.2.2)

def roPathDerefFields (p : RoParamPath) (flds : List String := []) :
    List (List String) × Bool × Bool :=
  roPathAppendFields (roPathDeref (p.segs, p.pendingAddr, p.overflow)) (roCapFlds flds)

def roMapFieldPaths (s : Std.HashSet RoParamPath) (fld : String)
    (skip : Bool := false) : Std.HashSet RoParamPath :=
  if skip then s
  else s.fold (fun acc p => acc.insert { p with segs := roPathAppendField p.segs fld }) {}

def roMapAppendFields (s : Std.HashSet RoParamPath)
    (flds : List String) (skip : Bool := false) : Std.HashSet RoParamPath :=
  if skip || flds.isEmpty then s
  else s.fold (fun acc p =>
    let (segs', pend', ovf') := roPathAppendFields (p.segs, p.pendingAddr, p.overflow) flds
    acc.insert { p with segs := segs', pendingAddr := pend', overflow := ovf' }) {}

def roMapDerefPaths (s : Std.HashSet RoParamPath) : Std.HashSet RoParamPath :=
  s.fold (fun acc p =>
    let (segs', pend', ovf') := roPathDeref (p.segs, p.pendingAddr, p.overflow)
    acc.insert { p with segs := segs', pendingAddr := pend', overflow := ovf' }) {}

def roMapArrowPaths (s : Std.HashSet RoParamPath) (fld : String)
    (skip : Bool := false) : Std.HashSet RoParamPath :=
  roMapFieldPaths (roMapDerefPaths s) fld skip

def roMarkPendingAddr (s : Std.HashSet RoParamPath) : Std.HashSet RoParamPath :=
  s.fold (fun acc p => acc.insert { p with pendingAddr := true }) {}

def roMarkWidenSibling (s : Std.HashSet RoParamPath) : Std.HashSet RoParamPath :=
  s.fold (fun acc p =>
    if p.segs.length == 1 || p.pendingAddr then acc.insert { p with widenSibling := true }
    else acc.insert p) {}

def roMarkTypePun (s : Std.HashSet RoParamPath) : Std.HashSet RoParamPath :=
  s.fold (fun acc p => acc.insert { p with typePun := true }) {}

def roIdxPathDeref (p : RoParamPath) : RoParamPath :=
  let (s, pend, ovf) := roPathDeref (p.segs, p.pendingAddr, p.overflow)
  { p with segs := s, pendingAddr := pend, overflow := ovf }

def roIdxPathAppendFields (p : RoParamPath) (flds : List String) : RoParamPath :=
  let (s, pend, ovf) := roPathAppendFields (p.segs, p.pendingAddr, p.overflow) flds
  { p with segs := s, pendingAddr := pend, overflow := ovf }

/-- Per-function `.rodata` write-protection summary computed by `RoWritePass`. -/
structure RoFnSummary : Type where
  mutFlags : List Bool := []
  mutFields : List (Nat × List String) := []
  derefMutFields : List (Nat × List String) := []
  derefMutSegs : List (Nat × List (List String)) := []
  retRo : Bool := false
  retRoFields : List (List String) := []
  retParamFields : List (Nat × List String) := []
  retFieldParamFields : List (List String × Nat × List String) := []
  retParamPaths : List RoParamPath := []
  retFieldParamPaths : List (List String × RoParamPath) := []
  outRoFields : List (Nat × List String) := []
  outParamFields : List (Nat × List String × Nat × List String) := []
  derefOutRoFields : List (Nat × List (List String)) := []
  derefOutParamFields : List (Nat × List (List String) × Nat × List (List String) × Bool) := []
  mutAnySubfieldParams : List Nat := []
  retAnySubfieldParams : List (List String × Nat) := []
  derefMutSiblingParams : List Nat := []
  outRoSiblingParams : List Nat := []
  outParamSiblingParams : List (Nat × Nat × List String) := []
  deriving Repr, Inhabited

/-- Whole-TU `.rodata` write-protection summary returned by `checkRoWritesInUnit`. -/
structure RoUnitSummary : Type where
  fnMutatedParams : Std.HashMap String (List Bool) := {}
  roRetFns : Std.HashSet String := {}
  fnSummaries : Std.HashMap String RoFnSummary := {}
  deriving Inhabited

/-- Base identity of a memory region tracked for `.rodata` content tainting in `Lower`. -/
inductive RoMemBase : Type
  | stack (declId : Nat)
  | param (paramIdx : Nat)
  | roSym (sym : String)
  deriving Repr, BEq, Inhabited

instance : Hashable RoMemBase where
  hash
    | .stack d => mixHash 1 (hash d)
    | .param p => mixHash 2 (hash p)
    | .roSym s => mixHash 3 (hash s)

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
  returnsRoWords : List Bool := []
  memPtrInfo : Std.HashMap Nat (RoMemBase × Option Nat) := {}
  roWholeMem : Std.HashSet RoMemBase := {}
  roMemRanges : Std.HashMap RoMemBase (List (Nat × Nat)) := {}
  slotPtrTargets : Std.HashMap (RoMemBase × Option Nat) (List (RoMemBase × Option Nat)) := {}
  memPtrTargets : Std.HashMap Nat (List (RoMemBase × Option Nat)) := {}
  joinVarIds : Std.HashMap Nat (List LVar) := {}

abbrev LowerM := StateT LowerState (Except String)

structure JumpTarget : Type where
  lblId : Nat
  vars : List (Nat × String × C0Type × Ty)
  overrideJump : Option (LocalEnv → LowerM LExpr) := none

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
  retCont : Option (List (C0Type × LArg) → LowerM LExpr) := none
  retTy : C0Type := .void
  fnMutatedParams : Std.HashMap String (List Bool) := {}
  roRetFns : Std.HashSet String := {}
  roRetWords : Std.HashMap String (List Bool) := {}
  addrTaken : Std.HashSet String := {}
  roSummary : RoUnitSummary := {}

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

def emitJumpTarget (env : LocalEnv) (tgt : JumpTarget) : LowerM LExpr := do
  match tgt.overrideJump with
  | some fn => fn env
  | none =>
    let args ← MonadExcept.ofExcept (snapshotArgs env tgt.vars)
    let st ← get
    let jLvs := st.joinVarIds.getD tgt.lblId []
    for (a, lv) in args.zip jLvs do
      if let .var sid _ := a then
        if st.roLVarIds.contains sid then
          modify fun s => { s with roLVarIds := s.roLVarIds.insert lv.id }
        if let some pIdx := st.paramLVarToIdx.get? sid then
          modify fun s => { s with paramLVarToIdx := s.paramLVarToIdx.insert lv.id pIdx }
        if let some info := st.memPtrInfo.get? sid then
          modify fun s =>
            let prev := s.memPtrTargets.getD lv.id []
            let merged := if prev.contains info then prev else info :: prev
            { s with
              memPtrInfo := s.memPtrInfo.insert lv.id info
              memPtrTargets := s.memPtrTargets.insert lv.id merged }
        if let some tgts := st.memPtrTargets.get? sid then
          modify fun s =>
            let prev := s.memPtrTargets.getD lv.id []
            let merged := tgts.foldl (fun acc t => if acc.contains t then acc else t :: acc) prev
            { s with memPtrTargets := s.memPtrTargets.insert lv.id merged }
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

def mergeMemPtrTargets (did : Nat) (tgts : List (RoMemBase × Option Nat)) :
    LowerM Unit := do
  if tgts.isEmpty then return ()
  modify fun s =>
    let prev := s.memPtrTargets.getD did []
    let merged := tgts.foldl (fun acc t => if acc.contains t then acc else t :: acc) prev
    { s with memPtrTargets := s.memPtrTargets.insert did merged }

def propagateRo (src dst : LArg) : LowerM Unit := do
  let st ← get
  if isRoLArg st src then
    markLArgRo dst
  if let (.var sid _, .var did _) := (src, dst) then
    if let some pIdx := st.paramLVarToIdx.get? sid then
      modify fun s => { s with paramLVarToIdx := s.paramLVarToIdx.insert did pIdx }
    if let some info := st.memPtrInfo.get? sid then
      modify fun s => { s with memPtrInfo := s.memPtrInfo.insert did info }
      mergeMemPtrTargets did [info]
    mergeMemPtrTargets did (st.memPtrTargets.getD sid [])

def propagateRoOffset (src dst : LArg) (off : Nat) : LowerM Unit := do
  let st ← get
  if isRoLArg st src then
    markLArgRo dst
  if let (.var sid _, .var did _) := (src, dst) then
    if let some pIdx := st.paramLVarToIdx.get? sid then
      modify fun s => { s with paramLVarToIdx := s.paramLVarToIdx.insert did pIdx }
    if let some (base, o?) := st.memPtrInfo.get? sid then
      let shifted := (base, o?.map (· + off))
      modify fun s => { s with memPtrInfo := s.memPtrInfo.insert did shifted }
      mergeMemPtrTargets did [shifted]
    mergeMemPtrTargets did ((st.memPtrTargets.getD sid []).map fun (b, o?) =>
      (b, o?.map (· + off)))

def propagateRoDynOffset (src dst : LArg) : LowerM Unit := do
  let st ← get
  if isRoLArg st src then
    markLArgRo dst
  if let (.var sid _, .var did _) := (src, dst) then
    if let some pIdx := st.paramLVarToIdx.get? sid then
      modify fun s => { s with paramLVarToIdx := s.paramLVarToIdx.insert did pIdx }
    if let some (base, _) := st.memPtrInfo.get? sid then
      modify fun s => { s with memPtrInfo := s.memPtrInfo.insert did (base, none) }
      mergeMemPtrTargets did [(base, none)]
    mergeMemPtrTargets did ((st.memPtrTargets.getD sid []).map fun (b, _) => (b, none))

def getPtrTargets (st : LowerState) (a : LArg) : List (RoMemBase × Option Nat) :=
  match a with
  | .var id _ =>
    let baseL := (st.memPtrInfo.get? id).toList
    (st.memPtrTargets.getD id []).foldl
      (fun acc t => if acc.contains t then acc else t :: acc) baseL
  | _ => []

def markBaseRangeRo (base : RoMemBase) (off? : Option Nat) (sz : Nat) : LowerM Unit := do
  match off? with
  | none => modify fun s => { s with roWholeMem := s.roWholeMem.insert base }
  | some off =>
    let st ← get
    let prev := st.roMemRanges.getD base []
    if !prev.contains (off, sz) then
      modify fun s => { s with roMemRanges := s.roMemRanges.insert base ((off, sz) :: prev) }

def isBaseRangeRo (st : LowerState) (base : RoMemBase) (off? : Option Nat) (sz : Nat) : Bool :=
  if st.roWholeMem.contains base then true
  else
    let ranges := st.roMemRanges.getD base []
    match off? with
    | none => !ranges.isEmpty
    | some off => ranges.any fun (rOff, rSz) => off < rOff + rSz && rOff < off + sz

def recordSlotPtrTargets (slot : RoMemBase × Option Nat)
    (tgts : List (RoMemBase × Option Nat)) : LowerM Unit := do
  if tgts.isEmpty then return ()
  modify fun s =>
    let prev := s.slotPtrTargets.getD slot []
    let merged := tgts.foldl (fun acc t => if acc.contains t then acc else t :: acc) prev
    { s with slotPtrTargets := s.slotPtrTargets.insert slot merged }

def recordSlotPtrStore (addr val : LArg) : LowerM Unit := do
  let st ← get
  let valTgts := getPtrTargets st val
  if !valTgts.isEmpty then
    for slot in getPtrTargets st addr do
      recordSlotPtrTargets slot valTgts

def lookupSlotPtrTargets (st : LowerState) (slot : RoMemBase × Option Nat) :
    List (RoMemBase × Option Nat) :=
  match slot with
  | (base, some off) =>
    let exact := st.slotPtrTargets.getD (base, some off) []
    let wild := st.slotPtrTargets.getD (base, none) []
    wild.foldl (fun acc t => if acc.contains t then acc else t :: acc) exact
  | (base, none) =>
    st.slotPtrTargets.toList.foldl (fun acc ((b, _), ts) =>
      if b == base then ts.foldl (fun a t => if a.contains t then a else t :: a) acc
      else acc) []

def propagateSlotPtrLoad (addr dst : LArg) : LowerM Unit := do
  let st ← get
  if let .var did _ := dst then
    for slot in getPtrTargets st addr do
      mergeMemPtrTargets did (lookupSlotPtrTargets st slot)

def markMemRangeRo (addr : LArg) (sz : Nat) (whole : Bool := false) : LowerM Unit := do
  let st ← get
  for (base, off?) in getPtrTargets st addr do
    markBaseRangeRo base (if whole then none else off?) sz

def isMemRangeRo (st : LowerState) (addr : LArg) (sz : Nat) (whole : Bool := false) : Bool :=
  (getPtrTargets st addr).any fun (base, off?) =>
    isBaseRangeRo st base (if whole then none else off?) sz

def propagateRoMemLoad (sz : Nat) (addr dst : LArg) : LowerM Unit := do
  if isMemRangeRo (← get) addr sz then
    markLArgRo dst

def registerJoinVars (lblId : Nat) (lvs : List LVar) : LowerM Unit :=
  modify fun st => { st with joinVarIds := st.joinVarIds.insert lblId lvs }

def emitJoinJump (lblId : Nat) (ts : List Ty) (args : List LArg) : LowerM LExpr := do
  let st ← get
  for (a, lv) in args.zip (st.joinVarIds.getD lblId []) do
    propagateRo a (.var lv.id lv.ty)
  pure (.jump lblId ts args)

def tyByteSize : Ty → Nat
  | .bool => 1
  | .bits n => max 1 ((n + 7) / 8)
  | .float f => max 1 (f.width / 8)
  | .pair a b => tyByteSize a + tyByteSize b

def emitRoAddr (sym : Sym) (nm : String := "ro") (k : LArg → LowerM LExpr) : LowerM LExpr := do
  let b ← freshLVar nm i64
  modify fun st =>
    let info := (RoMemBase.roSym sym, some 0)
    let prev := st.memPtrTargets.getD b.id []
    let tgts := if prev.contains info then prev else info :: prev
    { st with
      roLVarIds := st.roLVarIds.insert b.id
      memPtrInfo := st.memPtrInfo.insert b.id info
      memPtrTargets := st.memPtrTargets.insert b.id tgts }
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
    emitOp1 i64 [f64] (.bitcast f64 i64 rfl) [cv] "f2b" fun b64 => do
      propagateRoOnly cv b64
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
    propagateRoOffset base res off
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
      if rt matches .ptr _ | .structRef _ | .unionRef _ |
          .anonAggregate _ _ | .f64 | .int _ 64 then
        propagateRoOnly addr v
      if rt matches .ptr _ | .structRef _ | .unionRef _ |
          .anonAggregate _ _ | .int _ 64 then
        propagateSlotPtrLoad addr v
      propagateRoMemLoad (tyByteSize lt) addr v
      k rt v

def storeMemScalar (env : LayoutEnv) (dstTy srcTy : C0Type) (addr rhs : LArg)
    (k : LowerM LExpr) (isNullConst : Bool := false) : LowerM LExpr := do
  let rd ← MonadExcept.ofExcept (resolveType env dstTy)
  convertVal env srcTy rd rhs (isNullConst := isNullConst) fun cv =>
    match rd with
    | .bool => emitOp1 i8 [.bool] (.ofBool 8) [cv] "stb" fun b8 => emitStore i8 b8 addr k
    | _ => do
      let lt ← MonadExcept.ofExcept (lowerScalarTy env rd)
      let st ← get
      if isRoLArg st rhs || isRoLArg st cv then
        markMemRangeRo addr (tyByteSize lt)
      recordSlotPtrStore addr rhs
      recordSlotPtrStore addr cv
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
        let kProp := fun out => do
          propagateRoOnly wordVal out
          k outTy out
        if isSignedInt rdecl && width < wordBits then
          let sh := wordBits - width
          emitOp1 unitTy [unitTy, unitTy] (.shl unitTy)
            [masked, .imm unitTy (BitVec.ofNat wordBits sh)] "bfs1" fun s1 =>
            emitOp1 unitTy [unitTy, unitTy] (.ashr unitTy)
              [s1, .imm unitTy (BitVec.ofNat wordBits sh)] "bfs2" fun sx =>
              convertVal env (.int true wordBits) outTy sx kProp
        else convertVal env (.int false wordBits) outTy masked kProp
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
      emitLoad (.bits unitBits) addr "ldbf" fun raw => do
        propagateRoMemLoad unitBytes addr raw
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
    convertVal env rhsTy rdecl rhs (isNullConst := isNullConst) fun cv =>
      convertVal env rdecl (.int false unitBits) cv fun uval => do
        let valMask : BitVec unitBits := BitVec.ofNat unitBits ((1 <<< width) - 1)
        let maskedStep := fun mv => do
          let shiftedStep := fun sv => do
            addOffset baseAddr (byteOff + unitOff) fun addr => do
              let st ← get
              if rdecl != .bool &&
                  (isRoLArg st rhs || isRoLArg st cv || isRoLArg st uval) then
                markMemRangeRo addr (max 1 unitBytes)
              recordSlotPtrStore addr rhs
              recordSlotPtrStore addr cv
              recordSlotPtrStore addr uval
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

/-! ## `.rodata` Call-Summary & Memory-Range Helpers -/

def initRoSymMemRanges (ctx : LowerCtx) (st0 : LowerState) : LowerState := Id.run do
  let mut st := st0
  for (sym, cs) in ctx.constStructs.toList do
    let mut off : Nat := 0
    let mut ranges : List (Nat × Nat) := []
    for it in cs.rodata.items do
      let sz := it.byteSize
      if let .roPtr targetSym addend := it then
        ranges := (off, 8) :: ranges
        let tgtOff? := if addend >= 0 then some addend.toInt.toNat else none
        let slot := (RoMemBase.roSym sym, some off)
        let prev := st.slotPtrTargets.getD slot []
        let tgt := (RoMemBase.roSym targetSym, tgtOff?)
        if !prev.contains tgt then
          st := { st with slotPtrTargets := st.slotPtrTargets.insert slot (tgt :: prev) }
      off := off + sz
    if !ranges.isEmpty then
      st := { st with roMemRanges := st.roMemRanges.insert (.roSym sym) ranges }
  st

def markMemRangeRoAt (addr : LArg) (relOff sz : Nat) : LowerM Unit := do
  let st ← get
  for (base, off?) in getPtrTargets st addr do
    markBaseRangeRo base (off?.map (· + relOff)) sz

def isMemRangeRoAt (st : LowerState) (addr : LArg) (relOff sz : Nat) : Bool :=
  (getPtrTargets st addr).any fun (base, off?) =>
    isBaseRangeRo st base (off?.map (· + relOff)) sz

def resolvePtrFieldRange? (env : LayoutEnv) (ptrTy : C0Type) (flds : List String) :
    Option (Nat × Nat) :=
  if flds.isEmpty then none
  else
    match resolveType env ptrTy with
    | .ok (.ptr aggTy) =>
      match resolveFieldChain env aggTy flds with
      | .ok (baseOff, .regular fOff _ fsz) => some (baseOff + fOff, max 1 fsz)
      | .ok (baseOff, .bitfield uOff uBytes _ _ _) => some (baseOff + uOff, max 1 uBytes)
      | .error _ => none
    | _ => none

def resolveValFieldRange? (env : LayoutEnv) (valTy : C0Type) (flds : List String) :
    Option (Nat × Nat) :=
  if flds.isEmpty then none
  else
    match resolveFieldChain env valTy flds with
    | .ok (baseOff, .regular fOff _ fsz) => some (baseOff + fOff, max 1 fsz)
    | .ok (baseOff, .bitfield uOff uBytes _ _ _) => some (baseOff + uOff, max 1 uBytes)
    | .error _ => none

def roMatchingAddrTakenTargets (ctx : LowerCtx) (_retTy : C0Type) (paramTys : List C0Type) :
    Except String (List String) := do
  let cAbi ← paramTys.flatMapM (lowerParamTys ctx.layout)
  let mut out : List String := []
  for tgt in ctx.addrTaken.toList do
    let abi? ←
      if let some fd := ctx.fns.get? tgt then
        pure (some (← fd.params.flatMapM fun (t, _) => lowerParamTys ctx.layout t))
      else if let some sg := ctx.externs.get? tgt then
        pure (some (← sg.params.flatMapM fun (t, _) => lowerParamTys ctx.layout t))
      else pure none
    if abi? == some cAbi then
      out := tgt :: out
  pure out

private def roParamAbiRanges (env : LayoutEnv) (paramTys : List C0Type) :
    Option (List (C0Type × Nat × Nat)) := Id.run do
  let mut off := 0
  let mut out : List (C0Type × Nat × Nat) := []
  for pt in paramTys do
    let .ok rpt := resolveType env pt | return none
    let .ok abi := lowerParamTys env rpt | return none
    let len := abi.length
    out := out ++ [(rpt, off, off + len)]
    off := off + len
  some out

def roAbiOverlappingCalleeParams (env : LayoutEnv) (cParams tParams : List C0Type)
    (cIdx : Nat) : List Nat :=
  match roParamAbiRanges env cParams, roParamAbiRanges env tParams with
  | some cRs, some tRs =>
    match cRs[cIdx]? with
    | some (_, cw0, cw1) =>
      tRs.zipIdx.filterMap fun ((_, tw0, tw1), j) =>
        if cw0 < tw1 && tw0 < cw1 then some j else none
    | none => []
  | _, _ => List.range tParams.length

def roFnSig? (ctx : LowerCtx) (fn : String) : Option (C0Type × List C0Type) :=
  if let some fd := ctx.fns.get? fn then some (fd.retTy, fd.params.map Prod.fst)
  else if let some sg := ctx.externs.get? fn then some (sg.retTy, sg.params.map Prod.fst)
  else none

def roAdaptSummaryForCaller (env : LayoutEnv)
    (callerSig? tgtSig? : Option (C0Type × List C0Type)) (sum : RoFnSummary) :
    RoFnSummary := Id.run do
  let (some (cRetRaw, cParams), some (tRetRaw, tParams)) := (callerSig?, tgtSig?)
    | return sum
  let cRet? := (resolveType env cRetRaw).toOption
  let tRet? := (resolveType env tRetRaw).toOption
  let retExact := match cRet?, tRet? with
    | some cr, some tr => cr == tr
    | _, _ => false
  let cRanges? := roParamAbiRanges env cParams
  let tRanges? := roParamAbiRanges env tParams
  if retExact && cRanges?.isSome && cRanges? == tRanges? then
    return sum
  let exactMatch? (j : Nat) : Option Nat :=
    match cRanges?, tRanges? with
    | some cRs, some tRs =>
      match tRs[j]? with
      | some (tTy, tw0, tw1) =>
        cRs.zipIdx.findSome? fun ((cTy, cw0, cw1), i) =>
          if cw0 == tw0 && cw1 == tw1 && cTy == tTy then some i else none
      | none => none
    | _, _ => none
  let overlaps (j : Nat) : List Nat :=
    match cRanges?, tRanges? with
    | some cRs, some tRs =>
      match tRs[j]? with
      | some (_, tw0, tw1) =>
        cRs.zipIdx.filterMap fun ((_, cw0, cw1), i) =>
          if cw0 < tw1 && tw0 < cw1 then some i else none
      | none => List.range cParams.length
    | _, _ => List.range cParams.length
  let mapParam (j : Nat) (flds : List String) : List (Nat × List String) :=
    match exactMatch? j with
    | some i => [(i, flds)]
    | none => (overlaps j).map (·, [])
  let mapSegs (j : Nat) (segs : List (List String)) : List (Nat × List (List String)) :=
    match exactMatch? j with
    | some i => [(i, segs)]
    | none => (overlaps j).map (·, List.replicate (max 1 segs.length) [])
  let mut mFlags := Array.replicate cParams.length false
  let mut mutAny : List Nat := []
  let mut retAny : List (List String × Nat) := []
  let pushMutAny (xs : List Nat) (i : Nat) := if xs.contains i then xs else i :: xs
  let pushRetAny (xs : List (List String × Nat)) (rf : List String) (i : Nat) :=
    if xs.contains (rf, i) then xs else (rf, i) :: xs
  for (isMut, j) in sum.mutFlags.zipIdx do
    if isMut then
      for (i, _) in mapParam j [] do
        if i < mFlags.size then mFlags := mFlags.set! i true
      if (exactMatch? j).isNone then
        for i in overlaps j do mutAny := pushMutAny mutAny i
  let mut mFields : List (Nat × List String) := []
  for (j, flds) in sum.mutFields do
    for p in mapParam j flds do mFields := p :: mFields
    if (exactMatch? j).isNone then
      for i in overlaps j do
        if i < mFlags.size then mFlags := mFlags.set! i true
        mutAny := pushMutAny mutAny i
  let mut dMutFields : List (Nat × List String) := []
  for (j, flds) in sum.derefMutFields do
    for p in mapParam j flds do dMutFields := p :: dMutFields
    if (exactMatch? j).isNone then
      for i in overlaps j do
        if i < mFlags.size then mFlags := mFlags.set! i true
        mutAny := pushMutAny mutAny i
  let mut dMutSegs : List (Nat × List (List String)) := []
  for (j, segs) in sum.derefMutSegs do
    for p in mapSegs j segs do dMutSegs := p :: dMutSegs
    if (exactMatch? j).isNone then
      for i in overlaps j do
        if i < mFlags.size then mFlags := mFlags.set! i true
        dMutFields := (i, []) :: dMutFields
        mutAny := pushMutAny mutAny i
  let retRo := sum.retRo || (!retExact && !sum.retRoFields.isEmpty)
  let retRoFields := if retExact then sum.retRoFields else []
  let mut retPFs : List (Nat × List String) := []
  for (j, flds) in sum.retParamFields do
    match exactMatch? j with
    | some i => retPFs := (i, flds) :: retPFs
    | none =>
      for i in overlaps j do
        retPFs := (i, []) :: retPFs
        retAny := pushRetAny retAny [] i
  let mut retFPFs : List (List String × Nat × List String) := []
  for (rf, j, sf) in sum.retFieldParamFields do
    let rf' := if retExact then rf else []
    match exactMatch? j with
    | some i => retFPFs := (rf', i, sf) :: retFPFs
    | none =>
      for i in overlaps j do
        retFPFs := (rf', i, []) :: retFPFs
        retAny := pushRetAny retAny rf' i
  let mut retPPs : List RoParamPath := []
  for rp in sum.retParamPaths do
    match exactMatch? rp.paramIdx with
    | some i => retPPs := { rp with paramIdx := i } :: retPPs
    | none =>
      for i in overlaps rp.paramIdx do
        let segs' := List.replicate (max 2 rp.segs.length) []
        retPPs := { paramIdx := i, segs := segs', overflow := rp.overflow } :: retPPs
        retAny := pushRetAny retAny [] i
  let mut retFPPs : List (List String × RoParamPath) := []
  for (rf, rp) in sum.retFieldParamPaths do
    let rf' := if retExact then rf else []
    match exactMatch? rp.paramIdx with
    | some i => retFPPs := (rf', { rp with paramIdx := i }) :: retFPPs
    | none =>
      for i in overlaps rp.paramIdx do
        let segs' := List.replicate (max 2 rp.segs.length) []
        retFPPs := (rf', { paramIdx := i, segs := segs', overflow := rp.overflow }) :: retFPPs
        retAny := pushRetAny retAny rf' i
  let mut outRoF := sum.outRoFields.flatMap fun (j, flds) => mapParam j flds
  let outPF := sum.outParamFields.flatMap fun (dj, df, sj, sf) =>
    (mapParam dj df).flatMap fun (di, df') =>
      (mapParam sj sf).map fun (si, sf') => (di, df', si, sf')
  let dOutRo := sum.derefOutRoFields.flatMap fun (j, segs) => mapSegs j segs
  for (j, _) in sum.derefOutRoFields do
    if (exactMatch? j).isNone then
      for i in overlaps j do outRoF := (i, []) :: outRoF
  let dOutPF := sum.derefOutParamFields.flatMap fun (dj, ds, sj, ss, isLt64) =>
    (mapSegs dj ds).flatMap fun (di, ds') =>
      (mapSegs sj ss).map fun (si, ss') => (di, ds', si, ss', isLt64)
  { mutFlags := mFlags.toList
    mutFields := mFields.reverse
    derefMutFields := dMutFields.reverse
    derefMutSegs := dMutSegs.reverse
    retRo
    retRoFields
    retParamFields := retPFs.reverse
    retFieldParamFields := retFPFs.reverse
    retParamPaths := retPPs.reverse
    retFieldParamPaths := retFPPs.reverse
    outRoFields := outRoF
    outParamFields := outPF
    derefOutRoFields := dOutRo
    derefOutParamFields := dOutPF
    mutAnySubfieldParams := mutAny.reverse
    retAnySubfieldParams := retAny.reverse
    derefMutSiblingParams := sum.derefMutSiblingParams.flatMap fun j =>
      match exactMatch? j with | some i => [i] | none => overlaps j
    outRoSiblingParams := sum.outRoSiblingParams.flatMap fun j =>
      match exactMatch? j with | some i => [i] | none => overlaps j
    outParamSiblingParams := sum.outParamSiblingParams.flatMap fun (dj, sj, sf) =>
      (match exactMatch? dj with | some i => [i] | none => overlaps dj).flatMap fun di =>
        (mapParam sj sf).map fun (si, sf') => (di, si, sf') }

def roMergedMutInfo (ctx : LowerCtx) (tgts : List String) (arity : Nat)
    (callerSig? : Option (C0Type × List C0Type) := none) :
    Option (List Bool) × List (Nat × List String) := Id.run do
  let mut mFlags := List.replicate arity false
  let mut mFields : List (Nat × List String) := []
  for tgt in tgts do
    let rawSum := ctx.roSummary.fnSummaries.getD tgt {}
    let sum := match callerSig? with
      | some _ => roAdaptSummaryForCaller ctx.layout callerSig? (roFnSig? ctx tgt) rawSum
      | none => rawSum
    let fs := match callerSig? with
      | some _ => sum.mutFlags
      | none => ctx.fnMutatedParams.getD tgt []
    mFlags := (List.range arity).map fun i =>
      (mFlags[i]?.getD false) || (fs[i]?.getD false)
    for mf in sum.mutFields do
      if !mFields.contains mf then mFields := mf :: mFields
  (some mFlags, mFields)

def isParamArgFieldRo (env : LayoutEnv) (st : LowerState) (pty : C0Type)
    (words : List (C0Type × LArg)) (flds : List String) : Bool :=
  match words with
  | [(_, a)] => isRoLArg st a
  | [(_, lo), (_, hi)] =>
    match resolveValFieldRange? env pty flds with
    | some (off, sz) =>
      (off < 8 && isRoLArg st lo) || (off + sz > 8 && isRoLArg st hi)
    | none => isRoLArg st lo || isRoLArg st hi
  | _ => words.any fun (_, a) => isRoLArg st a

def roGroupCallArgs (env : LayoutEnv) (paramTys : List C0Type) (argVals : List (C0Type × LArg)) :
    Except String (List (C0Type × List (C0Type × LArg))) := do
  let mut rem := argVals
  let mut out : List (C0Type × List (C0Type × LArg)) := []
  for pt in paramTys do
    let rpt ← resolveType env pt
    if ← isTwoRegStruct16B env rpt then
      match rem with
      | w0 :: w1 :: rest =>
        out := out ++ [(rpt, [w0, w1])]
        rem := rest
      | _ => throw "internal error: truncated 16-byte struct argument group"
    else
      match rem with
      | w0 :: rest =>
        out := out ++ [(rpt, [w0])]
        rem := rest
      | _ => throw "internal error: missing scalar argument group"
  pure out

private def markRetFieldRo (env : LayoutEnv) (retTy : C0Type)
    (binders : List LVar) (flds : List String) : LowerM Unit := do
  if binders.length == 2 then
    if ← MonadExcept.ofExcept (isTwoRegStruct16B env retTy) then
      match resolveValFieldRange? env retTy flds with
      | some (off, sz) =>
        if off < 8 then markLArgRo (.var binders[0]!.id binders[0]!.ty)
        if off + sz > 8 then markLArgRo (.var binders[1]!.id binders[1]!.ty)
      | none =>
        for b in binders do markLArgRo (.var b.id b.ty)
      return ()
  for b in binders do
    markLArgRo (.var b.id b.ty)

private def peelPtrElemType? (env : LayoutEnv) (ty? : Option C0Type) : Option C0Type :=
  ty?.bind fun t =>
    match resolveType env t with
    | .ok (.ptr elem) | .ok (.array elem _) => (resolveType env elem).toOption
    | _ => none

private def resolveValFieldType? (env : LayoutEnv) (ty? : Option C0Type)
    (flds : List String) : Option C0Type :=
  if flds.isEmpty then ty?
  else ty?.bind fun ty =>
    match resolveFieldChain env ty flds with
    | .ok (_, .regular _ fty _) => (resolveType env fty).toOption
    | .ok (_, .bitfield _ _ _ _ dty) => (resolveType env dty).toOption
    | .error _ => none

private def roSegsTargetType? (env : LayoutEnv) (pty : C0Type)
    (segs : List (List String)) : Option C0Type :=
  match segs with
  | [] => (resolveType env pty).toOption
  | seg0 :: rest =>
    let ty0? := resolveValFieldType? env (some pty) seg0
    rest.foldl (fun cur? seg =>
      let elem? := peelPtrElemType? env cur?
      resolveValFieldType? env elem? seg) ty0?

private def roPickFieldWordArgs (env : LayoutEnv) (pty : C0Type)
    (ws : List (C0Type × LArg)) (flds : List String) : List LArg :=
  if flds.isEmpty || ws.length != 2 then ws.map Prod.snd
  else match resolveValFieldRange? env pty flds with
    | some (off, sz) =>
      (if off < 8 then [ws[0]!.2] else []) ++ (if off + sz > 8 then [ws[1]!.2] else [])
    | none => ws.map Prod.snd

private def roResolveMemLocsWithInterm (env : LayoutEnv) (st : LowerState) (pty : C0Type)
    (ws : List (C0Type × LArg)) (segs : List (List String)) :
    List (RoMemBase × Option Nat × Nat) × Bool := Id.run do
  match segs with
  | [] | [_] => ([], false)
  | seg0 :: rest =>
    let mut locs : List (RoMemBase × Option Nat) := []
    let mut intermRo := false
    for c in roPickFieldWordArgs env pty ws seg0 do
      if isRoLArg st c then intermRo := true
      for t in getPtrTargets st c do
        if !locs.contains t then locs := locs ++ [t]
    let mut curTy? := peelPtrElemType? env (resolveValFieldType? env (some pty) seg0)
    for seg in rest.dropLast do
      let mut nextLocs : List (RoMemBase × Option Nat) := []
      for (base, off?) in locs do
        let (slotOff?, slotSz) :=
          if seg.isEmpty then (none, 8)
          else match curTy?.bind (resolveValFieldRange? env · seg) with
            | some (fOff, fSz) => (off?.map (· + fOff), fSz)
            | none => (none, 8)
        if isBaseRangeRo st base slotOff? slotSz then
          intermRo := true
        for t in lookupSlotPtrTargets st (base, slotOff?) do
          if !nextLocs.contains t then nextLocs := nextLocs ++ [t]
      locs := nextLocs
      curTy? := peelPtrElemType? env (resolveValFieldType? env curTy? seg)
    let lastSeg := rest.getLast!
    let mut out : List (RoMemBase × Option Nat × Nat) := []
    for (base, off?) in locs do
      if lastSeg.isEmpty then
        match curTy? with
        | some t =>
          if t == .void then
            out := out ++ [(base, none, 8)]
          else
            let sz := match (typeSizeAlign env t).toOption with
              | some (s, _) => if s == 0 then 8 else s
              | none => 8
            out := out ++ [(base, off?, sz)]
        | none =>
          out := out ++ [(base, none, 8)]
      else match curTy?.bind (resolveValFieldRange? env · lastSeg) with
        | some (fOff, fSz) => out := out ++ [(base, off?.map (· + fOff), fSz)]
        | none => out := out ++ [(base, none, 8)]
    (out, intermRo)

private def roResolveMemLocs (env : LayoutEnv) (st : LowerState) (pty : C0Type)
    (ws : List (C0Type × LArg)) (segs : List (List String)) :
    List (RoMemBase × Option Nat × Nat) :=
  (roResolveMemLocsWithInterm env st pty ws segs).1

private def roCopyBaseRangeTaint (st0 : LowerState) (srcLoc : RoMemBase × Option Nat × Nat)
    (dstLoc : RoMemBase × Option Nat × Nat) : LowerM Unit := do
  let (sBase, sOff?, sSz) := srcLoc
  let (dBase, dOff?, dSz) := dstLoc
  if st0.roWholeMem.contains sBase then
    markBaseRangeRo dBase dOff? dSz
  else match sOff?, dOff? with
    | some sOff, some dOff =>
      for (rOff, rSz) in st0.roMemRanges.getD sBase [] do
        if sOff < rOff + rSz && rOff < sOff + sSz then
          let ovStart := max rOff sOff
          let ovEnd := min (rOff + rSz) (sOff + sSz)
          let relOff := ovStart - sOff
          let ovSz := ovEnd - ovStart
          if relOff < dSz then
            markBaseRangeRo dBase (some (dOff + relOff)) (min ovSz (dSz - relOff))
      for ((sb, so?), tgts) in st0.slotPtrTargets.toList do
        if sb == sBase then
          match so? with
          | some slotOff =>
            if sOff ≤ slotOff && slotOff < sOff + sSz then
              let relOff := slotOff - sOff
              if relOff < dSz then
                recordSlotPtrTargets (dBase, some (dOff + relOff)) tgts
          | none => recordSlotPtrTargets (dBase, none) tgts
    | _, _ =>
      if isBaseRangeRo st0 sBase sOff? sSz then
        markBaseRangeRo dBase dOff? dSz

def roPostCallPropagate (ctx : LowerCtx) (tgts : List String)
    (paramGroups : List (C0Type × List (C0Type × LArg))) (binders : List LVar)
    (retTy : C0Type := .void)
    (callerSig? : Option (C0Type × List C0Type) := none) : LowerM Unit := do
  let st0 ← get
  if tgts.any ctx.roRetFns.contains then
    for b in binders do
      markLArgRo (.var b.id b.ty)
  for tgt in tgts do
    if let some wFlags := ctx.roRetWords.get? tgt then
      if wFlags.length == binders.length then
        for (b, isRo) in binders.zip wFlags do
          if isRo then markLArgRo (.var b.id b.ty)
      else if wFlags.any id then
        for b in binders do markLArgRo (.var b.id b.ty)
    let rawSum := ctx.roSummary.fnSummaries.getD tgt {}
    let sum := match callerSig? with
      | some _ => roAdaptSummaryForCaller ctx.layout callerSig? (roFnSig? ctx tgt) rawSum
      | none => rawSum
    for (i, flds) in sum.derefMutFields do
      if let some (pty, ws) := paramGroups[i]? then
        let curSt ← get
        let isRo := match ws with
          | [(_, a)] =>
            match resolvePtrFieldRange? ctx.layout pty flds with
            | some (off, sz) => isMemRangeRoAt curSt a off sz
            | none => isMemRangeRo curSt a 8 (whole := true)
          | _ =>
            (roPickFieldWordArgs ctx.layout pty ws flds).any
              (isMemRangeRo curSt · 8 (whole := true))
        if isRo then
          throw "cannot pass read-only '.rodata' pointer contents to mutating parameter"
    for (i, segs) in sum.derefMutSegs do
      if let some (pty, ws) := paramGroups[i]? then
        let curSt ← get
        let (locs, intermRo) := roResolveMemLocsWithInterm ctx.layout curSt pty ws segs
        let allWild := segs.all (·.isEmpty)
        let isRo := intermRo ||
          (if allWild then
            ws.any (fun (_, a) => isRoLArg curSt a || isMemRangeRo curSt a 8 (whole := true)) ||
            locs.any fun (b, _, _) => isBaseRangeRo curSt b none 8
          else
            locs.any fun (b, o?, sz) => isBaseRangeRo curSt b o? sz)
        if isRo then
          throw "cannot pass read-only '.rodata' pointer contents to mutating parameter"
    for (i, flds) in sum.outRoFields do
      if let some (pty, [(_, a)]) := paramGroups[i]? then
        match resolvePtrFieldRange? ctx.layout pty flds with
        | some (off, sz) => markMemRangeRoAt a off sz
        | none => markMemRangeRo a 8 (whole := true)
    for (dstIdx, dstFlds, srcIdx, srcFlds) in sum.outParamFields do
      if let (some (dstPty, [(_, dstA)]), some (srcPty, srcWs)) :=
          (paramGroups[dstIdx]?, paramGroups[srcIdx]?) then
        let srcTgts := (roPickFieldWordArgs ctx.layout srcPty srcWs srcFlds).flatMap
          (getPtrTargets st0)
        for (dbase, doff?) in getPtrTargets st0 dstA do
          let slotOff? :=
            if dstFlds.isEmpty then doff?
            else match resolvePtrFieldRange? ctx.layout dstPty dstFlds with
              | some (off, _) => doff?.map (· + off)
              | none => none
          recordSlotPtrTargets (dbase, slotOff?) srcTgts
        if srcFlds.isEmpty && srcWs.length == 2 then
          let baseOff? :=
            if dstFlds.isEmpty then some 0
            else (resolvePtrFieldRange? ctx.layout dstPty dstFlds).map Prod.fst
          match baseOff? with
          | some baseOff =>
            if isRoLArg st0 srcWs[0]!.2 then markMemRangeRoAt dstA baseOff 8
            if isRoLArg st0 srcWs[1]!.2 then markMemRangeRoAt dstA (baseOff + 8) 8
          | none =>
            if isRoLArg st0 srcWs[0]!.2 || isRoLArg st0 srcWs[1]!.2 then
              markMemRangeRo dstA 8 (whole := true)
        else if isParamArgFieldRo ctx.layout st0 srcPty srcWs srcFlds then
          match resolvePtrFieldRange? ctx.layout dstPty dstFlds with
          | some (off, sz) => markMemRangeRoAt dstA off sz
          | none => markMemRangeRo dstA 8 (whole := true)
    for (i, segs) in sum.derefOutRoFields do
      if let some (pty, ws) := paramGroups[i]? then
        for (base, off?, sz) in roResolveMemLocs ctx.layout st0 pty ws segs do
          markBaseRangeRo base off? sz
    for (dstIdx, dstSegs, srcIdx, srcSegs, isLt64) in sum.derefOutParamFields do
      if let (some (dstPty, dstWs), some (srcPty, srcWs)) :=
          (paramGroups[dstIdx]?, paramGroups[srcIdx]?) then
        let dstLocs := roResolveMemLocs ctx.layout st0 dstPty dstWs dstSegs
        if srcSegs.length ≤ 1 then
          if isParamArgFieldRo ctx.layout st0 srcPty srcWs (srcSegs.headD []) then
            for (base, off?, sz) in dstLocs do
              markBaseRangeRo base off? sz
          if !isLt64 then
            let srcPtrTgts :=
              (roPickFieldWordArgs ctx.layout srcPty srcWs (srcSegs.headD [])).flatMap
                (getPtrTargets st0)
            for (base, off?, _) in dstLocs do
              recordSlotPtrTargets (base, off?) srcPtrTgts
        else
          let (srcLocs, srcIntermRo) :=
            roResolveMemLocsWithInterm ctx.layout st0 srcPty srcWs srcSegs
          let skipSeg0RoSym := isLt64 && srcSegs.length == 2 &&
            !srcLocs.isEmpty && srcLocs.all fun (b, _, _) => b matches .roSym _
          if !skipSeg0RoSym && srcIntermRo then
            for (base, off?, sz) in dstLocs do
              markBaseRangeRo base off? sz
          else
            for sLoc in srcLocs do
              for dLoc in dstLocs do
                roCopyBaseRangeTaint st0 sLoc dLoc
          if !isLt64 then
            let srcPtrTgts := srcLocs.flatMap fun (b, o?, _) => lookupSlotPtrTargets st0 (b, o?)
            for (base, off?, _) in dstLocs do
              recordSlotPtrTargets (base, off?) srcPtrTgts
    if sum.retRo then
      for b in binders do markLArgRo (.var b.id b.ty)
    for retFlds in sum.retRoFields do
      markRetFieldRo ctx.layout retTy binders retFlds
    for (i, flds) in sum.retParamFields do
      if let some (pty, ws) := paramGroups[i]? then
        if flds.isEmpty && ws.length == 2 && binders.length == 2 then
          propagateRo ws[0]!.2 (.var binders[0]!.id binders[0]!.ty)
          propagateRo ws[1]!.2 (.var binders[1]!.id binders[1]!.ty)
        else if flds.isEmpty && ws.length == 1 && binders.length == 1 then
          propagateRo ws[0]!.2 (.var binders[0]!.id binders[0]!.ty)
        else if isParamArgFieldRo ctx.layout st0 pty ws flds then
          for b in binders do
            markLArgRo (.var b.id b.ty)
    for (retFlds, i, srcFlds) in sum.retFieldParamFields do
      if let some (pty, ws) := paramGroups[i]? then
        if retFlds.isEmpty && srcFlds.isEmpty && ws.length == 2 && binders.length == 2 then
          propagateRo ws[0]!.2 (.var binders[0]!.id binders[0]!.ty)
          propagateRo ws[1]!.2 (.var binders[1]!.id binders[1]!.ty)
        else if isParamArgFieldRo ctx.layout st0 pty ws srcFlds then
          markRetFieldRo ctx.layout retTy binders retFlds
    let rRet? := (resolveType ctx.layout retTy).toOption
    let retIsLt64 := match rRet? with | some (.int _ w) => w < 64 | _ => false
    for rp in sum.retParamPaths do
      if let some (pty, ws) := paramGroups[rp.paramIdx]? then
        let (locs, intermRo) := roResolveMemLocsWithInterm ctx.layout st0 pty ws rp.segs
        let segIsLt64 := match roSegsTargetType? ctx.layout pty rp.segs with
          | some (.int _ w) => w < 64
          | _ => false
        let skipSeg0RoSym := (retIsLt64 || segIsLt64) && !rp.pendingAddr && rp.segs.length == 2 &&
          !locs.isEmpty && locs.all fun (b, _, _) => b matches .roSym _
        let hitRo :=
          if rp.pendingAddr then intermRo
          else (!skipSeg0RoSym && intermRo) ||
               locs.any fun (b, o?, sz) => isBaseRangeRo st0 b o? sz
        if hitRo then
          for b in binders do markLArgRo (.var b.id b.ty)
        for (base, off?, _) in locs do
          let ts := if rp.pendingAddr then [(base, off?)] else lookupSlotPtrTargets st0 (base, off?)
          for b in binders do mergeMemPtrTargets b.id ts
    for (retFlds, rp) in sum.retFieldParamPaths do
      if let some (pty, ws) := paramGroups[rp.paramIdx]? then
        let (locs, intermRo) := roResolveMemLocsWithInterm ctx.layout st0 pty ws rp.segs
        let fldIsLt64 := match resolveValFieldType? ctx.layout rRet? retFlds with
          | some (.int _ w) => w < 64
          | _ => false
        let segIsLt64 := match roSegsTargetType? ctx.layout pty rp.segs with
          | some (.int _ w) => w < 64
          | _ => false
        let skipSeg0RoSym := (fldIsLt64 || segIsLt64) && !rp.pendingAddr && rp.segs.length == 2 &&
          !locs.isEmpty && locs.all fun (b, _, _) => b matches .roSym _
        let hitRo :=
          if rp.pendingAddr then intermRo
          else (!skipSeg0RoSym && intermRo) ||
               locs.any fun (b, o?, sz) => isBaseRangeRo st0 b o? sz
        if hitRo then
          markRetFieldRo ctx.layout retTy binders retFlds
    for (retFlds, i) in sum.retAnySubfieldParams do
      if let some (_, ws) := paramGroups[i]? then
        if ws.any (fun (_, a) => isRoLArg st0 a || isMemRangeRo st0 a 8 (whole := true)) then
          markRetFieldRo ctx.layout retTy binders retFlds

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
