/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Interprocedural Stack-Escape Summaries (`Cpp.StackAllocPrepSummary`)

Shared constants, type predicates, and whole-TU fixpoint interprocedural escape summaries
(`FnEscapeSummary`, `FnEscapeEffects`, `computeFnEscapeEffects`) re-exported by `StackAllocPrep`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

def fnRefClsPrefix : String := "__cpp0_fnref_"

/-- Collect all field names visible on `clsCanon` and its ancestors. -/
def classFieldNamesInHierarchy (sym : SymbolTable) (clsCanon : String) : Std.HashSet String :=
  match sym.classes.get? clsCanon with
  | none => {}
  | some ci =>
    (clsCanon :: ci.ancestors).foldl (fun acc anc =>
      match sym.classes.get? anc with
      | some aci =>
        aci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name) acc
      | none => acc) {}

/-- Return the root local variable name if `e` is `nm` or a field chain `nm.f1.f2`. -/
partial def rootVarOfFieldChain? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => rootVarOfFieldChain? b
  | _ => none

/-- Return all root local variable names across field chains and ternary `c ? a : b` branches. -/
partial def rootVarsOfFieldChain : CppExpr → List String
  | .var nm => [nm]
  | .field b _ => rootVarsOfFieldChain b
  | .ternary _ t f => rootVarsOfFieldChain t ++ rootVarsOfFieldChain f
  | _ => []

/-- Interprocedural stack-pointer escape summary for a single function or method.
Parameter index `0` is `this` for non-static methods, constructors, and destructors. -/
structure FnEscapeSummary : Type where
  paramToParam : List (Nat × Nat) := []
  paramDerefToParam : List (Nat × Nat) := []
  paramDeepStore : List (Nat × Nat) := []
  paramToRet : List Nat := []
  paramDerefToRet : List Nat := []
  paramEscapesGlobal : List Nat := []
  deriving Repr, BEq, Inhabited

/-- Whole-TU interprocedural escape summary table indexed by function and method keys. -/
structure FnEscapeEffects : Type where
  byFn : Std.HashMap String FnEscapeSummary := {}
  byMethod : Std.HashMap String FnEscapeSummary := {}
  deriving Inhabited

def maxOpt (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (Nat.max x y)
  | some x, none => some x | none, some y => some y | none, none => none

def foldMaxOpt (xs : List (Option Nat)) : Option Nat := xs.foldl maxOpt none

def dedupNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def dedupPair (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  xs.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) []

def unionSet (a b : Std.HashSet String) : Std.HashSet String :=
  b.toList.foldl Std.HashSet.insert a

def mergeSummary (a b : FnEscapeSummary) : FnEscapeSummary := {
  paramToParam := dedupPair (a.paramToParam ++ b.paramToParam)
  paramDerefToParam := dedupPair (a.paramDerefToParam ++ b.paramDerefToParam)
  paramDeepStore := dedupPair (a.paramDeepStore ++ b.paramDeepStore)
  paramToRet := dedupNat (a.paramToRet ++ b.paramToRet)
  paramDerefToRet := dedupNat (a.paramDerefToRet ++ b.paramDerefToRet)
  paramEscapesGlobal := dedupNat (a.paramEscapesGlobal ++ b.paramEscapesGlobal)
}

partial def tyCanContainStackRef (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .enumTag _ _ | .nullptrTy | .fnPtr _ _ => false
    | .ptr _ | .ref _ | .rvalRef _ | .span _ => true
    | .array elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ =>
      tyCanContainStackRef sym elem (fuel - 1) seen
    | .expected ok err =>
      tyCanContainStackRef sym ok (fuel - 1) seen ||
      tyCanContainStackRef sym err (fuel - 1) seen
    | .tuple ts => ts.any fun t => tyCanContainStackRef sym t (fuel - 1) seen
    | .anonAggregate _ flds => flds.any fun f => tyCanContainStackRef sym f.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if nm.startsWith fnRefClsPrefix then true
      else if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci => ci.fields.any fun f => tyCanContainStackRef sym f.ty (fuel - 1) (nm :: seen)
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => tyCanContainStackRef sym tgt (fuel - 1) (nm :: seen)
          | none => !sym.enums.contains nm
    | _ => (isFnRefType? qt).isSome

/-- Recursive check for whether `qt` can carry a pointer, reference, `function_ref`, or 64-bit
integer address (including inside structs/unions/arrays/tuples/containers). -/
partial def tyCanCarryPtrOrAddr (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .void | .bool | .f64 | .enumTag _ _ | .nullptrTy | .fnPtr _ _ => false
    | .int _ w => w == 64
    | .ptr _ | .ref _ | .rvalRef _ | .span _ => true
    | .array elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ =>
      tyCanCarryPtrOrAddr sym elem (fuel - 1) seen
    | .expected ok err =>
      tyCanCarryPtrOrAddr sym ok (fuel - 1) seen ||
      tyCanCarryPtrOrAddr sym err (fuel - 1) seen
    | .tuple ts => ts.any fun t => tyCanCarryPtrOrAddr sym t (fuel - 1) seen
    | .anonAggregate _ flds => flds.any fun f => tyCanCarryPtrOrAddr sym f.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if nm.startsWith fnRefClsPrefix then true
      else if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci => ci.fields.any fun f => tyCanCarryPtrOrAddr sym f.ty (fuel - 1) (nm :: seen)
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => tyCanCarryPtrOrAddr sym tgt (fuel - 1) (nm :: seen)
          | none => !sym.enums.contains nm
    | _ => (isFnRefType? qt).isSome

def isInplaceVecQual (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .inplaceVector _ _ => true
  | .structTag [nm] _ | .named [nm] _ => nm.startsWith "bssl_InplaceVector_"
  | _ => false

def isKnownSafeExternalCall (nm : String) : Bool :=
  nm == "c0_abort" || nm.startsWith "c0_slab_" || nm.startsWith "c0_page_" ||
  nm.startsWith "c0_buddy_" || nm.startsWith "c0_f64_" ||
  nm == "bssl_make_span" || nm == "bssl_make_const_span" ||
  nm == "bssl_memzero" || nm == "bssl_cleanse" || nm == "bssl_crypto_memcmp" ||
  nm.startsWith "__cpp0_fnref_"

def stripVDispTag (nm : String) : String :=
  if nm.startsWith "__cpp0_vdisp__" then
    let rest := (nm.drop 14).toString
    match rest.splitOn "__" with
    | _ :: tl => if tl.isEmpty then nm else String.intercalate "__" tl
    | [] => nm
  else nm

def lookupSummaryForCall? (effs : FnEscapeEffects) (fn : List String) :
    Option FnEscapeSummary :=
  let stem := manglePath fn
  let stripped := stripVDispTag stem
  effs.byFn.get? stem <|> effs.byFn.get? stripped <|>
    effs.byMethod.get? stem <|> effs.byMethod.get? stripped <|>
    (fn.getLast?.bind fun raw => effs.byFn.get? raw <|> effs.byMethod.get? raw)

def lookupSummaryForMethod? (effs : FnEscapeEffects) (cls? : Option String)
    (meth : String) : Option FnEscapeSummary :=
  let realM := stripVDispTag meth
  (cls?.bind fun c => effs.byMethod.get? s!"{c}::{realM}") <|>
    effs.byMethod.get? meth <|> effs.byMethod.get? realM <|>
    effs.byFn.get? meth <|> effs.byFn.get? realM

/-! ## Whole-TU Interprocedural Summary Computation (`computeFnEscapeEffects`) -/

private structure SumCtx : Type where
  sym : SymbolTable
  effs : FnEscapeEffects
  retIsRef : Bool := false
  classFields : Std.HashSet String := {}
  varTys : Std.HashMap String QualType := {}
  paramRefs : Std.HashMap String Nat := {}
  varDirect : Std.HashMap String (List Nat) := {}
  varDeref : Std.HashMap String (List Nat) := {}
  varPtrTarget : Std.HashMap String (List Nat) := {}
  summary : FnEscapeSummary := {}

private def SumCtx.addDirect (c : SumCtx) (nm : String) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else { c with varDirect := c.varDirect.insert nm (dedupNat (c.varDirect.getD nm [] ++ ps)) }

private def SumCtx.addDeref (c : SumCtx) (nm : String) (ps : List Nat) : SumCtx :=
  if ps.isEmpty then c
  else { c with varDeref := c.varDeref.insert nm (dedupNat (c.varDeref.getD nm [] ++ ps)) }

private def SumCtx.addSummary (c : SumCtx) (s : FnEscapeSummary) : SumCtx :=
  { c with summary := mergeSummary c.summary s }

private def sumLookupFieldTy? (sym : SymbolTable) (qt : QualType) (fld : String) :
    Option QualType :=
  match qt.stripRef.ty with
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let key := manglePath p
    (sym.classes.get? key).bind fun ci =>
      (ci.canonName :: ci.ancestors).findSome? fun anc =>
        (sym.classes.get? anc).bind fun aci =>
          (aci.fields.find? fun f => f.name == fld && f.name != "__base").map (·.ty)
  | _ => none

private partial def sumInferExprTy? (c : SumCtx) : CppExpr → Option QualType
  | .var nm => c.varTys.get? nm
  | .thisExpr => c.varTys.get? "this"
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => some ty
  | .field b fld => (sumInferExprTy? c b).bind fun bt => sumLookupFieldTy? c.sym bt fld
  | .arrow p fld =>
    (sumInferExprTy? c p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inn | .uniquePtr inn => sumLookupFieldTy? c.sym inn fld
      | _ => none
  | .unary .deref p =>
    (sumInferExprTy? c p).bind fun pt =>
      match pt.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
  | .index a _ =>
    (sumInferExprTy? c a).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | _ => none

private partial def sumInferLValTy? (c : SumCtx) : CppLVal → Option QualType
  | .var nm => c.varTys.get? nm
  | .dot b fld => (sumInferLValTy? c b).bind fun bt => sumLookupFieldTy? c.sym bt fld
  | .arrow p fld =>
    (sumInferExprTy? c p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inn | .uniquePtr inn => sumLookupFieldTy? c.sym inn fld
      | _ => none
  | .deref p =>
    (sumInferExprTy? c p).bind fun pt =>
      match pt.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
  | .index a _ =>
    (sumInferExprTy? c a).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .exprDot b fld => (sumInferExprTy? c b).bind fun bt => sumLookupFieldTy? c.sym bt fld

private partial def sumExprFlow (c : SumCtx) (e : CppExpr) : List Nat × List Nat :=
  match e with
  | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _
  | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr => ([], [])
  | .thisExpr => ([0], [])
  | .var nm =>
    if c.varDirect.contains nm || c.varDeref.contains nm then
      (c.varDirect.getD nm [], c.varDeref.getD nm [])
    else if c.classFields.contains nm then ([], [0])
    else ([], [])
  | .unary .deref p | .arrow p _ =>
    let (pd, pdr) := sumExprFlow c p
    ([], dedupNat (pd ++ pdr))
  | .unary .addrOf sub =>
    match sub with
    | .unary .deref p | .arrow p _ | .index p _ => sumExprFlow c p
    | _ =>
      match rootVarOfFieldChain? sub with
      | some nm =>
        match c.paramRefs.get? nm with
        | some idx => ([idx], [])
        | none => sumExprFlow c sub
      | none => sumExprFlow c sub
  | .unary .lognot _ => ([], [])
  | .unary _ sub => sumExprFlow c sub
  | .field b _ => sumExprFlow c b
  | .index a _ =>
    let (ad, adr) := sumExprFlow c a
    ([], dedupNat (ad ++ adr))
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s => sumExprFlow c s
  | .binary op l r =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => ([], [])
    | _ =>
      let (ld, ldr) := sumExprFlow c l
      let (rd, rdr) := sumExprFlow c r
      (dedupNat (ld ++ rd), dedupNat (ldr ++ rdr))
  | .ternary _ t f =>
    let (td, tdr) := sumExprFlow c t
    let (fd, fdr) := sumExprFlow c f
    (dedupNat (td ++ fd), dedupNat (tdr ++ fdr))
  | .tupleLit es | .ctorCall _ es =>
    es.foldl (fun (ad, adr) x =>
      let (xd, xdr) := sumExprFlow c x
      (dedupNat (ad ++ xd), dedupNat (adr ++ xdr))) ([], [])
  | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v | .spanMake _ v _ => sumExprFlow c v
  | .call fn _ args =>
    let argFlows := args.map (sumExprFlow c)
    match lookupSummaryForCall? c.effs fn with
    | some cs =>
      let d1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.1)).getD []
      let dr1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.2)).getD []
      let dr2 := cs.paramDerefToRet.flatMap fun i =>
        match argFlows[i]? with | some (a, b) => a ++ b | none => []
      (dedupNat d1, dedupNat (dr1 ++ dr2))
    | none => ([], [])
  | .methodCall obj meth args | .arrowMethodCall obj meth args =>
    let argFlows := sumExprFlow c obj :: args.map (sumExprFlow c)
    match lookupSummaryForMethod? c.effs none meth with
    | some cs =>
      let d1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.1)).getD []
      let dr1 := cs.paramToRet.flatMap fun i => (argFlows[i]?.map (·.2)).getD []
      let dr2 := cs.paramDerefToRet.flatMap fun i =>
        match argFlows[i]? with | some (a, b) => a ++ b | none => []
      (dedupNat d1, dedupNat (dr1 ++ dr2))
    | none => ([], [])
  | _ => ([], [])

/-- Returns `(shallowDsts, deepDsts)` where `deepDsts` are parameters stored through `>= 2`
pointer dereferences (e.g. `(*dst)->p = ...` or `**dst = ...`). -/
private partial def sumLValDstParams (c : SumCtx) : CppLVal → List Nat × List Nat
  | .var nm =>
    if let some i := c.paramRefs.get? nm then ([i], [])
    else if let some ps := c.varPtrTarget.get? nm then (ps, [])
    else if !c.varDirect.contains nm && !c.varDeref.contains nm && c.classFields.contains nm then
      ([0], [])
    else ([], [])
  | .deref p | .arrow p _ | .index p _ | .exprDot p _ =>
    let (pd, pdr) := sumExprFlow c p
    (pd, pdr)
  | .dot b _ => sumLValDstParams c b

private def applyCallSummaryToCtx (c0 : SumCtx) (cs : FnEscapeSummary)
    (allArgs : List CppExpr) : SumCtx := Id.run do
  let mut c := c0
  let mut p2p : List (Nat × Nat) := []
  let mut pd2p : List (Nat × Nat) := []
  let mut pdeep : List (Nat × Nat) := []
  let mut esc : List Nat := []
  for (si, di) in cs.paramToParam do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := sumExprFlow c sArg
      let (dd, ddr) := sumExprFlow c dArg
      for d in dd do
        for s in sd do p2p := (s, d) :: p2p
        for s in sdr do pd2p := (s, d) :: pd2p
      for d in ddr do
        for s in dedupNat (sd ++ sdr) do pdeep := (s, d) :: pdeep
      match dArg with
      | .unary .addrOf sub =>
        if let some lnm := rootVarOfFieldChain? sub then
          c := c.addDirect lnm sd |>.addDeref lnm sdr
      | _ => pure ()
  for (si, di) in cs.paramDerefToParam do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := sumExprFlow c sArg
      let allS := dedupNat (sd ++ sdr)
      let (dd, ddr) := sumExprFlow c dArg
      for d in dd do
        for s in allS do pd2p := (s, d) :: pd2p
      for d in ddr do
        for s in allS do pdeep := (s, d) :: pdeep
      match dArg with
      | .unary .addrOf sub =>
        if let some lnm := rootVarOfFieldChain? sub then
          c := c.addDeref lnm allS
      | _ => pure ()
  for (si, di) in cs.paramDeepStore do
    if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
      let (sd, sdr) := sumExprFlow c sArg
      let (dd, ddr) := sumExprFlow c dArg
      for d in dedupNat (dd ++ ddr) do
        for s in dedupNat (sd ++ sdr) do pdeep := (s, d) :: pdeep
  for si in cs.paramEscapesGlobal do
    if let some sArg := allArgs[si]? then
      let (sd, _) := sumExprFlow c sArg
      esc := esc ++ sd
  c.addSummary {
    paramToParam := p2p, paramDerefToParam := pd2p
    paramDeepStore := pdeep, paramEscapesGlobal := esc
  }

private partial def scanSumCallsExpr (c0 : SumCtx) (e : CppExpr) : SumCtx :=
  let c1 := AstMap.foldExprChildren scanSumCallsExpr c0 e
  match e with
  | .call fn _ args =>
    match lookupSummaryForCall? c1.effs fn with
    | some cs => applyCallSummaryToCtx c1 cs args
    | none => c1
  | .methodCall obj meth args | .arrowMethodCall obj meth args =>
    match lookupSummaryForMethod? c1.effs none meth with
    | some cs => applyCallSummaryToCtx c1 cs (obj :: args)
    | none => c1
  | _ => c1

private def scanSumCallsLVal (c0 : SumCtx) (lv : CppLVal) : SumCtx :=
  AstMap.foldLValExprs scanSumCallsExpr c0 lv

private partial def scanSumStmt (c0 : SumCtx) (s : CppStmt) : SumCtx :=
  match s with
  | .block ss => ss.foldl scanSumStmt c0
  | .decl ty nm (.expr e) | .autoDecl ty nm e =>
    let c1 := scanSumCallsExpr c0 e
    let (ed, edr) := sumExprFlow c1 e
    let c2 := { c1.addDirect nm ed |>.addDeref nm edr with varTys := c1.varTys.insert nm ty }
    if ty.isAnyRef then
      let tgt := dedupNat (ed ++ edr)
      { c2 with varPtrTarget := c2.varPtrTarget.insert nm tgt }
    else c2
  | .decl ty nm (.ctorArgs args) | .ctorDecl ty nm args =>
    let c1 := { args.foldl scanSumCallsExpr c0 with varTys := c0.varTys.insert nm ty }
    args.foldl (fun acc a =>
      let (ad, adr) := sumExprFlow acc a
      acc.addDirect nm ad |>.addDeref nm adr) c1
  | .decl ty nm .zeroInit => { c0 with varTys := c0.varTys.insert nm ty }
  | .assign lv _ rhs =>
    let c1 := scanSumCallsExpr (scanSumCallsLVal c0 lv) rhs
    let lvCanCarry := match sumInferLValTy? c1 lv with
      | some lvTy => tyCanCarryPtrOrAddr c1.sym lvTy
      | none => true
    let (rd, rdr) := sumExprFlow c1 rhs
    let (shallowDsts, deepDsts) := sumLValDstParams c1 lv
    let c2 :=
      if lvCanCarry && (!shallowDsts.isEmpty || !deepDsts.isEmpty) then
        let p2p := shallowDsts.flatMap fun d => rd.map fun s => (s, d)
        let pd2p := shallowDsts.flatMap fun d => rdr.map fun s => (s, d)
        let pdeep := deepDsts.flatMap fun d => (dedupNat (rd ++ rdr)).map fun s => (s, d)
        c1.addSummary { paramToParam := p2p, paramDerefToParam := pd2p, paramDeepStore := pdeep }
      else c1
    let rootLocal? : Option String :=
      let rec go : CppLVal → Option String
        | .var nm => some nm
        | .dot b _ => go b
        | .index (.var nm) _ => some nm
        | _ => none
      go lv
    match rootLocal? with
    | some nm =>
      if !c2.paramRefs.contains nm &&
          (c2.varDirect.contains nm || c2.varDeref.contains nm || !c2.classFields.contains nm) then
        c2.addDirect nm rd |>.addDeref nm rdr
      else c2
    | none => c2
  | .retStmt vals =>
    vals.foldl (fun acc v =>
      let c1 := scanSumCallsExpr acc v
      let (vd, vdr) :=
        if c1.retIsRef then
          match rootVarOfFieldChain? v with
          | some nm =>
            match c1.paramRefs.get? nm with
            | some idx => ([idx], [])
            | none => sumExprFlow c1 v
          | none => sumExprFlow c1 v
        else sumExprFlow c1 v
      c1.addSummary { paramToRet := vd, paramDerefToRet := vdr }) c0
  | .callStmt tgts fn _ args =>
    let c1 := args.foldl scanSumCallsExpr c0
    let c2 := match lookupSummaryForCall? c1.effs fn with
      | some cs => applyCallSummaryToCtx c1 cs args
      | none => c1
    let (rd, rdr) := sumExprFlow c2 (.call fn false args)
    tgts.foldl (fun acc t =>
      match t with
      | .decl dty nm =>
        { acc.addDirect nm rd |>.addDeref nm rdr with varTys := acc.varTys.insert nm dty }
      | .lval lv =>
        let lvCanCarry := match sumInferLValTy? acc lv with
          | some lvTy => tyCanCarryPtrOrAddr acc.sym lvTy
          | none => true
        if lvCanCarry then
          let (shallowDsts, deepDsts) := sumLValDstParams acc lv
          let p2p := shallowDsts.flatMap fun d => rd.map fun s => (s, d)
          let pd2p := shallowDsts.flatMap fun d => rdr.map fun s => (s, d)
          let pdeep := deepDsts.flatMap fun d => (dedupNat (rd ++ rdr)).map fun s => (s, d)
          acc.addSummary { paramToParam := p2p, paramDerefToParam := pd2p, paramDeepStore := pdeep }
        else acc
      | .discard => acc) c2
  | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ => scanSumCallsExpr c0 e
  | .ifStmt cond t e? =>
    let c1 := scanSumCallsExpr c0 cond
    let c2 := scanSumStmt c1 t
    match e? with | some el => scanSumStmt c2 el | none => c2
  | .whileStmt cond b | .doWhileStmt b cond =>
    scanSumStmt (scanSumCallsExpr c0 cond) b
  | .forStmt i? cond? st? b =>
    let c1 := match i? with | some i => scanSumStmt c0 i | none => c0
    let c2 := match cond? with | some cd => scanSumCallsExpr c1 cd | none => c1
    let c3 := scanSumStmt c2 b
    match st? with | some st => scanSumStmt c3 st | none => c3
  | .switchStmt scrut arms =>
    let c1 := scanSumCallsExpr c0 scrut
    arms.foldl (fun acc arm => arm.body.foldl scanSumStmt acc) c1
  | .labelStmt _ inner => scanSumStmt c0 inner
  | _ => c0

private def summarizeBody (sym : SymbolTable) (effs : FnEscapeEffects)
    (clsName? : Option String) (classFields : Std.HashSet String) (hasThis : Bool)
    (retTy : QualType) (params : List ParamDecl) (inits : List MemberInit)
    (body : List CppStmt) : FnEscapeSummary := Id.run do
  let mut vd : Std.HashMap String (List Nat) := {}
  let mut vdr : Std.HashMap String (List Nat) := {}
  let mut vt : Std.HashMap String QualType := {}
  let mut pRefs : Std.HashMap String Nat := {}
  let off := if hasThis then 1 else 0
  if hasThis then
    vd := vd.insert "this" [0] |>.insert "c0_this" [0]
    if let some cls := clsName? then
      let thisTy := QualType.plain (.ptr (QualType.plain (.structTag [cls] false)))
      vt := vt.insert "this" thisTy |>.insert "c0_this" thisTy
      if let some ci := sym.classes.get? cls then
        for f in ci.fields do
          if f.name != "__base" then vt := vt.insert f.name f.ty
  for (i, p) in (List.range params.length).zip params do
    if let some nm := p.name then
      let idx := i + off
      vt := vt.insert nm p.ty
      if p.ty.isAnyRef then
        pRefs := pRefs.insert nm idx
        vdr := vdr.insert nm [idx]
      else
        vd := vd.insert nm [idx]
  let mut ctx : SumCtx := {
    sym, effs, retIsRef := retTy.isAnyRef, classFields, varTys := vt
    paramRefs := pRefs, varDirect := vd, varDeref := vdr
  }
  if hasThis then
    for mi in inits do
      let fldCanCarry := match vt.get? mi.fieldName with
        | some fty => tyCanCarryPtrOrAddr sym fty
        | none => true
      for a in mi.args do
        ctx := scanSumCallsExpr ctx a
        if fldCanCarry then
          let (ad, adr) := sumExprFlow ctx a
          let p2p := ad.map fun s => (s, 0)
          let pd2p := adr.map fun s => (s, 0)
          ctx := ctx.addSummary { paramToParam := p2p, paramDerefToParam := pd2p }
  ctx := body.foldl scanSumStmt ctx
  if tyCanCarryPtrOrAddr sym retTy then return ctx.summary
  else return { ctx.summary with paramToRet := [], paramDerefToRet := [] }

/-- Compute whole-TU interprocedural stack-pointer escape summaries via fixpoint iteration. -/
def computeFnEscapeEffects (sym : SymbolTable) (unit : CppUnit) : FnEscapeEffects := Id.run do
  let mut effs : FnEscapeEffects := {}
  let maxIter := unit.decls.length + 8
  for _ in [:maxIter] do
    let mut nextByFn := effs.byFn
    let mut nextByMeth := effs.byMethod
    let mut changed := false
    let updFn (k : String) (s : FnEscapeSummary)
        (m : Std.HashMap String FnEscapeSummary) (ch : Bool) :=
      let merged := match m.get? k with | some p => mergeSummary p s | none => s
      let isNew := m.get? k != some merged
      (m.insert k merged, ch || isNew)
    for d in unit.decls do
      match d with
      | .fnDecl fd =>
        if let some body := fd.body then
          let s := summarizeBody sym effs none {} false fd.retTy fd.params [] body
          let (m1, c1) := updFn fd.name s nextByFn changed
          nextByFn := m1; changed := c1
          if let some fi := sym.fnByMangled.get? fd.name then
            let (m2, c2) := updFn fi.stem s nextByFn changed
            nextByFn := m2; changed := c2
      | .classDecl cd =>
        let flds := classFieldNamesInHierarchy sym cd.name
        let ci? := sym.classes.get? cd.name
        for md in cd.methods do
          if let some body := md.body then
            let s := summarizeBody sym effs (some cd.name) flds (!md.isStatic)
              md.retTy md.params [] body
            let (mm1, c1) := updFn s!"{cd.name}::{md.name}" s nextByMeth changed
            let (mm2, c2) := updFn md.name s mm1 c1
            nextByMeth := mm2; changed := c2
            if let some ci := ci? then
              for mi in ci.methods.getD md.name [] do
                if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                    mi.params.length == md.params.length then
                  let (mf, cf) := updFn mi.mangledName s nextByFn changed
                  let (mm3, c3) := updFn mi.mangledName s nextByMeth cf
                  nextByFn := mf; nextByMeth := mm3; changed := c3
        for c in cd.ctors do
          if c.body.isSome || !c.inits.isEmpty then
            let s := summarizeBody sym effs (some cd.name) flds true (QualType.plain .void)
              c.params c.inits (c.body.getD [])
            let sNoThis : FnEscapeSummary := {
              paramToParam := s.paramToParam.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramDerefToParam := s.paramDerefToParam.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramDeepStore := s.paramDeepStore.filterMap fun (si, di) =>
                if si > 0 && di > 0 then some (si - 1, di - 1) else none
              paramToRet := dedupNat (s.paramToParam.filterMap fun (si, di) =>
                if si > 0 && di == 0 then some (si - 1) else none)
              paramDerefToRet := dedupNat (s.paramDerefToParam.filterMap fun (si, di) =>
                if si > 0 && di == 0 then some (si - 1) else none)
              paramEscapesGlobal := s.paramEscapesGlobal.filterMap fun si =>
                if si > 0 then some (si - 1) else none
            }
            let (mm1, c1) := updFn s!"{cd.name}::__ctor" s nextByMeth changed
            nextByMeth := mm1; changed := c1
            if let some ci := ci? then
              for ciCtor in ci.ctors do
                if ciCtor.params.length == c.params.length then
                  let (mf1, cf1) := updFn ciCtor.mangledName sNoThis nextByFn changed
                  let (mf2, cf2) := updFn s!"{ciCtor.mangledName}__val" sNoThis mf1 cf1
                  let (mf3, cf3) := updFn s!"{ciCtor.mangledName}__sroa" sNoThis mf2 cf2
                  let (mf4, cf4) := updFn s!"{ciCtor.mangledName}__mem" s mf3 cf3
                  nextByFn := mf4; changed := cf4
        if let some dt := cd.dtor then
          if let some body := dt.body then
            let s := summarizeBody sym effs (some cd.name) flds true (QualType.plain .void)
              [] [] body
            if let some dm := ci?.bind (·.dtorMangledName) then
              let (mf, cf) := updFn dm s nextByFn changed
              nextByFn := mf; changed := cf
      | _ => pure ()
    effs := { byFn := nextByFn, byMethod := nextByMeth }
    if !changed then break
  return effs

/-! ## Strict-Aliasing & Writable-Capability Helpers (Shared by StackAllocPrep & ConstRefAlias) -/

private partial def sameScalarAlias (sym : SymbolTable) (a b : CppType) : Bool :=
  let a := match a with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with | some ei => ei.baseTy.ty | none => a
    | t => t
  let b := match b with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with | some ei => ei.baseTy.ty | none => b
    | t => t
  if a == .void || b == .void then true
  else if a == .int false 8 || a == .int true 8 || b == .int false 8 || b == .int true 8 then
    true
  else if a == b then true
  else match a, b with
    | .int _ w1, .int _ w2 => w1 == w2
    | .ptr _, .ptr _ => true
    | _, _ => false

/-- Symmetric strict-aliasing and aggregate-subobject containment check: returns `true`
if writing to an lvalue of type `writeTy` may alias an object of type `readTy`. -/
def typesMayAlias (sym : SymbolTable) (readTy writeTy : CppType) : Bool :=
  let rec contain (depth : Nat) (haystack needle : CppType) : Bool :=
    match depth with
    | 0 => true
    | d + 1 =>
      if sameScalarAlias sym haystack needle then true
      else match haystack with
        | .array elem _ | .span elem | .optional elem
        | .boringArray elem | .inplaceVector elem _ =>
          contain d elem.ty needle
        | .tuple ts => ts.any (fun t => contain d t.ty needle)
        | .expected ok err => contain d ok.ty needle || contain d err.ty needle
        | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
          match sym.classes.get? nm with
          | some ci => ci.fields.any (fun fi => contain d fi.ty.ty needle)
          | none => false
        | _ => false
  contain 12 readTy writeTy || contain 12 writeTy readTy

/-- Collect all types writable through pointers/references reachable from parameter type `qt`
(treating `mutable` fields as writable even through `const` aggregates). -/
def writableCapsOfQual (sym : SymbolTable) (qt : QualType) : List CppType :=
  let rec go (depth : Nat) (seen : List String) (t : QualType) : List CppType :=
    match depth with
    | 0 => [CppType.void]
    | d + 1 =>
      match t.ty with
      | .ptr inner | .ref inner | .rvalRef inner =>
        (if !inner.isConst then [inner.ty] else []) ++ go d seen inner
      | .span elem | .uniquePtr elem =>
        (if !elem.isConst then [elem.ty] else []) ++ go d seen elem
      | .boringArray elem =>
        let eff := { elem with isConst := t.isConst || elem.isConst }
        (if !eff.isConst then [elem.ty] else []) ++ go d seen eff
      | .array elem _ | .optional elem | .inplaceVector elem _ =>
        go d seen { elem with isConst := t.isConst || elem.isConst }
      | .expected ok err =>
        go d seen { ok with isConst := t.isConst || ok.isConst } ++
        go d seen { err with isConst := t.isConst || err.isConst }
      | .tuple ts =>
        ts.foldl (fun acc x => acc ++ go d seen { x with isConst := t.isConst || x.isConst }) []
      | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
        if seen.contains nm then []
        else match sym.classes.get? nm with
          | some ci =>
            ci.fields.foldl (fun acc fi =>
              let effConst := (if fi.isMutable then false else t.isConst) || fi.ty.isConst
              let mutCap := if fi.isMutable && !fi.ty.isConst then [fi.ty.ty] else []
              acc ++ mutCap ++ go d (nm :: seen) { fi.ty with isConst := effConst }) []
          | none => []
      | _ => []
  go 10 [] qt

end LeanQbe.T.Frontend.C0.Cpp
