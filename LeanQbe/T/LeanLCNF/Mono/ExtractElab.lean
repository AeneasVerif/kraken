module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public meta import Lean
public meta import Lean.Compiler.LCNF.ToImpureType
public meta import LeanQbe.T.LeanLCNF.Mono.Basic

/-!
# Elaboration-Time `Phase.mono` & `Phase.base` LCNF Extraction (`LeanLCNF.Mono.ExtractElab`)

Meta-only compiler extractor reading real `Lean.Compiler.LCNF.Decl .pure` directly from Lean 4's
`monoExt` (`getDeclAt? nm .mono` / `getMonoDecl?`) and `baseExt` (`getDeclAt? nm .base` /
`getBaseDecl?`):
* Preserves `Alt.alt` constructor-parameter binders (`LcMonoAlt.alt layout params body`),
  local `Code.fun` closures (`LcMonoCode.fun_`), and `Code.jp` join points (`LcMonoCode.jp`).
* Pre-resolves `CtorLayout` (`getCtorLayout`) and `hasTrivialImpureStructure?` at elaboration time
  so all downstream verified passes and `MWp`/`BWp` semantics run in pure `Type 0`.
* Provides `lcnf_mono_of_lean! modId [roots,*]` and `lcnf_base_of_lean! modId [roots,*]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Mono

public meta section
open Lean Compiler LCNF
open LeanQbe.T.LeanLCNF

/-! ## 1. Numbering Monad & Type / Layout Conversion -/

/-- Per-declaration `FVarId → Nat` numbering state. -/
structure MXState where
  ids  : Std.HashMap FVarId Nat := {}
  next : Nat := 1

/-- Extraction monad over `CoreM`. -/
abbrev MXM := StateT MXState CoreM

/-- Assign or look up the dense `1`-based `Nat` ID for an `FVarId`. -/
def mxVar (f : FVarId) : MXM Nat := do
  let s ← get
  match s.ids[f]? with
  | some n => pure n
  | none =>
    set { s with ids := s.ids.insert f s.next, next := s.next + 1 }
    pure s.next

/-- Lift `CoreM` into `MXM`. -/
def liftMX {α : Type} (act : CoreM α) : MXM α := StateT.lift act

/-- Map a Lean `ImpureType` expression to `LcTy`. -/
def mxImpureTy (e : Lean.Expr) : Except String LcTy :=
  match e with
  | ImpureType.object => pure .object
  | ImpureType.tobject => pure .tobject
  | ImpureType.tagged => pure .tagged
  | ImpureType.erased => pure .erased
  | ImpureType.void => pure .void
  | ImpureType.uint8 => pure .uint8
  | ImpureType.uint16 => pure .uint16
  | ImpureType.uint32 => pure .uint32
  | ImpureType.uint64 => pure .uint64
  | ImpureType.usize => pure .usize
  | ImpureType.float => pure .float
  | _ => throw s!"LeanLCNF.Mono: unsupported impure type {e}"

/-- Check whether a base-phase `Expr` type is erased (`lcErased` or type former). -/
def mxIsIrrelevant (ty : Lean.Expr) : CoreM Bool :=
  return ty.isErased || Lean.Compiler.LCNF.isTypeFormerType ty

/-- Convert any `.base` or `.mono` LCNF `Expr` type into its runtime `LcTy`. -/
def mxMonoTy (ty : Lean.Expr) : CoreM LcTy := do
  if ty.isErased then return .erased
  let mty ← toMonoType ty
  if mty.isErased then return .erased
  let ity ← toImpureType mty
  match mxImpureTy ity with
  | .ok t => pure t
  | .error err => throwError err

/-- Peel `arity` leading `.forallE` binders from a declaration/function type and convert to
`LcTy`. -/
def mxResultTy (ty : Lean.Expr) (arity : Nat) : CoreM LcTy := do
  let mty ← toMonoType ty
  let rec peel (e : Lean.Expr) : Nat → Lean.Expr
    | 0 => e
    | k + 1 =>
      match e.headBeta with
      | .forallE _ _ b _ => peel (b.instantiate1 anyExpr) k
      | .const ``lcErased _ => erasedExpr
      | other => other
  mxMonoTy (peel mty arity)

/-- Convert a `LitValue` to `LcLit`. -/
def mxLit : LitValue → LcLit
  | .nat n => .nat n
  | .str s => .str s
  | .uint8 v => .scalar v.toNat
  | .uint16 v => .scalar v.toNat
  | .uint32 v => .scalar v.toNat
  | .uint64 v => .scalar v.toNat
  | .usize v => .scalar v.toNat

/-- Convert a `CtorFieldInfo` into `LcFieldInfo` (rejecting >255-field spilled constructors). -/
def mxFieldInfo (fi : CtorFieldInfo) : Except String LcFieldInfo := do
  match fi with
  | .erased => pure .erased
  | .void => pure .void
  | .object i ty => pure (.object i (← mxImpureTy ty))
  | .usize i => pure (.usize i)
  | .scalar sz off ty => pure (.scalar sz off (← mxImpureTy ty))
  | .spilled .. => throw "LeanLCNF.Mono: spilled (>255 field) constructor unsupported"

/-- Resolve a constructor's runtime layout via `Lean.Compiler.LCNF.getCtorLayout`. -/
def mxCtorLayout (ctorName : Name) : CoreM LcCtorLayout := do
  let layout ← getCtorLayout ctorName
  let ci := layout.ctorInfo
  let c : LcCtor := {
    name := ci.name.toString
    cidx := ci.cidx
    size := ci.size
    usize := ci.usize
    ssize := ci.ssize
  }
  let fs ← match layout.fieldInfo.toList.mapM mxFieldInfo with
    | .ok xs => pure xs
    | .error err => throwError err
  pure { ctor := c, fields := fs }

/-! ## 2. `Phase.mono` Extraction (`Decl .pure` at `.mono`) -/

/-- Convert `Arg .pure` at `Phase.mono` to `LcArg`. -/
def mxMonoArg (a : Lean.Compiler.LCNF.Arg .pure) : MXM LcArg := do
  match a with
  | .fvar f => pure (.var (← mxVar f))
  | .erased | .type .. => pure .erased

/-- Convert `Param .pure` at `Phase.mono` to `LcParam`. -/
def mxMonoParam (p : Param .pure) : MXM LcParam := do
  pure { id := ← mxVar p.fvarId, ty := ← liftMX (mxMonoTy p.type), borrow := p.borrow }

/-- Convert `LetValue .pure` at `Phase.mono` to `LcMonoVal`. -/
def mxMonoVal (v : LetValue .pure) : MXM LcMonoVal := do
  match v with
  | .lit l => pure (.lit (mxLit l))
  | .erased => pure .erased
  | .fvar f as =>
    if as.isEmpty then
      pure (.copy (← mxVar f))
    else
      pure (.fvar (← mxVar f) (← as.toList.mapM mxMonoArg))
  | .proj typeName idx fvarId _ =>
    let x ← mxVar fvarId
    if let some info ← liftMX (hasTrivialImpureStructure? typeName) then
      if info.fieldIdx == idx then pure (.copy x) else pure .erased
    else
      let env ← liftMX getEnv
      match env.find? typeName with
      | some (.inductInfo { ctors := [ctorName], .. }) =>
        let layout ← liftMX (mxCtorLayout ctorName)
        match layout.fields[idx]? with
        | some fi => pure (.proj layout.ctor fi x)
        | none => liftMX (throwError m!"LeanLCNF.Mono: proj index {idx} OOB for {typeName}")
      | _ => liftMX (throwError m!"LeanLCNF.Mono: proj on non-structure {typeName}")
  | .const declName _ args _ =>
    let env ← liftMX getEnv
    match env.find? declName with
    | some (.ctorInfo ctorVal) =>
      if let some info ← liftMX (hasTrivialImpureStructure? ctorVal.induct) then
        match args[ctorVal.numParams + info.fieldIdx]? with
        | some (.fvar fv) => pure (.copy (← mxVar fv))
        | _ => pure .erased
      else
        let layout ← liftMX (mxCtorLayout declName)
        let fieldArgs := (args.extract ctorVal.numParams args.size).toList
        pure (.ctor layout (← fieldArgs.mapM mxMonoArg))
    | _ =>
      pure (.const declName.toString (← args.toList.mapM mxMonoArg))
  | _ => liftMX (throwError "LeanLCNF.Mono: unexpected impure LetValue in .mono decl")

mutual
/-- Convert `Code .pure` at `Phase.mono` to `LcMonoCode`. -/
partial def mxMonoCode (c : Code .pure) : MXM LcMonoCode := do
  match c with
  | .let d k =>
    let x ← mxVar d.fvarId
    let ty ← liftMX (mxMonoTy d.type)
    let v ← mxMonoVal d.value
    pure (.let_ x ty v (← mxMonoCode k))
  | .fun d k _ =>
    let f ← mxVar d.fvarId
    let ps ← d.params.toList.mapM mxMonoParam
    let rTy ← liftMX (mxResultTy d.type d.params.size)
    pure (.fun_ f ps rTy (← mxMonoCode d.value) (← mxMonoCode k))
  | .jp d k =>
    let j ← mxVar d.fvarId
    let ps ← d.params.toList.mapM mxMonoParam
    let rTy ← liftMX (mxResultTy d.type d.params.size)
    pure (.jp j ps rTy (← mxMonoCode d.value) (← mxMonoCode k))
  | .jmp j as =>
    pure (.jmp (← mxVar j) (← as.toList.mapM mxMonoArg))
  | .cases cs =>
    let x ← mxVar cs.discr
    if let some info ← liftMX (hasTrivialImpureStructure? cs.typeName) then
      match cs.alts.toList with
      | [.alt _ ps k _] =>
        let mps ← ps.toList.mapM mxMonoParam
        let body ← mxMonoCode k
        let bindTriv := (List.range mps.length).zip mps |>.foldr
          (fun (idx, p) acc =>
            if idx == info.fieldIdx then .let_ p.id p.ty (.copy x) acc
            else .let_ p.id .erased .erased acc)
          body
        pure bindTriv
      | _ => liftMX (throwError m!"LeanLCNF.Mono: malformed trivial-struct cases on {cs.typeName}")
    else
      let rTy ← liftMX (mxMonoTy cs.resultType)
      let alts ← cs.alts.toList.mapM mxMonoAlt
      pure (.cases x rTy alts)
  | .return f => pure (.ret (.var (← mxVar f)))
  | .unreach ty => pure (.unreach (← liftMX (mxMonoTy ty)))
  | _ => liftMX (throwError "LeanLCNF.Mono: unexpected impure Code in .mono decl")

/-- Convert `Alt .pure` at `Phase.mono` to `LcMonoAlt`. -/
partial def mxMonoAlt (a : Alt .pure) : MXM LcMonoAlt := do
  match a with
  | .alt ctorName ps k _ =>
    let layout ← liftMX (mxCtorLayout ctorName)
    let mps ← ps.toList.mapM mxMonoParam
    pure (.alt layout mps (← mxMonoCode k))
  | .default k => pure (.dflt (← mxMonoCode k))
  | _ => liftMX (throwError "LeanLCNF.Mono: unexpected impure ctorAlt in .mono decl")
end

/-- Convert a real `Decl .pure` at `Phase.mono` with `.code` body to `LcMonoDecl`. -/
def mxMonoDecl (d : Decl .pure) : CoreM (Option LcMonoDecl) := do
  match d.value with
  | .extern _ => return none
  | .code body =>
    let act : MXM LcMonoDecl := do
      let ps ← d.params.toList.mapM mxMonoParam
      let rTy ← liftMX (mxResultTy d.type d.params.size)
      let code ← mxMonoCode body
      pure { name := d.name.toString, params := ps, retTy := rTy, body := code,
             inline := d.inlineable }
    let (res, _) ← act.run {}
    return some res

mutual
/-- Collect all `.const` callee names referenced in `LcMonoCode`. -/
partial def mxMonoRefs : LcMonoCode → List String
  | .let_ _ _ (.const g _) k => g :: mxMonoRefs k
  | .let_ _ _ _ k => mxMonoRefs k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => mxMonoRefs b ++ mxMonoRefs k
  | .cases _ _ alts => mxMonoAltsRefs alts
  | .jmp _ _ | .ret _ | .unreach _ => []

/-- Collect `.const` callee names across alternatives. -/
partial def mxMonoAltsRefs : List LcMonoAlt → List String
  | [] => []
  | .alt _ _ b :: rest | .dflt b :: rest => mxMonoRefs b ++ mxMonoAltsRefs rest
end

/-- Synthesize an `LcExtern` signature for an imported / extern callee `nm`. -/
partial def mxExternSig (nm : Name) : CoreM LcExtern := do
  if let some sig ← getImpureSignature? nm then
    let ps ← sig.params.toList.mapM fun p => ofExcept (mxImpureTy p.type)
    let rTy ← ofExcept (mxImpureTy sig.type)
    return { name := nm.toString, params := ps, retTy := rTy }
  if let some md ← getDeclAt? nm .mono then
    let ps ← md.params.toList.mapM fun p => mxMonoTy p.type
    let rTy ← mxResultTy md.type md.params.size
    return { name := nm.toString, params := ps, retTy := rTy }
  let mty ← getOtherDeclMonoType nm
  let rec splitArrows (e : Lean.Expr) (acc : List LcTy) : CoreM (List LcTy × LcTy) := do
    match e.headBeta with
    | .forallE _ d b _ =>
      let pt ← mxMonoTy d
      splitArrows (b.instantiate1 anyExpr) (acc ++ [pt])
    | other =>
      return (acc, ← mxMonoTy other)
  let (ps, rTy) ← splitArrows mty []
  return { name := nm.toString, params := ps, retTy := rTy }

/-- Read a transitively closed `LcMonoModule` from Lean 4's `.mono` phase
(`getDeclAt? nm .mono`). -/
partial def readLcMonoModule (modName : String) (roots : List Name) : CoreM LcMonoModule := do
  let mut queue := roots
  let mut seen : NameSet := {}
  let mut decls : Array LcMonoDecl := #[]
  let mut exts : Array LcExtern := #[]
  let mut snaps : Array LcMonoSnap := #[]
  while true do
    match queue with
    | [] => break
    | nm :: rest =>
      queue := rest
      if seen.contains nm then continue
      seen := seen.insert nm
      let mut found : Option LcMonoDecl := none
      if let some d ← getDeclAt? nm .mono then
        if let some ld ← mxMonoDecl d then
          found := some ld
          let pp ← ppDecl' d .mono
          snaps := snaps.push { name := nm.toString, pp := toString pp }
      match found with
      | some ld =>
        decls := decls.push ld
        for c in mxMonoRefs ld.body do
          let cn := c.toName
          if !seen.contains cn then queue := queue ++ [cn]
      | none =>
        exts := exts.push (← mxExternSig nm)
  pure { name := modName, roots := roots.map (·.toString), decls := decls.toList,
         externs := exts.toList, snaps := snaps.toList }

/-! ## 3. `Phase.base` Extraction (`Decl .pure` at `.base`) -/

/-- Convert `Arg .pure` at `Phase.base` to `LcBaseArg`. -/
def mxBaseArg (a : Lean.Compiler.LCNF.Arg .pure) : MXM LcBaseArg := do
  match a with
  | .erased => pure .erased
  | .type .. => pure .type
  | .fvar f => pure (.var (← mxVar f))

/-- Convert `Param .pure` at `Phase.base` to `LcBaseParam`. -/
def mxBaseParam (p : Param .pure) : MXM LcBaseParam := do
  let irrel ← liftMX (mxIsIrrelevant p.type)
  let ty ← if irrel then pure .erased else liftMX (mxMonoTy p.type)
  pure { id := ← mxVar p.fvarId, ty := ty, isIrrelevant := irrel, borrow := p.borrow }

/-- Compute per-argument `isErased` mask from a target's mono type (`argsToMonoWithFnType`). -/
def mxErasedMask (declName : Name) (numArgs : Nat) : CoreM (List Bool) := do
  let some md ← getDeclAt? declName .mono | return List.replicate numArgs false
  let rec go (ty : Option Lean.Expr) : Nat → List Bool
    | 0 => []
    | k + 1 =>
      match ty with
      | some (.forallE _ d b _) => d.isErased :: go (some b) k
      | _ => false :: go none k
  return go (some md.type) numArgs

/-- Convert `LetValue .pure` at `Phase.base` to `LcBaseVal`. -/
def mxBaseVal (v : LetValue .pure) : MXM LcBaseVal := do
  match v with
  | .lit l => pure (.lit (mxLit l))
  | .erased => pure .erased
  | .fvar f as =>
    if as.isEmpty then pure (.copy (← mxVar f))
    else pure (.fvar (← mxVar f) (← as.toList.mapM mxBaseArg))
  | .proj typeName idx fvarId _ =>
    let x ← mxVar fvarId
    if let some info ← liftMX (hasTrivialStructure? typeName) then
      if info.fieldIdx == idx then pure (.copy x) else pure .erased
    else if let some info ← liftMX (hasTrivialImpureStructure? typeName) then
      if info.fieldIdx == idx then pure (.copy x) else pure .erased
    else
      let env ← liftMX getEnv
      match env.find? typeName with
      | some (.inductInfo { ctors := [ctorName], .. }) =>
        let layout ← liftMX (mxCtorLayout ctorName)
        match layout.fields[idx]? with
        | some fi => pure (.proj layout.ctor fi x)
        | none => liftMX (throwError m!"LeanLCNF.Mono: base proj index {idx} OOB for {typeName}")
      | _ => liftMX (throwError m!"LeanLCNF.Mono: base proj on non-structure {typeName}")
  | .const declName _ args _ =>
    if declName == ``Nat.zero then
      pure .natZero
    else if declName == ``Nat.succ then
      match args.toList with
      | [a] => pure (.natSucc (← mxBaseArg a))
      | _ => liftMX (throwError "LeanLCNF.Mono: malformed Nat.succ arity in .base")
    else if declName == ``Decidable.isFalse then
      match args.toList with
      | [p, h] => pure (.decidableCtor false (← mxBaseArg p) (← mxBaseArg h))
      | _ => liftMX (throwError "LeanLCNF.Mono: malformed Decidable.isFalse arity in .base")
    else if declName == ``Decidable.isTrue then
      match args.toList with
      | [p, h] => pure (.decidableCtor true (← mxBaseArg p) (← mxBaseArg h))
      | _ => liftMX (throwError "LeanLCNF.Mono: malformed Decidable.isTrue arity in .base")
    else if declName == ``Quot.mk then
      match args.toList with
      | [a1, a2, a3] => pure (.quotMk (← mxBaseArg a1) (← mxBaseArg a2) (← mxBaseArg a3))
      | _ => liftMX (throwError "LeanLCNF.Mono: malformed Quot.mk arity in .base")
    else
      let env ← liftMX getEnv
      match env.find? declName with
      | some (.ctorInfo ctorVal) =>
        if let some info ← liftMX (hasTrivialStructure? ctorVal.induct) then
          match args[ctorVal.numParams + info.fieldIdx]? with
          | some (.fvar fv) => pure (.copy (← mxVar fv))
          | _ => pure .erased
        else if let some info ← liftMX (hasTrivialImpureStructure? ctorVal.induct) then
          match args[ctorVal.numParams + info.fieldIdx]? with
          | some (.fvar fv) => pure (.copy (← mxVar fv))
          | _ => pure .erased
        else
          let layout ← liftMX (mxCtorLayout declName)
          pure (.ctor layout ctorVal.numParams (← args.toList.mapM mxBaseArg))
      | _ =>
        let mask ← liftMX (mxErasedMask declName args.size)
        pure (.const declName.toString mask (← args.toList.mapM mxBaseArg))
  | _ => liftMX (throwError "LeanLCNF.Mono: unexpected impure LetValue in .base decl")

mutual
/-- Convert `Code .pure` at `Phase.base` to `LcBaseCode`. -/
partial def mxBaseCode (c : Code .pure) : MXM LcBaseCode := do
  match c with
  | .let d k =>
    let x ← mxVar d.fvarId
    let irrel ← liftMX (mxIsIrrelevant d.type)
    let ty ← if irrel then pure .erased else liftMX (mxMonoTy d.type)
    let v ← mxBaseVal d.value
    pure (.let_ x ty irrel v (← mxBaseCode k))
  | .fun d k _ =>
    let f ← mxVar d.fvarId
    let ps ← d.params.toList.mapM mxBaseParam
    let rTy ← liftMX (mxResultTy d.type d.params.size)
    pure (.fun_ f ps rTy (← mxBaseCode d.value) (← mxBaseCode k))
  | .jp d k =>
    let j ← mxVar d.fvarId
    let ps ← d.params.toList.mapM mxBaseParam
    let rTy ← liftMX (mxResultTy d.type d.params.size)
    pure (.jp j ps rTy (← mxBaseCode d.value) (← mxBaseCode k))
  | .jmp j as =>
    pure (.jmp (← mxVar j) (← as.toList.mapM mxBaseArg))
  | .cases cs =>
    let x ← mxVar cs.discr
    let rTy ← liftMX (mxMonoTy cs.resultType)
    if cs.typeName == ``Nat then
      match cs.alts.toList with
      | [.alt c1 _ k1 _, .alt _ ps2 k2 _] =>
        if c1 == ``Nat.zero && ps2.size == 1 then
          let zb ← mxBaseCode k1
          let sp ← mxBaseParam ps2[0]!
          let sb ← mxBaseCode k2
          pure (.cases (.natCases x rTy zb sp sb))
        else
          liftMX (throwError "LeanLCNF.Mono: unsupported Nat cases alt order in .base")
      | [.alt c1 ps1 k1 _, .default k2] =>
        if c1 == ``Nat.succ && ps1.size == 1 then
          let sp ← mxBaseParam ps1[0]!
          let sb ← mxBaseCode k1
          let zb ← mxBaseCode k2
          pure (.cases (.natCases x rTy zb sp sb))
        else
          liftMX (throwError "LeanLCNF.Mono: unsupported Nat default cases in .base")
      | _ => liftMX (throwError "LeanLCNF.Mono: unsupported Nat cases shape in .base")
    else if cs.typeName == ``Decidable then
      match cs.alts.toList with
      | [.alt c1 ps1 k1 _, .alt _ ps2 k2 _] =>
        if c1 == ``Decidable.isFalse && ps1.size == 1 && ps2.size == 1 then
          let fp ← mxBaseParam ps1[0]!
          let fb ← mxBaseCode k1
          let tp ← mxBaseParam ps2[0]!
          let tb ← mxBaseCode k2
          pure (.cases (.decidableCases x rTy fp fb tp tb))
        else if c1 == ``Decidable.isTrue && ps1.size == 1 && ps2.size == 1 then
          let tp ← mxBaseParam ps1[0]!
          let tb ← mxBaseCode k1
          let fp ← mxBaseParam ps2[0]!
          let fb ← mxBaseCode k2
          pure (.cases (.decidableCases x rTy fp fb tp tb))
        else
          liftMX (throwError "LeanLCNF.Mono: unsupported Decidable cases shape in .base")
      | _ => liftMX (throwError "LeanLCNF.Mono: unsupported Decidable cases count in .base")
    else if let some info ← liftMX (hasTrivialStructure? cs.typeName) then
      match cs.alts.toList with
      | [.alt _ ps k _] =>
        let bps ← ps.toList.mapM mxBaseParam
        let body ← mxBaseCode k
        pure <| (List.range bps.length).zip bps |>.foldr
          (fun (idx, p) acc =>
            if idx == info.fieldIdx then .let_ p.id p.ty p.isIrrelevant (.copy x) acc
            else .let_ p.id .erased true .erased acc)
          body
      | _ => liftMX (throwError m!"LeanLCNF.Mono: malformed base trivial cases on {cs.typeName}")
    else
      let alts ← cs.alts.toList.mapM mxBaseAlt
      pure (.cases (.data x rTy alts))
  | .return f => pure (.ret (.var (← mxVar f)))
  | .unreach ty => pure (.unreach (← liftMX (mxMonoTy ty)))
  | _ => liftMX (throwError "LeanLCNF.Mono: unexpected impure Code in .base decl")

/-- Convert `Alt .pure` at `Phase.base` to `LcBaseAlt`. -/
partial def mxBaseAlt (a : Alt .pure) : MXM LcBaseAlt := do
  match a with
  | .alt ctorName ps k _ =>
    let layout ← liftMX (mxCtorLayout ctorName)
    let bps ← ps.toList.mapM mxBaseParam
    pure (.alt layout bps (← mxBaseCode k))
  | .default k => pure (.dflt (← mxBaseCode k))
  | _ => liftMX (throwError "LeanLCNF.Mono: unexpected impure ctorAlt in .base decl")
end

/-- Convert a real `Decl .pure` at `Phase.base` with `.code` body to `LcBaseDecl`. -/
def mxBaseDecl (d : Decl .pure) : CoreM (Option LcBaseDecl) := do
  match d.value with
  | .extern _ => return none
  | .code body =>
    let act : MXM LcBaseDecl := do
      let ps ← d.params.toList.mapM mxBaseParam
      let rTy ← liftMX (mxResultTy d.type d.params.size)
      let code ← mxBaseCode body
      pure { name := d.name.toString, params := ps, retTy := rTy, body := code,
             inline := d.inlineable }
    let (res, _) ← act.run {}
    return some res

mutual
/-- Collect all `.const` callee names referenced in `LcBaseCode`. -/
partial def mxBaseRefs : LcBaseCode → List String
  | .let_ _ _ _ (.const g _ _) k => g :: mxBaseRefs k
  | .let_ _ _ _ _ k => mxBaseRefs k
  | .fun_ _ _ _ b k | .jp _ _ _ b k => mxBaseRefs b ++ mxBaseRefs k
  | .cases (.data _ _ alts) => mxBaseAltsRefs alts
  | .cases (.natCases _ _ zb _ sb) => mxBaseRefs zb ++ mxBaseRefs sb
  | .cases (.decidableCases _ _ _ fb _ tb) => mxBaseRefs fb ++ mxBaseRefs tb
  | .jmp _ _ | .ret _ | .unreach _ => []

/-- Collect `.const` callee names across base alternatives. -/
partial def mxBaseAltsRefs : List LcBaseAlt → List String
  | [] => []
  | .alt _ _ b :: rest | .dflt b :: rest => mxBaseRefs b ++ mxBaseAltsRefs rest
end

/-- Read a transitively closed `LcBaseModule` from Lean 4's `.base` phase
(`getDeclAt? nm .base`). -/
partial def readLcBaseModule (modName : String) (roots : List Name) : CoreM LcBaseModule := do
  let mut queue := roots
  let mut seen : NameSet := {}
  let mut decls : Array LcBaseDecl := #[]
  let mut exts : Array LcExtern := #[]
  let mut snaps : Array LcMonoSnap := #[]
  while true do
    match queue with
    | [] => break
    | nm :: rest =>
      queue := rest
      if seen.contains nm then continue
      seen := seen.insert nm
      let mut found : Option LcBaseDecl := none
      if let some d ← getDeclAt? nm .base then
        if let some ld ← mxBaseDecl d then
          found := some ld
          let pp ← ppDecl' d .base
          snaps := snaps.push { name := nm.toString, pp := toString pp }
      match found with
      | some ld =>
        decls := decls.push ld
        for c in mxBaseRefs ld.body do
          let cn := c.toName
          if !seen.contains cn then queue := queue ++ [cn]
      | none =>
        exts := exts.push (← mxExternSig nm)
  pure { name := modName, roots := roots.map (·.toString), decls := decls.toList,
         externs := exts.toList, snaps := snaps.toList }

/-! ## 4. Kernel `Lean.Expr` Encoders & Splicing Commands -/

def meList (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

def meTy (t : LcTy) : Lean.Expr :=
  mkConst <| match t with
    | .object => ``LcTy.object | .tobject => ``LcTy.tobject | .tagged => ``LcTy.tagged
    | .erased => ``LcTy.erased | .void => ``LcTy.void | .uint8 => ``LcTy.uint8
    | .uint16 => ``LcTy.uint16 | .uint32 => ``LcTy.uint32 | .uint64 => ``LcTy.uint64
    | .usize => ``LcTy.usize | .float => ``LcTy.float

def meArg : LcArg → Lean.Expr
  | .erased => mkConst ``LcArg.erased
  | .var i => mkApp (mkConst ``LcArg.var) (mkNatLit i)

def meArgs (as : List LcArg) : Lean.Expr := meList (mkConst ``LcArg) (as.map meArg)

def meLit : LcLit → Lean.Expr
  | .nat n => mkApp (mkConst ``LcLit.nat) (mkNatLit n)
  | .str s => mkApp (mkConst ``LcLit.str) (mkStrLit s)
  | .scalar n => mkApp (mkConst ``LcLit.scalar) (mkNatLit n)

def meCtor (c : LcCtor) : Lean.Expr :=
  mkAppN (mkConst ``LcCtor.mk) #[mkStrLit c.name, mkNatLit c.cidx, mkNatLit c.size,
    mkNatLit c.usize, mkNatLit c.ssize]

def meFieldInfo : LcFieldInfo → Lean.Expr
  | .erased => mkConst ``LcFieldInfo.erased
  | .void => mkConst ``LcFieldInfo.void
  | .object i t => mkApp2 (mkConst ``LcFieldInfo.object) (mkNatLit i) (meTy t)
  | .usize i => mkApp (mkConst ``LcFieldInfo.usize) (mkNatLit i)
  | .scalar sz off t => mkApp3 (mkConst ``LcFieldInfo.scalar) (mkNatLit sz) (mkNatLit off) (meTy t)

def meCtorLayout (l : LcCtorLayout) : Lean.Expr :=
  mkApp2 (mkConst ``LcCtorLayout.mk) (meCtor l.ctor)
    (meList (mkConst ``LcFieldInfo) (l.fields.map meFieldInfo))

def meParam (p : LcParam) : Lean.Expr :=
  mkApp3 (mkConst ``LcParam.mk) (mkNatLit p.id) (meTy p.ty) (toExpr p.borrow)

def meParams (ps : List LcParam) : Lean.Expr := meList (mkConst ``LcParam) (ps.map meParam)

def meMonoVal : LcMonoVal → Lean.Expr
  | .lit l => mkApp (mkConst ``LcMonoVal.lit) (meLit l)
  | .erased => mkConst ``LcMonoVal.erased
  | .copy x => mkApp (mkConst ``LcMonoVal.copy) (mkNatLit x)
  | .ctor l as => mkApp2 (mkConst ``LcMonoVal.ctor) (meCtorLayout l) (meArgs as)
  | .proj c f x => mkApp3 (mkConst ``LcMonoVal.proj) (meCtor c) (meFieldInfo f) (mkNatLit x)
  | .const f as => mkApp2 (mkConst ``LcMonoVal.const) (mkStrLit f) (meArgs as)
  | .fvar f as => mkApp2 (mkConst ``LcMonoVal.fvar) (mkNatLit f) (meArgs as)
  | .box t x => mkApp2 (mkConst ``LcMonoVal.box) (meTy t) (mkNatLit x)
  | .unbox x => mkApp (mkConst ``LcMonoVal.unbox) (mkNatLit x)

mutual
partial def meMonoCode : LcMonoCode → Lean.Expr
  | .let_ x t v k =>
    mkApp4 (mkConst ``LcMonoCode.let_) (mkNatLit x) (meTy t) (meMonoVal v) (meMonoCode k)
  | .fun_ f ps r b k =>
    mkAppN (mkConst ``LcMonoCode.fun_) #[mkNatLit f, meParams ps, meTy r,
      meMonoCode b, meMonoCode k]
  | .jp j ps r b k =>
    mkAppN (mkConst ``LcMonoCode.jp) #[mkNatLit j, meParams ps, meTy r, meMonoCode b, meMonoCode k]
  | .jmp j as => mkApp2 (mkConst ``LcMonoCode.jmp) (mkNatLit j) (meArgs as)
  | .cases x r alts =>
    mkApp3 (mkConst ``LcMonoCode.cases) (mkNatLit x) (meTy r)
      (meList (mkConst ``LcMonoAlt) (alts.map meMonoAlt))
  | .ret a => mkApp (mkConst ``LcMonoCode.ret) (meArg a)
  | .unreach t => mkApp (mkConst ``LcMonoCode.unreach) (meTy t)

partial def meMonoAlt : LcMonoAlt → Lean.Expr
  | .alt l ps b => mkApp3 (mkConst ``LcMonoAlt.alt) (meCtorLayout l) (meParams ps) (meMonoCode b)
  | .dflt b => mkApp (mkConst ``LcMonoAlt.dflt) (meMonoCode b)
end

def meMonoDecl (d : LcMonoDecl) : Lean.Expr :=
  mkAppN (mkConst ``LcMonoDecl.mk) #[mkStrLit d.name, meParams d.params, meTy d.retTy,
    meMonoCode d.body, toExpr d.inline]

def meExtern (e : LcExtern) : Lean.Expr :=
  mkApp3 (mkConst ``LcExtern.mk) (mkStrLit e.name)
    (meList (mkConst ``LcTy) (e.params.map meTy)) (meTy e.retTy)

def meMonoSnap (s : LcMonoSnap) : Lean.Expr :=
  mkApp2 (mkConst ``LcMonoSnap.mk) (mkStrLit s.name) (mkStrLit s.pp)

def meBaseArg : LcBaseArg → Lean.Expr
  | .erased => mkConst ``LcBaseArg.erased
  | .type => mkConst ``LcBaseArg.type
  | .var i => mkApp (mkConst ``LcBaseArg.var) (mkNatLit i)

def meBaseArgs (as : List LcBaseArg) : Lean.Expr :=
  meList (mkConst ``LcBaseArg) (as.map meBaseArg)

def meBaseParam (p : LcBaseParam) : Lean.Expr :=
  mkApp4 (mkConst ``LcBaseParam.mk) (mkNatLit p.id) (meTy p.ty)
    (toExpr p.isIrrelevant) (toExpr p.borrow)

def meBaseParams (ps : List LcBaseParam) : Lean.Expr :=
  meList (mkConst ``LcBaseParam) (ps.map meBaseParam)

def meBaseVal : LcBaseVal → Lean.Expr
  | .lit l => mkApp (mkConst ``LcBaseVal.lit) (meLit l)
  | .erased => mkConst ``LcBaseVal.erased
  | .copy x => mkApp (mkConst ``LcBaseVal.copy) (mkNatLit x)
  | .natZero => mkConst ``LcBaseVal.natZero
  | .natSucc a => mkApp (mkConst ``LcBaseVal.natSucc) (meBaseArg a)
  | .decidableCtor b a1 a2 =>
    mkApp3 (mkConst ``LcBaseVal.decidableCtor) (toExpr b) (meBaseArg a1) (meBaseArg a2)
  | .quotMk a1 a2 a3 =>
    mkApp3 (mkConst ``LcBaseVal.quotMk) (meBaseArg a1) (meBaseArg a2) (meBaseArg a3)
  | .ctor l n as =>
    mkApp3 (mkConst ``LcBaseVal.ctor) (meCtorLayout l) (mkNatLit n) (meBaseArgs as)
  | .proj c f x => mkApp3 (mkConst ``LcBaseVal.proj) (meCtor c) (meFieldInfo f) (mkNatLit x)
  | .const f mask as =>
    mkApp3 (mkConst ``LcBaseVal.const) (mkStrLit f)
      (meList (mkConst ``Bool) (mask.map toExpr)) (meBaseArgs as)
  | .fvar f as => mkApp2 (mkConst ``LcBaseVal.fvar) (mkNatLit f) (meBaseArgs as)

mutual
partial def meBaseCode : LcBaseCode → Lean.Expr
  | .let_ x t ir v k =>
    mkAppN (mkConst ``LcBaseCode.let_) #[mkNatLit x, meTy t, toExpr ir, meBaseVal v, meBaseCode k]
  | .fun_ f ps r b k =>
    mkAppN (mkConst ``LcBaseCode.fun_) #[mkNatLit f, meBaseParams ps, meTy r,
      meBaseCode b, meBaseCode k]
  | .jp j ps r b k =>
    mkAppN (mkConst ``LcBaseCode.jp) #[mkNatLit j, meBaseParams ps, meTy r,
      meBaseCode b, meBaseCode k]
  | .jmp j as => mkApp2 (mkConst ``LcBaseCode.jmp) (mkNatLit j) (meBaseArgs as)
  | .cases cs => mkApp (mkConst ``LcBaseCode.cases) (meBaseCases cs)
  | .ret a => mkApp (mkConst ``LcBaseCode.ret) (meBaseArg a)
  | .unreach t => mkApp (mkConst ``LcBaseCode.unreach) (meTy t)

partial def meBaseCases : LcBaseCases → Lean.Expr
  | .data x r alts =>
    mkApp3 (mkConst ``LcBaseCases.data) (mkNatLit x) (meTy r)
      (meList (mkConst ``LcBaseAlt) (alts.map meBaseAlt))
  | .natCases x r zb sp sb =>
    mkAppN (mkConst ``LcBaseCases.natCases) #[mkNatLit x, meTy r, meBaseCode zb,
      meBaseParam sp, meBaseCode sb]
  | .decidableCases x r fp fb tp tb =>
    mkAppN (mkConst ``LcBaseCases.decidableCases) #[mkNatLit x, meTy r, meBaseParam fp,
      meBaseCode fb, meBaseParam tp, meBaseCode tb]

partial def meBaseAlt : LcBaseAlt → Lean.Expr
  | .alt l ps b =>
    mkApp3 (mkConst ``LcBaseAlt.alt) (meCtorLayout l) (meBaseParams ps) (meBaseCode b)
  | .dflt b => mkApp (mkConst ``LcBaseAlt.dflt) (meBaseCode b)
end

def meBaseDecl (d : LcBaseDecl) : Lean.Expr :=
  mkAppN (mkConst ``LcBaseDecl.mk) #[mkStrLit d.name, meBaseParams d.params, meTy d.retTy,
    meBaseCode d.body, toExpr d.inline]

/-- Add a closed, exposed, compiled definition `nm : ty := val` into the kernel environment. -/
def addMonoConst (nm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  let decl := .defnDecl {
    name := nm, levelParams := [], type := ty, value := val
    hints := .regular 0, safety := .safe }
  addDecl decl (forceExpose := true)
  compileDecl decl

open Elab Command in
/-- `lcnf_mono_of_lean! m [f, g, ...]` defines `m : LcMonoModule` from Lean 4's real `Phase.mono`
(`getDeclAt? nm .mono`) LCNF of `roots` and their transitive callees. -/
elab "lcnf_mono_of_lean! " modId:ident "[" roots:ident,* "]" : command => do
  let ns ← getCurrNamespace
  let rs ← liftTermElabM <| roots.getElems.toList.mapM fun r =>
    Lean.resolveGlobalConstNoOverload r.raw
  let fullNm := ns ++ modId.getId
  let m ← liftCoreM <| readLcMonoModule modId.getId.toString rs
  liftCoreM do
    let mut dNames : Array Lean.Expr := #[]
    for (d, i) in m.decls.zip (List.range m.decls.length) do
      let nm := fullNm.str s!"d{i}"
      addMonoConst nm (mkConst ``LcMonoDecl) (meMonoDecl d)
      dNames := dNames.push (mkConst nm)
    let mut sNames : Array Lean.Expr := #[]
    for (s, i) in m.snaps.zip (List.range m.snaps.length) do
      let nm := fullNm.str s!"s{i}"
      addMonoConst nm (mkConst ``LcMonoSnap) (meMonoSnap s)
      sNames := sNames.push (mkConst nm)
    let strT := mkConst ``String
    let val := mkAppN (mkConst ``LcMonoModule.mk) #[mkStrLit m.name,
      meList strT (m.roots.map mkStrLit), meList (mkConst ``LcMonoDecl) dNames.toList,
      meList (mkConst ``LcExtern) (m.externs.map meExtern),
      meList (mkConst ``LcMonoSnap) sNames.toList]
    addMonoConst fullNm (mkConst ``LcMonoModule) val
    enableRealizationsForConst fullNm

open Elab Command in
/-- `lcnf_base_of_lean! m [f, g, ...]` defines `m : LcBaseModule` from Lean 4's real `Phase.base`
(`getDeclAt? nm .base`) LCNF of `roots` and their transitive callees. -/
elab "lcnf_base_of_lean! " modId:ident "[" roots:ident,* "]" : command => do
  let ns ← getCurrNamespace
  let rs ← liftTermElabM <| roots.getElems.toList.mapM fun r =>
    Lean.resolveGlobalConstNoOverload r.raw
  let fullNm := ns ++ modId.getId
  let m ← liftCoreM <| readLcBaseModule modId.getId.toString rs
  liftCoreM do
    let mut dNames : Array Lean.Expr := #[]
    for (d, i) in m.decls.zip (List.range m.decls.length) do
      let nm := fullNm.str s!"d{i}"
      addMonoConst nm (mkConst ``LcBaseDecl) (meBaseDecl d)
      dNames := dNames.push (mkConst nm)
    let mut sNames : Array Lean.Expr := #[]
    for (s, i) in m.snaps.zip (List.range m.snaps.length) do
      let nm := fullNm.str s!"s{i}"
      addMonoConst nm (mkConst ``LcMonoSnap) (meMonoSnap s)
      sNames := sNames.push (mkConst nm)
    let strT := mkConst ``String
    let val := mkAppN (mkConst ``LcBaseModule.mk) #[mkStrLit m.name,
      meList strT (m.roots.map mkStrLit), meList (mkConst ``LcBaseDecl) dNames.toList,
      meList (mkConst ``LcExtern) (m.externs.map meExtern),
      meList (mkConst ``LcMonoSnap) sNames.toList]
    addMonoConst fullNm (mkConst ``LcBaseModule) val
    enableRealizationsForConst fullNm

end

end LeanQbe.T.LeanLCNF.Mono
