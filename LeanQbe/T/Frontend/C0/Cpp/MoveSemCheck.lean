/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemAlias
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemCapAlias
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Static Linear Ownership & Use-After-Move Dataflow Checker (`MoveSemCheck`)

Path-sensitive linear ownership checker `checkMoveUseAfterMove` / `checkMoveBody`, building on
`MoveSemAlias` (`MoveConflictKey`, `MoveAliasMap`, sequence conflict checking, and pointer/span
alias tracking across calls, reassignments, loops, switches, and `goto` fixpoints).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 3. Static Linear Ownership & Use-After-Move Dataflow Checker (`checkMoveUseAfterMove`) -/

def prettyMovedVarName (nm : String) : String :=
  if nm == "__this__" then "this"
  else if nm.startsWith "__this__." then s!"this->{(nm.drop 9).toString}"
  else if nm.endsWith "__iv_sz" then (nm.dropEnd 7).toString
  else nm

private def pushGotoLabelAlias (m : Std.HashMap String (List MoveAliasMap)) (lbl : String)
    (am : MoveAliasMap) : Std.HashMap String (List MoveAliasMap) :=
  m.insert lbl (am :: m.getD lbl [])

private def restoreShadowedGotoAliasMap (outerAm : MoveAliasMap)
    (prev after : Std.HashMap String (List MoveAliasMap))
    (innerLabels : Std.HashSet String) (shadowedSnap : MoveEnv) :
    Std.HashMap String (List MoveAliasMap) := Id.run do
  if shadowedSnap.isEmpty then return after
  let mut out := after
  for (lbl, ams) in after.toList do
    if !innerLabels.contains lbl then
      let prevLen := (prev.getD lbl []).length
      if ams.length > prevLen then
        let added := ams.take (ams.length - prevLen)
        let old := ams.drop (ams.length - prevLen)
        let added' := added.map fun am => restoreShadowedAliasMap outerAm am shadowedSnap
        out := out.insert lbl (added' ++ old)
  return out

private def collapseGotoLabelAliases (prev : Std.HashMap String MoveAliasMap)
    (gotos : Std.HashMap String (List MoveAliasMap)) : Std.HashMap String MoveAliasMap := Id.run do
  let mut out := prev
  for (lbl, ams) in gotos do
    match ams with
    | [] => pure ()
    | h :: tl =>
      let merged := tl.foldl mergeMoveAliasMaps h
      let next := match out.get? lbl with
        | some old => mergeMoveAliasMaps old merged
        | none => merged
      out := out.insert lbl next
  return out

private def labelAliasMapEq (a b : Std.HashMap String MoveAliasMap) : Bool := Id.run do
  if a.size != b.size then return false
  for (k, va) in a do
    match b.get? k with
    | some vb => if !moveAliasMapEq va vb then return false
    | none => return false
  return true

private def restoreNewExitAliases (outerAm : MoveAliasMap) (prevLen : Nat)
    (after : List MoveAliasMap) (snap : MoveEnv) : List MoveAliasMap :=
  if snap.isEmpty || after.length ≤ prevLen then after
  else
    let nNew := after.length - prevLen
    (after.take nNew).map (fun am => restoreShadowedAliasMap outerAm am snap) ++ after.drop nNew

private def mergeAliasList (dflt : MoveAliasMap) : List MoveAliasMap → MoveAliasMap
  | [] => dflt
  | h :: tl => tl.foldl mergeMoveAliasMaps h

private def isSubobjOf (nm k : String) : Bool :=
  k.startsWith s!"{nm}." || k.startsWith s!"{nm}["

private def rootNameOfEnvKey (k : String) : String :=
  let s1 := (k.splitOn ".").headD k
  (s1.splitOn "[").headD s1

private def fieldPathEnvKey (root : String) (flds : List String) : String :=
  if flds.isEmpty then root else s!"{root}.{String.intercalate "." flds}"

private def arrayElemEnvKey (root : String) (idx : Int) (flds : List String) : String :=
  let base := s!"{root}[{idx}]"
  if flds.isEmpty then base else s!"{base}.{String.intercalate "." flds}"

private def arrayWildEnvKey (root : String) (flds : List String) : String :=
  let base := s!"{root}[*]"
  if flds.isEmpty then base else s!"{base}.{String.intercalate "." flds}"

private partial def collectSubobjEnvKeys (sym : SymbolTable) (pfx : String) (qt : QualType)
    (fuel : Nat := 9) : List String :=
  if fuel == 0 || qt.isAnyRef then []
  else match qt.ty with
    | .array elem len? =>
      if !qualTyNeedsMoveTrack sym elem then []
      else
        let wildBase := s!"{pfx}[*]"
        let wildKs := wildBase :: collectSubobjEnvKeys sym wildBase elem (fuel - 1)
        let elemKs := match len? with
          | some n =>
            if n <= 16 then
              (List.range n).flatMap fun i =>
                let b := s!"{pfx}[{i}]"
                b :: collectSubobjEnvKeys sym b elem (fuel - 1)
            else []
          | none => []
        wildKs ++ elemKs
    | .structTag _ _ | .unionTag _ _ | .named _ _ =>
      match classNameOfQualType? sym qt with
      | some cls =>
        if cls.startsWith "bssl_InplaceVector_" || cls.startsWith "bssl_UniquePtr_" ||
            cls.startsWith "bssl_Array_" then []
        else match sym.classes.get? cls with
          | some ci =>
            let flds :=
              if ci.fields.any (·.name == "__base") || ci.ancestors.isEmpty then ci.fields
              else (cls :: ci.ancestors).flatMap fun anc =>
                match sym.classes.get? anc with
                | some aci => aci.fields.filter fun fi => fi.name != "__base"
                | none => []
            flds.flatMap fun fi =>
              if qualTyNeedsMoveTrack sym fi.ty then
                let fk := s!"{pfx}.{fi.name}"
                fk :: collectSubobjEnvKeys sym fk fi.ty (fuel - 1)
              else []
          | none => []
      | none => []
    | _ => []

private structure MoveCheckCtx where
  sym : SymbolTable
  enclosingClass? : Option String := none
  thisIsConst : Bool := false
  retTy : QualType := QualType.plain .void
  localTys : Std.HashMap String QualType := {}
  addrTakenLocals : Std.HashSet String := {}
  aliasMap : MoveAliasMap := {}
  scopeShadowed : MoveEnv := {}
  breakEnvs : List MoveEnv := []
  contEnvs : List MoveEnv := []
  breakAliases : List MoveAliasMap := []
  contAliases : List MoveAliasMap := []
  inLabelEnvs : Std.HashMap String MoveEnv := {}
  outGotoEnvs : Std.HashMap String (List MoveEnv) := {}
  inLabelAliases : Std.HashMap String MoveAliasMap := {}
  outGotoAliases : Std.HashMap String (List MoveAliasMap) := {}

private def recordShadowCheck (ctx : MoveCheckCtx) (env : MoveEnv) (nm : String) :
    MoveCheckCtx := Id.run do
  let mut shad := ctx.scopeShadowed
  for (k, vOuter) in env.toList do
    if (k == nm || isSubobjOf nm k) && !shad.contains k then
      shad := shad.insert k vOuter
  return { ctx with scopeShadowed := shad }

private def initLocalMoveEnv (sym : SymbolTable) (env : MoveEnv) (nm : String)
    (ty : QualType) : MoveEnv := Id.run do
  let mut out := env
  for (k, _) in env.toList do
    if isSubobjOf nm k then
      out := out.erase k
  out := out.insert nm .live
  let subTy := if ty.isRValRef then ty.stripRef else ty
  if !ty.isRef then
    for sk in collectSubobjEnvKeys sym nm subTy do
      out := out.insert sk .live
  return out

private def exitCheckScope (outerCtx : MoveCheckCtx) (entryEnv : MoveEnv)
    (innerCtx : MoveCheckCtx) (innerEnv : MoveEnv) (innerLabels : Std.HashSet String) :
    MoveCheckCtx × MoveEnv :=
  let snap := innerCtx.scopeShadowed
  let brk' := restoreNewExitEnvs outerCtx.breakEnvs.length innerCtx.breakEnvs snap
  let cnt' := restoreNewExitEnvs outerCtx.contEnvs.length innerCtx.contEnvs snap
  let brkAm' := restoreNewExitAliases outerCtx.aliasMap outerCtx.breakAliases.length
    innerCtx.breakAliases snap
  let cntAm' := restoreNewExitAliases outerCtx.aliasMap outerCtx.contAliases.length
    innerCtx.contAliases snap
  let goto' := restoreShadowedGotoMap outerCtx.outGotoEnvs innerCtx.outGotoEnvs innerLabels snap
  let gotoAm' := restoreShadowedGotoAliasMap outerCtx.aliasMap outerCtx.outGotoAliases
    innerCtx.outGotoAliases innerLabels snap
  let am' := restoreShadowedAliasMap outerCtx.aliasMap innerCtx.aliasMap snap
  let outCtx := {
    outerCtx with
    aliasMap := am', breakEnvs := brk', contEnvs := cnt'
    breakAliases := brkAm', contAliases := cntAm'
    outGotoEnvs := goto', outGotoAliases := gotoAm'
  }
  (outCtx, restrictMoveEnv entryEnv innerEnv snap)

private def requireVarLive (env : MoveEnv) (nm : String) : Except String Unit :=
  match env.get? nm with
  | some .moved =>
    let pnm := prettyMovedVarName nm
    throw s!"use of moved-from variable '{pnm}' (use-after-move is forbidden unless reassigned)"
  | some .maybeMoved =>
    let pnm := prettyMovedVarName nm
    throw s!"use of potentially moved-from variable '{pnm}' (moved on a conditional path)"
  | _ => pure ()

private def requireVarAndSubobjsLive (env : MoveEnv) (nm : String) : Except String Unit := do
  requireVarLive env nm
  for (k, _) in env.toList do
    if isSubobjOf nm k then
      requireVarLive env k

private def requireTargetsLive (env : MoveEnv) (tgts : List String) : Except String Unit := do
  for t in tgts do
    requireVarAndSubobjsLive env t

private def fieldPrefixes (flds : List String) : List (List String) :=
  let rec go (acc : List String) : List String → List (List String)
    | [] => []
    | f :: rest =>
      let cur := acc ++ [f]
      cur :: go cur rest
  go [] flds

private def requireFieldPrefixesLive (env : MoveEnv) (root : String) (flds : List String) :
    Except String Unit := do
  requireVarLive env root
  for pfx in fieldPrefixes flds do
    requireVarLive env (fieldPathEnvKey root pfx)

private def requireFieldPathLive (env : MoveEnv) (root : String) (flds : List String)
    (checkSubobjs : Bool := true) : Except String Unit := do
  requireFieldPrefixesLive env root flds
  if checkSubobjs then
    let exact := fieldPathEnvKey root flds
    for (k, _) in env.toList do
      if isSubobjOf exact k then
        requireVarLive env k

private def requireArrayElemLive (env : MoveEnv) (root : String) (off? : Option Int)
    (flds : List String) (checkSubobjs : Bool := true) : Except String Unit := do
  requireVarLive env root
  match off? with
  | some idx =>
    let elemBase := arrayElemEnvKey root idx []
    if env.contains elemBase then
      requireFieldPathLive env elemBase flds checkSubobjs
    else
      requireFieldPathLive env (arrayWildEnvKey root []) flds checkSubobjs
  | none =>
    requireFieldPathLive env (arrayWildEnvKey root []) flds checkSubobjs
    let wildPfx := s!"{root}["
    for (k, _) in env.toList do
      if k.startsWith wildPfx then
        if flds.isEmpty then requireVarLive env k
        else
          let suf := s!".{String.intercalate "." flds}"
          if k.endsWith suf || (checkSubobjs && (k.splitOn s!"{suf}.").length > 1) then
            requireVarLive env k

private partial def envKeyQualType? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (envKey : String) : Option QualType :=
  let root := rootNameOfEnvKey envKey
  let baseTy? := localTys.get? root
  if envKey == root then baseTy?
  else
    let rest := (envKey.drop root.length).toString
    let parts := (rest.splitOn ".").filter (!·.isEmpty)
    let rec walk (cur? : Option QualType) (segs : List String) : Option QualType :=
      match cur?, segs with
      | none, _ => none
      | some qt, [] => some qt
      | some qt, seg :: tl =>
        let unwrapped := qt.stripRef
        if seg.startsWith "[" then
          match unwrapped.ty with
          | .array elem _ | .boringArray elem | .inplaceVector elem _ => walk (some elem) tl
          | _ => walk none tl
        else
          let fld := (seg.splitOn "[").headD seg
          let fldTy? := (classNameOfQualType? sym unwrapped).bind fun cls =>
            (sym.classes.get? cls).bind fun ci =>
              (ci.fields.find? (·.name == fld)).map (·.ty)
          let afterFld := if (seg.splitOn "[").length > 1 then
              fldTy?.bind fun fty =>
                match fty.stripRef.ty with
                | .array elem _ | .boringArray elem | .inplaceVector elem _ => some elem
                | _ => some fty
            else fldTy?
          walk afterFld tl
    walk baseTy? parts

private def requireUnknownAliasTargetLive (ctx : MoveCheckCtx) (env : MoveEnv)
    (pointeeTy? : Option QualType := none) (checkSubobjs : Bool := true) :
    Except String Unit := do
  for (envKey, st) in env.toList do
    if st != .live && (checkSubobjs || !isSynthFieldKey envKey) then
      let root := rootNameOfEnvKey envKey
      if ctx.addrTakenLocals.contains root then
        let isMoveSens : Bool := match ctx.localTys.get? root with
          | some rty => qualTyNeedsMoveTrack ctx.sym rty
          | none => false
        if isMoveSens then
          let keyTy? := envKeyQualType? ctx.sym ctx.localTys envKey <|> ctx.localTys.get? root
          let mayAlias : Bool := match pointeeTy?, keyTy? with
            | some pty, some rty => typesMayAlias ctx.sym pty.stripRef.ty rty.stripRef.ty
            | _, _ => true
          if mayAlias then
            throw (s!"use of moved-from variable '{prettyMovedVarName envKey}' " ++
              "through aliased pointer/reference")

private def requireAccessKeyLive (ctx : MoveCheckCtx) (env : MoveEnv)
    (k : MoveConflictKey) (pointeeTy? : Option QualType := none)
    (checkSubobjs : Bool := true) : Except String Unit := do
  let localTys := ctx.localTys
  let am := ctx.aliasMap
  let (expanded, widened) := expandConflictKeyWithWidened am k (includeCap := false)
  for ek in expanded do
    match ek with
    | .wholeVar r =>
      if checkSubobjs then requireVarAndSubobjsLive env r else requireVarLive env r
    | .fieldPath r fs => requireFieldPathLive env r fs checkSubobjs
    | .derefElem r off? fs =>
      if env.contains (arrayWildEnvKey r []) then
        requireArrayElemLive env r off? fs checkSubobjs
      else if !isPtrLikeVar localTys r && !am.ptrAliases.contains r &&
          !am.refAliases.contains r && env.contains r then
        if off? == some 0 || off?.isNone then
          if fs.isEmpty then
            if checkSubobjs then requireVarAndSubobjsLive env r else requireVarLive env r
          else requireFieldPathLive env r fs checkSubobjs
    | .dotRoot _ => pure ()
  let isUnkAlias : Bool := match k with
    | .derefElem r _ _ => derefRootExplicitlyUnknown am r
    | .wholeVar r | .fieldPath r _ =>
      (localTys.get? r).any (·.isAnyRef) && am.mayAliasUnknown.contains r
    | .dotRoot _ => false
  if isUnkAlias || widened then
    requireUnknownAliasTargetLive ctx env pointeeTy? checkSubobjs

private def inferPointeeTyOfPtrExpr? (ctx : MoveCheckCtx) (ptr : CppExpr) : Option QualType :=
  (inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys ptr).bind fun qt =>
    match qt.stripRef.ty with
    | .ptr inner | .array inner _ | .span inner | .uniquePtr inner => some inner
    | _ => none

private def exprIsInlineArrayField (ctx : MoveCheckCtx) (e : CppExpr) : Bool :=
  (e matches .field _ _ | .arrow .thisExpr _) &&
  (inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys e).any fun qt =>
    qt.stripRef.ty matches .array _ _

private partial def requirePtrDerefLive (ctx : MoveCheckCtx) (env : MoveEnv) (ptr : CppExpr)
    (tailFlds : List String) (pointeeTy? : Option QualType := none)
    (checkSubobjs : Bool := true) : Except String Unit := do
  let effTy? := pointeeTy? <|> inferPointeeTyOfPtrExpr? ctx ptr
  let (ks, isExpUnk) :=
    resolvePtrDerefTargets ctx.sym ctx.enclosingClass? ctx.thisIsConst
      ctx.localTys ctx.aliasMap ptr tailFlds
  for k in ks do
    requireAccessKeyLive ctx env k effTy? checkSubobjs
  if isExpUnk then
    requireUnknownAliasTargetLive ctx env effTy? checkSubobjs

private def markTargetsConsumed (env : MoveEnv) (tgts : List String) : MoveEnv := Id.run do
  let liveTgts := (dedupStrings tgts).filter env.contains
  let isSingle := liveTgts.length == 1
  let mut out := env
  for t in liveTgts do
    let st := if isSingle then MoveState.moved else (out.getD t .live).join .maybeMoved
    out := out.insert t st
    for (k, _) in env.toList do
      if isSubobjOf t k then
        let sk := if isSingle then MoveState.moved else (out.getD k .live).join .maybeMoved
        out := out.insert k sk
  return out

private def markAccessKeyConsumed (localTys : Std.HashMap String QualType) (env : MoveEnv)
    (am : MoveAliasMap) (k : MoveConflictKey) : MoveEnv × Bool := Id.run do
  let (expanded, widened) := expandConflictKeyWithWidened am k (includeCap := false)
  let mut exactRoots : List String := []
  let mut wildRoots : List String := []
  for ek in expanded do
    match ek with
    | .wholeVar r =>
      if env.contains r then exactRoots := r :: exactRoots
    | .fieldPath r fs =>
      let fk := fieldPathEnvKey r fs
      if env.contains fk then exactRoots := fk :: exactRoots
      else if env.contains r then
        let deepest := (fieldPrefixes fs).reverse.findSome? fun pfx =>
          let pk := fieldPathEnvKey r pfx
          if env.contains pk then some pk else none
        wildRoots := (deepest.getD r) :: wildRoots
    | .derefElem r off? fs =>
      if env.contains (arrayWildEnvKey r []) then
        match off? with
        | some idx =>
          let ekStr := arrayElemEnvKey r idx fs
          if env.contains ekStr then
            exactRoots := ekStr :: exactRoots
            wildRoots := arrayWildEnvKey r fs :: wildRoots
          else
            wildRoots := arrayWildEnvKey r fs :: wildRoots
        | none =>
          let wildK := arrayWildEnvKey r fs
          wildRoots := wildK :: wildRoots
          let pfx := s!"{r}["
          for (mk, _) in env.toList do
            if mk.startsWith pfx then
              if fs.isEmpty then wildRoots := mk :: wildRoots
              else
                let suf := s!".{String.intercalate "." fs}"
                if mk.endsWith suf || (mk.splitOn s!"{suf}.").length > 1 then
                  wildRoots := mk :: wildRoots
      else if !isPtrLikeVar localTys r && !am.ptrAliases.contains r &&
          !am.refAliases.contains r && env.contains r then
        if off? == some 0 || off?.isNone then
          let fk := fieldPathEnvKey r fs
          if env.contains fk then
            if off? == some 0 then exactRoots := fk :: exactRoots
            else wildRoots := fk :: wildRoots
    | .dotRoot _ => pure ()
  let uniqExact := dedupStrings exactRoots
  let isSingle := !widened && uniqExact.length == 1
  let mut out := env
  for r in uniqExact do
    let st := if isSingle then MoveState.moved else (out.getD r .live).join .maybeMoved
    out := out.insert r st
    for (mk, _) in env.toList do
      if isSubobjOf r mk then
        let sk := if isSingle then MoveState.moved else (out.getD mk .live).join .maybeMoved
        out := out.insert mk sk
  for w in dedupStrings wildRoots do
    if out.contains w then
      out := out.insert w ((out.getD w .live).join .maybeMoved)
    for (mk, _) in env.toList do
      if isSubobjOf w mk then
        out := out.insert mk ((out.getD mk .live).join .maybeMoved)
  return (out, widened)

private def markUnknownAddrTakenMoved (ctx : MoveCheckCtx) (env : MoveEnv) : MoveEnv := Id.run do
  let mut out := env
  for (k, v) in env.toList do
    let root := rootNameOfEnvKey k
    if ctx.addrTakenLocals.contains root then
      let isMoveSens := match ctx.localTys.get? root with
        | some ty => qualTyNeedsMoveTrack ctx.sym ty
        | none => false
      if isMoveSens then
        out := out.insert k (v.join .maybeMoved)
  return out

private def reviveKeyAndSubobjs (env : MoveEnv) (key : String) : MoveEnv := Id.run do
  let mut out := if env.contains key then env.insert key .live else env
  for (k, _) in env.toList do
    if isSubobjOf key k then
      out := out.insert k .live
  return out

private def reviveMustTarget (env : MoveEnv) (tgt? : Option String) : MoveEnv :=
  match tgt? with
  | some tgt => reviveKeyAndSubobjs env tgt
  | none => env

private def lvalDirectFieldChain? : CppLVal → Option (String × List String)
  | .var nm => some (nm, [])
  | .deref .thisExpr => some ("__this__", [])
  | .arrow .thisExpr fld => some ("__this__", [fld])
  | .dot b fld => (lvalDirectFieldChain? b).map fun (r, fs) => (r, fs ++ [fld])
  | _ => none

private def reviveLValDerefTarget (ctx : MoveCheckCtx) (env : MoveEnv) (lv : CppLVal) :
    MoveEnv :=
  match lv with
  | .deref .thisExpr => reviveKeyAndSubobjs env "__this__"
  | .deref p =>
    match unwrapPtrArithRoot? ctx.localTys p with
    | some (root, off?) =>
      match mustDerefTargetWholeVar? ctx.aliasMap root off? with
      | some tgt => reviveKeyAndSubobjs env tgt
      | none =>
        if !ctx.aliasMap.mayAliasUnknown.contains root && off? == some 0 then
          match ctx.aliasMap.ptrAliases.getD root [] with
          | [.fieldPath r fs] => reviveKeyAndSubobjs env (fieldPathEnvKey r fs)
          | _ => env
        else env
    | none => env
  | .arrow .thisExpr fld => reviveKeyAndSubobjs env (fieldPathEnvKey "__this__" [fld])
  | .arrow p fld =>
    match unwrapPtrArithRoot? ctx.localTys p with
    | some (root, off?) =>
      match mustDerefTargetWholeVar? ctx.aliasMap root off? with
      | some tgt => reviveKeyAndSubobjs env (fieldPathEnvKey tgt [fld])
      | none => env
    | none => env
  | .index a i =>
    match unwrapPtrArithRoot? ctx.localTys a with
    | some (root, baseOff?) =>
      let off? := addOptInt baseOff? (constIntLitOf? i)
      if env.contains (arrayWildEnvKey root []) then
        match off? with
        | some idx => reviveKeyAndSubobjs env (arrayElemEnvKey root idx [])
        | none => env
      else
        reviveMustTarget env (mustDerefTargetWholeVar? ctx.aliasMap root off?)
    | none => env
  | .dot _ _ =>
    match lvalDirectFieldChain? lv with
    | some (nm, fs) =>
      if (ctx.localTys.get? nm).any (·.isAnyRef) then
        match mustRefTargetWholeVar? ctx.aliasMap nm with
        | some tgt => reviveKeyAndSubobjs env (fieldPathEnvKey tgt fs)
        | none => env
      else reviveKeyAndSubobjs env (fieldPathEnvKey nm fs)
    | none => env
  | _ => env

private def requireLValDerefTargetsLive (ctx : MoveCheckCtx) (env : MoveEnv) :
    CppLVal → Except String Unit
  | .deref p => requirePtrDerefLive ctx env p []
  | .arrow p fld => requirePtrDerefLive ctx env p [fld]
  | .index a i =>
    if exprIsInlineArrayField ctx a then
      match exprAccessKey? ctx.localTys a (some ctx.aliasMap)
          (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst with
      | some k => requireAccessKeyLive ctx env k
      | none => pure ()
    else
      let effTy? := inferPointeeTyOfPtrExpr? ctx a
      match unwrapPtrArithRoot? ctx.localTys a with
      | some (root, baseOff?) =>
        let off? := addOptInt baseOff? (constIntLitOf? i)
        requireAccessKeyLive ctx env (.derefElem root off? []) effTy?
      | none => requirePtrDerefLive ctx env a [] effTy?
  | lv =>
    match exprAccessKey? ctx.localTys (moveLValToExpr lv) (some ctx.aliasMap)
        (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst with
    | some k => requireAccessKeyLive ctx env k
    | none => pure ()

private def lvalBaseFieldChain : CppLVal → CppLVal × List String
  | .dot b fld =>
    let (base, flds) := lvalBaseFieldChain b
    (base, flds ++ [fld])
  | other => (other, [])

private def isFnRefBindSentinel (fn : String) : Bool :=
  fn.startsWith fnRefBindNullPfx || fn.startsWith fnRefBindStaticPfx ||
  fn.startsWith fnRefBindObjPfx || fn.startsWith fnRefBindTempPfx ||
  fn.startsWith fnRefCtorSentinelPfx

private partial def checkCallCapExprAliases (ctx : MoveCheckCtx) (env : MoveEnv) (e : CppExpr) :
    Except String Unit := do
  let isCapTy : Bool := (inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst
    ctx.localTys e).any (qualTyHasClosureOrFnRefField ctx.sym ·)
  let checkKey (k : MoveConflictKey) : Except String Unit := do
    let (tgts, isUnk) := capTargetsAndUnkForAccessKey ctx.sym ctx.enclosingClass?
      ctx.thisIsConst ctx.localTys ctx.aliasMap k
    requireTargetsLive env tgts
    if isCapTy && isUnk then
      requireUnknownAliasTargetLive ctx env
  match e with
  | .var nm =>
    requireTargetsLive env (expandCapAliasWholeVars ctx.aliasMap nm)
    if isCapTy && capRootExplicitlyUnknown ctx.aliasMap nm then
      requireUnknownAliasTargetLive ctx env
  | .unary .deref p =>
    let (ks, isExpUnk) := resolvePtrDerefTargets ctx.sym ctx.enclosingClass? ctx.thisIsConst
      ctx.localTys ctx.aliasMap p []
    for k in ks do
      checkKey k
    if isCapTy && isExpUnk then
      requireUnknownAliasTargetLive ctx env
  | .ternary _ t f =>
    checkCallCapExprAliases ctx env t
    checkCallCapExprAliases ctx env f
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
    checkCallCapExprAliases ctx env s
  | _ =>
    if let some k := exprAccessKey? ctx.localTys e (some ctx.aliasMap)
        (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst then
      checkKey k
    else if isCapTy then
      match e with
      | .field b fld =>
        let (bs, bUnk) := structExprTargetChains (some ctx.sym) ctx.enclosingClass?
          ctx.thisIsConst ctx.localTys ctx.aliasMap b
        for (r, fs) in bs do
          checkKey (.fieldPath r (fs ++ [fld]))
        if bUnk || bs.isEmpty then
          requireUnknownAliasTargetLive ctx env
      | .arrow p fld =>
        let (ks, isExpUnk) := resolvePtrDerefTargets ctx.sym ctx.enclosingClass?
          ctx.thisIsConst ctx.localTys ctx.aliasMap p [fld]
        for k in ks do
          checkKey k
        if isExpUnk then
          requireUnknownAliasTargetLive ctx env
      | .call [fn] _ _ =>
        if !fn.startsWith fnRefBindNullPfx && !fn.startsWith fnRefBindStaticPfx &&
            !fn.startsWith fnRefBindObjPfx && !fn.startsWith fnRefBindTempPfx then
          requireUnknownAliasTargetLive ctx env
      | .call _ _ _ | .stdCall _ _ _ | .methodCall _ _ _ | .arrowMethodCall _ _ _
      | .index _ _ =>
        requireUnknownAliasTargetLive ctx env
      | _ => pure ()

private partial def requireLValEnclosingLive (ctx : MoveCheckCtx) (env : MoveEnv) :
    CppLVal → Except String Unit
  | .var _ | .deref _ | .index _ _ => pure ()
  | .arrow p _ =>
    requirePtrDerefLive ctx env p [] (checkSubobjs := false)
  | .exprDot p _ =>
    let aggTy? := inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys p
    if let some k := exprAccessKey? ctx.localTys p (some ctx.aliasMap)
        (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst then
      requireAccessKeyLive ctx env k aggTy? (checkSubobjs := false)
    else match p with
      | .stdCall "__cpp_span_idx" _ [sp, _] | .stdCall "__cpp_span_at" _ [sp, _] =>
        requirePtrDerefLive ctx env sp [] (inferPointeeTyOfPtrExpr? ctx sp)
          (checkSubobjs := false)
      | .call _ _ args | .stdCall _ _ args =>
        for k in callArgAliasTargets ctx.localTys ctx.aliasMap none args
            (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst do
          requireAccessKeyLive ctx env k aggTy? (checkSubobjs := false)
      | .methodCall recv _ args | .arrowMethodCall recv _ args =>
        for k in callArgAliasTargets ctx.localTys ctx.aliasMap none (recv :: args)
            (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst do
          requireAccessKeyLive ctx env k aggTy? (checkSubobjs := false)
      | _ => pure ()
  | .dot b _ => do
    requireLValEnclosingLive ctx env b
    let (base, flds) := lvalBaseFieldChain b
    match base with
    | .deref p => requirePtrDerefLive ctx env p flds (checkSubobjs := false)
    | .arrow p fld0 => requirePtrDerefLive ctx env p (fld0 :: flds) (checkSubobjs := false)
    | .index a _ =>
      if let some k := exprAccessKey? ctx.localTys (moveLValToExpr b) (some ctx.aliasMap)
          (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst then
        requireAccessKeyLive ctx env k (checkSubobjs := false)
      else
        requirePtrDerefLive ctx env a flds (checkSubobjs := false)
    | .exprDot p fld0 =>
      if let some k := exprAccessKey? ctx.localTys (moveLValToExpr b) (some ctx.aliasMap)
          (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst then
        requireAccessKeyLive ctx env k (checkSubobjs := false)
      else if p matches .stdCall "__cpp_span_idx" _ [_, _] |
          .stdCall "__cpp_span_at" _ [_, _] then
        if let .stdCall _ _ [sp, _] := p then
          requirePtrDerefLive ctx env sp (fld0 :: flds) (inferPointeeTyOfPtrExpr? ctx sp)
            (checkSubobjs := false)
    | _ =>
      if let some k := exprAccessKey? ctx.localTys (moveLValToExpr b) (some ctx.aliasMap)
          (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst then
        requireAccessKeyLive ctx env k (checkSubobjs := false)

/-- Update pointer/span alias tracking for compound `+=`/`-=` or `++`/`--` on local `nm`,
routing reference locals (`T * &`) through `updateRefPointeeAliasMap` so pointees stay sound. -/
private def updatePtrOrSpanArithAliasMap (ctx : MoveCheckCtx) (am : MoveAliasMap)
    (nm : String) (op : BinOp) (rhs : CppExpr) : MoveAliasMap :=
  if isPtrOrSpanLocal ctx.localTys nm then
    match ctx.localTys.get? nm with
    | some lty =>
      let rhsExpr := CppExpr.binary op (.var nm) rhs
      if lty.isAnyRef then
        updateRefPointeeAliasMap ctx.localTys ctx.addrTakenLocals am lty nm rhsExpr
      else
        updateAliasMapForExprInit ctx.sym ctx.localTys am lty nm rhsExpr
          ctx.enclosingClass? ctx.thisIsConst
    | none => am
  else am

mutual
  private partial def checkAccessBaseSubexprs (ctx : MoveCheckCtx) (env : MoveEnv) (e : CppExpr) :
      Except String (MoveEnv × MoveAliasMap) := do
    match e with
    | .var _ | .thisExpr => pure (env, ctx.aliasMap)
    | .field b _ => checkAccessBaseSubexprs ctx env b
    | .arrow p _ | .unary .deref p => checkMoveExpr ctx env false p
    | .index a i =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, a), (false, i)] ctx.aliasMap
      let (env1, am1) ← match a with
        | .var nm =>
          if env.contains (arrayWildEnvKey nm []) then pure (env, ctx.aliasMap)
          else checkMoveExpr ctx env false a
        | _ => checkAccessBaseSubexprs ctx env a
      checkMoveExpr { ctx with aliasMap := am1 } env1 false i
    | .stdCall _ _ args =>
      let mut curE := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } curE false a
        curE := e'; curAm := am'
      pure (curE, curAm)
    | _ => checkMoveExpr ctx env false e

  private partial def checkMoveExpr (ctx : MoveCheckCtx) (env : MoveEnv) (consume : Bool)
      (e : CppExpr) : Except String (MoveEnv × MoveAliasMap) := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
    | .thisExpr | .qualVar _ _ | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ =>
      pure (env, ctx.aliasMap)
    | .var nm =>
      requireVarAndSubobjsLive env nm
      requireTargetsLive env (expandRefAliasWholeVars ctx.aliasMap nm)
      pure (env, ctx.aliasMap)
    | .stdMove (.var nm) =>
      requireVarAndSubobjsLive env nm
      let refTgts := expandRefAliasWholeVars ctx.aliasMap nm
      requireTargetsLive env refTgts
      if consume then
        if let some lty := ctx.localTys.get? nm then
          if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
            throw s!"cannot std::move from const variable '{prettyMovedVarName nm}'"
        let env1 := markTargetsConsumed env (nm :: refTgts)
        let env2 :=
          if ctx.aliasMap.mayAliasUnknown.contains nm then markUnknownAddrTakenMoved ctx env1
          else env1
        pure (env2, ctx.aliasMap)
      else
        pure (env, ctx.aliasMap)
    | .stdMove (.stdMove sub) =>
      checkMoveExpr ctx env consume (.stdMove sub)
    | .stdMove sub =>
      if consume then
        if let some vTy :=
            inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys sub then
          if vTy.isConst then
            throw s!"cannot std::move from const '{ppQualType vTy}'"
      let (env1, am1) ← checkMoveExpr ctx env false sub
      if consume then
        let ctx1 := { ctx with aliasMap := am1 }
        let subKey? : Option MoveConflictKey := match sub with
          | .index a _ =>
            if exprIsInlineArrayField ctx1 a then
              exprAccessKey? ctx1.localTys a (some am1)
                (some ctx1.sym) ctx1.enclosingClass? ctx1.thisIsConst
            else
              exprAccessKey? ctx1.localTys sub (some am1)
                (some ctx1.sym) ctx1.enclosingClass? ctx1.thisIsConst
          | _ =>
            exprAccessKey? ctx1.localTys sub (some am1)
              (some ctx1.sym) ctx1.enclosingClass? ctx1.thisIsConst
        match subKey? with
        | some k =>
          let (env2, widened) := markAccessKeyConsumed ctx1.localTys env1 am1 k
          let isUnk : Bool := widened || match k with
            | .wholeVar nm | .fieldPath nm _ => am1.mayAliasUnknown.contains nm
            | .derefElem root _ _ => derefRootMayBeUnknown env1 am1 root
            | .dotRoot _ => true
          let env3 := if isUnk then markUnknownAddrTakenMoved ctx1 env2 else env2
          pure (env3, am1)
        | none =>
          let (arrowKs, isExpUnk) : List MoveConflictKey × Bool := match sub with
            | .unary .deref p =>
              resolvePtrDerefTargets ctx1.sym ctx1.enclosingClass? ctx1.thisIsConst
                ctx1.localTys am1 p []
            | .arrow p fld =>
              resolvePtrDerefTargets ctx1.sym ctx1.enclosingClass? ctx1.thisIsConst
                ctx1.localTys am1 p [fld]
            | .field b fld =>
              (expandArrowFieldDerefKeys ctx1.localTys am1 b [fld]).getD ([], false)
            | _ => ([], false)
          let (env2, anyWidened) := arrowKs.foldl (fun (acc, wAcc) ak =>
            let (acc', w') := markAccessKeyConsumed ctx1.localTys acc am1 ak
            (acc', wAcc || w')) (env1, false)
          if isExpUnk || anyWidened ||
              isSyntacticLValIn ctx1.sym ctx1.enclosingClass? ctx1.thisIsConst
                ctx1.localTys sub then
            pure (markUnknownAddrTakenMoved ctx1 env2, am1)
          else pure (env2, am1)
      else
        pure (env1, am1)
    | .stdCall "__cpp_ivec_moved" [] [.var nm] =>
      pure (env.insert nm .moved, ctx.aliasMap)
    | .cast t s | .staticCast t s | .reinterpretCast t s =>
      checkCastMoveSafety ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys t s
      checkMoveExpr ctx env false s
    | .unary .deref sub =>
      requirePtrDerefLive ctx env sub []
      checkMoveExpr ctx env false sub
    | .arrow ptr fld =>
      requirePtrDerefLive ctx env ptr [fld]
      checkMoveExpr ctx env false ptr
    | .field b fld =>
      match exprAccessKey? ctx.localTys (.field b fld) (some ctx.aliasMap)
          (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst with
      | some k =>
        requireAccessKeyLive ctx env k
        checkAccessBaseSubexprs ctx env b
      | none =>
        if let some (arrowKs, isExpUnk) :=
            expandArrowFieldDerefKeys ctx.localTys ctx.aliasMap b [fld] then
          let effTy? := inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst
            ctx.localTys (.field b fld)
          for k in arrowKs do
            requireAccessKeyLive ctx env k effTy?
          if isExpUnk then
            requireUnknownAliasTargetLive ctx env effTy?
        checkMoveExpr ctx env false b
    | .unary _ s =>
      checkMoveExpr ctx env false s
    | .optSome _ s | .expErr _ _ s =>
      checkMoveExpr ctx env true s
    | .expOk _ _ (some s) => checkMoveExpr ctx env true s
    | .expOk _ _ none | .optNone _ => pure (env, ctx.aliasMap)
    | .binary .logand l r | .binary .logor l r =>
      let (envL, amL) ← checkMoveExpr ctx env false l
      let (envR, amR) ← checkMoveExpr { ctx with aliasMap := amL } envL false r
      pure (mergeMoveEnvs envL envR, mergeMoveAliasMaps amL amR)
    | .index a i =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, a), (false, i)] ctx.aliasMap
      if exprIsInlineArrayField ctx a then
        match exprAccessKey? ctx.localTys a (some ctx.aliasMap)
            (some ctx.sym) ctx.enclosingClass? ctx.thisIsConst with
        | some k => requireAccessKeyLive ctx env k
        | none => pure ()
      else
        let effTy? := inferPointeeTyOfPtrExpr? ctx a
        match unwrapPtrArithRoot? ctx.localTys a with
        | some (root, baseOff?) =>
          let off? := addOptInt baseOff? (constIntLitOf? i)
          requireAccessKeyLive ctx env (.derefElem root off? []) effTy?
        | none =>
          requirePtrDerefLive ctx env a [] effTy?
      let (env1, am1) ← match a with
        | .var nm =>
          if env.contains (arrayWildEnvKey nm []) then pure (env, ctx.aliasMap)
          else checkMoveExpr ctx env false a
        | _ => checkMoveExpr ctx env false a
      checkMoveExpr { ctx with aliasMap := am1 } env1 false i
    | .binary _ l r | .spanMake _ l r =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, l), (false, r)] ctx.aliasMap
      let (env1, am1) ← checkMoveExpr ctx env false l
      checkMoveExpr { ctx with aliasMap := am1 } env1 false r
    | .ternary c t f =>
      checkTernaryMoveSafety ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys t f
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, c), (consume, t)] ctx.aliasMap
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, c), (consume, f)] ctx.aliasMap
      let (envC, amC) ← checkMoveExpr ctx env false c
      let ctxC := { ctx with aliasMap := amC }
      let (envT, amT) ← checkMoveExpr ctxC envC consume t
      let (envF, amF) ← checkMoveExpr ctxC envC consume f
      pure (mergeMoveEnvs envT envF, mergeMoveAliasMaps amT amF)
    | .call [fn] _ args =>
      let flags :=
        callArgConsumeFlags ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys fn args
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (flags.zip args) ctx.aliasMap
      for a in args do
        checkCallCapExprAliases ctx env a
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for (a, cFlag) in args.zip flags do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur cFlag a
        cur := e'; curAm := am'
      let targetParams? := lookupCallTargetParams ctx.sym ctx.enclosingClass? ctx.thisIsConst
        ctx.localTys fn args
      match targetParams? with
      | some (skipFirst, params) =>
        let checkArgs := if skipFirst then args.drop 1 else args
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          params checkArgs
      | none =>
        if fn.startsWith fnCallSentinelPfx then
          throw "cannot resolve function-pointer call signature for move/copy safety check"
      let effParams? := targetParams?.map fun (skipFirst, ps) =>
        if skipFirst then { ty := QualType.plain .void } :: ps else ps
      let outAm :=
        if isFnRefBindSentinel fn then curAm
        else updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm effParams? args
      pure (cur, outAm)
    | .stdCall fn ts args =>
      if fn == "__cpp_placement_move" then
        if let [dstE, srcE] := args then
          checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            [(false, dstE), (true, srcE)] ctx.aliasMap
          let (env1, am1) ← checkMoveExpr ctx env false dstE
          return ← checkMoveExpr { ctx with aliasMap := am1 } env1 true srcE
      if fn == "__cpp_exp_take" || fn == "__cpp_exp_take_chk" ||
         fn == "__cpp_opt_take" || fn == "__cpp_opt_take_chk" then
        if let [recvE] := args then
          match recvE with
          | .var nm =>
            requireVarAndSubobjsLive env nm
            let refTgts := expandRefAliasWholeVars ctx.aliasMap nm
            requireTargetsLive env refTgts
            let env1 := markTargetsConsumed env (nm :: refTgts)
            let env2 :=
              if ctx.aliasMap.mayAliasUnknown.contains nm then markUnknownAddrTakenMoved ctx env1
              else env1
            return (env2, ctx.aliasMap)
          | _ =>
            return ← checkMoveExpr ctx env true recvE
      if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        if let [sp, idxE] := args then
          let effTy? := inferPointeeTyOfPtrExpr? ctx sp
          match unwrapPtrArithRoot? ctx.localTys sp with
          | some (root, baseOff?) =>
            let off? := addOptInt baseOff? (constIntLitOf? idxE)
            requireAccessKeyLive ctx env (.derefElem root off? []) effTy?
          | none =>
            requirePtrDerefLive ctx env sp [] effTy?
      if fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor" then
        if let [recvE, defE] := args then
          let recvCons := recvE matches .stdMove _
          checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            [(recvCons, recvE), (true, defE)] ctx.aliasMap
          let (env1, am1) ← checkMoveExpr ctx env recvCons recvE
          return ← checkMoveExpr { ctx with aliasMap := am1 } env1 true defE
      if fn == "__cpp_min" || fn == "__cpp_max" || fn == "__cpp_clamp" then
        if let some valTy := ts.head? then
          if let some cls := classNameOfQualType? ctx.sym valTy then
            if isMoveSensitiveClass ctx.sym cls then
              throw (s!"std::{fn.drop 6} cannot copy move-only/RAII class '{cls}' by value")
      else if fn == "__cpp_find" then
        if let some targetTy := ts[1]? then
          if !targetTy.isAnyRef then
            if let some cls := classNameOfQualType? ctx.sym targetTy then
              if (ctx.sym.classes.get? cls).any (·.isNonTriviallyCopyable) then
                throw (s!"std::find cannot bitwise-copy non-trivially-copyable class '{cls}' " ++
                  "by value")
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·)) ctx.aliasMap
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur false a
        cur := e'; curAm := am'
      let outAm :=
        if fn == "swap" then
          updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none args
        else curAm
      pure (cur, outAm)
    | .call _ _ args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·)) ctx.aliasMap
      for a in args do
        checkCallCapExprAliases ctx env a
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur false a
        cur := e'; curAm := am'
      let outAm := updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none args
      pure (cur, outAm)
    | .ctorCall _ args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·)) ctx.aliasMap
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur true a
        cur := e'; curAm := am'
      let outAm := updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none args
      pure (cur, outAm)
    | .tupleLit args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·)) ctx.aliasMap
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur true a
        cur := e'; curAm := am'
      pure (cur, curAm)
    | .callExpr callee args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, callee) :: args.map (true, ·)) ctx.aliasMap
      checkCallCapExprAliases ctx env callee
      for a in args do
        checkCallCapExprAliases ctx env a
      let (env1, am1) ← checkMoveExpr ctx env false callee
      let mut cur := env1
      let mut curAm := am1
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur true a
        cur := e'; curAm := am'
      let outAm :=
        updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none (callee :: args)
      pure (cur, outAm)
    | .lambda _ _ _ _ _ _ =>
      throw "internal error: unlowered lambda expression reached MoveSem"
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ =>
      throw "internal error: uninstantiated template expression reached MoveSem"
    | .methodCall obj meth args =>
      let flags := methodArgConsumeFlags ctx.sym meth args.length
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, obj) :: flags.zip args) ctx.aliasMap
      checkCallCapExprAliases ctx env obj
      for a in args do
        checkCallCapExprAliases ctx env a
      let (env1, am1) ← checkMoveExpr ctx env false obj
      let mut cur := env1
      let mut curAm := am1
      for (a, cFlag) in args.zip flags do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur cFlag a
        cur := e'; curAm := am'
      let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
      let mi? := findMethodByMangled ctx.sym realM
      if let some (_, mi) := mi? then
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          mi.params args
      let params? := mi?.map fun (cls, mi) =>
        let thisInner : QualType := { ty := .structTag [cls] false, isConst := mi.isConst }
        { ty := QualType.plain (.ref thisInner) } :: mi.params
      let outAm :=
        updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm params? (obj :: args)
      pure (cur, outAm)
    | .arrowMethodCall ptr meth args =>
      let flags := methodArgConsumeFlags ctx.sym meth args.length
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, .unary .deref ptr) :: flags.zip args) ctx.aliasMap
      requirePtrDerefLive ctx env ptr []
      checkCallCapExprAliases ctx env (.unary .deref ptr)
      for a in args do
        checkCallCapExprAliases ctx env a
      let (env1, am1) ← checkMoveExpr ctx env false ptr
      let mut cur := env1
      let mut curAm := am1
      for (a, cFlag) in args.zip flags do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur cFlag a
        cur := e'; curAm := am'
      let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
      let mi? := findMethodByMangled ctx.sym realM
      if let some (_, mi) := mi? then
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          mi.params args
      let params? := mi?.map fun (cls, mi) =>
        let thisInner : QualType := { ty := .structTag [cls] false, isConst := mi.isConst }
        { ty := QualType.plain (.ptr thisInner) } :: mi.params
      let outAm :=
        updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm params? (ptr :: args)
      pure (cur, outAm)

  private partial def checkMoveLValRead (ctx : MoveCheckCtx) (env : MoveEnv) (lv : CppLVal) :
      Except String (MoveEnv × MoveAliasMap) := do
    match lv with
    | .var nm =>
      requireVarLive env nm
      for t in expandRefAliasWholeVars ctx.aliasMap nm do
        requireVarLive env t
      pure (env, ctx.aliasMap)
    | .deref p | .exprDot p _ =>
      checkMoveExpr ctx env false p
    | .arrow p _ =>
      if let some (root, off?) := unwrapPtrArithRoot? ctx.localTys p then
        for t in expandDerefAliasWholeVars ctx.aliasMap root off? do
          requireVarLive env t
      checkMoveExpr ctx env false p
    | .index a i =>
      let (env1, am1) ← match a with
        | .var nm =>
          if env.contains (arrayWildEnvKey nm []) then
            requireVarLive env nm
            pure (env, ctx.aliasMap)
          else checkMoveExpr ctx env false a
        | _ => checkMoveExpr ctx env false a
      checkMoveExpr { ctx with aliasMap := am1 } env1 false i
    | .dot b _ =>
      checkMoveLValRead ctx env b

  private partial def checkMoveStmtList (ctx : MoveCheckCtx) (env : MoveEnv) (reach0 : Bool)
      (stmts : List CppStmt) : Except String (MoveCheckCtx × MoveEnv × Bool) := do
    let mut curCtx := ctx
    let mut curEnv := env
    let mut reach := reach0
    for s in stmts do
      if reach || stmtHasAnyLabelCpp s then
        let (c', e', ft) ← checkMoveStmt curCtx curEnv reach s
        curCtx := c'
        curEnv := e'
        reach := ft
      else
        match s with
        | .decl ty nm _ | .autoDecl ty nm _ | .ctorDecl ty nm _ =>
          curCtx := recordShadowCheck curCtx curEnv nm
          curCtx := {
            curCtx with
            localTys := curCtx.localTys.insert nm ty
            aliasMap := curCtx.aliasMap.eraseVar nm
          }
          curEnv := initLocalMoveEnv curCtx.sym curEnv nm ty
        | .structBindDecl _ _ vars _ =>
          for v in vars do
            if !v.isDiscard then
              curCtx := recordShadowCheck curCtx curEnv v.name
              curCtx := { curCtx with aliasMap := curCtx.aliasMap.eraseVar v.name }
              curEnv := curEnv.insert v.name .live
        | _ => pure ()
    pure (curCtx, curEnv, reach)

  private partial def checkMoveScopedStmt (ctx : MoveCheckCtx) (env : MoveEnv) (reach : Bool)
      (s : CppStmt) : Except String (MoveCheckCtx × MoveEnv × Bool) := do
    let innerCtx0 : MoveCheckCtx := { ctx with scopeShadowed := {} }
    let (c', envAfter, ft) ← match s with
      | .block ss => checkMoveStmtList innerCtx0 env reach ss
      | _ => checkMoveStmt innerCtx0 env reach s
    let lbls := collectLabelsInMoveStmt {} s
    let (outCtx, outEnv) := exitCheckScope ctx env c' envAfter lbls
    pure (outCtx, outEnv, ft)

  private partial def checkMoveLoopFixpoint (ctx : MoveCheckCtx) (env0 : MoveEnv) (reach0 : Bool)
      (cond? : Option CppExpr) (step? : Option CppStmt) (body : CppStmt)
      (isDoWhile : Bool := false) :
      Except String (MoveEnv × Bool × Std.HashMap String (List MoveEnv) ×
        Std.HashMap String (List MoveAliasMap) × MoveAliasMap) := do
    let runOnce (inEnv : MoveEnv) (inReach : Bool) (inAlias : MoveAliasMap)
        (gotosIn : Std.HashMap String (List MoveEnv))
        (gotoAmsIn : Std.HashMap String (List MoveAliasMap)) :
        Except String (Option MoveEnv × Option MoveAliasMap × List MoveEnv × List MoveAliasMap ×
          Option MoveEnv × Option MoveAliasMap ×
          Std.HashMap String (List MoveEnv) × Std.HashMap String (List MoveAliasMap)) := do
      let loopCtx : MoveCheckCtx := {
        ctx with
        aliasMap := inAlias, scopeShadowed := {}
        breakEnvs := [], contEnvs := [], breakAliases := [], contAliases := []
        outGotoEnvs := gotosIn, outGotoAliases := gotoAmsIn
      }
      if isDoWhile then
        let (c1, envB, ftB) ← checkMoveScopedStmt loopCtx inEnv inReach body
        let preCondEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        let preCondAms := (if ftB then [c1.aliasMap] else []) ++ c1.contAliases
        match preCondEnvs with
        | [] =>
          pure (none, none, c1.breakEnvs, c1.breakAliases, none, none,
            c1.outGotoEnvs, c1.outGotoAliases)
        | h :: tl =>
          let envPreCond := tl.foldl mergeMoveEnvs h
          let amPreCond := mergeAliasList c1.aliasMap preCondAms
          let (envAfterCond, amAfterCond) ← match cond? with
            | some ce => checkMoveExpr { c1 with aliasMap := amPreCond } envPreCond false ce
            | none => pure (envPreCond, amPreCond)
          let back? := if cond?.any isConstFalseCpp then none else some envAfterCond
          let backAm? := if cond?.any isConstFalseCpp then none else some amAfterCond
          let condExit? := match cond? with
            | some ce => if isConstTrueCpp ce then none else some envAfterCond
            | none => none
          let condExitAm? := match cond? with
            | some ce => if isConstTrueCpp ce then none else some amAfterCond
            | none => none
          pure (condExit?, condExitAm?, c1.breakEnvs, c1.breakAliases, back?, backAm?,
            c1.outGotoEnvs, c1.outGotoAliases)
      else
        let (envC, amC) ← match cond? with
          | some ce =>
            if inReach then checkMoveExpr loopCtx inEnv false ce else pure (inEnv, inAlias)
          | none => pure (inEnv, inAlias)
        let bodyReach := inReach && !(cond?.any isConstFalseCpp)
        let (c1, envB, ftB) ←
          checkMoveScopedStmt { loopCtx with aliasMap := amC } envC bodyReach body
        let preStepEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        let preStepAms := (if ftB then [c1.aliasMap] else []) ++ c1.contAliases
        let (back?, backAm?, gotosOut, gotoAmsOut) ← match preStepEnvs with
          | [] => pure (none, none, c1.outGotoEnvs, c1.outGotoAliases)
          | h :: tl =>
            let joined := tl.foldl mergeMoveEnvs h
            let joinedAm := mergeAliasList c1.aliasMap preStepAms
            match step? with
            | some stS =>
              let (cSt, envSt, _) ←
                checkMoveScopedStmt { c1 with aliasMap := joinedAm } joined true stS
              pure (some envSt, some cSt.aliasMap, cSt.outGotoEnvs, cSt.outGotoAliases)
            | none => pure (some joined, some joinedAm, c1.outGotoEnvs, c1.outGotoAliases)
        let condExit? :=
          if !inReach then none
          else match cond? with
            | some ce => if isConstTrueCpp ce then none else some envC
            | none => none
        let condExitAm? :=
          if !inReach then none
          else match cond? with
            | some ce => if isConstTrueCpp ce then none else some amC
            | none => none
        pure (condExit?, condExitAm?, c1.breakEnvs, c1.breakAliases, back?, backAm?,
          gotosOut, gotoAmsOut)
    let mergeOptEnvList (acc : Option MoveEnv) (es : List MoveEnv) : Option MoveEnv :=
      es.foldl (fun a e => mergeOptMoveEnv a (some e)) acc
    let mergeOptAmList (acc : Option MoveAliasMap) (ams : List MoveAliasMap) :
        Option MoveAliasMap :=
      ams.foldl (fun a m => mergeOptMoveAliasMap a (some m)) acc
    let (condExit1?, condExitAm1?, brkEnvs1, brkAms1, back1?, backAm1?, gotos1, gotoAms1) ←
      runOnce env0 reach0 ctx.aliasMap ctx.outGotoEnvs ctx.outGotoAliases
    let (headerEnv, exitEnvOut?, exitAmOut?, gotosOut, gotoAmsOut) ←
      match back1? with
      | none =>
        let exitEnv? := mergeOptEnvList condExit1? brkEnvs1
        let exitAm? := mergeOptAmList condExitAm1? brkAms1
        pure (env0, exitEnv?, exitAm?, gotos1, gotoAms1)
      | some b1 => do
        let mut hdr :=
          if reach0 then mergeMoveEnvs env0 (restrictMoveEnv env0 b1)
          else restrictMoveEnv env0 b1
        let mut hdrAm := match backAm1? with
          | some am1 => mergeMoveAliasMaps ctx.aliasMap am1
          | none => ctx.aliasMap
        let mut accExitEnv? := mergeOptEnvList condExit1? brkEnvs1
        let mut accExitAm? := mergeOptAmList condExitAm1? brkAms1
        let mut accGotos := gotos1
        let mut accGotoAms := gotoAms1
        let maxIters := (env0.size + ctx.localTys.size) * 2 + 16
        let mut converged := false
        for _ in [:maxIters] do
          let (ce?, ceAm?, brk, brkAms, back?, backAm?, gOut, gaOut) ←
            runOnce hdr true hdrAm accGotos accGotoAms
          accExitEnv? := mergeOptEnvList (mergeOptMoveEnv accExitEnv? ce?) brk
          accExitAm? := mergeOptAmList (mergeOptMoveAliasMap accExitAm? ceAm?) brkAms
          accGotos := gOut
          accGotoAms := gaOut
          match back? with
          | none =>
            converged := true
            break
          | some bNext =>
            let nextHdr := mergeMoveEnvs hdr (restrictMoveEnv env0 bNext)
            let nextAm := match backAm? with
              | some aOut => mergeMoveAliasMaps hdrAm aOut
              | none => hdrAm
            if moveEnvEq hdr nextHdr && moveAliasMapEq hdrAm nextAm then
              hdr := nextHdr
              hdrAm := nextAm
              converged := true
              break
            hdr := nextHdr
            hdrAm := nextAm
        if !converged then
          throw "move analysis loop fixpoint did not converge"
        pure (hdr, accExitEnv?, accExitAm?, accGotos, accGotoAms)
    let outAm := exitAmOut?.getD ctx.aliasMap
    match exitEnvOut? with
    | none => pure (restrictMoveEnv env0 headerEnv, false, gotosOut, gotoAmsOut, outAm)
    | some merged => pure (restrictMoveEnv env0 merged, true, gotosOut, gotoAmsOut, outAm)

  private partial def checkMoveStmt (ctx : MoveCheckCtx) (env : MoveEnv) (reach : Bool)
      (s : CppStmt) : Except String (MoveCheckCtx × MoveEnv × Bool) := do
    if !reach && !stmtHasAnyLabelCpp s then
      return (ctx, env, false)
    match s with
    | .empty | .usingStmt _ | .staticAssertStmt _ _ =>
      pure (ctx, env, reach)
    | .block ss =>
      checkMoveScopedStmt ctx env reach (.block ss)
    | .decl ty nm init =>
      checkQualTypeMoveRules ctx.sym s!"variable '{nm}'" ty
      if ty.isRValRef then
        checkClassCanMoveConstruct ctx.sym ty s!"rvalue-reference variable '{nm}'"
        let inner := ty.stripRef
        if let some cls := classNameOfQualType? ctx.sym inner then
          if inner.isConst && isMoveSensitiveClass ctx.sym cls then
            throw s!"variable '{nm}' cannot have type 'const {cls} &&' for move-only/RAII class"
      let (env1, am1) ← match init with
        | .zeroInit => pure (env, ctx.aliasMap)
        | .expr e => checkMoveExpr ctx env (!ty.isRef) e
        | .ctorArgs es =>
          let items := es.map fun e => (!(e matches .call _ _ _), e)
          checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            items ctx.aliasMap
          let mut cur := env
          let mut curAm := ctx.aliasMap
          for (cFlag, e) in items do
            let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur cFlag e
            cur := e'; curAm := am'
          let postCallAm :=
            if es matches [.call _ _ _] then curAm
            else updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none es
          pure (cur, postCallAm)
      let am' := match init with
        | .zeroInit => am1.eraseVar nm
        | .expr e =>
          updateAliasMapForExprInit ctx.sym ctx.localTys am1 ty nm e
            ctx.enclosingClass? ctx.thisIsConst
        | .ctorArgs es =>
          updateAliasMapForArgsInit ctx.sym ctx.localTys am1 ty nm es
            ctx.enclosingClass? ctx.thisIsConst
      let ctx1 := recordShadowCheck ctx env1 nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty, aliasMap := am' }
      pure (ctx', initLocalMoveEnv ctx.sym env1 nm ty, true)
    | .autoDecl ty nm e =>
      checkQualTypeMoveRules ctx.sym s!"variable '{nm}'" ty
      if ty.isRValRef then
        checkClassCanMoveConstruct ctx.sym ty s!"rvalue-reference variable '{nm}'"
        let inner := ty.stripRef
        if let some cls := classNameOfQualType? ctx.sym inner then
          if inner.isConst && isMoveSensitiveClass ctx.sym cls then
            throw s!"variable '{nm}' cannot have type 'const {cls} &&' for move-only/RAII class"
      let (env1, am1) ← checkMoveExpr ctx env (!ty.isRef) e
      let am' :=
        updateAliasMapForExprInit ctx.sym ctx.localTys am1 ty nm e
          ctx.enclosingClass? ctx.thisIsConst
      let ctx1 := recordShadowCheck ctx env1 nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty, aliasMap := am' }
      pure (ctx', initLocalMoveEnv ctx.sym env1 nm ty, true)
    | .ctorDecl ty nm args =>
      checkQualTypeMoveRules ctx.sym s!"variable '{nm}'" ty
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·)) ctx.aliasMap
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur true a
        cur := e'; curAm := am'
      let postCallAm :=
        updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none args
      let am' :=
        updateAliasMapForArgsInit ctx.sym ctx.localTys postCallAm ty nm args
          ctx.enclosingClass? ctx.thisIsConst
      let ctx1 := recordShadowCheck ctx cur nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty, aliasMap := am' }
      pure (ctx', initLocalMoveEnv ctx.sym cur nm ty, true)
    | .structBindDecl _ _ vars e =>
      let (env1, am1) ← checkMoveExpr ctx env true e
      let mut cur := env1
      let mut ctx' := { ctx with aliasMap := am1 }
      for v in vars do
        if !v.isDiscard then
          ctx' := recordShadowCheck ctx' cur v.name
          ctx' := { ctx' with aliasMap := ctx'.aliasMap.eraseVar v.name }
          cur := cur.insert v.name .live
      pure (ctx', cur, true)
    | .assign (.var nm) none rhs =>
      let isRef := (ctx.localTys.get? nm).any (·.isAnyRef)
      if isRef then
        checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          (.var nm) false rhs ctx.aliasMap
      let (env1, am1) ← checkMoveExpr ctx env true rhs
      if isRef then
        let am' := match ctx.localTys.get? nm with
          | some lty =>
            updateRefPointeeAliasMap ctx.localTys ctx.addrTakenLocals am1 lty nm rhs
          | none => am1
        let env2 := reviveMustTarget (env1.insert nm .live)
          (mustRefTargetWholeVar? am1 nm)
        pure ({ ctx with aliasMap := am' }, env2, true)
      else
        let am' := match ctx.localTys.get? nm with
          | some lty =>
            updateAliasMapForExprInit ctx.sym ctx.localTys am1 lty nm rhs
              ctx.enclosingClass? ctx.thisIsConst
          | none => am1.eraseVar nm
        pure ({ ctx with aliasMap := am' }, reviveKeyAndSubobjs env1 nm, true)
    | .assign (.var nm) (some op) rhs =>
      requireVarAndSubobjsLive env nm
      requireTargetsLive env (expandRefAliasWholeVars ctx.aliasMap nm)
      checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (.var nm) true rhs ctx.aliasMap
      let (env1, am1) ← checkMoveExpr ctx env false rhs
      let am' :=
        if op == .add || op == .sub then updatePtrOrSpanArithAliasMap ctx am1 nm op rhs
        else am1
      pure ({ ctx with aliasMap := am' }, env1, true)
    | .assign lv op? rhs =>
      checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        lv op?.isSome rhs ctx.aliasMap
      if op?.isSome then
        requireLValDerefTargetsLive ctx env lv
      else
        requireLValEnclosingLive ctx env lv
      let (env1, am1) ← checkMoveLValRead ctx env lv
      let isExactSelfMove : Bool :=
        op?.isNone && match rhs with
          | .stdMove sub0 =>
            let inner := peelStdMove sub0
            moveLValToExpr lv == inner ||
            match lv, inner with
            | .index a1 i1, .stdCall "__cpp_span_idx" _ [a2, i2] => a1 == a2 && i1 == i2
            | .index a1 i1, .stdCall "__cpp_span_at" _ [a2, i2] => a1 == a2 && i1 == i2
            | _, _ => false
          | _ => false
      let (env2, am2) ←
        checkMoveExpr { ctx with aliasMap := am1 } env1 (op?.isNone && !isExactSelfMove) rhs
      let ctx2 := { ctx with aliasMap := am2 }
      let env3 := if op?.isNone then reviveLValDerefTarget ctx2 env2 lv else env2
      let am' :=
        updateIndirectAliasMapForAssign ctx.sym ctx.enclosingClass? ctx.thisIsConst
          ctx.localTys ctx.addrTakenLocals am2 lv (if op?.isNone then some rhs else none)
      pure ({ ctx with aliasMap := am' }, env3, true)
    | .incDec lv isInc =>
      requireLValDerefTargetsLive ctx env lv
      let (env1, am1) ← checkMoveLValRead ctx env lv
      let am' := match lv with
        | .var nm =>
          let op := if isInc then BinOp.add else BinOp.sub
          updatePtrOrSpanArithAliasMap ctx am1 nm op (.intLit 1 .ll true)
        | _ =>
          updateIndirectAliasMapForAssign ctx.sym ctx.enclosingClass? ctx.thisIsConst
            ctx.localTys ctx.addrTakenLocals am1 lv none
      pure ({ ctx with aliasMap := am' }, env1, true)
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ =>
      let (env1, am1) ← checkMoveExpr ctx env false e
      pure ({ ctx with aliasMap := am1 }, env1, true)
    | .callStmt tgts [fn] _ args =>
      let flags :=
        callArgConsumeFlags ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys fn args
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (flags.zip args) ctx.aliasMap
      for a in args do
        checkCallCapExprAliases ctx env a
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for (a, cFlag) in args.zip flags do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur cFlag a
        cur := e'; curAm := am'
      let targetParams? := lookupCallTargetParams ctx.sym ctx.enclosingClass? ctx.thisIsConst
        ctx.localTys fn args
      match targetParams? with
      | some (skipFirst, params) =>
        let checkArgs := if skipFirst then args.drop 1 else args
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          params checkArgs
      | none =>
        if fn.startsWith fnCallSentinelPfx then
          throw "cannot resolve function-pointer call signature for move/copy safety check"
      let effParams? := targetParams?.map fun (skipFirst, ps) =>
        if skipFirst then { ty := QualType.plain .void } :: ps else ps
      let callExprRep := CppExpr.call [fn] false args
      let outAm :=
        if isFnRefBindSentinel fn then curAm
        else updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm effParams? args
      let mut ctx' := { ctx with aliasMap := outAm }
      for t in tgts do
        match t with
        | .discard => pure ()
        | .decl dty nm =>
          checkQualTypeMoveRules ctx.sym s!"variable '{nm}'" dty
          ctx' := recordShadowCheck ctx' cur nm
          let amDecl := updateAliasMapForExprInit ctx'.sym ctx'.localTys ctx'.aliasMap
            dty nm callExprRep
          ctx' := {
            ctx' with
            localTys := ctx'.localTys.insert nm dty
            aliasMap := amDecl
          }
          cur := initLocalMoveEnv ctx.sym cur nm dty
        | .lval (.var nm) =>
          if (ctx'.localTys.get? nm).any (·.isAnyRef) then
            let lhsKeys := collectRefLValAddrReadKeys ctx.aliasMap nm
            if !lhsKeys.isEmpty then
              for (a, cFlag) in args.zip flags do
                let consKeys := collectConsumedMoveKeysInExpr ctx.sym ctx.enclosingClass?
                  ctx.thisIsConst ctx.localTys cFlag a ctx.aliasMap
                for ck in consKeys do
                  if lhsKeys.any (fun rk => moveKeyConflict rk ck) then
                    throw (s!"cannot read and std::move '{prettyConflictKey ck}' in the same " ++
                      "call statement (evaluate read before move in a separate statement)")
            let amUpd := match ctx'.localTys.get? nm with
              | some lty =>
                updateRefPointeeAliasMap ctx'.localTys ctx'.addrTakenLocals ctx'.aliasMap
                  lty nm callExprRep
              | none => ctx'.aliasMap
            cur := reviveMustTarget (cur.insert nm .live)
              (mustRefTargetWholeVar? ctx'.aliasMap nm)
            ctx' := { ctx' with aliasMap := amUpd }
          else
            let amUpd := match ctx'.localTys.get? nm with
              | some lty =>
                updateAliasMapForExprInit ctx'.sym ctx'.localTys ctx'.aliasMap lty nm callExprRep
                  ctx'.enclosingClass? ctx'.thisIsConst
              | none => ctx'.aliasMap.eraseVar nm
            ctx' := { ctx' with aliasMap := amUpd }
            cur := reviveKeyAndSubobjs cur nm
        | .lval lv =>
          for (a, cFlag) in args.zip flags do
            let consKeys := collectConsumedMoveKeysInExpr ctx.sym ctx.enclosingClass?
              ctx.thisIsConst ctx.localTys cFlag a ctx.aliasMap
            let lhsKeys := collectLValAddrReadKeys ctx.localTys ctx.aliasMap lv
            for ck in consKeys do
              if lhsKeys.any (fun rk => moveKeyConflict rk ck) then
                throw (s!"cannot read and std::move '{prettyConflictKey ck}' in the same " ++
                  "call statement (evaluate read before move in a separate statement)")
          requireLValEnclosingLive ctx' cur lv
          let (cur2, amLv) ← checkMoveLValRead ctx' cur lv
          ctx' := { ctx' with aliasMap := amLv }
          cur := reviveLValDerefTarget ctx' cur2 lv
          let amUpd := updateIndirectAliasMapForAssign ctx'.sym ctx'.enclosingClass?
            ctx'.thisIsConst ctx'.localTys ctx'.addrTakenLocals ctx'.aliasMap lv (some callExprRep)
          ctx' := { ctx' with aliasMap := amUpd }
      pure (ctx', cur, true)
    | .callStmt _ _ _ args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·)) ctx.aliasMap
      for a in args do
        checkCallCapExprAliases ctx env a
      let mut cur := env
      let mut curAm := ctx.aliasMap
      for a in args do
        let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur false a
        cur := e'; curAm := am'
      let outAm := updateAliasMapForCallArgs ctx.localTys ctx.addrTakenLocals curAm none args
      pure ({ ctx with aliasMap := outAm }, cur, true)
    | .ifStmt cond thn els? =>
      let (envC, amC) ←
        if reach then checkMoveExpr ctx env false cond else pure (env, ctx.aliasMap)
      let ctxC := { ctx with aliasMap := amC }
      let (cT, envT, ftT) ← checkMoveScopedStmt ctxC envC reach thn
      let (cE, envE, ftE) ←
        match els? with
        | some els => checkMoveScopedStmt { cT with aliasMap := amC } envC reach els
        | none => pure ({ cT with aliasMap := amC }, envC, reach)
      let res :=
        match ftT, ftE with
        | true, true =>
          ({ cE with aliasMap := mergeMoveAliasMaps cT.aliasMap cE.aliasMap },
            mergeMoveEnvs envT envE, true)
        | true, false => ({ cE with aliasMap := cT.aliasMap }, envT, true)
        | false, true => (cE, envE, true)
        | false, false => ({ cE with aliasMap := amC }, envC, false)
      pure res
    | .whileStmt cond body =>
      let (envOut, ft, gotosOut, gotoAmsOut, amOut) ←
        checkMoveLoopFixpoint ctx env reach (some cond) none body false
      pure ({ ctx with outGotoEnvs := gotosOut, outGotoAliases := gotoAmsOut, aliasMap := amOut },
        envOut, ft)
    | .doWhileStmt body cond =>
      let (envOut, ft, gotosOut, gotoAmsOut, amOut) ←
        checkMoveLoopFixpoint ctx env reach (some cond) none body true
      pure ({ ctx with outGotoEnvs := gotosOut, outGotoAliases := gotoAmsOut, aliasMap := amOut },
        envOut, ft)
    | .forStmt init? cond? step? body =>
      let innerCtx0 : MoveCheckCtx := { ctx with scopeShadowed := {} }
      let (forCtx, envInit, ftI) ← match init? with
        | some (.block ss) => checkMoveStmtList innerCtx0 env reach ss
        | some i => checkMoveStmt innerCtx0 env reach i
        | none => pure (innerCtx0, env, reach)
      let (envLoopOut, ft, gotosOut, gotoAmsOut, amLoop) ←
        checkMoveLoopFixpoint forCtx envInit ftI cond? step? body false
      let lbls := collectLabelsInMoveStmt {} (.forStmt init? cond? step? body)
      let snap := forCtx.scopeShadowed
      let goto' := restoreShadowedGotoMap ctx.outGotoEnvs gotosOut lbls snap
      let gotoAm' := restoreShadowedGotoAliasMap ctx.aliasMap ctx.outGotoAliases gotoAmsOut lbls
        snap
      let am' := restoreShadowedAliasMap ctx.aliasMap amLoop snap
      let outEnv := restrictMoveEnv env envLoopOut snap
      pure ({ ctx with outGotoEnvs := goto', outGotoAliases := gotoAm', aliasMap := am' },
        outEnv, ft)
    | .switchStmt scrut arms =>
      let (envS, amS) ←
        if reach then checkMoveExpr ctx env false scrut else pure (env, ctx.aliasMap)
      let mut brkExits : List MoveEnv := []
      let mut brkAms : List MoveAliasMap := []
      let mut fallEnv? : Option MoveEnv := none
      let mut fallAm? : Option MoveAliasMap := none
      let mut outConts := ctx.contEnvs
      let mut outContAms := ctx.contAliases
      let mut outGotos := ctx.outGotoEnvs
      let mut outGotoAms := ctx.outGotoAliases
      for arm in arms do
        let hasDirect := reach && (!arm.vals.isEmpty || arm.hasDefault)
        let (armEnv, armAm, armReach) := match hasDirect, fallEnv?, fallAm? with
          | true, some fe, some fa => (mergeMoveEnvs envS fe, mergeMoveAliasMaps amS fa, true)
          | true, some fe, none => (mergeMoveEnvs envS fe, amS, true)
          | true, none, _ => (envS, amS, true)
          | false, some fe, some fa => (fe, fa, true)
          | false, some fe, none => (fe, amS, true)
          | false, none, _ => (envS, amS, false)
        let armCtx : MoveCheckCtx := {
          ctx with
          aliasMap := armAm, scopeShadowed := {}
          breakEnvs := [], breakAliases := []
          contEnvs := outConts, contAliases := outContAms
          outGotoEnvs := outGotos, outGotoAliases := outGotoAms
        }
        let (cA, envA, ftA) ← checkMoveStmtList armCtx armEnv armReach arm.body
        let armLbls := arm.body.foldl collectLabelsInMoveStmt {}
        let snap := cA.scopeShadowed
        outConts := restoreNewExitEnvs outConts.length cA.contEnvs snap
        outContAms := restoreNewExitAliases amS outContAms.length cA.contAliases snap
        outGotos := restoreShadowedGotoMap outGotos cA.outGotoEnvs armLbls snap
        outGotoAms := restoreShadowedGotoAliasMap amS outGotoAms cA.outGotoAliases armLbls snap
        brkExits := brkExits ++ (cA.breakEnvs.map fun e => restoreShadowedEnv e snap)
        brkAms := brkAms ++ (cA.breakAliases.map fun am => restoreShadowedAliasMap amS am snap)
        fallEnv? := if ftA then some (restrictMoveEnv envS envA snap) else none
        fallAm? := if ftA then some (restoreShadowedAliasMap amS cA.aliasMap snap) else none
      let exitEnvs : List MoveEnv :=
        (if reach && !(arms.any (·.hasDefault)) then [envS] else []) ++
        brkExits ++ fallEnv?.toList
      let exitAms : List MoveAliasMap :=
        (if reach && !(arms.any (·.hasDefault)) then [amS] else []) ++
        brkAms ++ fallAm?.toList
      let outCtx := {
        ctx with
        contEnvs := outConts, contAliases := outContAms
        outGotoEnvs := outGotos, outGotoAliases := outGotoAms
        aliasMap := mergeAliasList amS exitAms
      }
      match exitEnvs with
      | [] => pure (outCtx, envS, false)
      | h :: tl => pure (outCtx, restrictMoveEnv env (tl.foldl mergeMoveEnvs h), true)
    | .breakStmt =>
      pure ({
        ctx with
        breakEnvs := env :: ctx.breakEnvs
        breakAliases := ctx.aliasMap :: ctx.breakAliases
      }, env, false)
    | .continueStmt =>
      pure ({
        ctx with
        contEnvs := env :: ctx.contEnvs
        contAliases := ctx.aliasMap :: ctx.contAliases
      }, env, false)
    | .retStmt vals =>
      if vals.length > 1 then
        let retItems : List (Bool × CppExpr) := match ctx.retTy.ty with
          | .tuple ts => (vals.zip ts).map fun (v, t) => (!t.isRef, v)
          | _ => vals.map fun v => (!ctx.retTy.isRef, v)
        checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          retItems ctx.aliasMap
      let mut cur := env
      let mut curAm := ctx.aliasMap
      match ctx.retTy.ty with
      | .tuple ts =>
        for (v, t) in vals.zip ts do
          let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur (!t.isRef) v
          cur := e'; curAm := am'
      | _ =>
        let cFlag := !ctx.retTy.isRef
        for v in vals do
          let (e', am') ← checkMoveExpr { ctx with aliasMap := curAm } cur cFlag v
          cur := e'; curAm := am'
      pure ({ ctx with aliasMap := curAm }, cur, false)
    | .gotoStmt lbl =>
      pure ({
        ctx with
        outGotoEnvs := pushGotoLabelEnv ctx.outGotoEnvs lbl env
        outGotoAliases := pushGotoLabelAlias ctx.outGotoAliases lbl ctx.aliasMap
      }, env, false)
    | .labelStmt lbl inner =>
      let incoming : List MoveEnv :=
        (if reach then [env] else []) ++ (ctx.inLabelEnvs.get? lbl).toList
      let incomingAms : List MoveAliasMap :=
        (if reach then [ctx.aliasMap] else []) ++ (ctx.inLabelAliases.get? lbl).toList
      match incoming with
      | [] => checkMoveStmt ctx env false inner
      | h :: tl =>
        let lblEnv := restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
        let lblAm := match incomingAms with
          | [] => ctx.aliasMap
          | ah :: atl => atl.foldl mergeMoveAliasMaps ah
        checkMoveStmt { ctx with aliasMap := lblAm } lblEnv true inner
    | other =>
      throw s!"unexpected unlowered statement in checkMoveUseAfterMove: {repr other}"
end

private def runMoveStmtListFixpoint (mctx : MoveCheckCtx) (initEnv : MoveEnv)
    (body : List CppStmt) (maxGotoRounds? : Option Nat := none) : Except String Unit := do
  if !(body.any stmtHasAnyGotoInMove) then
    let _ ← checkMoveStmtList mctx initEnv true body
    return ()
  let nLbls := body.foldl (fun n s => n + countLabelsInMoveStmt s) 0
  let maxRounds := maxGotoRounds?.getD (nLbls * 8 + 16)
  let mut curLblEnvs : Std.HashMap String MoveEnv := {}
  let mut curLblAliases : Std.HashMap String MoveAliasMap := {}
  for _ in [:maxRounds] do
    let (cOut, _, _) ← checkMoveStmtList
      { mctx with
        inLabelEnvs := curLblEnvs, outGotoEnvs := {}
        inLabelAliases := curLblAliases, outGotoAliases := {} }
      initEnv true body
    let nextLblEnvs := collapseGotoLabelEnvs curLblEnvs cOut.outGotoEnvs
    let nextLblAliases := collapseGotoLabelAliases curLblAliases cOut.outGotoAliases
    if labelEnvMapEq curLblEnvs nextLblEnvs && labelAliasMapEq curLblAliases nextLblAliases then
      return ()
    curLblEnvs := nextLblEnvs
    curLblAliases := nextLblAliases
  throw "move analysis goto/label fixpoint did not converge"

private def seedThisMoveEnv (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (env : MoveEnv) (tys : Std.HashMap String QualType) :
    MoveEnv × Std.HashMap String QualType :=
  match enclosingClass? with
  | some cls =>
    let thisTy : QualType := { ty := .structTag [cls] false, isConst := thisIsConst }
    (initLocalMoveEnv sym env "__this__" thisTy, tys.insert "__this__" thisTy)
  | none => (env, tys)

/-- Run static linear use-after-move verification on a single body with `params`. -/
def checkMoveBody (sym : SymbolTable) (params : List ParamDecl) (body : List CppStmt)
    (enclosingClass? : Option String := none) (retTy : QualType := QualType.plain .void)
    (thisIsConst : Bool := false) (maxGotoRounds? : Option Nat := none) : Except String Unit := do
  let (initEnv0, initTys0) := seedThisMoveEnv sym enclosingClass? thisIsConst {} {}
  let mut initEnv := initEnv0
  let mut initTys := initTys0
  for p in params do
    if let some nm := p.name then
      initEnv := initLocalMoveEnv sym initEnv nm p.ty
      initTys := initTys.insert nm p.ty
  let addrTaken0 := collectBodyImplicitAddrTaken sym retTy.isAnyRef [] body true
  let addrTaken := if enclosingClass?.isSome then addrTaken0.insert "__this__" else addrTaken0
  runMoveStmtListFixpoint
    { sym, enclosingClass?, thisIsConst, retTy, localTys := initTys, addrTakenLocals := addrTaken }
    initEnv body maxGotoRounds?

/-- Run `checkMoveUseAfterMove` across every function, method, constructor, and destructor
in `unit`, rejecting use-after-move at compile time. -/
def checkMoveUseAfterMove (sym : SymbolTable) (unit : CppUnit) : Except String Unit := do
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      checkFnSigMoveRules sym fd.name fd.retTy fd.params false
      if let some body := fd.body then
        checkMoveBody sym fd.params body none fd.retTy false
    | .classDecl cd =>
      if !cd.isForwardDecl then
        for f in cd.fields do
          checkQualTypeMoveRules sym s!"field '{cd.name}::{f.name}'" f.ty
        let ci? := sym.classes.get? cd.name
        for m in cd.methods do
          checkFnSigMoveRules sym s!"{cd.name}::{m.name}" m.retTy m.params false
          if let some body := m.body then
            let enc? := if m.isStatic then none else some cd.name
            let thisC := !m.isStatic && m.isConst
            checkMoveBody sym m.params body enc? m.retTy thisC
        for c in cd.ctors do
          if !c.isDeleted then
            checkFnSigMoveRules sym s!"{cd.name}::{cd.name}" (QualType.plain .void) c.params
              (isMoveCtorSig sym cd.name c.params)
            if let some body := c.body then
              let (initEnv0, initTys0) := seedThisMoveEnv sym (some cd.name) false {} {}
              let mut env0 := initEnv0
              let mut tys0 := initTys0
              for p in c.params do
                if let some nm := p.name then
                  env0 := initLocalMoveEnv sym env0 nm p.ty
                  tys0 := tys0.insert nm p.ty
              let addrTaken :=
                (collectBodyImplicitAddrTaken sym false c.inits body true).insert "__this__"
              let mut mctx : MoveCheckCtx := {
                sym, enclosingClass? := some cd.name, thisIsConst := false
                retTy := QualType.plain .void, localTys := tys0, addrTakenLocals := addrTaken
              }
              -- Check member initializers in strict member declaration order (`ci.fields`)
              let orderedInits : List MemberInit := match ci? with
                | some ci =>
                  let byDecl := ci.fields.filterMap fun fi =>
                    c.inits.find? (·.fieldName == fi.name)
                  let extras := c.inits.filter fun mi =>
                    !(ci.fields.any (·.name == mi.fieldName))
                  byDecl ++ extras
                | none => c.inits
              for mi in orderedInits do
                let items := mi.args.map fun a => (!(a matches .call _ _ _), a)
                checkMoveSeqConflict mctx.sym mctx.enclosingClass? mctx.thisIsConst mctx.localTys
                  items mctx.aliasMap
                for (cFlag, a) in items do
                  let (e', am') ← checkMoveExpr mctx env0 cFlag a
                  env0 := e'
                  mctx := { mctx with aliasMap := am' }
              runMoveStmtListFixpoint mctx env0 body
        if let some dt := cd.dtor then
          if let some body := dt.body then
            checkMoveBody sym [] body (some cd.name) (QualType.plain .void) false
    | _ => pure ()

end LeanQbe.T.Frontend.C0.Cpp
