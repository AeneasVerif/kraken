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
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Alias-Aware Move Conflict & Pointer/Reference Alias Tracking (`MoveSemAlias`)

Factored out of `MoveSemCheck.lean` to keep every module compact:
* Unified `MoveConflictKey` (`P0-18`): canonicalizes `*p`, `p->f`, `p[0]`, `p[0].f`, `*(p + 0)`,
  `(p + 0)->f`, `*(0 + p)`, `*(p - 0)`, `p[i]`, `sp[i]`, `sp.at(i)` under `.derefElem`.
* `MoveAliasMap` (`P0-19`): tracks reference (`T &`), pointer (`T *`), `span<T>`, capturing-lambda,
  and `cpp0::function_ref` aliases across declarations, reassignments, calls, and control-flow
  merges using visited-set BFS expansion.
* Symmetric `checkMoveSeqConflict` (`P0-20`) and `checkMoveLValAssignConflict` (`P0-21`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Unified `MoveConflictKey`, Alias Tracking & Conflict Detection -/

inductive MoveConflictKey : Type
  | wholeVar (nm : String)
  | dotRoot (nm : String)
  | fieldPath (root : String) (flds : List String)
  | derefElem (root : String) (constOff? : Option Int) (flds : List String)
  deriving BEq, Hashable, Repr

structure MoveAliasMap where
  refAliases : Std.HashMap String (List MoveConflictKey) := {}
  ptrAliases : Std.HashMap String (List MoveConflictKey) := {}
  capAliases : Std.HashMap String (List MoveConflictKey) := {}
  mayAliasUnknown : Std.HashSet String := {}
  deriving Inhabited

private def segMatchesWild (a b : String) : Bool :=
  a == b ||
  (a.startsWith "[" && a.endsWith "]" && b.startsWith "[" && b.endsWith "]" &&
    (a == "[*]" || b == "[*]"))

private def fieldListIsPrefixOf : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => segMatchesWild a b && fieldListIsPrefixOf as bs

def dedupConflictKeys (ks : List MoveConflictKey) : List MoveConflictKey := Id.run do
  let mut seen : Std.HashSet MoveConflictKey := {}
  let mut out : Array MoveConflictKey := #[]
  for k in ks do
    if !seen.contains k then
      seen := seen.insert k
      out := out.push k
  return out.toList

def dedupStrings (xs : List String) : List String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for s in xs do
    if !seen.contains s then
      seen := seen.insert s
      out := out.push s
  return out.toList

def mergeKeyListsWithChanged (xs ys : List MoveConflictKey) :
    List MoveConflictKey × Bool := Id.run do
  if ys.isEmpty then return (xs, false)
  if xs.isEmpty && ys.length <= 1 then return (ys, true)
  if xs.length <= 8 && ys.length <= 8 && !xs.isEmpty then
    let allPresent := ys.all fun k =>
      xs.contains k ||
      match k with
      | .derefElem r (some _) fs => xs.contains (.derefElem r none fs)
      | _ => false
    if allPresent then return (xs, false)
  let mut seen : Std.HashSet MoveConflictKey := {}
  let mut arr : Array MoveConflictKey := #[]
  for k in xs do
    if !seen.contains k then
      seen := seen.insert k
      arr := arr.push k
  if !xs.isEmpty then
    let mut allPresent := true
    for k in ys do
      if !seen.contains k then
        match k with
        | .derefElem r (some _) fs =>
          if !seen.contains (.derefElem r none fs) then
            allPresent := false
            break
        | _ =>
          allPresent := false
          break
    if allPresent then return (xs, false)
  let mut derefOffs : Std.HashMap (String × List String) (Option Int) := {}
  let mut wholeVars : Std.HashSet String := {}
  for k in arr do
    match k with
    | .derefElem r off? fs =>
      match derefOffs.get? (r, fs) with
      | none => derefOffs := derefOffs.insert (r, fs) off?
      | some prev? =>
        if prev?.isSome && prev? != off? then
          derefOffs := derefOffs.insert (r, fs) none
    | .wholeVar r => wholeVars := wholeVars.insert r
    | _ => pure ()
  for k in ys do
    if seen.contains k then continue
    match k with
    | .derefElem r none fs =>
      let mut nextArr := Array.mkEmpty arr.size
      for x in arr do
        match x with
        | .derefElem r2 _ fs2 =>
          if r2 == r && fs2 == fs then seen := seen.erase x
          else nextArr := nextArr.push x
        | _ => nextArr := nextArr.push x
      arr := nextArr.push k
      seen := seen.insert k
      derefOffs := derefOffs.insert (r, fs) none
    | .derefElem r (some o2) fs =>
      if seen.contains (.derefElem r none fs) then continue
      let conflictsPrev :=
        (match derefOffs.get? (r, fs) with
         | some (some o1) => o1 != o2
         | some none => true
         | none => false) ||
        (fs.isEmpty && o2 != 0 && wholeVars.contains r)
      if conflictsPrev then
        let mut nextArr := Array.mkEmpty arr.size
        for x in arr do
          match x with
          | .derefElem r1 _ fs1 =>
            if r1 == r && fs1 == fs then seen := seen.erase x
            else nextArr := nextArr.push x
          | _ => nextArr := nextArr.push x
        let wide := MoveConflictKey.derefElem r none fs
        arr := nextArr.push wide
        seen := seen.insert wide
        derefOffs := derefOffs.insert (r, fs) none
      else
        seen := seen.insert k
        arr := arr.push k
        if !derefOffs.contains (r, fs) then
          derefOffs := derefOffs.insert (r, fs) (some o2)
    | .wholeVar r =>
      let hasNonZero :=
        (match derefOffs.get? (r, []) with
         | some (some o1) => o1 != 0
         | _ => false) ||
        arr.any fun
          | .derefElem r1 (some o1) [] => r1 == r && o1 != 0
          | _ => false
      if hasNonZero then
        let mut nextArr := Array.mkEmpty arr.size
        for x in arr do
          match x with
          | .derefElem r1 (some _) [] =>
            if r1 == r then seen := seen.erase x
            else nextArr := nextArr.push x
          | _ => nextArr := nextArr.push x
        let wide := MoveConflictKey.derefElem r none []
        if !seen.contains wide then
          seen := seen.insert wide
          nextArr := nextArr.push wide
        derefOffs := derefOffs.insert (r, []) none
        seen := seen.insert k
        arr := nextArr.push k
        wholeVars := wholeVars.insert r
      else
        seen := seen.insert k
        arr := arr.push k
        wholeVars := wholeVars.insert r
    | _ =>
      seen := seen.insert k
      arr := arr.push k
  return (arr.toList, true)

def mergeKeyLists (xs ys : List MoveConflictKey) : List MoveConflictKey :=
  (mergeKeyListsWithChanged xs ys).1

private def mergeAliasMapField (a b : Std.HashMap String (List MoveConflictKey)) :
    Std.HashMap String (List MoveConflictKey) := Id.run do
  if b.isEmpty then return a
  if a.isEmpty then return b
  let mut out := a
  for (k, vb) in b do
    match out.get? k with
    | some va =>
      let (merged, changed) := mergeKeyListsWithChanged va vb
      if changed then
        out := out.insert k merged
    | none => out := out.insert k vb
  return out

private def unionStrSet (a b : Std.HashSet String) : Std.HashSet String := Id.run do
  if b.isEmpty then return a
  if a.isEmpty then return b
  let mut out := a
  for s in b do out := out.insert s
  return out

private def strSetEq (a b : Std.HashSet String) : Bool := Id.run do
  if a.size != b.size then return false
  for s in a do
    if !b.contains s then return false
  return true

def mergeMoveAliasMaps (a b : MoveAliasMap) : MoveAliasMap := Id.run do
  let mut unk := unionStrSet a.mayAliasUnknown b.mayAliasUnknown
  if !a.ptrAliases.isEmpty || !b.ptrAliases.isEmpty then
    for (k, _) in a.ptrAliases do
      if !b.ptrAliases.contains k then unk := unk.insert k
    for (k, _) in b.ptrAliases do
      if !a.ptrAliases.contains k then unk := unk.insert k
  if !a.refAliases.isEmpty || !b.refAliases.isEmpty then
    for (k, _) in a.refAliases do
      if !b.refAliases.contains k then unk := unk.insert k
    for (k, _) in b.refAliases do
      if !a.refAliases.contains k then unk := unk.insert k
  return {
    refAliases := mergeAliasMapField a.refAliases b.refAliases
    ptrAliases := mergeAliasMapField a.ptrAliases b.ptrAliases
    capAliases := mergeAliasMapField a.capAliases b.capAliases
    mayAliasUnknown := unk
  }

def mergeOptMoveAliasMap : Option MoveAliasMap → Option MoveAliasMap → Option MoveAliasMap
  | none, b => b
  | a, none => a
  | some a, some b => some (mergeMoveAliasMaps a b)

private def keyListSetEq (va vb : List MoveConflictKey) : Bool := Id.run do
  if va == vb then return true
  if va.length <= 8 && vb.length <= 8 then
    return va.all (vb.contains ·) && vb.all (va.contains ·)
  let mut sa : Std.HashSet MoveConflictKey := {}
  for k in va do sa := sa.insert k
  let mut sb : Std.HashSet MoveConflictKey := {}
  for k in vb do
    if !sa.contains k then return false
    sb := sb.insert k
  for k in va do
    if !sb.contains k then return false
  return true

private def aliasMapFieldEq (a b : Std.HashMap String (List MoveConflictKey)) : Bool := Id.run do
  if a.size != b.size then return false
  for (k, va) in a do
    match b.get? k with
    | some vb =>
      if !keyListSetEq va vb then return false
    | none => return false
  return true

def moveAliasMapEq (a b : MoveAliasMap) : Bool :=
  aliasMapFieldEq a.refAliases b.refAliases &&
  aliasMapFieldEq a.ptrAliases b.ptrAliases &&
  aliasMapFieldEq a.capAliases b.capAliases &&
  strSetEq a.mayAliasUnknown b.mayAliasUnknown

def mergeOptMoveEnv : Option MoveEnv → Option MoveEnv → Option MoveEnv
  | none, b => b
  | a, none => a
  | some a, some b => some (mergeMoveEnvs a b)

private def eraseKeyAndSynthFields {α : Type} (m : Std.HashMap String α) (nm : String) :
    Std.HashMap String α := Id.run do
  if m.isEmpty then return m
  let pfx := s!"{nm}."
  let mut acc := m
  for (k, _) in m do
    if k == nm || k.startsWith pfx then acc := acc.erase k
  return acc

private def eraseSetAndSynthFields (s : Std.HashSet String) (nm : String) :
    Std.HashSet String := Id.run do
  if s.isEmpty then return s
  let pfx := s!"{nm}."
  let mut acc := s
  for k in s do
    if k == nm || k.startsWith pfx then acc := acc.erase k
  return acc

private def synthKeyMatchesRoot (root k : String) : Bool :=
  let pfx := s!"{root}."
  if k.startsWith pfx then true
  else
    let rParts := root.splitOn "."
    let kParts := k.splitOn "."
    kParts.length > rParts.length &&
    (List.zip rParts kParts).all (fun (a, b) => segMatchesWild a b)

def syntheticFieldKeysOf (am : MoveAliasMap) (root : String) : List String := Id.run do
  let mut out : Array String := #[]
  for (k, _) in am.ptrAliases do
    if synthKeyMatchesRoot root k then out := out.push k
  for (k, _) in am.capAliases do
    if synthKeyMatchesRoot root k then out := out.push k
  for k in am.mayAliasUnknown do
    if synthKeyMatchesRoot root k then out := out.push k
  return dedupStrings out.toList

def syntheticCapFieldKeysOf (am : MoveAliasMap) (root : String) : List String := Id.run do
  let mut out : Array String := #[]
  for (k, _) in am.capAliases do
    if synthKeyMatchesRoot root k then out := out.push k
  for k in am.mayAliasUnknown do
    if synthKeyMatchesRoot root k then out := out.push k
  return dedupStrings out.toList

def MoveAliasMap.eraseVar (am : MoveAliasMap) (nm : String) : MoveAliasMap := {
  refAliases := eraseKeyAndSynthFields am.refAliases nm
  ptrAliases := eraseKeyAndSynthFields am.ptrAliases nm
  capAliases := eraseKeyAndSynthFields am.capAliases nm
  mayAliasUnknown := eraseSetAndSynthFields am.mayAliasUnknown nm
}

def restoreShadowedAliasMap (outer cur : MoveAliasMap) (shadowed : MoveEnv) : MoveAliasMap :=
  Id.run do
    if shadowed.isEmpty then return cur
    let mut refA := cur.refAliases
    let mut ptrA := cur.ptrAliases
    let mut capA := cur.capAliases
    let mut unk := cur.mayAliasUnknown
    for (nm, _) in shadowed do
      refA := eraseKeyAndSynthFields refA nm
      ptrA := eraseKeyAndSynthFields ptrA nm
      capA := eraseKeyAndSynthFields capA nm
      unk := eraseSetAndSynthFields unk nm
      let pfx := s!"{nm}."
      for (k, v) in outer.refAliases do
        if k == nm || k.startsWith pfx then refA := refA.insert k v
      for (k, v) in outer.ptrAliases do
        if k == nm || k.startsWith pfx then ptrA := ptrA.insert k v
      for (k, v) in outer.capAliases do
        if k == nm || k.startsWith pfx then capA := capA.insert k v
      for k in outer.mayAliasUnknown do
        if k == nm || k.startsWith pfx then unk := unk.insert k
    return { refAliases := refA, ptrAliases := ptrA, capAliases := capA, mayAliasUnknown := unk }

def moveKeyConflict (k1 k2 : MoveConflictKey) : Bool :=
  match k1, k2 with
  | .dotRoot r1, .wholeVar r2 | .wholeVar r1, .dotRoot r2 => r1 == r2
  | .dotRoot _, _ | _, .dotRoot _ => false
  | .wholeVar r1, .wholeVar r2 => r1 == r2
  | .wholeVar r1, .fieldPath r2 _ | .fieldPath r1 _, .wholeVar r2 => r1 == r2
  | .wholeVar r1, .derefElem r2 _ _ | .derefElem r1 _ _, .wholeVar r2 => r1 == r2
  | .fieldPath r1 f1, .fieldPath r2 f2 =>
    r1 == r2 && (fieldListIsPrefixOf f1 f2 || fieldListIsPrefixOf f2 f1)
  | .derefElem r1 o1 f1, .derefElem r2 o2 f2 =>
    r1 == r2 &&
    (match o1, o2 with | some a, some b => a == b | _, _ => true) &&
    (fieldListIsPrefixOf f1 f2 || fieldListIsPrefixOf f2 f1)
  | _, _ => false

def prettyConflictKey : MoveConflictKey → String
  | .wholeVar nm | .dotRoot nm => if nm == "__this__" then "this" else nm
  | .fieldPath r fs =>
    let base := if r == "__this__" then "this->" else s!"{r}."
    s!"{base}{String.intercalate "." fs}"
  | .derefElem r off? fs =>
    let head := match off? with
      | some i => s!"{r}[{i}]"
      | none => s!"{r}[...]"
    if fs.isEmpty then head else s!"{head}.{String.intercalate "." fs}"

def constIntLitOf? : CppExpr → Option Int
  | .intLit v _ _ => some v
  | .unary .neg sub => (constIntLitOf? sub).map (- ·)
  | .unary .pos sub => constIntLitOf? sub
  | .cast _ sub | .staticCast _ sub => constIntLitOf? sub
  | _ => none

def addOptInt : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

def isPtrLikeVar (localTys : Std.HashMap String QualType) (nm : String) : Bool :=
  match localTys.get? nm with
  | some qt =>
    match qt.stripRef.ty with
    | .ptr _ | .array _ _ | .span _ => true
    | _ => false
  | none => false

def isPtrOrSpanLocal (localTys : Std.HashMap String QualType) (nm : String) : Bool :=
  match localTys.get? nm with
  | some qt => qt.stripRef.isPtr || (qt.stripRef.ty matches .span _)
  | none => false

def directFieldChainExpr? : CppExpr → Option (String × List String)
  | .var nm => some (nm, [])
  | .field b fld => (directFieldChainExpr? b).map fun (r, fs) => (r, fs ++ [fld])
  | _ => none

def directFieldChainLVal? : CppLVal → Option (String × List String)
  | .var nm => some (nm, [])
  | .dot b fld => (directFieldChainLVal? b).map fun (r, fs) => (r, fs ++ [fld])
  | _ => none

def synthFieldKey (root : String) (flds : List String) : String :=
  if flds.isEmpty then root else s!"{root}.{String.intercalate "." flds}"

def isSynthFieldKey (nm : String) : Bool :=
  (nm.splitOn ".").length > 1

def synthFieldRoot (nm : String) : String :=
  (nm.splitOn ".").headD nm

def fieldChainIsTrackedPtr (am : MoveAliasMap) (r : String) (fs : List String) : Bool :=
  let fk := synthFieldKey r fs
  am.ptrAliases.contains fk || am.mayAliasUnknown.contains fk ||
  am.mayAliasUnknown.contains s!"{r}.*" ||
  (am.refAliases.getD r []).any fun
    | .wholeVar r2 =>
      let fk2 := synthFieldKey r2 fs
      am.ptrAliases.contains fk2 || am.mayAliasUnknown.contains fk2 ||
      am.mayAliasUnknown.contains s!"{r2}.*"
    | .fieldPath r2 fs2 =>
      let fk2 := synthFieldKey r2 (fs2 ++ fs)
      am.ptrAliases.contains fk2 || am.mayAliasUnknown.contains fk2 ||
      am.mayAliasUnknown.contains s!"{r2}.*"
    | _ => false

private def fieldChainHasIndexedCap (am : MoveAliasMap) (r : String) (fs : List String) : Bool :=
  let fk := synthFieldKey r fs
  !am.ptrAliases.contains fk &&
  am.capAliases.toList.any fun (k, _) => synthKeyMatchesRoot s!"{fk}.[*]" k

def isInlineArrayBaseExpr (sym? : Option SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (am? : Option MoveAliasMap) (b : CppExpr) : Bool :=
  match b with
  | .var nm => (localTys.get? nm).any (fun qt => qt.stripRef.ty matches .array _ _)
  | _ =>
    match sym? with
    | some sym =>
      (inferMoveExprTyIn sym encl? thisIsConst localTys b).any
        (fun qt => qt.stripRef.ty matches .array _ _)
    | none =>
      match directFieldChainExpr? b, am? with
      | some (r, fs), some am =>
        !fs.isEmpty && (fieldChainHasIndexedCap am r fs || !fieldChainIsTrackedPtr am r fs)
      | _, _ => false

partial def directElemChainExpr? (sym? : Option SymbolTable := none)
    (encl? : Option String := none) (thisIsConst : Bool := false)
    (localTys : Std.HashMap String QualType := {}) (am? : Option MoveAliasMap := none) :
    CppExpr → Option (String × List String × Bool)
  | .var nm => some (nm, [], false)
  | .field b fld =>
    (directElemChainExpr? sym? encl? thisIsConst localTys am? b).map fun (r, fs, w) =>
      (r, fs ++ [fld], w)
  | .index b idxE =>
    if isInlineArrayBaseExpr sym? encl? thisIsConst localTys am? b then
      (directElemChainExpr? sym? encl? thisIsConst localTys am? b).map fun (r, fs, w) =>
        let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
        (r, fs ++ [seg], w || seg == "[*]")
    else none
  | _ => none

partial def directElemChainLVal? (sym? : Option SymbolTable := none)
    (encl? : Option String := none) (thisIsConst : Bool := false)
    (localTys : Std.HashMap String QualType := {}) (am? : Option MoveAliasMap := none) :
    CppLVal → Option (String × List String × Bool)
  | .var nm => some (nm, [], false)
  | .dot b fld =>
    (directElemChainLVal? sym? encl? thisIsConst localTys am? b).map fun (r, fs, w) =>
      (r, fs ++ [fld], w)
  | .index a idxE =>
    if isInlineArrayBaseExpr sym? encl? thisIsConst localTys am? a then
      (directElemChainExpr? sym? encl? thisIsConst localTys am? a).map fun (r, fs, w) =>
        let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
        (r, fs ++ [seg], w || seg == "[*]")
    else none
  | _ => none

def wildBracketVariant? (fk : String) : Option String :=
  let parts := fk.splitOn "."
  let mapped := parts.map fun s =>
    if s.startsWith "[" && s.endsWith "]" && s != "[*]" then "[*]" else s
  let w := String.intercalate "." mapped
  if w == fk then none else some w

private def wildMapLookup (m : Std.HashMap String (List MoveConflictKey)) (fk : String) :
    List MoveConflictKey :=
  let exact := m.getD fk []
  let wExact := match wildBracketVariant? fk with
    | some w => mergeKeyLists exact (m.getD w [])
    | none => exact
  if (fk.splitOn "[*]").length > 1 then
    m.toList.foldl (fun acc (k, ks) =>
      if wildBracketVariant? k == some fk then mergeKeyLists acc ks else acc) wExact
  else wExact

def ptrAliasesLookup (am : MoveAliasMap) (fk : String) : List MoveConflictKey :=
  wildMapLookup am.ptrAliases fk

def capAliasesLookup (am : MoveAliasMap) (fk : String) : List MoveConflictKey :=
  let base := wildMapLookup am.capAliases fk
  let parts := fk.splitOn "."
  let rec goPrefix (acc : List String) (ks : List MoveConflictKey) :
      List String → List MoveConflictKey
    | [] | [_] => ks
    | p :: rest =>
      let cur := acc ++ [p]
      let wk := s!"{String.intercalate "." cur}.*"
      goPrefix cur (mergeKeyLists ks (wildMapLookup am.capAliases wk)) rest
  goPrefix [] base parts

def hasTrackedPtrAlias (am : MoveAliasMap) (fk : String) : Bool :=
  am.ptrAliases.contains fk ||
  (wildBracketVariant? fk).any am.ptrAliases.contains ||
  ((fk.splitOn "[*]").length > 1 &&
    am.ptrAliases.toList.any fun (k, _) => wildBracketVariant? k == some fk)

def matchWildPrefixRel? (pfx fk : String) : Option (String × Bool) :=
  let pParts := pfx.splitOn "."
  let fParts := fk.splitOn "."
  if fParts.length > pParts.length &&
      (List.zip pParts fParts).all (fun (a, b) => segMatchesWild a b) then
    let rel := String.intercalate "." (fParts.drop pParts.length)
    let viaWild := fParts.take pParts.length != pParts
    some (rel, viaWild)
  else none

def sameWildKeyShape (a b : String) : Bool :=
  let ap := a.splitOn "."
  let bp := b.splitOn "."
  ap.length == bp.length && (List.zip ap bp).all (fun (x, y) => segMatchesWild x y)

def unknownWildPrefixMatch (am : MoveAliasMap) (fk : String) : Bool :=
  let parts := fk.splitOn "."
  let hasStarInSet (wk : String) : Bool :=
    am.mayAliasUnknown.contains wk ||
    (wildBracketVariant? wk).any am.mayAliasUnknown.contains ||
    ((wk.splitOn "[*]").length > 1 &&
      am.mayAliasUnknown.toList.any fun k => wildBracketVariant? k == some wk)
  let rec goPrefix (acc : List String) : List String → Bool
    | [] | [_] => false
    | p :: rest =>
      let cur := acc ++ [p]
      hasStarInSet s!"{String.intercalate "." cur}.*" || goPrefix cur rest
  goPrefix [] parts ||
  am.mayAliasUnknown.contains fk ||
  (wildBracketVariant? fk).any am.mayAliasUnknown.contains ||
  ((fk.splitOn "[*]").length > 1 &&
    am.mayAliasUnknown.toList.any fun k => wildBracketVariant? k == some fk)

/-- Canonicalize pointer-arithmetic / struct-field-pointer / `span::data()` roots into
`(varOrFieldKey, constOffset?)`. -/
partial def unwrapPtrArithRoot? (localTys : Std.HashMap String QualType := {}) :
    CppExpr → Option (String × Option Int)
  | .var nm => some (nm, some 0)
  | .field b fld =>
    (directFieldChainExpr? (.field b fld)).map fun (r, fs) => (synthFieldKey r fs, some 0)
  | .binary .add l r =>
    match constIntLitOf? r with
    | some off =>
      (unwrapPtrArithRoot? localTys l).map fun (nm, base) => (nm, addOptInt base (some off))
    | none =>
      match constIntLitOf? l with
      | some off =>
        (unwrapPtrArithRoot? localTys r).map fun (nm, base) => (nm, addOptInt base (some off))
      | none =>
        match unwrapPtrArithRoot? localTys l, unwrapPtrArithRoot? localTys r with
        | some (nmL, _), some (nmR, _) =>
          if isPtrLikeVar localTys nmL then some (nmL, none)
          else if isPtrLikeVar localTys nmR then some (nmR, none)
          else if isSynthFieldKey nmL then some (nmL, none)
          else if isSynthFieldKey nmR then some (nmR, none)
          else none
        | some (nmL, _), none =>
          if isPtrLikeVar localTys nmL || isSynthFieldKey nmL then some (nmL, none) else none
        | none, some (nmR, _) =>
          if isPtrLikeVar localTys nmR || isSynthFieldKey nmR then some (nmR, none) else none
        | none, none => none
  | .binary .sub l r =>
    (unwrapPtrArithRoot? localTys l).map fun (nm, base) =>
      (nm, addOptInt base ((constIntLitOf? r).map (- ·)))
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s => unwrapPtrArithRoot? localTys s
  | .stdCall "__cpp_span_data" _ [sp] => unwrapPtrArithRoot? localTys sp
  | _ => none

/-- Canonicalize `pbp->p` / `outerp->pb.p` chains into `(ptrRoot, ptrOff?, fieldPath)`. -/
partial def unwrapArrowFieldChain? (localTys : Std.HashMap String QualType := {}) :
    CppExpr → Option (String × Option Int × List String)
  | .arrow ptr fld =>
    (unwrapPtrArithRoot? localTys ptr).map fun (r, off?) => (r, off?, [fld])
  | .field b fld =>
    (unwrapArrowFieldChain? localTys b).map fun (r, off?, fs) => (r, off?, fs ++ [fld])
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s => unwrapArrowFieldChain? localTys s
  | _ => none

private def appendFieldPath (k : MoveConflictKey) (fs : List String) : MoveConflictKey × Bool :=
  if fs.isEmpty then (k, false)
  else match k with
    | .wholeVar r =>
      if fs.length > 8 then (.wholeVar r, true) else (.fieldPath r fs, false)
    | .fieldPath r fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 8 then (.wholeVar r, true) else (.fieldPath r comb, false)
    | .derefElem r off? fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 8 then (.derefElem r off? [], true) else (.derefElem r off? comb, false)
    | .dotRoot r => (.dotRoot r, false)

private def toDotRootKey : MoveConflictKey → MoveConflictKey
  | .wholeVar r => .dotRoot r
  | other => other

/-- Expand a `MoveConflictKey` transitively through `refAliases`, `ptrAliases`, and `capAliases`
using visited-set BFS that widens cyclic/deep roots soundly and reports `wasWidened = true`
whenever field paths or offsets were truncated/widened. -/
def expandConflictKeyWithWidened (am : MoveAliasMap) (k : MoveConflictKey) (fuel : Nat := 8)
    (includeCap : Bool := true) : List MoveConflictKey × Bool := Id.run do
  let step (cur : MoveConflictKey) : List MoveConflictKey × Bool :=
    match cur with
    | .wholeVar nm =>
      let synthCaps :=
        if includeCap then (syntheticCapFieldKeysOf am nm).flatMap (capAliasesLookup am) else []
      (am.refAliases.getD nm [] ++ am.ptrAliases.getD nm [] ++
        (if includeCap then am.capAliases.getD nm [] ++ synthCaps else []), false)
    | .dotRoot nm =>
      let base := synthFieldRoot nm
      let baseDot := if base != nm then [.dotRoot base] else []
      (baseDot ++ (am.refAliases.getD base []).map toDotRootKey, false)
    | .fieldPath r fs =>
      let pairs := (am.refAliases.getD r []).map (appendFieldPath · fs)
      let refKs := pairs.map Prod.fst
      let trunc := pairs.any Prod.snd
      if includeCap then
        let fk := synthFieldKey r fs
        (refKs ++ capAliasesLookup am fk ++
          (syntheticCapFieldKeysOf am fk).flatMap (capAliasesLookup am), trunc)
      else (refKs, trunc)
    | .derefElem r off? fs =>
      let refKs := (am.refAliases.getD r []).flatMap fun
        | .wholeVar r2 => [.derefElem r2 off? fs]
        | .fieldPath r2 fs2 => [.derefElem (synthFieldKey r2 fs2) off? fs]
        | .derefElem b2 o2 fs2 =>
          let seg := match o2 with | some i => s!"[{i}]" | none => "[*]"
          let fk := synthFieldKey b2 (seg :: fs2)
          let arrKs :=
            if hasTrackedPtrAlias am fk || am.mayAliasUnknown.contains fk ||
                unknownWildPrefixMatch am fk || am.refAliases.contains b2 ||
                am.capAliases.contains fk then
              [.derefElem fk off? fs]
            else []
          let ptrRefKs :=
            if o2 == some 0 || o2.isNone then
              (ptrAliasesLookup am b2).filterMap fun
                | .wholeVar r2 => some (.derefElem (synthFieldKey r2 fs2) off? fs)
                | .fieldPath r2 fs3 => some (.derefElem (synthFieldKey r2 (fs3 ++ fs2)) off? fs)
                | .derefElem b3 o3 fs3 =>
                  let seg3 := match o3 with | some i => s!"[{i}]" | none => "[*]"
                  let fk3 := synthFieldKey b3 (seg3 :: fs3 ++ fs2)
                  if hasTrackedPtrAlias am fk3 || am.mayAliasUnknown.contains fk3 ||
                      unknownWildPrefixMatch am fk3 || am.refAliases.contains b3 ||
                      am.capAliases.contains fk3 then
                    some (.derefElem fk3 off? fs)
                  else none
                | .dotRoot _ => none
            else []
          arrKs ++ ptrRefKs
        | .dotRoot _ => []
      let (fieldRefKs, fieldTrunc) := Id.run do
        let mkDerefOrWiden (base : String) (comb : List String) : MoveConflictKey × Bool :=
          if comb.length > 8 then (.wholeVar base, true)
          else (.derefElem (synthFieldKey base comb) off? fs, false)
        match r.splitOn "." with
        | base :: fld1 :: rest =>
          let pathFlds := fld1 :: rest
          let refs := am.refAliases.getD base []
          let mut out : List MoveConflictKey := []
          let mut trunc := false
          if pathFlds.length > 8 then
            if !refs.isEmpty then trunc := true
            for ak in refs do
              match ak with
              | .wholeVar base2 | .fieldPath base2 _ | .derefElem base2 _ _ =>
                out := out ++ [.wholeVar base2]
              | _ => pure ()
          else
            for ak in refs do
              match ak with
              | .wholeVar base2 =>
                out := out ++ [.derefElem (synthFieldKey base2 pathFlds) off? fs]
              | .fieldPath base2 fs2 =>
                let (k', tw) := mkDerefOrWiden base2 (fs2 ++ pathFlds)
                if tw then trunc := true
                out := out ++ [k']
              | .derefElem pBase pOff? pFs =>
                let seg := match pOff? with | some i => s!"[{i}]" | none => "[*]"
                let arrComb := seg :: pFs ++ pathFlds
                if arrComb.length > 8 then
                  trunc := true
                  out := out ++ [.wholeVar pBase]
                else
                  let arrFk := synthFieldKey pBase arrComb
                  if hasTrackedPtrAlias am arrFk || am.mayAliasUnknown.contains arrFk ||
                      unknownWildPrefixMatch am arrFk || am.refAliases.contains pBase ||
                      am.capAliases.contains arrFk then
                    out := out ++ [.derefElem arrFk off? fs]
                if pOff? == some 0 || pOff?.isNone then
                  for pk in ptrAliasesLookup am pBase do
                    match pk with
                    | .wholeVar b2 =>
                      let (k', tw) := mkDerefOrWiden b2 (pFs ++ pathFlds)
                      if tw then trunc := true
                      out := out ++ [k']
                    | .fieldPath b2 bfs =>
                      let (k', tw) := mkDerefOrWiden b2 (bfs ++ pFs ++ pathFlds)
                      if tw then trunc := true
                      out := out ++ [k']
                    | _ => pure ()
              | _ => pure ()
          return (out, trunc)
        | _ => return ([], false)
      let (ptrKs, ptrTrunc) := (ptrAliasesLookup am r).foldl (fun (acc, w) ak =>
        match ak with
        | .derefElem baseR baseOff? [] =>
          (acc ++ [.derefElem baseR (addOptInt baseOff? off?) fs], w)
        | .wholeVar baseR =>
          if off? == some 0 || off?.isNone then
            let (k', tw) := appendFieldPath (.wholeVar baseR) fs
            (acc ++ [k'], w || tw)
          else (acc ++ [.derefElem baseR off? fs], w)
        | _ =>
          if off? == some 0 || off?.isNone then
            let (k', tw) := appendFieldPath ak fs
            (acc ++ [k'], w || tw)
          else (acc, w)) ([], false)
      let capKs :=
        if includeCap then
          let seg := match off? with | some i => s!"[{i}]" | none => "[*]"
          let fk := synthFieldKey r (seg :: fs)
          capAliasesLookup am fk ++ (syntheticCapFieldKeysOf am fk).flatMap (capAliasesLookup am)
        else []
      (refKs ++ fieldRefKs ++ ptrKs ++ capKs, fieldTrunc || ptrTrunc)
  let mut widened := false
  let mut seenSet : Std.HashSet MoveConflictKey := ({} : Std.HashSet _).insert k
  let mut seenList : Array MoveConflictKey := #[k]
  let mut seenDeref : Std.HashMap (String × List String) (Option Int) :=
    match k with
    | .derefElem r off? fs => ({} : Std.HashMap _ _).insert (r, fs) off?
    | _ => {}
  let mut seenDerefRoots : Std.HashMap String Nat :=
    match k with
    | .derefElem r _ _ => ({} : Std.HashMap _ _).insert r 1
    | _ => {}
  let mut widenedDerefRoots : Std.HashSet String := {}
  let mut seenFieldRoots : Std.HashMap String Nat :=
    match k with
    | .fieldPath r _ => ({} : Std.HashMap _ _).insert r 1
    | _ => {}
  let mut widenedFieldRoots : Std.HashSet String := {}
  let mut frontier : List MoveConflictKey := [k]
  for _ in [:fuel] do
    if frontier.isEmpty then break
    let mut nextF : List MoveConflictKey := []
    for cur in frontier do
      let (nexts, stepTrunc) := step cur
      if stepTrunc then
        widened := true
      for nxt in nexts do
        match nxt with
        | .derefElem r off? fs =>
          if widenedDerefRoots.contains r then
            widened := true
            continue
          match seenDeref.get? (r, fs) with
          | none =>
            let cnt := seenDerefRoots.getD r 0
            let isNonLeaf := am.ptrAliases.contains r || am.refAliases.contains r
            if (cnt >= 2 && isNonLeaf) || fs.length > 6 then
              widened := true
              widenedDerefRoots := widenedDerefRoots.insert r
              let wide :=
                if isNonLeaf then MoveConflictKey.derefElem r none []
                else MoveConflictKey.derefElem r off? []
              seenDeref := seenDeref.insert (r, []) (if isNonLeaf then none else off?)
              if !seenSet.contains wide then
                seenSet := seenSet.insert wide
                seenList := seenList.push wide
                nextF := wide :: nextF
            else
              seenDerefRoots := seenDerefRoots.insert r (cnt + 1)
              seenDeref := seenDeref.insert (r, fs) off?
              if !seenSet.contains nxt then
                seenSet := seenSet.insert nxt
                seenList := seenList.push nxt
                nextF := nxt :: nextF
          | some prevOff? =>
            if prevOff? != off? && prevOff?.isSome then
              seenDeref := seenDeref.insert (r, fs) none
              let wide := MoveConflictKey.derefElem r none fs
              if !seenSet.contains wide then
                seenSet := seenSet.insert wide
                seenList := seenList.push wide
                nextF := wide :: nextF
        | .fieldPath r fs =>
          if widenedFieldRoots.contains r then
            widened := true
            continue
          if !seenSet.contains nxt then
            let cnt := seenFieldRoots.getD r 0
            let isNonLeaf := am.refAliases.contains r || (includeCap && am.capAliases.contains r)
            if (cnt >= 2 && isNonLeaf) || fs.length > 8 then
              widened := true
              widenedFieldRoots := widenedFieldRoots.insert r
              let wide := MoveConflictKey.wholeVar r
              if !seenSet.contains wide then
                seenSet := seenSet.insert wide
                seenList := seenList.push wide
                nextF := wide :: nextF
            else
              seenFieldRoots := seenFieldRoots.insert r (cnt + 1)
              seenSet := seenSet.insert nxt
              seenList := seenList.push nxt
              nextF := nxt :: nextF
        | _ =>
          if !seenSet.contains nxt then
            seenSet := seenSet.insert nxt
            seenList := seenList.push nxt
            nextF := nxt :: nextF
    frontier := nextF
  if !frontier.isEmpty then
    widened := true
  return (seenList.toList, widened)

def expandConflictKey (am : MoveAliasMap) (k : MoveConflictKey) (fuel : Nat := 8)
    (includeCap : Bool := true) : List MoveConflictKey :=
  (expandConflictKeyWithWidened am k fuel includeCap).1

def expandDerefBaseChainsWithWidened (am : MoveAliasMap) (root : String) (off? : Option Int)
    (localTys : Std.HashMap String QualType := {}) : List (String × List String) × Bool :=
  let (expanded, widened) :=
    expandConflictKeyWithWidened am (.derefElem root off? []) (includeCap := false)
  let chains := expanded.filterMap fun
    | .wholeVar b => some (b, [])
    | .fieldPath b fs => some (b, fs)
    | .derefElem r idx? fs =>
      if (localTys.get? r).any (fun qt => qt.stripRef.ty matches .array _ _) then
        let seg := match idx? with | some i => s!"[{i}]" | none => "[*]"
        some (synthFieldKey r (seg :: fs), [])
      else none
    | _ => none
  (chains, widened)

def expandDerefBaseChains (am : MoveAliasMap) (root : String) (off? : Option Int)
    (localTys : Std.HashMap String QualType := {}) : List (String × List String) :=
  (expandDerefBaseChainsWithWidened am root off? localTys).1

def expandArrowFieldDerefKeys (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (ptr : CppExpr) (tailFlds : List String) : Option (List MoveConflictKey) :=
  (unwrapArrowFieldChain? localTys ptr).map fun (baseR, baseOff?, midFlds) =>
    let (bases, widened) := expandDerefBaseChainsWithWidened am baseR baseOff? localTys
    dedupConflictKeys (bases.flatMap fun (b, bfs) =>
      let exact := expandConflictKey am
        (.derefElem (synthFieldKey b (bfs ++ midFlds)) (some 0) tailFlds)
        (includeCap := false)
      if widened then .wholeVar b :: exact else exact)

/-- Shared helper for resolving reference-alias targets when checking whether a dereference root
is explicitly or potentially unknown. -/
private def refTargetDerefUnknownAux (am : MoveAliasMap) (extraFlds : List String)
    (recFn : String → Bool) : MoveConflictKey → Bool
  | .wholeVar r2 => recFn (synthFieldKey r2 extraFlds)
  | .fieldPath r2 fs2 => recFn (synthFieldKey r2 (fs2 ++ extraFlds))
  | .derefElem b2 o2 fs2 =>
    let seg := match o2 with | some i => s!"[{i}]" | none => "[*]"
    let fk := synthFieldKey b2 (seg :: fs2 ++ extraFlds)
    if hasTrackedPtrAlias am fk || am.mayAliasUnknown.contains fk ||
        unknownWildPrefixMatch am fk || am.refAliases.contains b2 ||
        am.capAliases.contains fk then
      recFn fk
    else if (o2 == some 0 || o2.isNone) && hasTrackedPtrAlias am b2 then
      (ptrAliasesLookup am b2).any fun
        | .wholeVar r2 => recFn (synthFieldKey r2 (fs2 ++ extraFlds))
        | .fieldPath r2 fs3 => recFn (synthFieldKey r2 (fs3 ++ fs2 ++ extraFlds))
        | _ => true
    else true
  | .dotRoot _ => true

/-- True iff `root` (a pointer variable or synthetic `pb.p` / `r.p` field key) was explicitly
marked unknown in `am.mayAliasUnknown` (or its owning struct was mutated via `"base.*"`). -/
partial def derefRootExplicitlyUnknown (am : MoveAliasMap) (root : String)
    (fuel : Nat := 8) : Bool :=
  if fuel == 0 then true
  else if am.mayAliasUnknown.contains root || am.mayAliasUnknown.contains s!"{root}.*" ||
      unknownWildPrefixMatch am root then true
  else if hasTrackedPtrAlias am root then false
  else if am.refAliases.contains root then
    (am.refAliases.getD root []).any
      (refTargetDerefUnknownAux am [] (derefRootExplicitlyUnknown am · (fuel - 1)))
  else match root.splitOn "." with
    | base :: fld1 :: rest =>
      let pathFlds := fld1 :: rest
      if am.mayAliasUnknown.contains base then true
      else if am.refAliases.contains base then
        (am.refAliases.getD base []).any
          (refTargetDerefUnknownAux am pathFlds (derefRootExplicitlyUnknown am · (fuel - 1)))
      else false
    | _ => false

/-- True iff `root` may alias an unknown address-taken local when consuming `std::move(*root)`. -/
partial def derefRootMayBeUnknown (env : MoveEnv) (am : MoveAliasMap) (root : String)
    (fuel : Nat := 8) : Bool :=
  if fuel == 0 then true
  else if env.contains (s!"{root}[*]") then false
  else if am.mayAliasUnknown.contains root || unknownWildPrefixMatch am root then true
  else if hasTrackedPtrAlias am root then false
  else if am.refAliases.contains root then
    let tgts := am.refAliases.getD root []
    tgts.isEmpty ||
      tgts.any (refTargetDerefUnknownAux am [] (derefRootMayBeUnknown env am · (fuel - 1)))
  else match root.splitOn "." with
    | base :: fld1 :: rest =>
      let pathFlds := fld1 :: rest
      if am.mayAliasUnknown.contains base then true
      else if am.refAliases.contains base then
        let tgts := am.refAliases.getD base []
        tgts.isEmpty ||
          tgts.any
            (refTargetDerefUnknownAux am pathFlds (derefRootMayBeUnknown env am · (fuel - 1)))
      else true
    | _ => true

partial def exprAccessKey? (localTys : Std.HashMap String QualType := {})
    (e : CppExpr) (am? : Option MoveAliasMap := none)
    (sym? : Option SymbolTable := none) (encl? : Option String := none)
    (thisIsConst : Bool := false) : Option MoveConflictKey :=
  let appendIndexSeg (base : CppExpr) (idxE : CppExpr) : Option MoveConflictKey :=
    let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
    match exprAccessKey? localTys base am? sym? encl? thisIsConst with
    | some (.fieldPath r fs) => some (.fieldPath r (fs ++ [seg]))
    | some (.derefElem r off? fs) => some (.derefElem r off? (fs ++ [seg]))
    | some (.wholeVar r) => some (.derefElem r (constIntLitOf? idxE) [])
    | _ => none
  match e with
  | .var nm => some (.wholeVar nm)
  | .thisExpr => some (.wholeVar "__this__")
  | .unary .deref sub =>
    (unwrapPtrArithRoot? localTys sub).map fun (nm, off?) => .derefElem nm off? []
  | .arrow .thisExpr fld => some (.fieldPath "__this__" [fld])
  | .arrow ptr fld =>
    (unwrapPtrArithRoot? localTys ptr).map fun (nm, off?) => .derefElem nm off? [fld]
  | .index base idxE =>
    let isInlineSub := !(base matches .var _) &&
      isInlineArrayBaseExpr sym? encl? thisIsConst localTys am? base
    if isInlineSub then
      appendIndexSeg base idxE
    else match base with
      | .field b fld =>
        match directFieldChainExpr? (.field b fld), am? with
        | some (r, fs), some am =>
          if fieldChainIsTrackedPtr am r fs then
            some (.derefElem (synthFieldKey r fs) (constIntLitOf? idxE) [])
          else exprAccessKey? localTys (.field b fld) am? sym? encl? thisIsConst
        | _, _ => exprAccessKey? localTys (.field b fld) am? sym? encl? thisIsConst
      | .arrow p fld => exprAccessKey? localTys (.arrow p fld) am? sym? encl? thisIsConst
      | arr =>
        (unwrapPtrArithRoot? localTys arr).map fun (nm, baseOff?) =>
          .derefElem nm (addOptInt baseOff? (constIntLitOf? idxE)) []
  | .stdCall "__cpp_span_idx" _ [sp, idxE] | .stdCall "__cpp_span_at" _ [sp, idxE] =>
    (unwrapPtrArithRoot? localTys sp).map fun (nm, baseOff?) =>
      .derefElem nm (addOptInt baseOff? (constIntLitOf? idxE)) []
  | .field b fld =>
    match exprAccessKey? localTys b am? sym? encl? thisIsConst with
    | some (.wholeVar r) => some (.fieldPath r [fld])
    | some (.fieldPath r fs) => some (.fieldPath r (fs ++ [fld]))
    | some (.derefElem r off? fs) => some (.derefElem r off? (fs ++ [fld]))
    | _ => none
  | _ => none

mutual
  private partial def collectPtrArithOffKeys (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (sym? : Option SymbolTable := none)
      (encl? : Option String := none) (thisIsConst : Bool := false) :
      CppExpr → List MoveConflictKey
    | .var _ => []
    | .binary .add l r =>
      match constIntLitOf? r with
      | some _ => collectPtrArithOffKeys localTys am sym? encl? thisIsConst l
      | none =>
        match constIntLitOf? l with
        | some _ => collectPtrArithOffKeys localTys am sym? encl? thisIsConst r
        | none =>
          match unwrapPtrArithRoot? localTys l, unwrapPtrArithRoot? localTys r with
          | some (nmL, _), _ =>
            if isPtrLikeVar localTys nmL then
              collectPtrArithOffKeys localTys am sym? encl? thisIsConst l ++
                collectReadKeysInExpr localTys am r sym? encl? thisIsConst
            else
              collectReadKeysInExpr localTys am l sym? encl? thisIsConst ++
                collectPtrArithOffKeys localTys am sym? encl? thisIsConst r
          | none, _ =>
            collectReadKeysInExpr localTys am l sym? encl? thisIsConst ++
              collectPtrArithOffKeys localTys am sym? encl? thisIsConst r
    | .binary .sub l r =>
      collectPtrArithOffKeys localTys am sym? encl? thisIsConst l ++
        collectReadKeysInExpr localTys am r sym? encl? thisIsConst
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s =>
      collectPtrArithOffKeys localTys am sym? encl? thisIsConst s
    | .stdCall "__cpp_span_data" _ [sp] =>
      collectPtrArithOffKeys localTys am sym? encl? thisIsConst sp
    | _ => []

  partial def collectReadKeysInExpr (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (e : CppExpr) (sym? : Option SymbolTable := none)
      (encl? : Option String := none) (thisIsConst : Bool := false) : List MoveConflictKey :=
    let go (x : CppExpr) := collectReadKeysInExpr localTys am x sym? encl? thisIsConst
    let goOff (x : CppExpr) := collectPtrArithOffKeys localTys am sym? encl? thisIsConst x
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
    | .qualVar _ _ | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => []
    | .var nm => expandConflictKey am (.wholeVar nm)
    | .thisExpr => [.wholeVar "__this__"]
    | .unary .deref sub =>
      match unwrapPtrArithRoot? localTys sub with
      | some (nm, off?) =>
        expandConflictKey am (.derefElem nm off? []) ++
          expandConflictKey am (.dotRoot nm) ++ goOff sub
      | none =>
        match expandArrowFieldDerefKeys localTys am sub [] with
        | some ks => ks ++ go sub
        | none => go sub
    | .unary _ s | .cast _ s | .staticCast _ s | .reinterpretCast _ s
    | .stdMove s | .optSome _ s | .expErr _ _ s => go s
    | .expOk _ _ (some s) => go s
    | .expOk _ _ none | .optNone _ => []
    | .arrow .thisExpr fld => [.fieldPath "__this__" [fld]]
    | .arrow ptr fld =>
      match unwrapPtrArithRoot? localTys ptr with
      | some (nm, off?) =>
        expandConflictKey am (.derefElem nm off? [fld]) ++
          expandConflictKey am (.dotRoot nm) ++ goOff ptr
      | none =>
        match expandArrowFieldDerefKeys localTys am ptr [fld] with
        | some ks => ks ++ go ptr
        | none => go ptr
    | .field b fld =>
      match exprAccessKey? localTys (.field b fld) (some am) sym? encl? thisIsConst with
      | some k =>
        let extra := match b with
          | .index a idxE =>
            let baseKs := match unwrapPtrArithRoot? localTys a with
              | some (nm, _) => expandConflictKey am (.dotRoot nm)
              | none => []
            baseKs ++ goOff a ++ go idxE
          | .stdCall "__cpp_span_idx" _ [sp, idxE]
          | .stdCall "__cpp_span_at" _ [sp, idxE] =>
            let baseKs := match unwrapPtrArithRoot? localTys sp with
              | some (nm, _) => expandConflictKey am (.dotRoot nm)
              | none => []
            baseKs ++ go idxE
          | .unary .deref sub | .arrow sub _ =>
            let baseKs := match unwrapPtrArithRoot? localTys sub with
              | some (nm, _) => expandConflictKey am (.dotRoot nm)
              | none => []
            baseKs ++ goOff sub
          | _ => []
        expandConflictKey am k ++ extra
      | none => go b
    | .index a i =>
      if !(a matches .var _) &&
          isInlineArrayBaseExpr sym? encl? thisIsConst localTys (some am) a then
        match exprAccessKey? localTys (.index a i) (some am) sym? encl? thisIsConst with
        | some k => expandConflictKey am k ++ go i
        | none => go a ++ go i
      else match unwrapPtrArithRoot? localTys a with
      | some (nm, baseOff?) =>
        let k := MoveConflictKey.derefElem nm (addOptInt baseOff? (constIntLitOf? i)) []
        expandConflictKey am k ++ expandConflictKey am (.dotRoot nm) ++ goOff a ++ go i
      | none => go a ++ go i
    | .stdCall "__cpp_span_idx" _ [sp, i] | .stdCall "__cpp_span_at" _ [sp, i] =>
      match unwrapPtrArithRoot? localTys sp with
      | some (nm, baseOff?) =>
        let k := MoveConflictKey.derefElem nm (addOptInt baseOff? (constIntLitOf? i)) []
        expandConflictKey am k ++ expandConflictKey am (.dotRoot nm) ++ go i
      | none => go sp ++ go i
    | .binary _ l r | .spanMake _ l r => go l ++ go r
    | .ternary c t f => go c ++ go t ++ go f
    | .call _ _ as | .stdCall _ _ as | .ctorCall _ as | .tupleLit as => as.flatMap go
    | .callExpr c as | .methodCall c _ as => go c ++ as.flatMap go
    | .arrowMethodCall ptr _ as =>
      let recvKs := match unwrapPtrArithRoot? localTys ptr with
        | some (nm, off?) =>
          expandConflictKey am (.derefElem nm off? []) ++
            expandConflictKey am (.dotRoot nm) ++ goOff ptr
        | none =>
          match expandArrowFieldDerefKeys localTys am ptr [] with
          | some ks => ks ++ go ptr
          | none => go ptr
      recvKs ++ as.flatMap go
    | _ => []
end

/-- Extract the consumed target key(s) of a `std::move(inner)` operand without falsely marking
index subexpressions (e.g. `__k` in `other.m_data[__k]`) as consumed. -/
private partial def collectConsumedTargetKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (e : CppExpr) (sym? : Option SymbolTable := none)
    (encl? : Option String := none) (thisIsConst : Bool := false) : List MoveConflictKey :=
  match exprAccessKey? localTys e (some am) sym? encl? thisIsConst with
  | some k => expandConflictKey am k (includeCap := false)
  | none =>
    match e with
    | .index arr _ => collectConsumedTargetKeys localTys am arr sym? encl? thisIsConst
    | .stdCall "__cpp_span_idx" _ [sp, _] | .stdCall "__cpp_span_at" _ [sp, _] =>
      collectConsumedTargetKeys localTys am sp sym? encl? thisIsConst
    | .field b fld =>
      match expandArrowFieldDerefKeys localTys am b [fld] with
      | some ks =>
        if !ks.isEmpty then ks else collectConsumedTargetKeys localTys am b sym? encl? thisIsConst
      | none => collectConsumedTargetKeys localTys am b sym? encl? thisIsConst
    | .arrow p fld =>
      match expandArrowFieldDerefKeys localTys am p [fld] with
      | some ks =>
        if !ks.isEmpty then ks else collectConsumedTargetKeys localTys am p sym? encl? thisIsConst
      | none => collectConsumedTargetKeys localTys am p sym? encl? thisIsConst
    | .unary .deref sub =>
      match expandArrowFieldDerefKeys localTys am sub [] with
      | some ks =>
        if !ks.isEmpty then ks
        else collectConsumedTargetKeys localTys am sub sym? encl? thisIsConst
      | none => collectConsumedTargetKeys localTys am sub sym? encl? thisIsConst
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      collectConsumedTargetKeys localTys am s sym? encl? thisIsConst
    | .binary .add l r =>
      collectConsumedTargetKeys localTys am l sym? encl? thisIsConst ++
        collectConsumedTargetKeys localTys am r sym? encl? thisIsConst
    | .binary .sub l _ => collectConsumedTargetKeys localTys am l sym? encl? thisIsConst
    | other => collectReadKeysInExpr localTys am other sym? encl? thisIsConst

partial def collectLValReadKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lv : CppLVal) (sym? : Option SymbolTable := none)
    (encl? : Option String := none) (thisIsConst : Bool := false) : List MoveConflictKey :=
  collectReadKeysInExpr localTys am (moveLValToExpr lv) sym? encl? thisIsConst

def collectRefLValAddrReadKeys (am : MoveAliasMap) (nm : String) :
    List MoveConflictKey :=
  (am.refAliases.getD nm []).flatMap fun
    | .derefElem base _ _ | .fieldPath base _ => expandConflictKey am (.dotRoot base)
    | _ => []

partial def collectLValAddrReadKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lv : CppLVal) (sym? : Option SymbolTable := none)
    (encl? : Option String := none) (thisIsConst : Bool := false) : List MoveConflictKey :=
  let goRead (x : CppExpr) := collectReadKeysInExpr localTys am x sym? encl? thisIsConst
  let goOff (x : CppExpr) := collectPtrArithOffKeys localTys am sym? encl? thisIsConst x
  match lv with
  | .var nm => collectRefLValAddrReadKeys am nm
  | .dot (.var nm) _ => expandConflictKey am (.dotRoot nm)
  | .dot (.deref p) _ =>
    match unwrapPtrArithRoot? localTys p with
    | some (nm, off?) =>
      let targetRoots := (expandConflictKey am (.derefElem nm off? [])).map toDotRootKey
      targetRoots ++ expandConflictKey am (.dotRoot nm) ++ goOff p
    | none => goRead p
  | .dot b _ => collectLValAddrReadKeys localTys am b sym? encl? thisIsConst
  | .deref p =>
    match unwrapPtrArithRoot? localTys p with
    | some (nm, _) => expandConflictKey am (.dotRoot nm) ++ goOff p
    | none => goRead p
  | .arrow .thisExpr _ => []
  | .arrow p fld =>
    match unwrapPtrArithRoot? localTys p with
    | some (nm, off?) =>
      expandConflictKey am (.derefElem nm off? [fld]) ++
        expandConflictKey am (.dotRoot nm) ++ goOff p
    | none => goRead p
  | .exprDot p _ => goRead p
  | .index a i =>
    let baseKs := match unwrapPtrArithRoot? localTys a with
      | some (nm, _) => expandConflictKey am (.dotRoot nm) ++ goOff a
      | none => goRead a
    baseKs ++ goRead i

partial def collectConsumedMoveKeysInExpr (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (consume : Bool)
    (e : CppExpr) (am : MoveAliasMap := {}) : List MoveConflictKey :=
  let go (c : Bool) (x : CppExpr) :=
    collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys c x am
  match e with
  | .stdMove sub0 =>
    let inner := peelStdMove sub0
    let own :=
      if consume then
        collectConsumedTargetKeys localTys am inner (some sym) enclosingClass? thisIsConst
      else []
    own ++ go false inner
  | .call [fn] _ [arg] =>
    if (isMoveCtorHelper? sym fn).isSome then
      match arg with
      | .stdMove sub0 => go true (.stdMove sub0)
      | prval => go true prval
    else
      let flags := callArgConsumeFlags sym enclosingClass? thisIsConst localTys fn [arg]
      go (flags.headD false) arg
  | .call [fn] _ args =>
    let flags := callArgConsumeFlags sym enclosingClass? thisIsConst localTys fn args
    (args.zip flags).flatMap fun (a, cFlag) => go cFlag a
  | .call _ _ as | .stdCall _ _ as => as.flatMap (go false)
  | .ctorCall _ as | .tupleLit as => as.flatMap (go true)
  | .callExpr c as => go false c ++ as.flatMap (go true)
  | .methodCall o m as =>
    let flags := methodArgConsumeFlags sym m as.length
    go false o ++ (as.zip flags).flatMap fun (a, cFlag) => go cFlag a
  | .arrowMethodCall p m as =>
    let flags := methodArgConsumeFlags sym m as.length
    go false p ++ (as.zip flags).flatMap fun (a, cFlag) => go cFlag a
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .unary _ s | .field s _ | .arrow s _ =>
    go false s
  | .optSome _ s | .expErr _ _ s => go true s
  | .expOk _ _ (some s) => go true s
  | .binary _ l r | .index l r | .spanMake _ l r => go false l ++ go false r
  | .ternary c t f => go false c ++ go consume t ++ go consume f
  | _ => []

def checkMoveSeqConflict (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (items : List (Bool × CppExpr)) (am : MoveAliasMap := {}) : Except String Unit := do
  let mut prevReads : List MoveConflictKey := []
  let mut prevCons : List MoveConflictKey := []
  for (cFlag, expr) in items do
    let consKeys :=
      collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys cFlag expr am
    let readKeys := collectReadKeysInExpr localTys am expr (some sym) enclosingClass? thisIsConst
    for ck in consKeys do
      if prevReads.any (fun rk => moveKeyConflict rk ck) then
        throw (s!"cannot read and std::move '{prettyConflictKey ck}' in the same " ++
          "expression (evaluate read before move in a separate statement)")
      if prevCons.any (fun pck => moveKeyConflict pck ck) then
        throw (s!"cannot std::move '{prettyConflictKey ck}' multiple times in the same " ++
          "expression")
    for rk in readKeys do
      if prevCons.any (fun pck => moveKeyConflict pck rk) then
        throw (s!"cannot std::move and read '{prettyConflictKey rk}' in the same " ++
          "expression (evaluate read before move in a separate statement)")
    prevReads := prevReads ++ readKeys
    prevCons := prevCons ++ consKeys

def checkMoveLValAssignConflict (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (lv : CppLVal) (isCompound : Bool) (rhs : CppExpr)
    (am : MoveAliasMap := {}) : Except String Unit := do
  let lhsKeys :=
    if isCompound then
      collectLValReadKeys localTys am lv (some sym) enclosingClass? thisIsConst
    else
      collectLValAddrReadKeys localTys am lv (some sym) enclosingClass? thisIsConst
  let lhsCons :=
    collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys false
      (moveLValToExpr lv) am
  if lhsKeys.isEmpty && lhsCons.isEmpty then return ()
  let rhsCons :=
    if !isCompound then
      match rhs with
      | .stdMove sub0 =>
        let inner := peelStdMove sub0
        let isExactSelfMove :=
          moveLValToExpr lv == inner ||
          match lv, inner with
          | .index a1 i1, .stdCall "__cpp_span_idx" _ [a2, i2] => a1 == a2 && i1 == i2
          | .index a1 i1, .stdCall "__cpp_span_at" _ [a2, i2] => a1 == a2 && i1 == i2
          | _, _ => false
        if isExactSelfMove then
          collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys false inner am
        else
          collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys true rhs am
      | _ =>
        collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys true rhs am
    else
      collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys false rhs am
  for ck in rhsCons do
    if lhsKeys.any (fun rk => moveKeyConflict rk ck) then
      throw (s!"cannot read and std::move '{prettyConflictKey ck}' in the same " ++
        "assignment (evaluate read before move in a separate statement)")
    if lhsCons.any (fun lck => moveKeyConflict lck ck) then
      throw (s!"cannot std::move '{prettyConflictKey ck}' multiple times in the same " ++
        "assignment")
  if !lhsCons.isEmpty then
    let rhsReads := collectReadKeysInExpr localTys am rhs (some sym) enclosingClass? thisIsConst
    for rk in rhsReads do
      if lhsCons.any (fun lck => moveKeyConflict lck rk) then
        throw (s!"cannot std::move and read '{prettyConflictKey rk}' in the same " ++
          "assignment (evaluate read before move in a separate statement)")

/-! ## 2. Alias-Map Updates for Declarations, Reassignments & Calls (`P0-18`, `P0-19`, `P0-20`) -/

partial def peelCastsForAlias : CppExpr → CppExpr
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s => peelCastsForAlias s
  | e => e

private def accessKeyMayBeUnknown (am : MoveAliasMap) : MoveConflictKey → Bool
  | .wholeVar r | .dotRoot r => am.mayAliasUnknown.contains r
  | .fieldPath r fs =>
    am.mayAliasUnknown.contains r ||
    (fs.contains "[*]" && unknownWildPrefixMatch am (synthFieldKey r fs))
  | .derefElem p _ _ =>
    am.mayAliasUnknown.contains p || (!am.ptrAliases.contains p && !am.refAliases.contains p)

private def isPtrOrSpanExprForAlias (localTys : Std.HashMap String QualType) (e : CppExpr) : Bool :=
  match peelCastsForAlias e with
  | .var nm => isPtrOrSpanLocal localTys nm
  | .unary .addrOf _ | .spanMake _ _ _ => true
  | _ => false

def qualTyCanStorePtrOrSpan (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .ptr _ | .span _ | .structTag _ _ | .unionTag _ _ | .named _ _
  | .array _ _ | .anonAggregate _ _ | .tuple _ | .optional _ | .expected _ _
  | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ | .fnPtr _ _ => true
  | _ => false

private def expandAliasWholeVarsBfs (am : MoveAliasMap) (initRef : Option String)
    (initDeref : Option (String × Option Int)) (includeCap : Bool := false) : List String :=
  Id.run do
  let mut resSet : Std.HashSet String := {}
  let mut resArr : Array String := #[]
  let mut visRef : Std.HashMap String Bool := {}
  let mut visDeref : Std.HashMap String (Option Int) := {}
  let mut refQ : List (String × Bool) := []
  let mut derefQ : List (String × Option Int) := []
  if let some nm := initRef then
    visRef := visRef.insert nm false
    refQ := [(nm, false)]
  if let some (r, o?) := initDeref then
    visDeref := visDeref.insert r o?
    derefQ := [(r, o?)]
  let mut fuel := (am.refAliases.size + am.ptrAliases.size + am.capAliases.size + 4) * 6
  while (!refQ.isEmpty || !derefQ.isEmpty) && fuel > 0 do
    fuel := fuel - 1
    match refQ with
    | (nm, inCap) :: rest =>
      refQ := rest
      let mut stepKeys : List (MoveConflictKey × Bool) :=
        (am.refAliases.getD nm []).map (·, inCap)
      if includeCap then
        stepKeys := stepKeys ++ (capAliasesLookup am nm).map (·, true)
        for fk in syntheticCapFieldKeysOf am nm do
          stepKeys := stepKeys ++ (capAliasesLookup am fk).map (·, true)
      if inCap then
        stepKeys := stepKeys ++ (ptrAliasesLookup am nm).map (·, true)
        for fk in syntheticFieldKeysOf am nm do
          stepKeys := stepKeys ++ (ptrAliasesLookup am fk ++ capAliasesLookup am fk).map (·, true)
      for (k, nextCap) in stepKeys do
        match k with
        | .wholeVar r2 | .fieldPath r2 _ =>
          if !resSet.contains r2 then
            resSet := resSet.insert r2
            resArr := resArr.push r2
          let prevCap := visRef.getD r2 false
          if !visRef.contains r2 || (nextCap && !prevCap) then
            visRef := visRef.insert r2 (prevCap || nextCap)
            refQ := (r2, nextCap) :: refQ
          if includeCap then
            if let .fieldPath r2 fs2 := k then
              if !fs2.isEmpty then
                let fk := synthFieldKey r2 fs2
                let prevFkCap := visRef.getD fk false
                if !visRef.contains fk || (nextCap && !prevFkCap) then
                  visRef := visRef.insert fk (prevFkCap || nextCap)
                  refQ := (fk, nextCap) :: refQ
        | .dotRoot r2 =>
          if nextCap then
            if !resSet.contains r2 then
              resSet := resSet.insert r2
              resArr := resArr.push r2
            let prevCap := visRef.getD r2 false
            if !visRef.contains r2 || !prevCap then
              visRef := visRef.insert r2 true
              refQ := (r2, true) :: refQ
        | .derefElem base off? fs2 =>
          if am.ptrAliases.contains base || am.refAliases.contains base then
            match visDeref.get? base with
            | none =>
              visDeref := visDeref.insert base off?
              derefQ := (base, off?) :: derefQ
            | some prev? =>
              if prev? != off? && prev?.isSome then
                visDeref := visDeref.insert base none
                derefQ := (base, none) :: derefQ
          else if includeCap || off? == some 0 || off?.isNone then
            if !resSet.contains base then
              resSet := resSet.insert base
              resArr := resArr.push base
            if !visRef.contains base then
              visRef := visRef.insert base inCap
              refQ := (base, inCap) :: refQ
          if includeCap && (!fs2.isEmpty || off?.isSome) then
            let seg := match off? with | some i => s!"[{i}]" | none => "[*]"
            let fk := synthFieldKey base (seg :: fs2)
            if !(capAliasesLookup am fk).isEmpty then
              let prevFkCap := visRef.getD fk false
              if !visRef.contains fk || !prevFkCap then
                visRef := visRef.insert fk true
                refQ := (fk, true) :: refQ
    | [] =>
      match derefQ with
      | (root, off?) :: rest =>
        derefQ := rest
        for k in am.refAliases.getD root [] do
          match k with
          | .wholeVar r2 | .fieldPath r2 _ =>
            match visDeref.get? r2 with
            | none =>
              visDeref := visDeref.insert r2 off?
              derefQ := (r2, off?) :: derefQ
            | some prev? =>
              if prev? != off? && prev?.isSome then
                visDeref := visDeref.insert r2 none
                derefQ := (r2, none) :: derefQ
          | .derefElem base baseOff? _ =>
            let comb := addOptInt baseOff? off?
            if am.ptrAliases.contains base || am.refAliases.contains base then
              match visDeref.get? base with
              | none =>
                visDeref := visDeref.insert base comb
                derefQ := (base, comb) :: derefQ
              | some prev? =>
                if prev? != comb && prev?.isSome then
                  visDeref := visDeref.insert base none
                  derefQ := (base, none) :: derefQ
            else if comb == some 0 || comb.isNone then
              if !resSet.contains base then
                resSet := resSet.insert base
                resArr := resArr.push base
              if !visRef.contains base then
                visRef := visRef.insert base false
                refQ := (base, false) :: refQ
          | _ => pure ()
        for k in am.ptrAliases.getD root [] do
          match k with
          | .wholeVar tgt | .fieldPath tgt _ =>
            if off? == some 0 || off?.isNone then
              if !resSet.contains tgt then
                resSet := resSet.insert tgt
                resArr := resArr.push tgt
              if !visRef.contains tgt then
                visRef := visRef.insert tgt false
                refQ := (tgt, false) :: refQ
          | .derefElem base baseOff? _ =>
            let comb := addOptInt baseOff? off?
            if am.ptrAliases.contains base || am.refAliases.contains base then
              match visDeref.get? base with
              | none =>
                visDeref := visDeref.insert base comb
                derefQ := (base, comb) :: derefQ
              | some prev? =>
                if prev? != comb && prev?.isSome then
                  visDeref := visDeref.insert base none
                  derefQ := (base, none) :: derefQ
            else if comb == some 0 || comb.isNone then
              if !resSet.contains base then
                resSet := resSet.insert base
                resArr := resArr.push base
              if !visRef.contains base then
                visRef := visRef.insert base false
                refQ := (base, false) :: refQ
          | _ => pure ()
      | [] => break
  return resArr.toList

def expandDerefAliasWholeVars (am : MoveAliasMap) (root : String)
    (off? : Option Int) : List String :=
  expandAliasWholeVarsBfs am none (some (root, off?))

def expandRefAliasWholeVars (am : MoveAliasMap) (nm : String) : List String :=
  (expandAliasWholeVarsBfs am (some nm) none).filter (· != nm)

def expandCapAliasWholeVars (am : MoveAliasMap) (nm : String) : List String :=
  (expandAliasWholeVarsBfs am (some nm) none (includeCap := true)).filter (· != nm)

def capRootExplicitlyUnknown (am : MoveAliasMap) (root : String) : Bool :=
  derefRootExplicitlyUnknown am root ||
  am.mayAliasUnknown.toList.any (synthKeyMatchesRoot root) ||
  (expandRefAliasWholeVars am root).any fun r2 =>
    derefRootExplicitlyUnknown am r2 ||
    am.mayAliasUnknown.toList.any (synthKeyMatchesRoot r2)

partial def qualTyHasPtrOrSpanField (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.stripRef.ty with
  | .ptr _ | .ref _ | .rvalRef _ | .span _ => true
  | .array e _ | .arrayExpr e _ | .optional e | .uniquePtr e
  | .boringArray e | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualTyHasPtrOrSpanField sym e (fuel - 1) seen
  | .expected ok err =>
    qualTyHasPtrOrSpanField sym ok (fuel - 1) seen ||
    qualTyHasPtrOrSpanField sym err (fuel - 1) seen
  | .tuple ts => ts.any fun t => qualTyHasPtrOrSpanField sym t (fuel - 1) seen
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let nm := manglePath p
    if seen.contains nm then false
    else match sym.classes.get? nm with
      | some ci =>
        (nm :: ci.ancestors).any fun anc =>
          (sym.classes.get? anc).any fun aci =>
            aci.fields.any fun f =>
              f.name != "__base" && qualTyHasPtrOrSpanField sym f.ty (fuel - 1) (nm :: seen)
      | none =>
        match sym.typedefs.get? nm with
        | some tgt => qualTyHasPtrOrSpanField sym tgt (fuel - 1) (nm :: seen)
        | none => false
  | .anonAggregate _ flds =>
    flds.any fun f => qualTyHasPtrOrSpanField sym f.ty (fuel - 1) seen
  | _ => false

def conflictKeyToStructChains (localTys : Std.HashMap String QualType)
    (k : MoveConflictKey) : Option (String × List String) :=
  match k with
  | .wholeVar b => some (b, [])
  | .fieldPath b fs => some (b, fs)
  | .derefElem r off? fs =>
    if (localTys.get? r).any fun qt => qt.stripRef.ty matches .array _ _ then
      let seg := match off? with | some idx => s!"[{idx}]" | none => "[*]"
      some (r, seg :: fs)
    else none
  | _ => none

def isClosureOrFnRefType (sym : SymbolTable) (qt : QualType) : Bool :=
  if isFnRefStructQual qt then true
  else match classNameOfQualType? sym qt.stripRef with
    | some cls => (sym.classes.get? cls).any (·.isLambdaClosure)
    | none => false

partial def qualTyHasClosureOrFnRefField (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then false
  else if isClosureOrFnRefType sym qt then true
  else match qt.stripRef.ty with
  | .array e _ | .arrayExpr e _ | .optional e | .uniquePtr e
  | .boringArray e | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualTyHasClosureOrFnRefField sym e (fuel - 1) seen
  | .expected ok err =>
    qualTyHasClosureOrFnRefField sym ok (fuel - 1) seen ||
    qualTyHasClosureOrFnRefField sym err (fuel - 1) seen
  | .tuple ts => ts.any fun t => qualTyHasClosureOrFnRefField sym t (fuel - 1) seen
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let nm := manglePath p
    if seen.contains nm then false
    else match sym.classes.get? nm with
      | some ci =>
        (nm :: ci.ancestors).any fun anc =>
          (sym.classes.get? anc).any fun aci =>
            aci.fields.any fun f =>
              f.name != "__base" &&
                qualTyHasClosureOrFnRefField sym f.ty (fuel - 1) (nm :: seen)
      | none =>
        match sym.typedefs.get? nm with
        | some tgt => qualTyHasClosureOrFnRefField sym tgt (fuel - 1) (nm :: seen)
        | none => false
  | .anonAggregate _ flds =>
    flds.any fun f => qualTyHasClosureOrFnRefField sym f.ty (fuel - 1) seen
  | _ => false

mutual
  partial def refTargetsOfExpr (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (e0 : CppExpr) (sym? : Option SymbolTable := none)
      (encl? : Option String := none) (thisIsConst : Bool := false) :
      List MoveConflictKey × Bool :=
    let e := peelCastsForAlias (peelStdMove e0)
    match exprAccessKey? localTys e (some am) sym? encl? thisIsConst with
    | some k =>
      let (ks, widened) := expandConflictKeyWithWidened am k (includeCap := false)
      (ks, accessKeyMayBeUnknown am k || widened)
    | none =>
      let argRefTargets (a : CppExpr) : List MoveConflictKey :=
        let a' := peelCastsForAlias a
        if a' matches .stdMove _ | .ctorCall _ _ then []
        else match a' with
          | .unary .addrOf sub =>
            (refTargetsOfExpr localTys am sub sym? encl? thisIsConst).1
          | _ => match exprAccessKey? localTys a' (some am) sym? encl? thisIsConst with
            | some k => expandConflictKey am k (includeCap := false)
            | none => []
      match e with
      | .ternary _ t f =>
        let (kt, ut) := refTargetsOfExpr localTys am t sym? encl? thisIsConst
        let (kf, uf) := refTargetsOfExpr localTys am f sym? encl? thisIsConst
        (dedupConflictKeys (kt ++ kf), ut || uf || kt.isEmpty || kf.isEmpty)
      | .unary .deref sub => refTargetsOfExpr localTys am sub sym? encl? thisIsConst
      | .call _ _ args | .stdCall _ _ args => (dedupConflictKeys (args.flatMap argRefTargets), true)
      | .methodCall recv _ args | .arrowMethodCall recv _ args =>
        (dedupConflictKeys
          ((refTargetsOfExpr localTys am recv sym? encl? thisIsConst).1 ++
            args.flatMap argRefTargets),
          true)
      | _ => ([], true)

  partial def structExprTargetChains (sym? : Option SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
      (e0 : CppExpr) : List (String × List String) × Bool :=
    let e := peelCastsForAlias (peelStdMove e0)
    match directElemChainExpr? sym? encl? thisIsConst localTys (some am) e with
    | some (s, segs, hasWild) =>
      if (localTys.get? s).any (·.isAnyRef) || am.refAliases.contains s then
        let initK := if segs.isEmpty then .wholeVar s else .fieldPath s segs
        let (expanded, widened) := expandConflictKeyWithWidened am initK (includeCap := false)
        let chains := expanded.filterMap (conflictKeyToStructChains localTys)
        let unk := hasWild || widened || chains.isEmpty || am.mayAliasUnknown.contains s
        (chains, unk)
      else
        let unk := hasWild || am.mayAliasUnknown.contains s ||
          unknownWildPrefixMatch am (synthFieldKey s segs) ||
          unknownWildPrefixMatch am (synthFieldKey s (segs ++ ["*"]))
        ([(s, segs)], unk)
    | none =>
      match e with
      | .unary .deref p =>
        let (pKs, pUnk) := ptrTargetsOfExpr localTys am p sym? encl? thisIsConst
        let chains := pKs.filterMap (conflictKeyToStructChains localTys)
        (chains, pUnk || chains.isEmpty || chains.length != pKs.length)
      | .field b fld =>
        let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am b
        (bs.map (fun (r, fs) => (r, fs ++ [fld])), bUnk || bs.isEmpty)
      | .arrow p fld =>
        let (pKs, pUnk) := ptrTargetsOfExpr localTys am p sym? encl? thisIsConst
        let chains := pKs.filterMap (conflictKeyToStructChains localTys)
        (chains.map (fun (r, fs) => (r, fs ++ [fld])),
          pUnk || chains.isEmpty || chains.length != pKs.length)
      | .index a idxE =>
        if isInlineArrayBaseExpr sym? encl? thisIsConst localTys (some am) a then
          let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am a
          let (seg, isW) := match constIntLitOf? idxE with
            | some k => (s!"[{k}]", false) | none => ("[*]", true)
          (bs.map (fun (r, fs) => (r, fs ++ [seg])), bUnk || isW || bs.isEmpty)
        else ([], true)
      | .ternary _ t f =>
        let (ct, ut) := structExprTargetChains sym? encl? thisIsConst localTys am t
        let (cf, uf) := structExprTargetChains sym? encl? thisIsConst localTys am f
        (ct ++ cf, ut || uf || ct.isEmpty || cf.isEmpty)
      | _ => ([], true)

  partial def callArgAliasTargets (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (params? : Option (List ParamDecl)) (args : List CppExpr)
      (sym? : Option SymbolTable := none) (encl? : Option String := none)
      (thisIsConst : Bool := false) : List MoveConflictKey :=
    dedupConflictKeys (args.zipIdx.flatMap fun (a, idx) =>
      let pks := (ptrTargetsOfExpr localTys am a sym? encl? thisIsConst).1
      let includeRef : Bool := match params?.bind (·[idx]?) with
        | some p => p.ty.isAnyRef
        | none => !isPtrOrSpanExprForAlias localTys a
      let rks := if !includeRef then []
        else match peelCastsForAlias a with
          | .unary .addrOf _ | .stdMove _ | .ctorCall _ _ => []
          | other => (refTargetsOfExpr localTys am other sym? encl? thisIsConst).1
      pks ++ rks)

  private partial def derefStoredPtrKey (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (k : MoveConflictKey) : List MoveConflictKey × Bool :=
    match k with
    | .wholeVar v =>
      let (ks, widened) :=
        expandConflictKeyWithWidened am (.derefElem v (some 0) []) (includeCap := false)
      (ks, widened || am.mayAliasUnknown.contains v ||
        (!am.ptrAliases.contains v && !am.refAliases.contains v))
    | .fieldPath r fs =>
      let initK := if fs.isEmpty then .wholeVar r else .fieldPath r fs
      let (expanded, widened) := expandConflictKeyWithWidened am initK (includeCap := false)
      let chains := expanded.filterMap (conflictKeyToStructChains localTys)
      let fks := dedupStrings (chains.map fun (r2, fs2) => synthFieldKey r2 fs2)
      let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
      let unk := widened || fks.isEmpty || fks.any fun fk =>
        derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
      (ks, unk)
    | .derefElem baseR baseOff? fs =>
      if (localTys.get? baseR).any (fun qt => qt.stripRef.ty matches .array _ _) then
        let (seg, w) := match baseOff? with | some k => (s!"[{k}]", false) | none => ("[*]", true)
        let fk := synthFieldKey baseR (seg :: fs)
        (ptrAliasesLookup am fk, w || derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk)
      else ([], true)
    | _ => ([], true)

  partial def ptrTargetsOfExprAux (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
      (e0 : CppExpr) (sym? : Option SymbolTable := none) (encl? : Option String := none)
      (thisIsConst : Bool := false) : List MoveConflictKey × Bool × Bool :=
    let e := peelCastsForAlias e0
    match e with
    | .unary .addrOf sub =>
      match directElemChainExpr? sym? encl? thisIsConst localTys (some am) sub with
      | some (r, segs, w) =>
        let k := if segs.isEmpty then .wholeVar r else .fieldPath r segs
        let (ks, widened) := expandConflictKeyWithWidened am k (includeCap := false)
        (ks, w || widened || accessKeyMayBeUnknown am k, widened)
      | none =>
        match exprAccessKey? localTys sub (some am) sym? encl? thisIsConst with
        | some k =>
          let (ks, widened) := expandConflictKeyWithWidened am k (includeCap := false)
          (ks, widened || accessKeyMayBeUnknown am k, widened)
        | none =>
          (collectReadKeysInExpr localTys am sub sym? encl? thisIsConst, true, false)
    | .ternary _ t f =>
      let (kt, ut, wt) := ptrTargetsOfExprAux localTys am t sym? encl? thisIsConst
      let (kf, uf, wf) := ptrTargetsOfExprAux localTys am f sym? encl? thisIsConst
      (dedupConflictKeys (kt ++ kf), ut || uf || kt.isEmpty || kf.isEmpty, wt || wf)
    | .unary .deref sub =>
      let (subKs, subUnk, subW) := ptrTargetsOfExprAux localTys am sub sym? encl? thisIsConst
      let stepRes := subKs.map (derefStoredPtrKey localTys am)
      let ks := dedupConflictKeys (stepRes.flatMap (·.1))
      (ks, subUnk || subKs.isEmpty || stepRes.any (·.2), subW)
    | .stdCall "__cpp_span_data" _ [sp] =>
      let (ks, unk) := spanTargetsOfExpr localTys am sp sym? encl? thisIsConst
      (ks, unk, false)
    | .call _ _ args | .stdCall _ _ args =>
      (callArgAliasTargets localTys am none args sym? encl? thisIsConst, true, false)
    | .methodCall recv _ args | .arrowMethodCall recv _ args =>
      (callArgAliasTargets localTys am none (recv :: args) sym? encl? thisIsConst, true, false)
    | .field b fld =>
      let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am b
      let fks := dedupStrings (bs.map fun (r, fs) => synthFieldKey r (fs ++ [fld]))
      let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
      let unk := bUnk || fks.isEmpty ||
        fks.any fun fk => derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
      (ks, unk, bUnk)
    | .arrow p fld =>
      let (pKs, pUnk, pW) := ptrTargetsOfExprAux localTys am p sym? encl? thisIsConst
      let chains := pKs.filterMap (conflictKeyToStructChains localTys)
      let fks := dedupStrings (chains.map fun (r, fs) => synthFieldKey r (fs ++ [fld]))
      let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
      let unk := pUnk || chains.isEmpty || chains.length != pKs.length ||
        fks.any fun fk => derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
      (ks, unk, pW)
    | .index a idxE =>
      if isInlineArrayBaseExpr sym? encl? thisIsConst localTys (some am) a then
        let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am a
        let (seg, isW) := match constIntLitOf? idxE with
          | some k => (s!"[{k}]", false) | none => ("[*]", true)
        let fks := dedupStrings (bs.map fun (r, fs) => synthFieldKey r (fs ++ [seg]))
        let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
        let unk := bUnk || isW || fks.isEmpty ||
          fks.any fun fk => derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
        (ks, unk, bUnk)
      else
        match unwrapPtrArithRoot? localTys e with
        | some (srcPtr, off?) =>
          let (rawKs, widened) :=
            expandConflictKeyWithWidened am (.derefElem srcPtr off? []) (includeCap := false)
          let hasUnk := widened || am.mayAliasUnknown.contains srcPtr ||
            (!am.ptrAliases.contains srcPtr && !am.refAliases.contains srcPtr)
          (rawKs, hasUnk, widened)
        | none =>
          let (aKs, aUnk, aW) := ptrTargetsOfExprAux localTys am a sym? encl? thisIsConst
          (aKs, aUnk || (constIntLitOf? idxE).isNone, aW)
    | _ =>
      match unwrapPtrArithRoot? localTys e with
      | some (srcPtr, off?) =>
        let (rawKs, widened) :=
          expandConflictKeyWithWidened am (.derefElem srcPtr off? []) (includeCap := false)
        let ks := dedupConflictKeys (rawKs.map fun
          | .derefElem baseR baseOff? [] =>
            if (baseOff? == some 0 || baseOff?.isNone) &&
                !isPtrLikeVar localTys baseR && !am.ptrAliases.contains baseR &&
                !am.refAliases.contains baseR then
              .wholeVar baseR
            else .derefElem baseR baseOff? []
          | other => other)
        let hasUnk := widened || am.mayAliasUnknown.contains srcPtr ||
          (!am.ptrAliases.contains srcPtr && !am.refAliases.contains srcPtr)
        (ks, hasUnk, widened)
      | none =>
        match e with
        | .binary .add l r =>
          if (constIntLitOf? r).isSome then
            ptrTargetsOfExprAux localTys am l sym? encl? thisIsConst
          else if (constIntLitOf? l).isSome then
            ptrTargetsOfExprAux localTys am r sym? encl? thisIsConst
          else
            let (kl, _, wl) := ptrTargetsOfExprAux localTys am l sym? encl? thisIsConst
            let (kr, _, wr) := ptrTargetsOfExprAux localTys am r sym? encl? thisIsConst
            (dedupConflictKeys (kl ++ kr), true, wl || wr)
        | .binary .sub l _ =>
          ptrTargetsOfExprAux localTys am l sym? encl? thisIsConst
        | _ => ([], true, false)

  partial def ptrTargetsOfExpr (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
      (e0 : CppExpr) (sym? : Option SymbolTable := none) (encl? : Option String := none)
      (thisIsConst : Bool := false) : List MoveConflictKey × Bool :=
    let (ks, unk, _) := ptrTargetsOfExprAux localTys am e0 sym? encl? thisIsConst
    (ks, unk)

  partial def spanTargetsOfExpr
      (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (e : CppExpr) (sym? : Option SymbolTable := none) (encl? : Option String := none)
      (thisIsConst : Bool := false) : List MoveConflictKey × Bool :=
    match e with
    | .spanMake _ p _ => ptrTargetsOfExpr localTys am0 p sym? encl? thisIsConst
    | .var src =>
      let ks := dedupConflictKeys (.derefElem src none [] :: am0.ptrAliases.getD src [])
      (ks, am0.mayAliasUnknown.contains src || !am0.ptrAliases.contains src)
    | .ternary _ t f =>
      let (kt, ut) := spanTargetsOfExpr localTys am0 t sym? encl? thisIsConst
      let (kf, uf) := spanTargetsOfExpr localTys am0 f sym? encl? thisIsConst
      (dedupConflictKeys (kt ++ kf), ut || uf || kt.isEmpty || kf.isEmpty)
    | .stdCall "__cpp_span_sub" _ (sp :: _) =>
      match unwrapPtrArithRoot? localTys sp with
      | some (src, _) =>
        let ks := dedupConflictKeys (.derefElem src none [] :: am0.ptrAliases.getD src [])
        (ks, am0.mayAliasUnknown.contains src || !am0.ptrAliases.contains src)
      | none => (collectReadKeysInExpr localTys am0 sp sym? encl? thisIsConst, true)
    | .methodCall recv _ _ | .arrowMethodCall recv _ _ =>
      match unwrapPtrArithRoot? localTys recv with
      | some (src, _) =>
        let ks := dedupConflictKeys (.derefElem src none [] :: am0.ptrAliases.getD src [])
        (ks, true)
      | none => (collectReadKeysInExpr localTys am0 recv sym? encl? thisIsConst, true)
    | .call _ _ (p :: _) | .ctorCall _ (p :: _) =>
      ptrTargetsOfExpr localTys am0 p sym? encl? thisIsConst
    | _ => ([], true)
end

private def isBoringPtrAccessorMeth (meth : String) : Bool :=
  meth.endsWith "__deref_ptr" || meth.endsWith "__at_ptr" || meth.endsWith "__cat_ptr" ||
  meth.endsWith "__back_ptr" || meth.endsWith "__cback_ptr"

partial def qualTyNeedsMoveTrack (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) : Bool :=
  if fuel == 0 then false
  else if stdTyIsMoveOnlyRaii sym qt then true
  else match qt.stripRef.ty with
    | .array elem _ => qualTyNeedsMoveTrack sym elem (fuel - 1)
    | .structTag _ _ | .unionTag _ _ | .named _ _ =>
      match classNameOfQualType? sym qt.stripRef with
      | some cls =>
        if isMoveSensitiveClass sym cls then true
        else match sym.classes.get? cls with
          | some ci =>
            (cls :: ci.ancestors).any fun anc =>
              (sym.classes.get? anc).any fun aci =>
                aci.fields.any fun fi =>
                  fi.name != "__base" && qualTyNeedsMoveTrack sym fi.ty (fuel - 1)
          | none => false
      | none => false
    | _ => false

private def boringContainerElemTy? (sym : SymbolTable) (qt : QualType) : Option QualType :=
  match qt.stripRef.ty with
  | .uniquePtr elem | .boringArray elem | .inplaceVector elem _ => some elem
  | .structTag [nm] _ | .named [nm] _ =>
    if nm.startsWith "bssl_UniquePtr_" || nm.startsWith "bssl_Array_" ||
        nm.startsWith "bssl_InplaceVector_" then
      (sym.classes.get? nm).bind fun ci =>
        (ci.fields.find? fun f => f.name == "m_ptr" || f.name == "m_data").bind fun fi =>
          match fi.ty.ty with
          | .ptr elem | .array elem _ => some elem
          | _ => none
    else none
  | _ => none

private def isBoringTrackableContainer (sym? : Option SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (e : CppExpr) :
    Option Bool :=
  sym?.bind fun sym =>
    (inferMoveExprTyIn sym encl? thisIsConst localTys e).bind fun qt =>
      (boringContainerElemTy? sym qt).map fun elem =>
        qualTyCanStorePtrOrSpan elem || qualTyNeedsMoveTrack sym elem

partial def ptrDerefIsExplicitUnknown (sym? : Option SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (ptr0 : CppExpr) : Bool :=
  let ptr := peelCastsForAlias ptr0
  match ptr with
  | .var nm => derefRootExplicitlyUnknown am nm
  | .unary .addrOf sub =>
    match exprAccessKey? localTys sub (some am) sym? encl? thisIsConst with
    | some k => accessKeyMayBeUnknown am k
    | none => false
  | .ternary _ t f =>
    ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am t ||
    ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am f
  | .methodCall recv meth _ =>
    if isBoringPtrAccessorMeth meth then
      match isBoringTrackableContainer sym? encl? thisIsConst localTys recv with
      | some b => b
      | none => ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am recv
    else true
  | .arrowMethodCall recv meth _ =>
    if isBoringPtrAccessorMeth meth then
      match isBoringTrackableContainer sym? encl? thisIsConst localTys recv with
      | some b => b
      | none => ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am recv
    else true
  | .call _ _ _ => true
  | .stdCall "__cpp_span_data" _ (sp :: _) | .stdCall "__cpp_span_idx" _ (sp :: _)
  | .stdCall "__cpp_span_at" _ (sp :: _) | .stdCall "__cpp_span_sub" _ (sp :: _) =>
    ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am sp
  | .stdCall _ _ _ => false
  | .binary .add l r =>
    if (constIntLitOf? r).isSome then
      ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am l
    else if (constIntLitOf? l).isSome then
      ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am r
    else
      ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am l ||
      ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am r
  | .binary .sub l _ =>
    ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am l
  | .unary .deref sub =>
    if ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am sub then true
    else
      let (subKs, _, subW) := ptrTargetsOfExprAux localTys am sub sym? encl? thisIsConst
      subW || subKs.any fun k => match conflictKeyToStructChains localTys k with
        | some (r, fs) => derefRootExplicitlyUnknown am (synthFieldKey r fs)
        | none => false
  | .field b fld =>
    match directElemChainExpr? sym? encl? thisIsConst localTys (some am) (.field b fld) with
    | some (s, segs, hasWild) =>
      if (localTys.get? s).any (·.isAnyRef) || am.refAliases.contains s then
        let initK := .fieldPath s segs
        let (expanded, widened) := expandConflictKeyWithWidened am initK (includeCap := false)
        let chains := expanded.filterMap (conflictKeyToStructChains localTys)
        widened || am.mayAliasUnknown.contains s ||
          (hasWild && unknownWildPrefixMatch am (synthFieldKey s segs)) ||
          chains.any fun (r, fs) => derefRootExplicitlyUnknown am (synthFieldKey r fs)
      else
        derefRootExplicitlyUnknown am (synthFieldKey s segs) ||
          (hasWild && unknownWildPrefixMatch am (synthFieldKey s segs))
    | none =>
      let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am b
      bUnk || bs.isEmpty ||
        bs.any fun (r, fs) => derefRootExplicitlyUnknown am (synthFieldKey r (fs ++ [fld]))
  | .arrow p fld =>
    if ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am p then true
    else
      let (pKs, _, pW) := ptrTargetsOfExprAux localTys am p sym? encl? thisIsConst
      pW || pKs.any fun k => match conflictKeyToStructChains localTys k with
        | some (r, fs) => derefRootExplicitlyUnknown am (synthFieldKey r (fs ++ [fld]))
        | none => false
  | .index a idxE =>
    if isInlineArrayBaseExpr sym? encl? thisIsConst localTys (some am) a then
      let (bs, _) := structExprTargetChains sym? encl? thisIsConst localTys am a
      let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
      bs.any fun (r, fs) => derefRootExplicitlyUnknown am (synthFieldKey r (fs ++ [seg]))
    else ptrDerefIsExplicitUnknown sym? encl? thisIsConst localTys am a
  | _ => false

/-- Resolve candidate target `MoveConflictKey`s and explicit-unknown status when dereferencing
`ptr` with trailing fields `tailFlds` (`*ptr` has `[]`, `ptr->f` has `[f]`). -/
def resolvePtrDerefTargets (sym : SymbolTable) (encl? : Option String) (thisIsConst : Bool)
    (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (ptr : CppExpr) (tailFlds : List String) : List MoveConflictKey × Bool := Id.run do
  let (baseKs, _, baseWidened) :=
    ptrTargetsOfExprAux localTys am ptr (some sym) encl? thisIsConst
  let isUnk := ptrDerefIsExplicitUnknown (some sym) encl? thisIsConst localTys am ptr
  let appendTail (k : MoveConflictKey) : MoveConflictKey :=
    if tailFlds.isEmpty then k
    else match k with
      | .wholeVar r => .fieldPath r tailFlds
      | .fieldPath r fs => .fieldPath r (fs ++ tailFlds)
      | .derefElem r off? fs => .derefElem r off? (fs ++ tailFlds)
      | .dotRoot r => .dotRoot r
  let mut widened := baseWidened
  let mut acc : Array MoveConflictKey := #[]
  for k in baseKs do
    let (ks, w) := expandConflictKeyWithWidened am (appendTail k) (includeCap := false)
    if w then widened := true
    for ek in ks do
      acc := acc.push ek
    if baseWidened then
      match k with
      | .wholeVar r | .fieldPath r _ | .derefElem r _ _ =>
        if !isPtrLikeVar localTys r && !am.ptrAliases.contains r && !am.refAliases.contains r then
          acc := acc.push (.wholeVar r)
      | .dotRoot _ => pure ()
  return (dedupConflictKeys acc.toList, isUnk || widened)

def isPureAliasLiteral : CppExpr → Bool
  | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => true
  | _ => false

def stripSelfAliasKeys (nm : String) (ks : List MoveConflictKey) : List MoveConflictKey :=
  ks.filter fun
    | .wholeVar r | .dotRoot r | .fieldPath r _ | .derefElem r _ _ => r != nm

def copyStructAliasMap (am0 am : MoveAliasMap) (dstRoot : String) (dstSegs : List String)
    (srcs : List (String × List String)) (srcUnk : Bool) (eraseDst : Bool) : MoveAliasMap :=
  Id.run do
    let dstPfx := synthFieldKey dstRoot dstSegs
    let dstDot := s!"{dstPfx}."
    let mut ptrA := am.ptrAliases
    let mut capA := am.capAliases
    let mut unkA := am.mayAliasUnknown
    if eraseDst then
      if dstSegs.isEmpty then
        let am' := am.eraseVar dstRoot
        ptrA := am'.ptrAliases
        capA := am'.capAliases
        unkA := am'.mayAliasUnknown
      else
        for (k, _) in ptrA do
          if k == dstPfx || k.startsWith dstDot then ptrA := ptrA.erase k
        for (k, _) in capA do
          if k == dstPfx || k.startsWith dstDot then capA := capA.erase k
        for k in unkA do
          if k == dstPfx || k.startsWith dstDot then unkA := unkA.erase k
    let multi := srcs.length > 1
    let mut copiedAny := false
    if !am0.ptrAliases.isEmpty || !am0.capAliases.isEmpty || !am0.mayAliasUnknown.isEmpty then
      for (srcR, srcSegs) in srcs do
        let srcPfx := synthFieldKey srcR srcSegs
        let srcDot := s!"{srcPfx}."
        for fk in syntheticFieldKeysOf am0 srcR do
          let relOpt : Option (String × Bool) :=
            if srcSegs.isEmpty then
              if fk.startsWith srcDot then some ((fk.drop srcDot.length).toString, false)
              else none
            else matchWildPrefixRel? srcPfx fk
          if let some (rel, viaWild) := relOpt then
            if !rel.isEmpty then
              let dstFk := s!"{dstPfx}.{rel}"
              let dstKs := stripSelfAliasKeys dstFk (am0.ptrAliases.getD fk [])
              if !dstKs.isEmpty then
                copiedAny := true
                ptrA := if eraseDst && !multi && !viaWild then ptrA.insert dstFk dstKs
                  else ptrA.insert dstFk (mergeKeyLists (ptrA.getD dstFk []) dstKs)
              let dstCapKs := stripSelfAliasKeys dstFk (am0.capAliases.getD fk [])
              if !dstCapKs.isEmpty then
                copiedAny := true
                capA := if eraseDst && !multi && !viaWild then capA.insert dstFk dstCapKs
                  else capA.insert dstFk (mergeKeyLists (capA.getD dstFk []) dstCapKs)
              if viaWild || am0.mayAliasUnknown.contains fk || multi then
                copiedAny := true
                unkA := unkA.insert dstFk
        if !am0.mayAliasUnknown.isEmpty then
          for u in am0.mayAliasUnknown do
            if srcSegs.isEmpty then
              if u.startsWith srcDot then
                let rel := (u.drop srcDot.length).toString
                if !rel.isEmpty then
                  unkA := unkA.insert s!"{dstPfx}.{rel}"
            else if sameWildKeyShape srcPfx u then
              unkA := unkA.insert s!"{dstPfx}.*"
            else if let some (rel, _) := matchWildPrefixRel? srcPfx u then
              if !rel.isEmpty then
                unkA := unkA.insert s!"{dstPfx}.{rel}"
    if srcUnk || (multi && !copiedAny) then
      unkA := unkA.insert s!"{dstPfx}.*"
    return { am with ptrAliases := ptrA, capAliases := capA, mayAliasUnknown := unkA }

def updateRefPointeeAliasMap (localTys : Std.HashMap String QualType)
    (addrTakenLocals : Std.HashSet String) (am : MoveAliasMap) (lty : QualType) (nm : String)
    (rhs : CppExpr) : MoveAliasMap := Id.run do
  let inner := lty.stripRef
  let isPtrOrSpan := inner.isPtr || (inner.ty matches .span _)
  if !isPtrOrSpan && !qualTyCanStorePtrOrSpan inner then
    return am
  let (newKs, newUnk) : List MoveConflictKey × Bool :=
    if inner.isPtr then ptrTargetsOfExpr localTys am rhs
    else if inner.ty matches .span _ then spanTargetsOfExpr localTys am rhs
    else (collectReadKeysInExpr localTys am rhs, true)
  let mut ptrA := am.ptrAliases
  let mut unkA := am.mayAliasUnknown
  let mut hasUnk := am.mayAliasUnknown.contains nm
  let refKs := am.refAliases.getD nm []
  if refKs.isEmpty then hasUnk := true
  let mut synthRoots : List String := []
  for k in refKs do
    match k with
    | .wholeVar tgt =>
      if isPtrOrSpan then
        let ks := stripSelfAliasKeys tgt newKs
        if !ks.isEmpty then ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) ks)
        if newUnk || ks.isEmpty then unkA := unkA.insert tgt
      else
        synthRoots := tgt :: synthRoots
    | .fieldPath s flds =>
      if !flds.isEmpty then
        let fk := synthFieldKey s flds
        let ks := stripSelfAliasKeys fk newKs
        if !ks.isEmpty then ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) ks)
        unkA := unkA.insert fk
      synthRoots := s :: synthRoots
    | .dotRoot s =>
      synthRoots := s :: synthRoots
    | .derefElem s o? flds =>
      hasUnk := true
      if (localTys.get? s).any (fun qt => qt.stripRef.ty matches .array _ _) then
        let seg := match o? with | some i => s!"[{i}]" | none => "[*]"
        let fk := synthFieldKey s (seg :: flds)
        let ks := stripSelfAliasKeys fk newKs
        if !ks.isEmpty then ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) ks)
        unkA := unkA.insert fk
        synthRoots := s :: synthRoots
  if !isPtrOrSpan then
    synthRoots := dedupStrings (synthRoots ++ expandRefAliasWholeVars am nm)
  if hasUnk then
    synthRoots := dedupStrings (synthRoots ++ addrTakenLocals.toList)
    if isPtrOrSpan then
      for a in addrTakenLocals.toList do
        if isPtrOrSpanLocal localTys a then
          let ks := stripSelfAliasKeys a newKs
          if !ks.isEmpty then ptrA := ptrA.insert a (mergeKeyLists (ptrA.getD a []) ks)
          unkA := unkA.insert a
  for root in synthRoots do
    for fk in syntheticFieldKeysOf am root do
      let ks := stripSelfAliasKeys fk newKs
      if !ks.isEmpty then ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) ks)
      unkA := unkA.insert fk
    if !isPtrOrSpanLocal localTys root then
      unkA := unkA.insert s!"{root}.*"
  return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }

mutual
  /-- Strict MUST-alias resolver for a reference variable `nm`: returns `some tgt` ONLY when
  `nm` unambiguously refers to the single whole local `tgt` on every path (never on MAY-alias,
  `.fieldPath`, non-local, or precision-lost branches). -/
  partial def mustRefTargetWholeVar? (am : MoveAliasMap) (nm : String)
      (fuel : Nat := 8) : Option String :=
    if fuel == 0 || am.mayAliasUnknown.contains nm then none
    else match am.refAliases.getD nm [] with
      | [.wholeVar r2] =>
        if r2 == nm then none
        else if am.refAliases.contains r2 || am.mayAliasUnknown.contains r2 then
          mustRefTargetWholeVar? am r2 (fuel - 1)
        else some r2
      | [.derefElem base off? []] => mustDerefTargetWholeVar? am base off? (fuel - 1)
      | _ => none

  /-- Strict MUST-alias resolver for dereferencing `*(root + off?)`: returns `some tgt` ONLY when
  `off? == some 0` and `root` unambiguously points to the single whole local `tgt` on every path. -/
  partial def mustDerefTargetWholeVar? (am : MoveAliasMap) (root : String)
      (off? : Option Int) (fuel : Nat := 8) : Option String :=
    if fuel == 0 || am.mayAliasUnknown.contains root || off? != some 0 then none
    else if am.refAliases.contains root then
      match am.refAliases.getD root [] with
      | [.wholeVar r2] => mustDerefTargetWholeVar? am r2 off? (fuel - 1)
      | _ => none
    else match am.ptrAliases.getD root [] with
      | [.wholeVar tgt] =>
        if am.refAliases.contains tgt || am.mayAliasUnknown.contains tgt then
          mustRefTargetWholeVar? am tgt (fuel - 1)
        else some tgt
      | [.derefElem base baseOff? []] =>
        mustDerefTargetWholeVar? am base (addOptInt baseOff? off?) (fuel - 1)
      | _ => none
end

private def isLocalRawPtrArray (localTys : Std.HashMap String QualType) (nm : String) : Bool :=
  (localTys.get? nm).any fun qt =>
    match qt.stripRef.ty with
    | .array elem _ => elem.stripRef.isPtr || (elem.stripRef.ty matches .span _)
    | _ => false

private def isLocalPtrArray (localTys : Std.HashMap String QualType) (nm : String) : Bool :=
  (localTys.get? nm).any fun qt =>
    match qt.stripRef.ty with
    | .array elem _ => qualTyCanStorePtrOrSpan elem
    | _ => false

private partial def collectCallMutArgEffects (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (isMutRefParam : Bool) (arg : CppExpr) :
    List String × List String × Bool :=
  let peeled := peelCastsForAlias arg
  if isPureAliasLiteral peeled then ([], [], false)
  else match peeled with
  | .ternary _ t f =>
    let (mt1, mr1, u1) := collectCallMutArgEffects localTys am isMutRefParam t
    let (mt2, mr2, u2) := collectCallMutArgEffects localTys am isMutRefParam f
    (mt1 ++ mt2, mr1 ++ mr2, u1 || u2)
  | .unary .addrOf (.var tgt) =>
    let allT := tgt :: expandRefAliasWholeVars am tgt
    let ptrTs := allT.filter (isPtrOrSpanLocal localTys)
    let deepD := ptrTs.flatMap fun p => expandDerefAliasWholeVars am p (some 0)
    let deepPtrTs := deepD.filter (isPtrOrSpanLocal localTys)
    let unk := !ptrTs.isEmpty || allT.any (isLocalPtrArray localTys)
    (ptrTs ++ deepPtrTs, allT ++ deepD, unk)
  | .unary .addrOf sub =>
    match directElemChainExpr? none none false localTys (some am) sub with
    | some (s, flds, _) =>
      if !flds.isEmpty then
        let fk := synthFieldKey s flds
        let tracked := hasTrackedPtrAlias am fk || am.mayAliasUnknown.contains fk
        let mt := if tracked then [fk] else []
        let deepD := if tracked then expandDerefAliasWholeVars am fk (some 0) else []
        (mt ++ deepD.filter (isPtrOrSpanLocal localTys),
          s :: expandRefAliasWholeVars am s ++ deepD, true)
      else ([], [], true)
    | none => ([], [], true)
  | .var nm =>
    if isMutRefParam then
      let allT := nm :: expandRefAliasWholeVars am nm
      let ptrTs := allT.filter (isPtrOrSpanLocal localTys)
      let deepD := ptrTs.flatMap fun p => expandDerefAliasWholeVars am p (some 0)
      let unk := am.mayAliasUnknown.contains nm || !ptrTs.isEmpty ||
        allT.any (isLocalPtrArray localTys)
      (ptrTs ++ deepD.filter (isPtrOrSpanLocal localTys), allT ++ deepD, unk)
    else if isLocalPtrArray localTys nm then
      let dAll := expandDerefAliasWholeVars am nm none
      (dAll.filter (isPtrOrSpanLocal localTys), nm :: dAll, true)
    else if isPtrOrSpanLocal localTys nm then
      let dAll := expandDerefAliasWholeVars am nm (some 0)
      let unk := dAll.isEmpty || am.mayAliasUnknown.contains nm
      (dAll.filter (isPtrOrSpanLocal localTys), dAll, unk)
    else
      let fks := syntheticFieldKeysOf am nm
      let dAll := fks.flatMap fun fk => expandDerefAliasWholeVars am fk (some 0)
      let unk := fks.any (am.mayAliasUnknown.contains ·) || am.mayAliasUnknown.contains s!"{nm}.*"
      (dAll.filter (isPtrOrSpanLocal localTys), dAll, unk)
  | other =>
    match unwrapPtrArithRoot? localTys other with
    | some (root, off?) =>
      if isLocalPtrArray localTys root then
        let dAll := expandDerefAliasWholeVars am root off?
        (dAll.filter (isPtrOrSpanLocal localTys), root :: dAll, true)
      else
        let dAll := expandDerefAliasWholeVars am root off?
        let unk := dAll.isEmpty || derefRootExplicitlyUnknown am root
        (dAll.filter (isPtrOrSpanLocal localTys), dAll, unk)
    | none => ([], [], true)

def updateAliasMapForCallArgs (localTys : Std.HashMap String QualType)
    (addrTakenLocals : Std.HashSet String) (am : MoveAliasMap)
    (params? : Option (List ParamDecl)) (args : List CppExpr) : MoveAliasMap := Id.run do
  let allArgPtrKs := callArgAliasTargets localTys am params? args
  let mut ptrA := am.ptrAliases
  let mut unkA := am.mayAliasUnknown
  let mut hasUnkPtrMut := false
  let mut mutStructRoots : List String := []
  for (a, idx) in args.zipIdx do
    let skipNonPtrValParam : Bool := match params?.bind (·[idx]?) with
      | some p =>
        if p.ty.isAnyRef then p.ty.stripRef.isConst
        else if !qualTyCanStorePtrOrSpan p.ty then true
        else match p.ty.stripRef.ty with
          | .ptr inner => inner.isConst
          | _ => false
      | none => false
    if skipNonPtrValParam then continue
    let isMutRefParam : Bool := match params?.bind (·[idx]?) with
      | some p => p.ty.isAnyRef && !p.ty.stripRef.isConst
      | none => true
    let (mutTgts, roots, unk) := collectCallMutArgEffects localTys am isMutRefParam a
    mutStructRoots := mutStructRoots ++ roots
    if unk then hasUnkPtrMut := true
    for tgt in dedupStrings mutTgts do
      let filteredKs := stripSelfAliasKeys tgt allArgPtrKs
      if !filteredKs.isEmpty then
        ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) filteredKs)
      unkA := unkA.insert tgt
  if hasUnkPtrMut then
    mutStructRoots := mutStructRoots ++ addrTakenLocals.toList
    for tgt in addrTakenLocals.toList do
      if isPtrOrSpanLocal localTys tgt || isLocalRawPtrArray localTys tgt then
        let filteredKs := stripSelfAliasKeys tgt allArgPtrKs
        if !filteredKs.isEmpty then
          ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) filteredKs)
        unkA := unkA.insert tgt
  for root in dedupStrings mutStructRoots do
    let fks := syntheticFieldKeysOf am root
    if !fks.isEmpty then
      for fk in fks do
        let filteredKs := stripSelfAliasKeys fk allArgPtrKs
        if !filteredKs.isEmpty then
          ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) filteredKs)
        unkA := unkA.insert fk
    if !isPtrOrSpanLocal localTys root then
      unkA := unkA.insert s!"{root}.*"
  return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }

end LeanQbe.T.Frontend.C0.Cpp
