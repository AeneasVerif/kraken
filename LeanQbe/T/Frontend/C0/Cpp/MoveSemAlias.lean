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

private def listIsPrefixOf {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && listIsPrefixOf as bs

private def dedupConflictKeys (ks : List MoveConflictKey) : List MoveConflictKey := Id.run do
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

private def mergeKeyLists (xs ys : List MoveConflictKey) : List MoveConflictKey :=
  ys.foldl (fun acc k =>
    if acc.contains k then acc
    else match k with
      | .derefElem r none fs =>
        let acc' := acc.filter fun
          | .derefElem r2 _ fs2 => !(r2 == r && fs2 == fs)
          | _ => true
        acc' ++ [k]
      | .derefElem r (some o2) fs =>
        if acc.contains (.derefElem r none fs) then acc
        else
          let conflictsPrev := acc.any fun
            | .derefElem r1 (some o1) fs1 => r1 == r && fs1 == fs && o1 != o2
            | .wholeVar r1 => r1 == r && fs.isEmpty && o2 != 0
            | _ => false
          if conflictsPrev then
            let acc' := acc.filter fun
              | .derefElem r1 _ fs1 => !(r1 == r && fs1 == fs)
              | _ => true
            acc' ++ [.derefElem r none fs]
          else acc ++ [k]
      | .wholeVar r =>
        let hasNonZeroDeref := acc.any fun
          | .derefElem r1 (some o1) [] => r1 == r && o1 != 0
          | _ => false
        if hasNonZeroDeref then
          let acc' := acc.filter fun
            | .derefElem r1 (some _) [] => r1 != r
            | _ => true
          let acc'' :=
            if acc'.contains (.derefElem r none []) then acc' else acc' ++ [.derefElem r none []]
          acc'' ++ [k]
        else acc ++ [k]
      | _ => acc ++ [k]) xs

private def mergeAliasMapField (a b : Std.HashMap String (List MoveConflictKey)) :
    Std.HashMap String (List MoveConflictKey) := Id.run do
  let mut out := a
  for (k, vb) in b.toList do
    match out.get? k with
    | some va => out := out.insert k (mergeKeyLists va vb)
    | none => out := out.insert k vb
  return out

private def unionStrSet (a b : Std.HashSet String) : Std.HashSet String :=
  b.toList.foldl Std.HashSet.insert a

private def strSetEq (a b : Std.HashSet String) : Bool :=
  a.size == b.size && a.toList.all b.contains

def mergeMoveAliasMaps (a b : MoveAliasMap) : MoveAliasMap := Id.run do
  let mut unk := unionStrSet a.mayAliasUnknown b.mayAliasUnknown
  for (k, _) in a.ptrAliases.toList do
    if !b.ptrAliases.contains k then unk := unk.insert k
  for (k, _) in b.ptrAliases.toList do
    if !a.ptrAliases.contains k then unk := unk.insert k
  for (k, _) in a.refAliases.toList do
    if !b.refAliases.contains k then unk := unk.insert k
  for (k, _) in b.refAliases.toList do
    if !a.refAliases.contains k then unk := unk.insert k
  return {
    refAliases := mergeAliasMapField a.refAliases b.refAliases
    ptrAliases := mergeAliasMapField a.ptrAliases b.ptrAliases
    capAliases := mergeAliasMapField a.capAliases b.capAliases
    mayAliasUnknown := unk
  }

private def aliasMapFieldEq (a b : Std.HashMap String (List MoveConflictKey)) : Bool :=
  a.size == b.size && a.toList.all fun (k, va) =>
    match b.get? k with
    | some vb => va.all (vb.contains ·) && vb.all (va.contains ·)
    | none => false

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
    Std.HashMap String α :=
  let pfx := s!"{nm}."
  m.toList.foldl (fun acc (k, _) =>
    if k == nm || k.startsWith pfx then acc.erase k else acc) m

private def eraseSetAndSynthFields (s : Std.HashSet String) (nm : String) :
    Std.HashSet String :=
  let pfx := s!"{nm}."
  s.toList.foldl (fun acc k =>
    if k == nm || k.startsWith pfx then acc.erase k else acc) s

private def syntheticFieldKeysOf (am : MoveAliasMap) (root : String) : List String :=
  let pfx := s!"{root}."
  let fromPtr := am.ptrAliases.toList.filterMap fun (k, _) =>
    if k.startsWith pfx then some k else none
  let fromCap := am.capAliases.toList.filterMap fun (k, _) =>
    if k.startsWith pfx then some k else none
  let fromUnk := am.mayAliasUnknown.toList.filter fun k => k.startsWith pfx
  dedupStrings (fromPtr ++ fromCap ++ fromUnk)

def MoveAliasMap.eraseVar (am : MoveAliasMap) (nm : String) : MoveAliasMap := {
  refAliases := eraseKeyAndSynthFields am.refAliases nm
  ptrAliases := eraseKeyAndSynthFields am.ptrAliases nm
  capAliases := eraseKeyAndSynthFields am.capAliases nm
  mayAliasUnknown := eraseSetAndSynthFields am.mayAliasUnknown nm
}

def restoreShadowedAliasMap (outer cur : MoveAliasMap) (shadowed : MoveEnv) : MoveAliasMap :=
  Id.run do
    let mut refA := cur.refAliases
    let mut ptrA := cur.ptrAliases
    let mut capA := cur.capAliases
    let mut unk := cur.mayAliasUnknown
    for (nm, _) in shadowed.toList do
      refA := eraseKeyAndSynthFields refA nm
      ptrA := eraseKeyAndSynthFields ptrA nm
      capA := eraseKeyAndSynthFields capA nm
      unk := eraseSetAndSynthFields unk nm
      let pfx := s!"{nm}."
      for (k, v) in outer.refAliases.toList do
        if k == nm || k.startsWith pfx then refA := refA.insert k v
      for (k, v) in outer.ptrAliases.toList do
        if k == nm || k.startsWith pfx then ptrA := ptrA.insert k v
      for (k, v) in outer.capAliases.toList do
        if k == nm || k.startsWith pfx then capA := capA.insert k v
      for k in outer.mayAliasUnknown.toList do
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
    r1 == r2 && (listIsPrefixOf f1 f2 || listIsPrefixOf f2 f1)
  | .derefElem r1 o1 f1, .derefElem r2 o2 f2 =>
    r1 == r2 &&
    (match o1, o2 with | some a, some b => a == b | _, _ => true) &&
    (listIsPrefixOf f1 f2 || listIsPrefixOf f2 f1)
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

private def fieldChainIsTrackedPtr (am : MoveAliasMap) (r : String) (fs : List String) : Bool :=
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

private def isInlineArrayBaseExpr (sym? : Option SymbolTable) (encl? : Option String)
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
      | some (r, fs), some am => !fs.isEmpty && !fieldChainIsTrackedPtr am r fs
      | _, _ => false

private partial def directElemChainExpr? (sym? : Option SymbolTable := none)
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

private partial def directElemChainLVal? (sym? : Option SymbolTable := none)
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

private def wildBracketVariant? (fk : String) : Option String :=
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

private def ptrAliasesLookup (am : MoveAliasMap) (fk : String) : List MoveConflictKey :=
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

private def hasTrackedPtrAlias (am : MoveAliasMap) (fk : String) : Bool :=
  am.ptrAliases.contains fk ||
  (wildBracketVariant? fk).any am.ptrAliases.contains ||
  ((fk.splitOn "[*]").length > 1 &&
    am.ptrAliases.toList.any fun (k, _) => wildBracketVariant? k == some fk)

private def segMatchesWild (a b : String) : Bool :=
  a == b ||
  (a.startsWith "[" && a.endsWith "]" && b.startsWith "[" && b.endsWith "]" &&
    (a == "[*]" || b == "[*]"))

private def matchWildPrefixRel? (pfx fk : String) : Option (String × Bool) :=
  let pParts := pfx.splitOn "."
  let fParts := fk.splitOn "."
  if fParts.length > pParts.length &&
      (List.zip pParts fParts).all (fun (a, b) => segMatchesWild a b) then
    let rel := String.intercalate "." (fParts.drop pParts.length)
    let viaWild := fParts.take pParts.length != pParts
    some (rel, viaWild)
  else none

private def sameWildKeyShape (a b : String) : Bool :=
  let ap := a.splitOn "."
  let bp := b.splitOn "."
  ap.length == bp.length && (List.zip ap bp).all (fun (x, y) => segMatchesWild x y)

private def unknownWildPrefixMatch (am : MoveAliasMap) (fk : String) : Bool :=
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

private def appendFieldPath (k : MoveConflictKey) (fs : List String) : MoveConflictKey :=
  if fs.isEmpty then k
  else match k with
    | .wholeVar r => if fs.length > 8 then .wholeVar r else .fieldPath r fs
    | .fieldPath r fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 8 then .wholeVar r else .fieldPath r comb
    | .derefElem r off? fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 8 then .derefElem r off? [] else .derefElem r off? comb
    | .dotRoot r => .dotRoot r

private def toDotRootKey : MoveConflictKey → MoveConflictKey
  | .wholeVar r => .dotRoot r
  | other => other

/-- Expand a `MoveConflictKey` transitively through `refAliases`, `ptrAliases`, and `capAliases`
using visited-set BFS that widens revisited `.derefElem` offsets to `none` (preventing exponential
blowup on alias cycles or pointer-arithmetic self-cycles like `p = p + 1`). -/
def expandConflictKey (am : MoveAliasMap) (k : MoveConflictKey) (fuel : Nat := 8)
    (includeCap : Bool := true) : List MoveConflictKey := Id.run do
  let step (cur : MoveConflictKey) : List MoveConflictKey :=
    match cur with
    | .wholeVar nm =>
      am.refAliases.getD nm [] ++ am.ptrAliases.getD nm [] ++
        (if includeCap then am.capAliases.getD nm [] else [])
    | .dotRoot nm =>
      let base := synthFieldRoot nm
      let baseDot := if base != nm then [.dotRoot base] else []
      baseDot ++ (am.refAliases.getD base []).map toDotRootKey
    | .fieldPath r fs =>
      let refKs := (am.refAliases.getD r []).map fun ak => appendFieldPath ak fs
      if includeCap then refKs ++ capAliasesLookup am (synthFieldKey r fs) else refKs
    | .derefElem r off? fs =>
      let refKs := (am.refAliases.getD r []).filterMap fun
        | .wholeVar r2 => some (.derefElem r2 off? fs)
        | _ => none
      let fieldRefKs := match r.splitOn "." with
        | base :: fld1 :: rest =>
          let pathFlds := fld1 :: rest
          (am.refAliases.getD base []).flatMap fun
            | .wholeVar base2 => [.derefElem (synthFieldKey base2 pathFlds) off? fs]
            | .fieldPath base2 fs2 => [.derefElem (synthFieldKey base2 (fs2 ++ pathFlds)) off? fs]
            | .derefElem pBase pOff? pFs =>
              if pOff? == some 0 || pOff?.isNone then
                (am.ptrAliases.getD pBase []).filterMap fun
                  | .wholeVar b2 => some (.derefElem (synthFieldKey b2 (pFs ++ pathFlds)) off? fs)
                  | .fieldPath b2 bfs =>
                    some (.derefElem (synthFieldKey b2 (bfs ++ pFs ++ pathFlds)) off? fs)
                  | _ => none
              else []
            | _ => []
        | _ => []
      let ptrKs := (ptrAliasesLookup am r).filterMap fun ak =>
        match ak with
        | .derefElem baseR baseOff? [] =>
          some (.derefElem baseR (addOptInt baseOff? off?) fs)
        | .wholeVar baseR =>
          if off? == some 0 then some (appendFieldPath (.wholeVar baseR) fs)
          else some (.derefElem baseR off? fs)
        | _ =>
          if off? == some 0 || off?.isNone then some (appendFieldPath ak fs)
          else none
      let capKs :=
        if includeCap then
          let seg := match off? with | some i => s!"[{i}]" | none => "[*]"
          capAliasesLookup am (synthFieldKey r (seg :: fs))
        else []
      refKs ++ fieldRefKs ++ ptrKs ++ capKs
  let mut seenSet : Std.HashSet MoveConflictKey := ({} : Std.HashSet _).insert k
  let mut seenList : Array MoveConflictKey := #[k]
  let mut seenDeref : Std.HashMap (String × List String) (Option Int) :=
    match k with
    | .derefElem r off? fs => ({} : Std.HashMap _ _).insert (r, fs) off?
    | _ => {}
  let mut frontier : List MoveConflictKey := [k]
  for _ in [:fuel] do
    if frontier.isEmpty then break
    let mut nextF : List MoveConflictKey := []
    for cur in frontier do
      for nxt in step cur do
        match nxt with
        | .derefElem r off? fs =>
          match seenDeref.get? (r, fs) with
          | none =>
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
        | _ =>
          if !seenSet.contains nxt then
            seenSet := seenSet.insert nxt
            seenList := seenList.push nxt
            nextF := nxt :: nextF
    frontier := nextF
  return seenList.toList

def expandDerefBaseChains (am : MoveAliasMap) (root : String) (off? : Option Int)
    (localTys : Std.HashMap String QualType := {}) : List (String × List String) :=
  (expandConflictKey am (.derefElem root off? []) (includeCap := false)).filterMap fun
    | .wholeVar b => some (b, [])
    | .fieldPath b fs => some (b, fs)
    | .derefElem r idx? fs =>
      if (localTys.get? r).any (fun qt => qt.stripRef.ty matches .array _ _) then
        let seg := match idx? with | some i => s!"[{i}]" | none => "[*]"
        some (synthFieldKey r (seg :: fs), [])
      else none
    | _ => none

def expandArrowFieldDerefKeys (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (ptr : CppExpr) (tailFlds : List String) : Option (List MoveConflictKey) :=
  (unwrapArrowFieldChain? localTys ptr).map fun (baseR, baseOff?, midFlds) =>
    let bases := expandDerefBaseChains am baseR baseOff? localTys
    dedupConflictKeys (bases.flatMap fun (b, bfs) =>
      expandConflictKey am (.derefElem (synthFieldKey b (bfs ++ midFlds)) (some 0) tailFlds)
        (includeCap := false))

/-- True iff `root` (a pointer variable or synthetic `pb.p` / `r.p` field key) was explicitly
marked unknown in `am.mayAliasUnknown` (or its owning struct was mutated via `"base.*"`). -/
partial def derefRootExplicitlyUnknown (am : MoveAliasMap) (root : String)
    (fuel : Nat := 8) : Bool :=
  if fuel == 0 then true
  else if am.mayAliasUnknown.contains root || am.mayAliasUnknown.contains s!"{root}.*" ||
      unknownWildPrefixMatch am root then true
  else if hasTrackedPtrAlias am root then false
  else if am.refAliases.contains root then
    (am.refAliases.getD root []).any fun
      | .wholeVar r2 => derefRootExplicitlyUnknown am r2 (fuel - 1)
      | .fieldPath r2 fs2 => derefRootExplicitlyUnknown am (synthFieldKey r2 fs2) (fuel - 1)
      | _ => false
  else match root.splitOn "." with
    | base :: fld1 :: rest =>
      let pathFlds := fld1 :: rest
      if am.mayAliasUnknown.contains base then true
      else if am.refAliases.contains base then
        let tgts := am.refAliases.getD base []
        tgts.any fun
          | .wholeVar b2 =>
            derefRootExplicitlyUnknown am (synthFieldKey b2 pathFlds) (fuel - 1)
          | .fieldPath b2 fs2 =>
            derefRootExplicitlyUnknown am (synthFieldKey b2 (fs2 ++ pathFlds)) (fuel - 1)
          | _ => true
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
    tgts.isEmpty || tgts.any fun
      | .wholeVar r2 => derefRootMayBeUnknown env am r2 (fuel - 1)
      | _ => true
  else match root.splitOn "." with
    | base :: fld1 :: rest =>
      let pathFlds := fld1 :: rest
      if am.mayAliasUnknown.contains base then true
      else if am.refAliases.contains base then
        let tgts := am.refAliases.getD base []
        tgts.isEmpty || tgts.any fun
          | .wholeVar b2 =>
            derefRootMayBeUnknown env am (synthFieldKey b2 pathFlds) (fuel - 1)
          | .fieldPath b2 fs2 =>
            derefRootMayBeUnknown env am (synthFieldKey b2 (fs2 ++ pathFlds)) (fuel - 1)
          | _ => true
      else true
    | _ => true

partial def exprAccessKey? (localTys : Std.HashMap String QualType := {})
    (e : CppExpr) (am? : Option MoveAliasMap := none) : Option MoveConflictKey :=
  match e with
  | .var nm => some (.wholeVar nm)
  | .thisExpr => some (.wholeVar "__this__")
  | .unary .deref sub =>
    (unwrapPtrArithRoot? localTys sub).map fun (nm, off?) => .derefElem nm off? []
  | .arrow .thisExpr fld => some (.fieldPath "__this__" [fld])
  | .arrow ptr fld =>
    (unwrapPtrArithRoot? localTys ptr).map fun (nm, off?) => .derefElem nm off? [fld]
  | .index (.field b fld) idxE =>
    match directFieldChainExpr? (.field b fld), am? with
    | some (r, fs), some am =>
      if fieldChainIsTrackedPtr am r fs then
        some (.derefElem (synthFieldKey r fs) (constIntLitOf? idxE) [])
      else exprAccessKey? localTys (.field b fld) am?
    | _, _ => exprAccessKey? localTys (.field b fld) am?
  | .index (.arrow p fld) _ => exprAccessKey? localTys (.arrow p fld) am?
  | .index arr idxE =>
    (unwrapPtrArithRoot? localTys arr).map fun (nm, baseOff?) =>
      .derefElem nm (addOptInt baseOff? (constIntLitOf? idxE)) []
  | .stdCall "__cpp_span_idx" _ [sp, idxE] | .stdCall "__cpp_span_at" _ [sp, idxE] =>
    (unwrapPtrArithRoot? localTys sp).map fun (nm, baseOff?) =>
      .derefElem nm (addOptInt baseOff? (constIntLitOf? idxE)) []
  | .field b fld =>
    match exprAccessKey? localTys b am? with
    | some (.wholeVar r) => some (.fieldPath r [fld])
    | some (.fieldPath r fs) => some (.fieldPath r (fs ++ [fld]))
    | some (.derefElem r off? fs) => some (.derefElem r off? (fs ++ [fld]))
    | _ => none
  | _ => none

mutual
  private partial def collectPtrArithOffKeys (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) : CppExpr → List MoveConflictKey
    | .var _ => []
    | .binary .add l r =>
      match constIntLitOf? r with
      | some _ => collectPtrArithOffKeys localTys am l
      | none =>
        match constIntLitOf? l with
        | some _ => collectPtrArithOffKeys localTys am r
        | none =>
          match unwrapPtrArithRoot? localTys l, unwrapPtrArithRoot? localTys r with
          | some (nmL, _), _ =>
            if isPtrLikeVar localTys nmL then
              collectPtrArithOffKeys localTys am l ++ collectReadKeysInExpr localTys am r
            else
              collectReadKeysInExpr localTys am l ++ collectPtrArithOffKeys localTys am r
          | none, _ =>
            collectReadKeysInExpr localTys am l ++ collectPtrArithOffKeys localTys am r
    | .binary .sub l r =>
      collectPtrArithOffKeys localTys am l ++ collectReadKeysInExpr localTys am r
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s =>
      collectPtrArithOffKeys localTys am s
    | .stdCall "__cpp_span_data" _ [sp] => collectPtrArithOffKeys localTys am sp
    | _ => []

  partial def collectReadKeysInExpr (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (e : CppExpr) : List MoveConflictKey :=
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
    | .qualVar _ _ | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => []
    | .var nm => expandConflictKey am (.wholeVar nm)
    | .thisExpr => [.wholeVar "__this__"]
    | .unary .deref sub =>
      match unwrapPtrArithRoot? localTys sub with
      | some (nm, off?) =>
        expandConflictKey am (.derefElem nm off? []) ++
          expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am sub
      | none =>
        match expandArrowFieldDerefKeys localTys am sub [] with
        | some ks => ks ++ collectReadKeysInExpr localTys am sub
        | none => collectReadKeysInExpr localTys am sub
    | .unary _ s | .cast _ s | .staticCast _ s | .reinterpretCast _ s
    | .stdMove s | .optSome _ s | .expErr _ _ s => collectReadKeysInExpr localTys am s
    | .expOk _ _ (some s) => collectReadKeysInExpr localTys am s
    | .expOk _ _ none | .optNone _ => []
    | .arrow .thisExpr fld => [.fieldPath "__this__" [fld]]
    | .arrow ptr fld =>
      match unwrapPtrArithRoot? localTys ptr with
      | some (nm, off?) =>
        expandConflictKey am (.derefElem nm off? [fld]) ++
          expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am ptr
      | none =>
        match expandArrowFieldDerefKeys localTys am ptr [fld] with
        | some ks => ks ++ collectReadKeysInExpr localTys am ptr
        | none => collectReadKeysInExpr localTys am ptr
    | .field b fld =>
      match exprAccessKey? localTys (.field b fld) with
      | some k =>
        let extra := match b with
          | .index a idxE =>
            let baseKs := match unwrapPtrArithRoot? localTys a with
              | some (nm, _) => expandConflictKey am (.dotRoot nm)
              | none => []
            baseKs ++ collectPtrArithOffKeys localTys am a ++
              collectReadKeysInExpr localTys am idxE
          | .stdCall "__cpp_span_idx" _ [sp, idxE]
          | .stdCall "__cpp_span_at" _ [sp, idxE] =>
            let baseKs := match unwrapPtrArithRoot? localTys sp with
              | some (nm, _) => expandConflictKey am (.dotRoot nm)
              | none => []
            baseKs ++ collectReadKeysInExpr localTys am idxE
          | .unary .deref sub | .arrow sub _ =>
            let baseKs := match unwrapPtrArithRoot? localTys sub with
              | some (nm, _) => expandConflictKey am (.dotRoot nm)
              | none => []
            baseKs ++ collectPtrArithOffKeys localTys am sub
          | _ => []
        expandConflictKey am k ++ extra
      | none => collectReadKeysInExpr localTys am b
    | .index a i =>
      match unwrapPtrArithRoot? localTys a with
      | some (nm, baseOff?) =>
        let k := MoveConflictKey.derefElem nm (addOptInt baseOff? (constIntLitOf? i)) []
        expandConflictKey am k ++ expandConflictKey am (.dotRoot nm) ++
          collectPtrArithOffKeys localTys am a ++ collectReadKeysInExpr localTys am i
      | none => collectReadKeysInExpr localTys am a ++ collectReadKeysInExpr localTys am i
    | .stdCall "__cpp_span_idx" _ [sp, i] | .stdCall "__cpp_span_at" _ [sp, i] =>
      match unwrapPtrArithRoot? localTys sp with
      | some (nm, baseOff?) =>
        let k := MoveConflictKey.derefElem nm (addOptInt baseOff? (constIntLitOf? i)) []
        expandConflictKey am k ++ expandConflictKey am (.dotRoot nm) ++
          collectReadKeysInExpr localTys am i
      | none => collectReadKeysInExpr localTys am sp ++ collectReadKeysInExpr localTys am i
    | .binary _ l r | .spanMake _ l r =>
      collectReadKeysInExpr localTys am l ++ collectReadKeysInExpr localTys am r
    | .ternary c t f =>
      collectReadKeysInExpr localTys am c ++ collectReadKeysInExpr localTys am t ++
        collectReadKeysInExpr localTys am f
    | .call _ _ as | .stdCall _ _ as | .ctorCall _ as | .tupleLit as =>
      as.flatMap (collectReadKeysInExpr localTys am)
    | .callExpr c as | .methodCall c _ as =>
      collectReadKeysInExpr localTys am c ++ as.flatMap (collectReadKeysInExpr localTys am)
    | .arrowMethodCall ptr _ as =>
      let recvKs := match unwrapPtrArithRoot? localTys ptr with
        | some (nm, off?) =>
          expandConflictKey am (.derefElem nm off? []) ++
            expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am ptr
        | none =>
          match expandArrowFieldDerefKeys localTys am ptr [] with
          | some ks => ks ++ collectReadKeysInExpr localTys am ptr
          | none => collectReadKeysInExpr localTys am ptr
      recvKs ++ as.flatMap (collectReadKeysInExpr localTys am)
    | _ => []
end

/-- Extract the consumed target key(s) of a `std::move(inner)` operand without falsely marking
index subexpressions (e.g. `__k` in `other.m_data[__k]`) as consumed. -/
private partial def collectConsumedTargetKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (e : CppExpr) : List MoveConflictKey :=
  match exprAccessKey? localTys e (some am) with
  | some k => expandConflictKey am k (includeCap := false)
  | none =>
    match e with
    | .index arr _ => collectConsumedTargetKeys localTys am arr
    | .stdCall "__cpp_span_idx" _ [sp, _] | .stdCall "__cpp_span_at" _ [sp, _] =>
      collectConsumedTargetKeys localTys am sp
    | .field b fld =>
      match expandArrowFieldDerefKeys localTys am b [fld] with
      | some ks => if !ks.isEmpty then ks else collectConsumedTargetKeys localTys am b
      | none => collectConsumedTargetKeys localTys am b
    | .arrow p fld =>
      match expandArrowFieldDerefKeys localTys am p [fld] with
      | some ks => if !ks.isEmpty then ks else collectConsumedTargetKeys localTys am p
      | none => collectConsumedTargetKeys localTys am p
    | .unary .deref sub =>
      match expandArrowFieldDerefKeys localTys am sub [] with
      | some ks => if !ks.isEmpty then ks else collectConsumedTargetKeys localTys am sub
      | none => collectConsumedTargetKeys localTys am sub
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      collectConsumedTargetKeys localTys am s
    | .binary .add l r =>
      collectConsumedTargetKeys localTys am l ++ collectConsumedTargetKeys localTys am r
    | .binary .sub l _ => collectConsumedTargetKeys localTys am l
    | other => collectReadKeysInExpr localTys am other

partial def collectLValReadKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lv : CppLVal) : List MoveConflictKey :=
  collectReadKeysInExpr localTys am (moveLValToExpr lv)

def collectRefLValAddrReadKeys (am : MoveAliasMap) (nm : String) :
    List MoveConflictKey :=
  (am.refAliases.getD nm []).flatMap fun
    | .derefElem base _ _ | .fieldPath base _ => expandConflictKey am (.dotRoot base)
    | _ => []

partial def collectLValAddrReadKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lv : CppLVal) : List MoveConflictKey :=
  match lv with
  | .var nm => collectRefLValAddrReadKeys am nm
  | .dot (.var nm) _ => expandConflictKey am (.dotRoot nm)
  | .dot (.deref p) _ =>
    match unwrapPtrArithRoot? localTys p with
    | some (nm, off?) =>
      let targetRoots := (expandConflictKey am (.derefElem nm off? [])).map toDotRootKey
      targetRoots ++ expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am p
    | none => collectReadKeysInExpr localTys am p
  | .dot b _ => collectLValAddrReadKeys localTys am b
  | .deref p =>
    match unwrapPtrArithRoot? localTys p with
    | some (nm, _) => expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am p
    | none => collectReadKeysInExpr localTys am p
  | .arrow .thisExpr _ => []
  | .arrow p fld =>
    match unwrapPtrArithRoot? localTys p with
    | some (nm, off?) =>
      expandConflictKey am (.derefElem nm off? [fld]) ++
        expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am p
    | none => collectReadKeysInExpr localTys am p
  | .exprDot p _ => collectReadKeysInExpr localTys am p
  | .index a i =>
    let baseKs := match unwrapPtrArithRoot? localTys a with
      | some (nm, _) => expandConflictKey am (.dotRoot nm) ++ collectPtrArithOffKeys localTys am a
      | none => collectReadKeysInExpr localTys am a
    baseKs ++ collectReadKeysInExpr localTys am i

partial def collectConsumedMoveKeysInExpr (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (consume : Bool)
    (e : CppExpr) (am : MoveAliasMap := {}) : List MoveConflictKey :=
  let go (c : Bool) (x : CppExpr) :=
    collectConsumedMoveKeysInExpr sym enclosingClass? thisIsConst localTys c x am
  match e with
  | .stdMove sub0 =>
    let inner := peelStdMove sub0
    let own := if consume then collectConsumedTargetKeys localTys am inner else []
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
    let readKeys := collectReadKeysInExpr localTys am expr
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
    if isCompound then collectLValReadKeys localTys am lv
    else collectLValAddrReadKeys localTys am lv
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
    let rhsReads := collectReadKeysInExpr localTys am rhs
    for rk in rhsReads do
      if lhsCons.any (fun lck => moveKeyConflict lck rk) then
        throw (s!"cannot std::move and read '{prettyConflictKey rk}' in the same " ++
          "assignment (evaluate read before move in a separate statement)")

/-! ## 2. Alias-Map Updates for Declarations, Reassignments & Calls (`P0-18`, `P0-19`, `P0-20`) -/

private partial def peelCastsForAlias : CppExpr → CppExpr
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s => peelCastsForAlias s
  | e => e

private def accessKeyMayBeUnknown (am : MoveAliasMap) : MoveConflictKey → Bool
  | .wholeVar r | .dotRoot r | .fieldPath r _ => am.mayAliasUnknown.contains r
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

private partial def qualTyHasPtrOrSpanField (sym : SymbolTable) (qt : QualType)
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

private def conflictKeyToStructChains (localTys : Std.HashMap String QualType)
    (k : MoveConflictKey) : Option (String × List String) :=
  match k with
  | .wholeVar b => some (b, [])
  | .fieldPath b fs => some (b, fs)
  | .derefElem r (some idx) fs =>
    if (localTys.get? r).any fun qt => qt.stripRef.ty matches .array _ _ then
      some (r, s!"[{idx}]" :: fs)
    else none
  | _ => none

def isClosureOrFnRefType (sym : SymbolTable) (qt : QualType) : Bool :=
  if isFnRefStructQual qt then true
  else match classNameOfQualType? sym qt.stripRef with
    | some cls => (sym.classes.get? cls).any (·.isLambdaClosure)
    | none => false

mutual
  private partial def refTargetsOfExpr (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (e0 : CppExpr) : List MoveConflictKey × Bool :=
    let e := peelCastsForAlias (peelStdMove e0)
    match exprAccessKey? localTys e (some am) with
    | some k => (expandConflictKey am k (includeCap := false), accessKeyMayBeUnknown am k)
    | none =>
      let argRefTargets (a : CppExpr) : List MoveConflictKey :=
        let a' := peelCastsForAlias a
        if a' matches .stdMove _ | .ctorCall _ _ then []
        else match a' with
          | .unary .addrOf sub => (refTargetsOfExpr localTys am sub).1
          | _ => match exprAccessKey? localTys a' (some am) with
            | some k => expandConflictKey am k (includeCap := false)
            | none => []
      match e with
      | .ternary _ t f =>
        let (kt, ut) := refTargetsOfExpr localTys am t
        let (kf, uf) := refTargetsOfExpr localTys am f
        (dedupConflictKeys (kt ++ kf), ut || uf || kt.isEmpty || kf.isEmpty)
      | .unary .deref sub => refTargetsOfExpr localTys am sub
      | .call _ _ args | .stdCall _ _ args => (dedupConflictKeys (args.flatMap argRefTargets), true)
      | .methodCall recv _ args | .arrowMethodCall recv _ args =>
        (dedupConflictKeys ((refTargetsOfExpr localTys am recv).1 ++ args.flatMap argRefTargets),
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
        let chains := (expandConflictKey am initK (includeCap := false)).filterMap
          (conflictKeyToStructChains localTys)
        let unk := hasWild || chains.isEmpty || am.mayAliasUnknown.contains s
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
          | other => (refTargetsOfExpr localTys am other).1
      pks ++ rks)

  private partial def derefStoredPtrKey (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (k : MoveConflictKey) : List MoveConflictKey × Bool :=
    match k with
    | .wholeVar v =>
      let ks := expandConflictKey am (.derefElem v (some 0) []) (includeCap := false)
      (ks, am.mayAliasUnknown.contains v ||
        (!am.ptrAliases.contains v && !am.refAliases.contains v))
    | .fieldPath r fs =>
      let initK := if fs.isEmpty then .wholeVar r else .fieldPath r fs
      let fks := dedupStrings ((expandConflictKey am initK (includeCap := false)).filterMap
        fun ck => (conflictKeyToStructChains localTys ck).map fun (r2, fs2) =>
          synthFieldKey r2 fs2)
      let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
      let unk := fks.isEmpty || fks.any fun fk =>
        derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
      (ks, unk)
    | .derefElem baseR baseOff? fs =>
      if (localTys.get? baseR).any (fun qt => qt.stripRef.ty matches .array _ _) then
        let (seg, w) := match baseOff? with | some k => (s!"[{k}]", false) | none => ("[*]", true)
        let fk := synthFieldKey baseR (seg :: fs)
        (ptrAliasesLookup am fk, w || derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk)
      else ([], true)
    | _ => ([], true)

  private partial def ptrTargetsOfExpr (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
      (e0 : CppExpr) (sym? : Option SymbolTable := none) (encl? : Option String := none)
      (thisIsConst : Bool := false) : List MoveConflictKey × Bool :=
    let e := peelCastsForAlias e0
    match e with
    | .unary .addrOf sub =>
      match directElemChainExpr? sym? encl? thisIsConst localTys (some am) sub with
      | some (r, segs, w) =>
        let k := if segs.isEmpty then .wholeVar r else .fieldPath r segs
        (expandConflictKey am k (includeCap := false), w || accessKeyMayBeUnknown am k)
      | none =>
        match exprAccessKey? localTys sub (some am) with
        | some k => (expandConflictKey am k (includeCap := false), accessKeyMayBeUnknown am k)
        | none => (collectReadKeysInExpr localTys am sub, true)
    | .ternary _ t f =>
      let (kt, ut) := ptrTargetsOfExpr localTys am t sym? encl? thisIsConst
      let (kf, uf) := ptrTargetsOfExpr localTys am f sym? encl? thisIsConst
      (dedupConflictKeys (kt ++ kf), ut || uf || kt.isEmpty || kf.isEmpty)
    | .unary .deref sub =>
      let (subKs, subUnk) := ptrTargetsOfExpr localTys am sub sym? encl? thisIsConst
      let stepRes := subKs.map (derefStoredPtrKey localTys am)
      let ks := dedupConflictKeys (stepRes.flatMap (·.1))
      (ks, subUnk || subKs.isEmpty || stepRes.any (·.2))
    | .stdCall "__cpp_span_data" _ [sp] =>
      spanTargetsOfExpr localTys am sp sym? encl? thisIsConst
    | .call _ _ args | .stdCall _ _ args =>
      (callArgAliasTargets localTys am none args sym? encl? thisIsConst, true)
    | .methodCall recv _ args | .arrowMethodCall recv _ args =>
      (callArgAliasTargets localTys am none (recv :: args) sym? encl? thisIsConst, true)
    | .field b fld =>
      let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am b
      let fks := dedupStrings (bs.map fun (r, fs) => synthFieldKey r (fs ++ [fld]))
      let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
      let unk := bUnk || fks.isEmpty ||
        fks.any fun fk => derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
      (ks, unk)
    | .arrow p fld =>
      let (pKs, pUnk) := ptrTargetsOfExpr localTys am p sym? encl? thisIsConst
      let chains := pKs.filterMap (conflictKeyToStructChains localTys)
      let fks := dedupStrings (chains.map fun (r, fs) => synthFieldKey r (fs ++ [fld]))
      let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
      let unk := pUnk || chains.isEmpty || chains.length != pKs.length ||
        fks.any fun fk => derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
      (ks, unk)
    | .index a idxE =>
      if isInlineArrayBaseExpr sym? encl? thisIsConst localTys (some am) a then
        let (bs, bUnk) := structExprTargetChains sym? encl? thisIsConst localTys am a
        let (seg, isW) := match constIntLitOf? idxE with
          | some k => (s!"[{k}]", false) | none => ("[*]", true)
        let fks := dedupStrings (bs.map fun (r, fs) => synthFieldKey r (fs ++ [seg]))
        let ks := dedupConflictKeys (fks.flatMap (ptrAliasesLookup am))
        let unk := bUnk || isW || fks.isEmpty ||
          fks.any fun fk => derefRootExplicitlyUnknown am fk || !hasTrackedPtrAlias am fk
        (ks, unk)
      else
        match unwrapPtrArithRoot? localTys e with
        | some (srcPtr, off?) =>
          let rawKs := expandConflictKey am (.derefElem srcPtr off? []) (includeCap := false)
          let hasUnk := am.mayAliasUnknown.contains srcPtr ||
            (!am.ptrAliases.contains srcPtr && !am.refAliases.contains srcPtr)
          (rawKs, hasUnk)
        | none =>
          let (aKs, aUnk) := ptrTargetsOfExpr localTys am a sym? encl? thisIsConst
          (aKs, aUnk || (constIntLitOf? idxE).isNone)
    | _ =>
      match unwrapPtrArithRoot? localTys e with
      | some (srcPtr, off?) =>
        let rawKs := expandConflictKey am (.derefElem srcPtr off? []) (includeCap := false)
        let ks := dedupConflictKeys (rawKs.map fun
          | .derefElem baseR (some 0) [] =>
            if !isPtrLikeVar localTys baseR && !am.ptrAliases.contains baseR &&
                !am.refAliases.contains baseR then
              .wholeVar baseR
            else .derefElem baseR (some 0) []
          | other => other)
        let hasUnk := am.mayAliasUnknown.contains srcPtr ||
          (!am.ptrAliases.contains srcPtr && !am.refAliases.contains srcPtr)
        (ks, hasUnk)
      | none =>
        match e with
        | .binary .add l r =>
          if (constIntLitOf? r).isSome then
            ptrTargetsOfExpr localTys am l sym? encl? thisIsConst
          else if (constIntLitOf? l).isSome then
            ptrTargetsOfExpr localTys am r sym? encl? thisIsConst
          else
            let (kl, _) := ptrTargetsOfExpr localTys am l sym? encl? thisIsConst
            let (kr, _) := ptrTargetsOfExpr localTys am r sym? encl? thisIsConst
            (dedupConflictKeys (kl ++ kr), true)
        | .binary .sub l _ =>
          ptrTargetsOfExpr localTys am l sym? encl? thisIsConst
        | _ => ([], true)

  private partial def spanTargetsOfExpr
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
      | none => (collectReadKeysInExpr localTys am0 sp, true)
    | .methodCall recv _ _ | .arrowMethodCall recv _ _ =>
      match unwrapPtrArithRoot? localTys recv with
      | some (src, _) =>
        let ks := dedupConflictKeys (.derefElem src none [] :: am0.ptrAliases.getD src [])
        (ks, true)
      | none => (collectReadKeysInExpr localTys am0 recv, true)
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

private partial def ptrDerefIsExplicitUnknown (sym? : Option SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (ptr0 : CppExpr) : Bool :=
  let ptr := peelCastsForAlias ptr0
  match ptr with
  | .var nm => derefRootExplicitlyUnknown am nm
  | .unary .addrOf sub =>
    match exprAccessKey? localTys sub (some am) with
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
      let (subKs, _) := ptrTargetsOfExpr localTys am sub sym? encl? thisIsConst
      subKs.any fun k => match conflictKeyToStructChains localTys k with
        | some (r, fs) => derefRootExplicitlyUnknown am (synthFieldKey r fs)
        | none => false
  | .field b fld =>
    match directElemChainExpr? sym? encl? thisIsConst localTys (some am) (.field b fld) with
    | some (s, segs, hasWild) =>
      if (localTys.get? s).any (·.isAnyRef) || am.refAliases.contains s then
        let initK := .fieldPath s segs
        let chains := (expandConflictKey am initK (includeCap := false)).filterMap
          (conflictKeyToStructChains localTys)
        am.mayAliasUnknown.contains s ||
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
      let (pKs, _) := ptrTargetsOfExpr localTys am p sym? encl? thisIsConst
      pKs.any fun k => match conflictKeyToStructChains localTys k with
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
    (ptr : CppExpr) (tailFlds : List String) : List MoveConflictKey × Bool :=
  let (baseKs, _) := ptrTargetsOfExpr localTys am ptr (some sym) encl? thisIsConst
  let isUnk := ptrDerefIsExplicitUnknown (some sym) encl? thisIsConst localTys am ptr
  let appendTail (k : MoveConflictKey) : MoveConflictKey :=
    if tailFlds.isEmpty then k
    else match k with
      | .wholeVar r => .fieldPath r tailFlds
      | .fieldPath r fs => .fieldPath r (fs ++ tailFlds)
      | .derefElem r off? fs => .derefElem r off? (fs ++ tailFlds)
      | .dotRoot r => .dotRoot r
  let expanded := dedupConflictKeys (baseKs.flatMap fun k =>
    expandConflictKey am (appendTail k) (includeCap := false))
  (expanded, isUnk)

private def isPureAliasLiteral : CppExpr → Bool
  | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => true
  | _ => false

private def stripSelfAliasKeys (nm : String) (ks : List MoveConflictKey) : List MoveConflictKey :=
  ks.filter fun
    | .wholeVar r | .dotRoot r | .fieldPath r _ | .derefElem r _ _ => r != nm

private def copyStructAliasMap (am0 am : MoveAliasMap) (dstRoot : String) (dstSegs : List String)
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
        for (k, _) in ptrA.toList do
          if k == dstPfx || k.startsWith dstDot then ptrA := ptrA.erase k
        for (k, _) in capA.toList do
          if k == dstPfx || k.startsWith dstDot then capA := capA.erase k
        for k in unkA.toList do
          if k == dstPfx || k.startsWith dstDot then unkA := unkA.erase k
    let multi := srcs.length > 1
    let mut copiedAny := false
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
      for u in am0.mayAliasUnknown.toList do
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

private def closureClassOfQual? (sym : SymbolTable) (qt : QualType) : Option ClassInfo :=
  match classNameOfQualType? sym qt.stripRef with
  | some cls =>
    match sym.classes.get? cls with
    | some ci => if ci.isLambdaClosure then some ci else none
    | none => none
  | none => none

private def capAliasesOfAccessedVar (am : MoveAliasMap) (nm : String) : List MoveConflictKey :=
  let direct := am.capAliases.getD nm []
  let viaRefs := (am.refAliases.getD nm []).flatMap fun
    | .wholeVar r => am.capAliases.getD r []
    | .fieldPath r fs => capAliasesLookup am (synthFieldKey r fs)
    | _ => []
  let viaBfs := (expandRefAliasWholeVars am nm).flatMap fun r => am.capAliases.getD r []
  dedupConflictKeys (direct ++ viaRefs ++ viaBfs)

private def resolveCapLeafKeys (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (k : MoveConflictKey) : List String × List String × Bool :=
  let arrElemKey (r : String) (off? : Option Int) (fs : List String) : Option String :=
    if (localTys.get? r).any (fun qt => qt.stripRef.ty matches .array _ _) then
      let seg := match off? with | some i => s!"[{i}]" | none => "[*]"
      some (synthFieldKey r (seg :: fs))
    else none
  let fieldChains (r : String) (fs : List String) :=
    if (localTys.get? r).any (·.isAnyRef) || am.refAliases.contains r then
      (expandConflictKey am (.fieldPath r fs) (includeCap := false)).filterMap
        (conflictKeyToStructChains localTys)
    else [(r, fs)]
  match k with
  | .wholeVar r => ([r], [], derefRootExplicitlyUnknown am r)
  | .fieldPath r fs =>
    let chains := fieldChains r fs
    let fks := chains.map fun (r2, fs2) => synthFieldKey r2 fs2
    let unk := am.mayAliasUnknown.contains r || chains.isEmpty ||
      fks.any (derefRootExplicitlyUnknown am)
    ([], fks, unk)
  | .derefElem r off? fs =>
    match arrElemKey r off? fs with
    | some fk => ([], [fk], derefRootExplicitlyUnknown am fk)
    | none =>
      let expanded := expandConflictKey am (.derefElem r off? fs) (includeCap := false)
      let vars := expanded.filterMap fun | .wholeVar r2 => some r2 | _ => none
      let fks := expanded.filterMap fun
        | .fieldPath r2 fs2 => some (synthFieldKey r2 fs2)
        | .derefElem r2 o2? fs2 => arrElemKey r2 o2? fs2
        | _ => none
      let unk := derefRootExplicitlyUnknown am r || vars.any (derefRootExplicitlyUnknown am) ||
        fks.any (derefRootExplicitlyUnknown am)
      (dedupStrings vars, dedupStrings fks, unk)
  | _ => ([], [], false)

private def capAliasesAndUnkForAccessKey (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (k : MoveConflictKey) : List MoveConflictKey × Bool :=
  let (vars, fks, unk) := resolveCapLeafKeys localTys am0 k
  let ks := vars.flatMap (capAliasesOfAccessedVar am0) ++ fks.flatMap (capAliasesLookup am0)
  (dedupConflictKeys ks, unk)

private def callArgsCapAliasKeys (sym : SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
    (args : List CppExpr) (capFn : QualType → CppExpr → List MoveConflictKey) :
    List MoveConflictKey :=
  let nonClosureArgs := args.filter fun a =>
    !(inferMoveExprTyIn sym encl? thisIsConst localTys a).any (isClosureOrFnRefType sym ·)
  let raw := callArgAliasTargets localTys am0 none nonClosureArgs (some sym) encl? thisIsConst
  let capKs := args.flatMap fun a =>
    match inferMoveExprTyIn sym encl? thisIsConst localTys a with
    | some aTy => if isClosureOrFnRefType sym aTy then capFn aTy a else []
    | none => []
  dedupConflictKeys (raw ++ capKs)

mutual
  private partial def capKeysForClosureCtor (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ci : ClassInfo) (capArgs : List CppExpr) : List MoveConflictKey :=
    if ci.fields.length != capArgs.length then
      dedupConflictKeys (capArgs.flatMap (collectReadKeysInExpr localTys am0))
    else
      dedupConflictKeys <| (ci.fields.zip capArgs).flatMap fun (fld, arg) =>
        let fty := fld.ty.stripRef
        if fty.isPtr then
          let (pks, _) := ptrTargetsOfExpr localTys am0 arg (some sym) encl? thisIsConst
          if !pks.isEmpty then pks
          else match peelCastsForAlias arg with
            | .thisExpr | .arrow .thisExpr _ => collectReadKeysInExpr localTys am0 arg
            | _ => []
        else if fty.ty matches .span _ then
          (spanTargetsOfExpr localTys am0 arg (some sym) encl? thisIsConst).1
        else if isClosureOrFnRefType sym fty then
          closureCapAliasesForExpr sym encl? thisIsConst localTys am0 fty arg
        else if qualTyHasPtrOrSpanField sym fty then
          let arg1 := peelCastsForAlias (peelStdMove arg)
          let (chains, _) :=
            structExprTargetChains (some sym) encl? thisIsConst localTys am0 arg1
          if !chains.isEmpty then
            chains.flatMap fun (r, fs) =>
              let pfx := synthFieldKey r fs
              let fks := pfx :: (syntheticFieldKeysOf am0 r).filter fun k =>
                k == pfx || k.startsWith s!"{pfx}."
              fks.flatMap fun fk => ptrAliasesLookup am0 fk ++ capAliasesLookup am0 fk
          else match arg1 with
            | .call _ _ cArgs | .stdCall _ _ cArgs | .ctorCall _ cArgs =>
              callArgsCapAliasKeys sym encl? thisIsConst localTys am0 cArgs
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0)
            | .methodCall recv _ cArgs | .arrowMethodCall recv _ cArgs =>
              callArgsCapAliasKeys sym encl? thisIsConst localTys am0 (recv :: cArgs)
                (closureCapAliasesForExpr sym encl? thisIsConst localTys am0)
            | _ => []
        else []

  private partial def closureCapAliasesWithUnk (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ty : QualType) (e : CppExpr) : List MoveConflictKey × Bool :=
    let go (x : CppExpr) := (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty x).1
    let e1 := peelCastsForAlias (peelStdMove e)
    let fallbackAccess (expr : CppExpr) : List MoveConflictKey × Bool :=
      match exprAccessKey? localTys expr (some am0) with
      | some (.wholeVar r) =>
        if (localTys.get? r).any (isClosureOrFnRefType sym) then
          (dedupConflictKeys (capAliasesOfAccessedVar am0 r), derefRootExplicitlyUnknown am0 r)
        else
          (dedupConflictKeys (collectReadKeysInExpr localTys am0 expr),
            derefRootExplicitlyUnknown am0 r)
      | some k => capAliasesAndUnkForAccessKey localTys am0 k
      | none =>
        match expr with
        | .field b fld =>
          let (bs, bUnk) := structExprTargetChains (some sym) encl? thisIsConst localTys am0 b
          let res := bs.map fun (r, fs) =>
            capAliasesAndUnkForAccessKey localTys am0 (.fieldPath r (fs ++ [fld]))
          (dedupConflictKeys (res.flatMap (·.1)), bUnk || bs.isEmpty || res.any (·.2))
        | .arrow p fld =>
          let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p [fld]
          let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
          (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
        | _ =>
          (dedupConflictKeys (collectReadKeysInExpr localTys am0 expr),
            ptrDerefIsExplicitUnknown (some sym) encl? thisIsConst localTys am0 expr)
    if isFnRefStructQual ty then
      match e1 with
      | .call [fn] _ args =>
        if fn.startsWith fnRefBindNullPfx || fn.startsWith fnRefBindStaticPfx then
          ([], false)
        else if fn.startsWith fnRefBindTempPfx then
          let ks := dedupConflictKeys <| args.flatMap fun a =>
            match peelCastsForAlias (peelStdMove a) with
            | .ctorCall cTy cArgs =>
              match closureClassOfQual? sym cTy with
              | some ci => capKeysForClosureCtor sym encl? thisIsConst localTys am0 ci cArgs
              | none => collectReadKeysInExpr localTys am0 a
            | _ => collectReadKeysInExpr localTys am0 a
          (ks, false)
        else if fn.startsWith fnRefBindObjPfx then
          let ks := dedupConflictKeys (args.flatMap (collectReadKeysInExpr localTys am0))
          let unk := args.any fun a => (fallbackAccess (peelCastsForAlias (peelStdMove a))).2
          (ks, unk)
        else
          (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 args
            (fun t x => (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 t x).1),
           true)
      | .ternary _ t f =>
        let (kt, ut) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty t
        let (kf, uf) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty f
        (dedupConflictKeys (kt ++ kf), ut || uf)
      | .unary .deref p =>
        let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p []
        let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
        (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
      | _ => fallbackAccess e1
    else
      match closureClassOfQual? sym ty with
      | none => (dedupConflictKeys (collectReadKeysInExpr localTys am0 e), false)
      | some ci =>
        match e1 with
        | .ctorCall _ capArgs =>
          (capKeysForClosureCtor sym encl? thisIsConst localTys am0 ci capArgs, false)
        | .ternary _ t f =>
          let (kt, ut) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty t
          let (kf, uf) := closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty f
          (dedupConflictKeys (kt ++ kf), ut || uf)
        | .unary .deref p =>
          let (ks, pUnk) := resolvePtrDerefTargets sym encl? thisIsConst localTys am0 p []
          let res := ks.map (capAliasesAndUnkForAccessKey localTys am0)
          (dedupConflictKeys (res.flatMap (·.1)), pUnk || res.any (·.2))
        | .call _ _ args | .stdCall _ _ args =>
          (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 args
            (fun t x => (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 t x).1),
           true)
        | .methodCall recv _ args | .arrowMethodCall recv _ args =>
          let _ := go
          (callArgsCapAliasKeys sym encl? thisIsConst localTys am0 (recv :: args)
            (fun t x => (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 t x).1),
           true)
        | _ => fallbackAccess e1

  private partial def closureCapAliasesForExpr (sym : SymbolTable) (encl? : Option String)
      (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
      (ty : QualType) (e : CppExpr) : List MoveConflictKey :=
    (closureCapAliasesWithUnk sym encl? thisIsConst localTys am0 ty e).1
end

private def assignStructChainAlias (sym : SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am0 am : MoveAliasMap)
    (dstRoot : String) (dstSegs : List String) (rhs? : Option CppExpr) (eraseDst : Bool) :
    MoveAliasMap :=
  match rhs? with
  | some rhs =>
    let rhs1 := peelStdMove (peelCastsForAlias rhs)
    if isPureAliasLiteral rhs1 then
      copyStructAliasMap am0 am dstRoot dstSegs [] false eraseDst
    else
      let (srcs, srcUnk) := structExprTargetChains (some sym) encl? thisIsConst localTys am0 rhs1
      let markUnk := srcUnk || srcs.isEmpty
      let am1 := copyStructAliasMap am0 am dstRoot dstSegs srcs markUnk eraseDst
      if srcs.isEmpty then
        let callArgs? := match rhs1 with
          | .call _ _ as | .stdCall _ _ as | .ctorCall _ as => some as
          | .methodCall r _ as | .arrowMethodCall r _ as => some (r :: as)
          | _ => none
        match callArgs? with
        | some cArgs =>
          let capKs := stripSelfAliasKeys dstRoot (callArgsCapAliasKeys sym encl? thisIsConst
            localTys am0 cArgs (closureCapAliasesForExpr sym encl? thisIsConst localTys am0))
          if capKs.isEmpty then am1
          else
            let wk := s!"{synthFieldKey dstRoot dstSegs}.*"
            let merged := mergeKeyLists (am1.capAliases.getD wk []) capKs
            { am1 with capAliases := am1.capAliases.insert wk merged }
        | none => am1
      else am1
  | none =>
    copyStructAliasMap am0 am dstRoot dstSegs [] true eraseDst

def capTargetsAndUnkForAccessKey (sym : SymbolTable) (encl? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (k : MoveConflictKey) : List String × Bool :=
  let (vars, fks, unk) := resolveCapLeafKeys localTys am k
  let directTgts := (vars ++ fks).flatMap (expandCapAliasWholeVars am)
  let (ks, _) := capAliasesAndUnkForAccessKey localTys am k
  let extraTgts := ks.flatMap fun
    | .wholeVar r | .dotRoot r | .fieldPath r _ | .derefElem r _ _ =>
      r :: expandCapAliasWholeVars am r
  let _ := (sym, encl?, thisIsConst)
  (dedupStrings (directTgts ++ extraTgts), unk)

def updateAliasMapForExprInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (e : CppExpr)
    (enclosingClass? : Option String := none) (thisIsConst : Bool := false) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.isAnyRef then
    let (ks0, unk) := refTargetsOfExpr localTys am0 e
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with refAliases := am.refAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.isPtr then
    let (ks0, unk) := ptrTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.stripRef.ty matches .span _ then
    let (ks0, unk) := spanTargetsOfExpr localTys am0 e (some sym) enclosingClass? thisIsConst
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if isClosureOrFnRefType sym ty then
    let (ks0, unk) :=
      closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty e
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
    if unk then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm } else am1
  else if qualTyHasPtrOrSpanField sym ty then
    assignStructChainAlias sym enclosingClass? thisIsConst localTys am0 am nm [] (some e) true
  else am

def updateAliasMapForArgsInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (args : List CppExpr)
    (enclosingClass? : Option String := none) (thisIsConst : Bool := false) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.stripRef.ty matches .span _ then
    match args.head? with
    | some p =>
      let (ks, unk) := ptrTargetsOfExpr localTys am0 p (some sym) enclosingClass? thisIsConst
      let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
      if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
      else am1
    | none => { am with mayAliasUnknown := am.mayAliasUnknown.insert nm }
  else if isClosureOrFnRefType sym ty then
    let (ks0, unk) :=
      if isFnRefStructQual ty then
        match args with
        | [singleArg] =>
          closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty singleArg
        | _ => (dedupConflictKeys (args.flatMap (collectReadKeysInExpr localTys am0)), true)
      else
        let ctorArgs := match args with
          | [.call _ _ innerArgs] => innerArgs
          | _ => args
        let copyArg? : Option CppExpr := match ctorArgs with
          | [singleArg] =>
            let isCopy : Bool := (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys
              singleArg).any fun aqt => canonTypeEq sym aqt.stripRef.ty ty.stripRef.ty
            if isCopy then some singleArg else none
          | _ => none
        match copyArg? with
        | some singleArg =>
          closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am0 ty singleArg
        | none =>
          match closureClassOfQual? sym ty with
          | some ci =>
            (capKeysForClosureCtor sym enclosingClass? thisIsConst localTys am0 ci ctorArgs, false)
          | none =>
            (dedupConflictKeys (ctorArgs.flatMap (collectReadKeysInExpr localTys am0)), true)
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
    if unk then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm } else am1
  else if qualTyHasPtrOrSpanField sym ty then
    let ctorArgs := match args with
      | [.call _ _ innerArgs] => innerArgs
      | _ => args
    if ctorArgs.all isPureAliasLiteral then am
    else
      let isCopyArg : Bool := match ctorArgs with
        | [singleArg] =>
          (inferMoveExprTyIn sym enclosingClass? thisIsConst localTys singleArg).any fun aqt =>
            canonTypeEq sym aqt.stripRef.ty ty.stripRef.ty
        | _ => false
      if isCopyArg then
        assignStructChainAlias sym enclosingClass? thisIsConst localTys am0 am nm []
          ctorArgs.head? true
      else
        let capKs := stripSelfAliasKeys nm (callArgsCapAliasKeys sym enclosingClass? thisIsConst
          localTys am0 ctorArgs
          (closureCapAliasesForExpr sym enclosingClass? thisIsConst localTys am0))
        let capA := if capKs.isEmpty then am.capAliases else am.capAliases.insert s!"{nm}.*" capKs
        { am with capAliases := capA, mayAliasUnknown := am.mayAliasUnknown.insert s!"{nm}.*" }
  else am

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
    | .derefElem _ _ _ =>
      hasUnk := true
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

private def updateDirectFieldAliasMap (am : MoveAliasMap)
    (localTys : Std.HashMap String QualType) (addrTakenLocals : Std.HashSet String)
    (s : String) (flds : List String) (isRefBase hasWild isCap : Bool)
    (newKs : List MoveConflictKey) (newUnk : Bool) : MoveAliasMap := Id.run do
  let mut fieldMap := if isCap then am.capAliases else am.ptrAliases
  let mut unkA := am.mayAliasUnknown
  if isRefBase || hasWild then
    let initK := if flds.isEmpty then .wholeVar s else .fieldPath s flds
    let chains := if isRefBase then
        (expandConflictKey am initK (includeCap := false)).filterMap
          (conflictKeyToStructChains localTys)
      else [(s, flds)]
    let directFks := chains.map fun (r2, fs2) => synthFieldKey r2 fs2
    let extraFks :=
      if isRefBase && (directFks.isEmpty || am.mayAliasUnknown.contains s) then
        addrTakenLocals.toList.map fun root => synthFieldKey root flds
      else []
    let refUnk := isRefBase && (directFks.isEmpty || am.mayAliasUnknown.contains s)
    for fk in dedupStrings (directFks ++ extraFks) do
      let ks := stripSelfAliasKeys fk newKs
      if !ks.isEmpty then fieldMap := fieldMap.insert fk (mergeKeyLists (fieldMap.getD fk []) ks)
      if newUnk || hasWild || (if isCap then refUnk else (isRefBase || ks.isEmpty)) then
        unkA := unkA.insert fk
    if hasWild then
      for (r2, fs2) in chains do
        for (seg, idx) in fs2.zipIdx do
          if seg == "[*]" then
            unkA := unkA.insert (synthFieldKey r2 (fs2.take idx ++ ["*"]))
            unkA := unkA.insert (synthFieldKey r2 (fs2.take (idx + 1)))
            unkA := unkA.insert (synthFieldKey r2 (fs2.take (idx + 1) ++ ["*"]))
      for (ek, _) in fieldMap.toList do
        let fkW := synthFieldKey s flds
        if wildBracketVariant? ek == some fkW then
          let ks := stripSelfAliasKeys ek newKs
          if !ks.isEmpty then
            fieldMap := fieldMap.insert ek (mergeKeyLists (fieldMap.getD ek []) ks)
          unkA := unkA.insert ek
  else
    let fk := synthFieldKey s flds
    let ks := stripSelfAliasKeys fk newKs
    fieldMap := if ks.isEmpty then fieldMap.erase fk else fieldMap.insert fk ks
    let markUnk := newUnk || (!isCap && ks.isEmpty)
    unkA := if markUnk then unkA.insert fk else unkA.erase fk
  if isCap then return { am with capAliases := fieldMap, mayAliasUnknown := unkA }
  else return { am with ptrAliases := fieldMap, mayAliasUnknown := unkA }

def updateIndirectAliasMapForAssign (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (addrTakenLocals : Std.HashSet String) (am : MoveAliasMap) (lv : CppLVal)
    (rhs? : Option CppExpr) : MoveAliasMap := Id.run do
  -- Track direct struct/inline-array field/elem chains (`pb.p = &a`, `arr[0].p = &a`,
  -- `pb.arr[0] = &p`),
  -- and aggregate field copies `outer.pb = pb`
  if let some (s, flds, hasWild) :=
      directElemChainLVal? (some sym) enclosingClass? thisIsConst localTys (some am) lv then
    if !flds.isEmpty then
      if let some lty := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv then
        let isRefBase := (localTys.get? s).any (·.isAnyRef) || am.refAliases.contains s
        if lty.stripRef.isPtr || (lty.stripRef.ty matches .span _) then
          let (newKs, newUnk) := match rhs? with
            | some rhs =>
              if lty.stripRef.isPtr then
                ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
              else spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
            | none => ([], true)
          return updateDirectFieldAliasMap am localTys addrTakenLocals s flds isRefBase hasWild
            false newKs newUnk
        else if isClosureOrFnRefType sym lty then
          let (newKs, newUnk) := match rhs? with
            | some rhs =>
              closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am lty rhs
            | none => ([], true)
          return updateDirectFieldAliasMap am localTys addrTakenLocals s flds isRefBase hasWild
            true newKs newUnk
        else if qualTyHasPtrOrSpanField sym lty then
          if isRefBase || hasWild then
            let initK := .fieldPath s flds
            let chains := if isRefBase then
                (expandConflictKey am initK (includeCap := false)).filterMap
                  (conflictKeyToStructChains localTys)
              else [(s, flds)]
            let mut cur := am
            for (r2, fs2) in chains do
              cur := assignStructChainAlias sym enclosingClass? thisIsConst localTys am cur r2 fs2
                rhs? false
              if hasWild then
                cur := { cur with mayAliasUnknown :=
                  cur.mayAliasUnknown.insert s!"{synthFieldKey r2 fs2}.*" }
            if chains.isEmpty then
              cur := { cur with mayAliasUnknown :=
                cur.mayAliasUnknown.insert s!"{synthFieldKey s flds}.*" }
            return cur
          else
            return assignStructChainAlias sym enclosingClass? thisIsConst localTys am am s flds
              rhs? true
  -- Plain non-pointer/non-aggregate scalar stores (`*u32_ptr = 0u`) cannot rebind pointer locals.
  if let some lty := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv then
    if !qualTyCanStorePtrOrSpan lty && !qualTyHasPtrOrSpanField sym lty then
      return am
  -- Handle chains ending in `.arrow p fld` or `(*p).fld`
  let rec extractExprArrowTail? : CppExpr → List String → Option (CppExpr × List String)
    | .arrow p fld, suf => some (p, fld :: suf)
    | .field (.unary .deref p) fld, suf => some (p, fld :: suf)
    | .field b fld, suf => extractExprArrowTail? b (fld :: suf)
    | .index a idxE, suf =>
      if isInlineArrayBaseExpr (some sym) enclosingClass? thisIsConst localTys (some am) a then
        let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
        extractExprArrowTail? a (seg :: suf)
      else none
    | _, _ => none
  let rec extractArrowTail? : CppLVal → List String → Option (CppExpr × List String)
    | .arrow p fld, suf => some (p, fld :: suf)
    | .dot (.deref p) fld, suf => some (p, fld :: suf)
    | .dot b fld, suf => extractArrowTail? b (fld :: suf)
    | .index a idxE, suf =>
      if isInlineArrayBaseExpr (some sym) enclosingClass? thisIsConst localTys (some am) a then
        let seg := match constIntLitOf? idxE with | some k => s!"[{k}]" | none => "[*]"
        extractExprArrowTail? a (seg :: suf)
      else none
    | _, _ => none
  if let some (basePtr, tailSegs) := extractArrowTail? lv [] then
    let (pKs, pUnk) := ptrTargetsOfExpr localTys am basePtr (some sym) enclosingClass? thisIsConst
    let isExpUnk := ptrDerefIsExplicitUnknown (some sym) enclosingClass? thisIsConst localTys
      am basePtr
    let chains := pKs.filterMap (conflictKeyToStructChains localTys)
    let lvTy? := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv
    let lvIsCap := lvTy?.any (isClosureOrFnRefType sym)
    let (fallbackKs, rhsCapUnk) : List MoveConflictKey × Bool := match rhs? with
      | some rhs =>
        if lvIsCap then
          closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am
            (lvTy?.getD (QualType.plain .void)) rhs
        else
          let (rk, _) := ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
          (if rk.isEmpty then collectReadKeysInExpr localTys am rhs else rk, false)
      | none => ([], true)
    let hasWildTail := tailSegs.any (· == "[*]")
    let isMustOne := !pUnk && !isExpUnk && !hasWildTail && chains.length == 1
    let mut fieldA := if lvIsCap then am.capAliases else am.ptrAliases
    let mut unkA := am.mayAliasUnknown
    for (tR, tFs) in chains do
      let fullSegs := tFs ++ tailSegs
      let fk := synthFieldKey tR fullSegs
      let fks := stripSelfAliasKeys fk fallbackKs
      if isMustOne then
        if fks.isEmpty then fieldA := fieldA.erase fk else fieldA := fieldA.insert fk fks
      else if !fks.isEmpty then
        fieldA := fieldA.insert fk (mergeKeyLists (fieldA.getD fk []) fks)
      if !isMustOne || rhsCapUnk || (!lvIsCap && fks.isEmpty) then unkA := unkA.insert fk
      if hasWildTail || !isMustOne || rhs?.isNone then
        unkA := unkA.insert s!"{synthFieldKey tR tFs}.*"
      for exFk in syntheticFieldKeysOf am tR do
        if exFk == fk || exFk.startsWith s!"{fk}." then
          if !fks.isEmpty then
            fieldA := fieldA.insert exFk (mergeKeyLists (fieldA.getD exFk []) fks)
          unkA := unkA.insert exFk
    if pUnk || isExpUnk || chains.isEmpty || chains.length != pKs.length then
      for tR in addrTakenLocals.toList do
        if !isPtrOrSpanLocal localTys tR then
          let fk := synthFieldKey tR tailSegs
          let fks := stripSelfAliasKeys fk fallbackKs
          if !fks.isEmpty then fieldA := fieldA.insert fk (mergeKeyLists (fieldA.getD fk []) fks)
          unkA := unkA.insert fk
          unkA := unkA.insert s!"{tR}.*"
    if lvIsCap then return { am with capAliases := fieldA, mayAliasUnknown := unkA }
    else return { am with ptrAliases := fieldA, mayAliasUnknown := unkA }
  let rec unwrapDotRoot : CppLVal → CppLVal
    | .dot b _ => unwrapDotRoot b
    | other => other
  let baseLv := unwrapDotRoot lv
  let isDotField := lv matches .dot _ _
  let (tgts, mustTgt?, isUnkIndirect) : List String × Option String × Bool := match baseLv with
    | .deref p =>
      match unwrapPtrArithRoot? localTys p with
      | some (root, off?) =>
        let ts := expandDerefAliasWholeVars am root off?
        let unk := ts.isEmpty || am.mayAliasUnknown.contains root
        (ts, if isDotField then none else mustDerefTargetWholeVar? am root off?, unk)
      | none => ([], none, true)
    | .index a i =>
      match unwrapPtrArithRoot? localTys a with
      | some (root, baseOff?) =>
        let off? := addOptInt baseOff? (constIntLitOf? i)
        let ts := expandDerefAliasWholeVars am root off?
        let isLocArr := (localTys.get? root).any fun qt => qt.stripRef.ty matches .array _ _
        let isPtrArr := (localTys.get? root).any fun qt =>
          match qt.stripRef.ty with
          | .array elem _ => elem.stripRef.isPtr || (elem.stripRef.ty matches .span _)
          | _ => false
        let unk := !isLocArr && (ts.isEmpty || am.mayAliasUnknown.contains root)
        (if isPtrArr then dedupStrings (root :: ts) else ts,
          if isDotField then none else mustDerefTargetWholeVar? am root off?, unk)
      | none => ([], none, true)
    | .var nm =>
      if (localTys.get? nm).any (·.isAnyRef) then
        let ts := expandRefAliasWholeVars am nm
        (ts, if isDotField then none else mustRefTargetWholeVar? am nm,
          ts.isEmpty || am.mayAliasUnknown.contains nm)
      else if isDotField then ([nm], none, false)
      else ([], none, false)
    | .arrow p _ =>
      match unwrapPtrArithRoot? localTys p with
      | some (root, off?) =>
        let ts := expandDerefAliasWholeVars am root off?
        (ts, none, true)
      | none => ([], none, true)
    | .exprDot _ _ => ([], none, true)
    | _ => ([], none, false)
  let computeKs (tgt : String) : List MoveConflictKey × Bool :=
    match rhs?, localTys.get? tgt with
    | some rhs, some ty =>
      if ty.stripRef.isPtr then
        ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else if ty.stripRef.ty matches .span _ then
        spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      else match ty.stripRef.ty with
        | .array elem _ =>
          if elem.stripRef.isPtr then
            ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
          else if elem.stripRef.ty matches .span _ then
            spanTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
          else (collectReadKeysInExpr localTys am rhs, true)
        | _ => (collectReadKeysInExpr localTys am rhs, true)
    | none, some ty =>
      if ty.stripRef.isPtr || (ty.stripRef.ty matches .span _) then ([], true) else ([], false)
    | _, none => ([], false)
  let rhsFallbackKs : List MoveConflictKey := match rhs? with
    | some rhs =>
      let (pks, _) := ptrTargetsOfExpr localTys am rhs (some sym) enclosingClass? thisIsConst
      if pks.isEmpty then collectReadKeysInExpr localTys am rhs else pks
    | none => []
  if !isUnkIndirect then
    if let some tgt := mustTgt? then
      if isPtrOrSpanLocal localTys tgt then
        let (newKs0, newUnk) := computeKs tgt
        let newKs := stripSelfAliasKeys tgt newKs0
        let ptrA :=
          if newKs.isEmpty then am.ptrAliases.erase tgt else am.ptrAliases.insert tgt newKs
        let unkA :=
          if newUnk || newKs.isEmpty then am.mayAliasUnknown.insert tgt
          else am.mayAliasUnknown.erase tgt
        return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }
      else if (localTys.get? tgt).any (isClosureOrFnRefType sym) then
        let (newKs0, newUnk) := match rhs?, localTys.get? tgt with
          | some rhs, some tty =>
            closureCapAliasesWithUnk sym enclosingClass? thisIsConst localTys am tty rhs
          | _, _ => ([], true)
        let newKs := stripSelfAliasKeys tgt newKs0
        let capA :=
          if newKs.isEmpty then am.capAliases.erase tgt else am.capAliases.insert tgt newKs
        let unkA := if newUnk then am.mayAliasUnknown.insert tgt else am.mayAliasUnknown.erase tgt
        return { am with capAliases := capA, mayAliasUnknown := unkA }
      else if (localTys.get? tgt).any (qualTyHasPtrOrSpanField sym) then
        return assignStructChainAlias sym enclosingClass? thisIsConst localTys am am tgt []
          rhs? true
  let mut ptrA := am.ptrAliases
  let mut capA := am.capAliases
  let mut unkA := am.mayAliasUnknown
  let allRoots :=
    if isUnkIndirect then dedupStrings (tgts ++ addrTakenLocals.toList)
    else tgts
  if allRoots.isEmpty then return am
  let isRawPtrArr (nm : String) : Bool :=
    (localTys.get? nm).any fun qt =>
      match qt.stripRef.ty with
      | .array elem _ => elem.stripRef.isPtr || (elem.stripRef.ty matches .span _)
      | _ => false
  for tgt in allRoots do
    if isPtrOrSpanLocal localTys tgt || isRawPtrArr tgt then
      let (newKs0, _) := computeKs tgt
      let newKs := stripSelfAliasKeys tgt newKs0
      if !newKs.isEmpty then
        ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) newKs)
      unkA := unkA.insert tgt
    else if (localTys.get? tgt).any (isClosureOrFnRefType sym) then
      let newKs0 := match rhs?, localTys.get? tgt with
        | some rhs, some tty =>
          closureCapAliasesForExpr sym enclosingClass? thisIsConst localTys am tty rhs
        | _, _ => []
      let newKs := stripSelfAliasKeys tgt newKs0
      if !newKs.isEmpty then
        capA := capA.insert tgt (mergeKeyLists (capA.getD tgt []) newKs)
      unkA := unkA.insert tgt
    for fk in syntheticFieldKeysOf am tgt do
      let fks := stripSelfAliasKeys fk rhsFallbackKs
      if !fks.isEmpty then
        ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) fks)
      unkA := unkA.insert fk
    if !isPtrOrSpanLocal localTys tgt && !isRawPtrArr tgt &&
        !(localTys.get? tgt).any (isClosureOrFnRefType sym) &&
        (isUnkIndirect || mustTgt?.isNone) then
      unkA := unkA.insert s!"{tgt}.*"
  return { am with ptrAliases := ptrA, capAliases := capA, mayAliasUnknown := unkA }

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
      | some p => !p.ty.isAnyRef && !qualTyCanStorePtrOrSpan p.ty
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
