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
  let fromUnk := am.mayAliasUnknown.toList.filter fun k => k.startsWith pfx
  dedupStrings (fromPtr ++ fromUnk)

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
    | .wholeVar r => if fs.length > 3 then .wholeVar r else .fieldPath r fs
    | .fieldPath r fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 3 then .wholeVar r else .fieldPath r comb
    | .derefElem r off? fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 3 then .derefElem r off? [] else .derefElem r off? comb
    | .dotRoot r => .dotRoot r

private def toDotRootKey : MoveConflictKey → MoveConflictKey
  | .wholeVar r => .dotRoot r
  | other => other

/-- Expand a `MoveConflictKey` transitively through `refAliases`, `ptrAliases`, and `capAliases`
using visited-set BFS that widens revisited `.derefElem` offsets to `none` (preventing exponential
blowup on alias cycles or pointer-arithmetic self-cycles like `p = p + 1`). -/
def expandConflictKey (am : MoveAliasMap) (k : MoveConflictKey) (fuel : Nat := 8) :
    List MoveConflictKey := Id.run do
  let step (cur : MoveConflictKey) : List MoveConflictKey :=
    match cur with
    | .wholeVar nm =>
      am.refAliases.getD nm [] ++ am.ptrAliases.getD nm [] ++ am.capAliases.getD nm []
    | .dotRoot nm =>
      let base := synthFieldRoot nm
      let baseDot := if base != nm then [.dotRoot base] else []
      baseDot ++ (am.refAliases.getD base []).map toDotRootKey
    | .fieldPath r fs =>
      (am.refAliases.getD r []).map fun ak => appendFieldPath ak fs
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
      let ptrKs := (am.ptrAliases.getD r []).filterMap fun ak =>
        match ak with
        | .derefElem baseR baseOff? [] =>
          some (.derefElem baseR (addOptInt baseOff? off?) fs)
        | .wholeVar baseR =>
          if off? == some 0 then some (appendFieldPath (.wholeVar baseR) fs)
          else some (.derefElem baseR off? fs)
        | _ =>
          if off? == some 0 || off?.isNone then some (appendFieldPath ak fs)
          else none
      refKs ++ fieldRefKs ++ ptrKs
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

def expandDerefBaseChains (am : MoveAliasMap) (root : String) (off? : Option Int) :
    List (String × List String) :=
  (expandConflictKey am (.derefElem root off? [])).filterMap fun
    | .wholeVar b => some (b, [])
    | .fieldPath b fs => some (b, fs)
    | _ => none

def expandArrowFieldDerefKeys (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (ptr : CppExpr) (tailFlds : List String) : Option (List MoveConflictKey) :=
  (unwrapArrowFieldChain? localTys ptr).map fun (baseR, baseOff?, midFlds) =>
    let bases := expandDerefBaseChains am baseR baseOff?
    dedupConflictKeys (bases.flatMap fun (b, bfs) =>
      expandConflictKey am (.derefElem (synthFieldKey b (bfs ++ midFlds)) (some 0) tailFlds))

/-- True iff `root` (a pointer variable or synthetic `pb.p` / `r.p` field key) was explicitly
marked unknown in `am.mayAliasUnknown` (or its owning struct was mutated via `"base.*"`). -/
partial def derefRootExplicitlyUnknown (am : MoveAliasMap) (root : String)
    (fuel : Nat := 8) : Bool :=
  if fuel == 0 then true
  else if am.mayAliasUnknown.contains root then true
  else if am.ptrAliases.contains root then false
  else if am.refAliases.contains root then
    (am.refAliases.getD root []).any fun
      | .wholeVar r2 => derefRootExplicitlyUnknown am r2 (fuel - 1)
      | _ => false
  else match root.splitOn "." with
    | base :: fld1 :: rest =>
      let pathFlds := fld1 :: rest
      if am.mayAliasUnknown.contains base || am.mayAliasUnknown.contains s!"{base}.*" then true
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
  else if am.mayAliasUnknown.contains root then true
  else if am.ptrAliases.contains root then false
  else if am.refAliases.contains root then
    let tgts := am.refAliases.getD root []
    tgts.isEmpty || tgts.any fun
      | .wholeVar r2 => derefRootMayBeUnknown env am r2 (fuel - 1)
      | _ => true
  else match root.splitOn "." with
    | base :: fld1 :: rest =>
      let pathFlds := fld1 :: rest
      if am.mayAliasUnknown.contains base || am.mayAliasUnknown.contains s!"{base}.*" then true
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
  | some k => expandConflictKey am k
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
    (initDeref : Option (String × Option Int)) : List String := Id.run do
  let mut resSet : Std.HashSet String := {}
  let mut resArr : Array String := #[]
  let mut visRef : Std.HashSet String := {}
  let mut visDeref : Std.HashMap String (Option Int) := {}
  let mut refQ : List String := []
  let mut derefQ : List (String × Option Int) := []
  if let some nm := initRef then
    visRef := visRef.insert nm
    refQ := [nm]
  if let some (r, o?) := initDeref then
    visDeref := visDeref.insert r o?
    derefQ := [(r, o?)]
  let mut fuel := (am.refAliases.size + am.ptrAliases.size + 4) * 6
  while (!refQ.isEmpty || !derefQ.isEmpty) && fuel > 0 do
    fuel := fuel - 1
    match refQ with
    | nm :: rest =>
      refQ := rest
      for k in am.refAliases.getD nm [] do
        match k with
        | .wholeVar r2 | .fieldPath r2 _ =>
          if !resSet.contains r2 then
            resSet := resSet.insert r2
            resArr := resArr.push r2
          if !visRef.contains r2 then
            visRef := visRef.insert r2
            refQ := r2 :: refQ
        | .derefElem base off? _ =>
          match visDeref.get? base with
          | none =>
            visDeref := visDeref.insert base off?
            derefQ := (base, off?) :: derefQ
          | some prev? =>
            if prev? != off? && prev?.isSome then
              visDeref := visDeref.insert base none
              derefQ := (base, none) :: derefQ
        | _ => pure ()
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
                visRef := visRef.insert base
                refQ := base :: refQ
          | _ => pure ()
        for k in am.ptrAliases.getD root [] do
          match k with
          | .wholeVar tgt | .fieldPath tgt _ =>
            if off? == some 0 || off?.isNone then
              if !resSet.contains tgt then
                resSet := resSet.insert tgt
                resArr := resArr.push tgt
              if !visRef.contains tgt then
                visRef := visRef.insert tgt
                refQ := tgt :: refQ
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
                visRef := visRef.insert base
                refQ := base :: refQ
          | _ => pure ()
      | [] => break
  return resArr.toList

def expandDerefAliasWholeVars (am : MoveAliasMap) (root : String)
    (off? : Option Int) : List String :=
  expandAliasWholeVarsBfs am none (some (root, off?))

def expandRefAliasWholeVars (am : MoveAliasMap) (nm : String) : List String :=
  (expandAliasWholeVarsBfs am (some nm) none).filter (· != nm)

mutual
  private partial def refTargetsOfExpr (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (e0 : CppExpr) : List MoveConflictKey × Bool :=
    let e := peelCastsForAlias (peelStdMove e0)
    match exprAccessKey? localTys e with
    | some k => (expandConflictKey am k, accessKeyMayBeUnknown am k)
    | none =>
      let argRefTargets (a : CppExpr) : List MoveConflictKey :=
        let a' := peelCastsForAlias a
        if a' matches .stdMove _ | .ctorCall _ _ then []
        else match a' with
          | .unary .addrOf sub => (refTargetsOfExpr localTys am sub).1
          | _ => match exprAccessKey? localTys a' with
            | some k => expandConflictKey am k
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

  private partial def callArgAliasTargets (localTys : Std.HashMap String QualType)
      (am : MoveAliasMap) (params? : Option (List ParamDecl)) (args : List CppExpr) :
      List MoveConflictKey :=
    dedupConflictKeys (args.zipIdx.flatMap fun (a, idx) =>
      let pks := (ptrTargetsOfExpr localTys am a).1
      let includeRef : Bool := match params?.bind (·[idx]?) with
        | some p => p.ty.isAnyRef
        | none => !isPtrOrSpanExprForAlias localTys a
      let rks := if !includeRef then []
        else match peelCastsForAlias a with
          | .unary .addrOf _ | .stdMove _ | .ctorCall _ _ => []
          | other => (refTargetsOfExpr localTys am other).1
      pks ++ rks)

  private partial def ptrTargetsOfExpr (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
      (e0 : CppExpr) : List MoveConflictKey × Bool :=
    let e := peelCastsForAlias e0
    match e with
    | .unary .addrOf sub =>
      match exprAccessKey? localTys sub with
      | some k => (expandConflictKey am k, accessKeyMayBeUnknown am k)
      | none =>
        let ks := collectReadKeysInExpr localTys am sub
        (ks, true)
    | .ternary _ t f =>
      let (kt, ut) := ptrTargetsOfExpr localTys am t
      let (kf, uf) := ptrTargetsOfExpr localTys am f
      (dedupConflictKeys (kt ++ kf), ut || uf || kt.isEmpty || kf.isEmpty)
    | .call _ _ args | .stdCall _ _ args =>
      (callArgAliasTargets localTys am none args, true)
    | .methodCall recv _ args | .arrowMethodCall recv _ args =>
      (callArgAliasTargets localTys am none (recv :: args), true)
    | .field _ _ =>
      match directFieldChainExpr? e with
      | some (s, flds) =>
        if (localTys.get? s).any (·.isAnyRef) then
          let refChains := (am.refAliases.getD s []).filterMap fun
            | .wholeVar r2 => some (r2, [])
            | .fieldPath r2 fs2 => some (r2, fs2)
            | _ => none
          let tgts := dedupStrings (refChains.map fun (r2, fs2) => synthFieldKey r2 (fs2 ++ flds))
          let ks := dedupConflictKeys (tgts.flatMap fun fk => am.ptrAliases.getD fk [])
          let unk := tgts.isEmpty || am.mayAliasUnknown.contains s ||
            tgts.any fun fk => derefRootExplicitlyUnknown am fk || !am.ptrAliases.contains fk
          (ks, unk)
        else
          let fk := synthFieldKey s flds
          let unk := derefRootExplicitlyUnknown am fk || !am.ptrAliases.contains fk
          (am.ptrAliases.getD fk [], unk)
      | none =>
        match unwrapArrowFieldChain? localTys e with
        | some (baseR, baseOff?, midFlds) =>
          let bases := expandDerefBaseChains am baseR baseOff?
          let fks := dedupStrings (bases.map fun (b, bfs) => synthFieldKey b (bfs ++ midFlds))
          let ks := dedupConflictKeys (fks.flatMap fun fk => am.ptrAliases.getD fk [])
          (ks, true)
        | none => ([], true)
    | .arrow _ _ =>
      match unwrapArrowFieldChain? localTys e with
      | some (baseR, baseOff?, midFlds) =>
        let bases := expandDerefBaseChains am baseR baseOff?
        let fks := dedupStrings (bases.map fun (b, bfs) => synthFieldKey b (bfs ++ midFlds))
        let ks := dedupConflictKeys (fks.flatMap fun fk => am.ptrAliases.getD fk [])
        (ks, true)
      | none => ([], true)
    | _ =>
      match unwrapPtrArithRoot? localTys e with
      | some (srcPtr, off?) =>
        let rawKs := expandConflictKey am (.derefElem srcPtr off? [])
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
      | none => ([], true)
end

private def isClosureOrFnRefType (sym : SymbolTable) (qt : QualType) : Bool :=
  if isFnRefStructQual qt then true
  else match classNameOfQualType? sym qt.stripRef with
    | some cls => (sym.classes.get? cls).any (·.isLambdaClosure)
    | none => false

private partial def spanTargetsOfExpr (localTys : Std.HashMap String QualType) (am0 : MoveAliasMap)
    (e : CppExpr) : List MoveConflictKey × Bool :=
  match e with
  | .spanMake _ p _ => ptrTargetsOfExpr localTys am0 p
  | .var src =>
    let ks := dedupConflictKeys (.derefElem src none [] :: am0.ptrAliases.getD src [])
    (ks, am0.mayAliasUnknown.contains src || !am0.ptrAliases.contains src)
  | .ternary _ t f =>
    let (kt, ut) := spanTargetsOfExpr localTys am0 t
    let (kf, uf) := spanTargetsOfExpr localTys am0 f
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
  | .call _ _ (p :: _) | .ctorCall _ (p :: _) => ptrTargetsOfExpr localTys am0 p
  | _ => ([], true)

private def stripSelfAliasKeys (nm : String) (ks : List MoveConflictKey) : List MoveConflictKey :=
  ks.filter fun
    | .wholeVar r | .dotRoot r | .fieldPath r _ | .derefElem r _ _ => r != nm

def updateAliasMapForExprInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (e : CppExpr) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.isAnyRef then
    let (ks0, unk) := refTargetsOfExpr localTys am0 e
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with refAliases := am.refAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.isPtr then
    let (ks0, unk) := ptrTargetsOfExpr localTys am0 e
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.stripRef.ty matches .span _ then
    let (ks0, unk) := spanTargetsOfExpr localTys am0 e
    let ks := stripSelfAliasKeys nm ks0
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if isClosureOrFnRefType sym ty then
    let ks := dedupConflictKeys (collectReadKeysInExpr localTys am0 e)
    if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
  else am

def updateAliasMapForArgsInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (args : List CppExpr) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.stripRef.ty matches .span _ then
    match args.head? with
    | some p =>
      let (ks, unk) := ptrTargetsOfExpr localTys am0 p
      let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
      if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
      else am1
    | none => { am with mayAliasUnknown := am.mayAliasUnknown.insert nm }
  else if isClosureOrFnRefType sym ty then
    let ks := dedupConflictKeys (args.flatMap (collectReadKeysInExpr localTys am0))
    if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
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

def updateIndirectAliasMapForAssign (sym : SymbolTable) (enclosingClass? : Option String)
    (thisIsConst : Bool) (localTys : Std.HashMap String QualType)
    (addrTakenLocals : Std.HashSet String) (am : MoveAliasMap) (lv : CppLVal)
    (rhs? : Option CppExpr) : MoveAliasMap := Id.run do
  -- Track direct struct pointer field chains `pb.p = &a` / `outer.pb.p = &a`; invalidate for refs
  if let some (s, flds) := directFieldChainLVal? lv then
    if !flds.isEmpty then
      if let some lty := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv then
        if lty.stripRef.isPtr || (lty.stripRef.ty matches .span _) then
          let (newKs, newUnk) := match rhs? with
            | some rhs =>
              if lty.stripRef.isPtr then ptrTargetsOfExpr localTys am rhs
              else spanTargetsOfExpr localTys am rhs
            | none => ([], true)
          if (localTys.get? s).any (·.isAnyRef) then
            let refChains := (am.refAliases.getD s []).filterMap fun
              | .wholeVar r2 => some (r2, [])
              | .fieldPath r2 fs2 => some (r2, fs2)
              | _ => none
            let directFks := refChains.map fun (r2, fs2) => synthFieldKey r2 (fs2 ++ flds)
            let extraFks :=
              if directFks.isEmpty || am.mayAliasUnknown.contains s then
                addrTakenLocals.toList.map fun root => synthFieldKey root flds
              else []
            let mut ptrA := am.ptrAliases
            let mut unkA := am.mayAliasUnknown
            for fk in dedupStrings (directFks ++ extraFks) do
              let ks := stripSelfAliasKeys fk newKs
              if !ks.isEmpty then ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) ks)
              unkA := unkA.insert fk
            return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }
          else
            let fk := synthFieldKey s flds
            let ks := stripSelfAliasKeys fk newKs
            let ptrA := if ks.isEmpty then am.ptrAliases.erase fk else am.ptrAliases.insert fk ks
            let unkA :=
              if newUnk || ks.isEmpty then am.mayAliasUnknown.insert fk
              else am.mayAliasUnknown.erase fk
            return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }
  -- Plain non-pointer/non-aggregate scalar stores (`*u32_ptr = 0u`) cannot rebind pointer locals.
  if let some lty := inferMoveLValTyIn sym enclosingClass? thisIsConst localTys lv then
    if !qualTyCanStorePtrOrSpan lty then
      return am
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
      if ty.stripRef.isPtr then ptrTargetsOfExpr localTys am rhs
      else if ty.stripRef.ty matches .span _ then spanTargetsOfExpr localTys am rhs
      else match ty.stripRef.ty with
        | .array elem _ =>
          if elem.stripRef.isPtr then ptrTargetsOfExpr localTys am rhs
          else if elem.stripRef.ty matches .span _ then spanTargetsOfExpr localTys am rhs
          else (collectReadKeysInExpr localTys am rhs, true)
        | _ => (collectReadKeysInExpr localTys am rhs, true)
    | none, some ty =>
      if ty.stripRef.isPtr || (ty.stripRef.ty matches .span _) then ([], true) else ([], false)
    | _, none => ([], false)
  let rhsFallbackKs : List MoveConflictKey := match rhs? with
    | some rhs =>
      let (pks, _) := ptrTargetsOfExpr localTys am rhs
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
  let mut ptrA := am.ptrAliases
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
    for fk in syntheticFieldKeysOf am tgt do
      let fks := stripSelfAliasKeys fk rhsFallbackKs
      if !fks.isEmpty then
        ptrA := ptrA.insert fk (mergeKeyLists (ptrA.getD fk []) fks)
      unkA := unkA.insert fk
  return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }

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

private def isPureAliasLiteral : CppExpr → Bool
  | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => true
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
    match directFieldChainExpr? sub with
    | some (s, flds) =>
      if !flds.isEmpty then
        let fk := synthFieldKey s flds
        let tracked := am.ptrAliases.contains fk || am.mayAliasUnknown.contains fk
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
