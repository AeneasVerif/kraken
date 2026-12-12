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
# Static Linear Ownership, Alias-Aware Sequencing & Use-After-Move Checker (`MoveSemCheck`)

Factored out of `MoveSem.lean` to keep every module compact:
* Unified `MoveConflictKey` (`P0-18`): canonicalizes `*p`, `p->f`, `p[0]`, `p[0].f`, `*(p + 0)`,
  `(p + 0)->f`, `*(0 + p)`, `*(p - 0)`, `p[i]`, `sp[i]`, `sp.at(i)` under `.derefElem`.
* `MoveAliasMap` (`P0-19`): tracks reference (`T &`), pointer (`T *`), `span<T>`, capturing-lambda,
  and `cpp0::function_ref` aliases across declarations, reassignments, and control-flow merges.
* Symmetric `checkMoveSeqConflict` (`P0-20`), `checkMoveLValAssignConflict` (`P0-21`), and
  `__cpp_find` non-trivially-copyable guard (`P0-24`).
* Path-sensitive linear ownership checker `checkMoveUseAfterMove` / `checkMoveBody`.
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

private def dedupConflictKeys (ks : List MoveConflictKey) : List MoveConflictKey :=
  ks.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []

private def mergeKeyLists (xs ys : List MoveConflictKey) : List MoveConflictKey :=
  ys.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) xs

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

private def moveAliasMapEq (a b : MoveAliasMap) : Bool :=
  aliasMapFieldEq a.refAliases b.refAliases &&
  aliasMapFieldEq a.ptrAliases b.ptrAliases &&
  aliasMapFieldEq a.capAliases b.capAliases &&
  strSetEq a.mayAliasUnknown b.mayAliasUnknown

private def mergeOptMoveEnv : Option MoveEnv → Option MoveEnv → Option MoveEnv
  | none, b => b
  | a, none => a
  | some a, some b => some (mergeMoveEnvs a b)

def MoveAliasMap.eraseVar (am : MoveAliasMap) (nm : String) : MoveAliasMap := {
  refAliases := am.refAliases.erase nm
  ptrAliases := am.ptrAliases.erase nm
  capAliases := am.capAliases.erase nm
  mayAliasUnknown := am.mayAliasUnknown.erase nm
}

def restoreShadowedAliasMap (outer cur : MoveAliasMap) (shadowed : MoveEnv) : MoveAliasMap :=
  Id.run do
    let mut refA := cur.refAliases
    let mut ptrA := cur.ptrAliases
    let mut capA := cur.capAliases
    let mut unk := cur.mayAliasUnknown
    for (nm, _) in shadowed.toList do
      refA := match outer.refAliases.get? nm with
        | some v => refA.insert nm v
        | none => refA.erase nm
      ptrA := match outer.ptrAliases.get? nm with
        | some v => ptrA.insert nm v
        | none => ptrA.erase nm
      capA := match outer.capAliases.get? nm with
        | some v => capA.insert nm v
        | none => capA.erase nm
      unk := if outer.mayAliasUnknown.contains nm then unk.insert nm else unk.erase nm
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

private def constIntLitOf? : CppExpr → Option Int
  | .intLit v _ _ => some v
  | .unary .neg sub => (constIntLitOf? sub).map (- ·)
  | .unary .pos sub => constIntLitOf? sub
  | .cast _ sub | .staticCast _ sub => constIntLitOf? sub
  | _ => none

private def addOptInt : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

private def isPtrLikeVar (localTys : Std.HashMap String QualType) (nm : String) : Bool :=
  match localTys.get? nm with
  | some qt =>
    match qt.stripRef.ty with
    | .ptr _ | .array _ _ | .span _ => true
    | _ => false
  | none => false

/-- Canonicalize pointer-arithmetic / `span::data()` roots into `(varName, constOffset?)`. -/
partial def unwrapPtrArithRoot? (localTys : Std.HashMap String QualType := {}) :
    CppExpr → Option (String × Option Int)
  | .var nm => some (nm, some 0)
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
          else none
        | some (nmL, _), none =>
          if isPtrLikeVar localTys nmL then some (nmL, none) else none
        | none, some (nmR, _) =>
          if isPtrLikeVar localTys nmR then some (nmR, none) else none
        | none, none => none
  | .binary .sub l r =>
    (unwrapPtrArithRoot? localTys l).map fun (nm, base) =>
      (nm, addOptInt base ((constIntLitOf? r).map (- ·)))
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s => unwrapPtrArithRoot? localTys s
  | .stdCall "__cpp_span_data" _ [sp] => unwrapPtrArithRoot? localTys sp
  | _ => none

private def appendFieldPath (k : MoveConflictKey) (fs : List String) : MoveConflictKey :=
  if fs.isEmpty then k
  else match k with
    | .wholeVar r => if fs.length > 6 then .wholeVar r else .fieldPath r fs
    | .fieldPath r fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 6 then .wholeVar r else .fieldPath r comb
    | .derefElem r off? fs0 =>
      let comb := fs0 ++ fs
      if comb.length > 6 then .derefElem r off? [] else .derefElem r off? comb
    | .dotRoot r => .dotRoot r

private def toDotRootKey : MoveConflictKey → MoveConflictKey
  | .wholeVar r => .dotRoot r
  | other => other

/-- Expand a `MoveConflictKey` transitively through `refAliases`, `ptrAliases`, and `capAliases`
using visited-set BFS that widens revisited `.derefElem` offsets to `none` (preventing exponential
blowup on pointer-arithmetic self-cycles like `p = p + 1`). -/
def expandConflictKey (am : MoveAliasMap) (k : MoveConflictKey) (fuel : Nat := 8) :
    List MoveConflictKey := Id.run do
  let step (cur : MoveConflictKey) : List MoveConflictKey :=
    match cur with
    | .wholeVar nm =>
      am.refAliases.getD nm [] ++ am.ptrAliases.getD nm [] ++ am.capAliases.getD nm []
    | .dotRoot nm =>
      (am.refAliases.getD nm []).map toDotRootKey
    | .fieldPath r fs =>
      (am.refAliases.getD r []).map fun ak => appendFieldPath ak fs
    | .derefElem r off? fs =>
      let refKs := (am.refAliases.getD r []).filterMap fun
        | .wholeVar r2 => some (.derefElem r2 off? fs)
        | _ => none
      let ptrKs := (am.ptrAliases.getD r []).filterMap fun ak =>
        match ak with
        | .derefElem baseR baseOff? [] =>
          some (.derefElem baseR (addOptInt baseOff? off?) fs)
        | _ =>
          if off? == some 0 || off?.isNone then some (appendFieldPath ak fs)
          else none
      refKs ++ ptrKs
  let mut seen : List MoveConflictKey := [k]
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
            if !seen.contains nxt then
              seen := nxt :: seen
              nextF := nxt :: nextF
          | some prevOff? =>
            if prevOff? != off? && prevOff?.isSome then
              seenDeref := seenDeref.insert (r, fs) none
              let wide := MoveConflictKey.derefElem r none fs
              if !seen.contains wide then
                seen := wide :: seen
                nextF := wide :: nextF
        | _ =>
          if !seen.contains nxt then
            seen := nxt :: seen
            nextF := nxt :: nextF
    frontier := nextF
  return seen

partial def exprAccessKey? (localTys : Std.HashMap String QualType := {}) :
    CppExpr → Option MoveConflictKey
  | .var nm => some (.wholeVar nm)
  | .thisExpr => some (.wholeVar "__this__")
  | .unary .deref sub =>
    (unwrapPtrArithRoot? localTys sub).map fun (nm, off?) => .derefElem nm off? []
  | .arrow .thisExpr fld => some (.fieldPath "__this__" [fld])
  | .arrow ptr fld =>
    (unwrapPtrArithRoot? localTys ptr).map fun (nm, off?) => .derefElem nm off? [fld]
  | .index (.field b fld) _ => exprAccessKey? localTys (.field b fld)
  | .index (.arrow p fld) _ => exprAccessKey? localTys (.arrow p fld)
  | .index arr idxE =>
    (unwrapPtrArithRoot? localTys arr).map fun (nm, baseOff?) =>
      .derefElem nm (addOptInt baseOff? (constIntLitOf? idxE)) []
  | .stdCall "__cpp_span_idx" _ [sp, idxE] | .stdCall "__cpp_span_at" _ [sp, idxE] =>
    (unwrapPtrArithRoot? localTys sp).map fun (nm, baseOff?) =>
      .derefElem nm (addOptInt baseOff? (constIntLitOf? idxE)) []
  | .field b fld =>
    match exprAccessKey? localTys b with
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
        | none => collectReadKeysInExpr localTys am ptr
      recvKs ++ as.flatMap (collectReadKeysInExpr localTys am)
    | _ => []
end

/-- Extract the consumed target key(s) of a `std::move(inner)` operand without falsely marking
index subexpressions (e.g. `__k` in `other.m_data[__k]`) as consumed. -/
private partial def collectConsumedTargetKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (e : CppExpr) : List MoveConflictKey :=
  match exprAccessKey? localTys e with
  | some k => expandConflictKey am k
  | none =>
    match e with
    | .index arr _ => collectConsumedTargetKeys localTys am arr
    | .stdCall "__cpp_span_idx" _ [sp, _] | .stdCall "__cpp_span_at" _ [sp, _] =>
      collectConsumedTargetKeys localTys am sp
    | .field b _ => collectConsumedTargetKeys localTys am b
    | .arrow p _ => collectConsumedTargetKeys localTys am p
    | .unary .deref sub => collectConsumedTargetKeys localTys am sub
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      collectConsumedTargetKeys localTys am s
    | .binary .add l r =>
      collectConsumedTargetKeys localTys am l ++ collectConsumedTargetKeys localTys am r
    | .binary .sub l _ => collectConsumedTargetKeys localTys am l
    | other => collectReadKeysInExpr localTys am other

partial def collectLValReadKeys (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lv : CppLVal) : List MoveConflictKey :=
  collectReadKeysInExpr localTys am (moveLValToExpr lv)

private def collectRefLValAddrReadKeys (am : MoveAliasMap) (nm : String) :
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

/-! ## 2. Alias-Map Updates for Declarations & Reassignments (`P0-19`) -/

private partial def peelCastsForAlias : CppExpr → CppExpr
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s => peelCastsForAlias s
  | e => e

private def accessKeyMayBeUnknown (am : MoveAliasMap) : MoveConflictKey → Bool
  | .wholeVar r | .dotRoot r | .fieldPath r _ => am.mayAliasUnknown.contains r
  | .derefElem p _ _ =>
    am.mayAliasUnknown.contains p || (!am.ptrAliases.contains p && !am.refAliases.contains p)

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
    let ks := dedupConflictKeys (args.flatMap fun a => (ptrTargetsOfExpr localTys am a).1)
    (ks, true)
  | .methodCall recv _ args | .arrowMethodCall recv _ args =>
    let ks := dedupConflictKeys ((ptrTargetsOfExpr localTys am recv).1 ++
      args.flatMap fun a => (ptrTargetsOfExpr localTys am a).1)
    (ks, true)
  | _ =>
    match unwrapPtrArithRoot? localTys e with
    | some (srcPtr, off?) =>
      let ks := expandConflictKey am (.derefElem srcPtr off? [])
      let hasUnk := am.mayAliasUnknown.contains srcPtr ||
        (!am.ptrAliases.contains srcPtr && !am.refAliases.contains srcPtr)
      (ks, hasUnk)
    | none => ([], true)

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

private def updateAliasMapForExprInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (am0 : MoveAliasMap) (ty : QualType) (nm : String) (e : CppExpr) : MoveAliasMap :=
  let am := am0.eraseVar nm
  if ty.isAnyRef then
    let (ks, unk) := refTargetsOfExpr localTys am0 e
    let am1 := if ks.isEmpty then am else { am with refAliases := am.refAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.isPtr then
    let (ks, unk) := ptrTargetsOfExpr localTys am0 e
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if ty.stripRef.ty matches .span _ then
    let (ks, unk) := spanTargetsOfExpr localTys am0 e
    let am1 := if ks.isEmpty then am else { am with ptrAliases := am.ptrAliases.insert nm ks }
    if unk || ks.isEmpty then { am1 with mayAliasUnknown := am1.mayAliasUnknown.insert nm }
    else am1
  else if isClosureOrFnRefType sym ty then
    let ks := dedupConflictKeys (collectReadKeysInExpr localTys am0 e)
    if ks.isEmpty then am else { am with capAliases := am.capAliases.insert nm ks }
  else am

private def updateAliasMapForArgsInit (sym : SymbolTable) (localTys : Std.HashMap String QualType)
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

private def updateRefPointeeAliasMap (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lty : QualType) (nm : String) (rhs : CppExpr) : MoveAliasMap :=
  let inner := lty.stripRef
  let (newKs, newUnk) : List MoveConflictKey × Bool :=
    if inner.isPtr then ptrTargetsOfExpr localTys am rhs
    else if inner.ty matches .span _ then spanTargetsOfExpr localTys am rhs
    else ([], false)
  if !inner.isPtr && !(inner.ty matches .span _) then am
  else
    let (ptrA, unkA) := (am.refAliases.getD nm []).foldl (fun (pa, ua) k =>
      match k with
      | .wholeVar tgt =>
        let pa' :=
          if newKs.isEmpty then pa else pa.insert tgt (mergeKeyLists (pa.getD tgt []) newKs)
        let ua' := if newUnk || newKs.isEmpty then ua.insert tgt else ua
        (pa', ua')
      | _ => (pa, ua)) (am.ptrAliases, am.mayAliasUnknown)
    { am with ptrAliases := ptrA, mayAliasUnknown := unkA }

private def dedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []

mutual
  private partial def expandRefAliasWholeVarsGo (am : MoveAliasMap) (nm : String)
      (fuel : Nat) : List String :=
    if fuel == 0 then []
    else
      (am.refAliases.getD nm []).flatMap fun
        | .wholeVar r2 => r2 :: expandRefAliasWholeVarsGo am r2 (fuel - 1)
        | .fieldPath root _ => root :: expandRefAliasWholeVarsGo am root (fuel - 1)
        | .derefElem base off? _ => expandDerefAliasWholeVars am base off? (fuel - 1)
        | _ => []

  private partial def expandDerefAliasWholeVars (am : MoveAliasMap) (root : String)
      (off? : Option Int) (fuel : Nat := 8) : List String :=
    if fuel == 0 then []
    else
      let refKs := (am.refAliases.getD root []).flatMap fun
        | .wholeVar r2 => expandDerefAliasWholeVars am r2 off? (fuel - 1)
        | .fieldPath r2 _ => expandDerefAliasWholeVars am r2 off? (fuel - 1)
        | .derefElem base baseOff? _ =>
          expandDerefAliasWholeVars am base (addOptInt baseOff? off?) (fuel - 1)
        | _ => []
      let ptrKs := (am.ptrAliases.getD root []).flatMap fun
        | .wholeVar tgt =>
          if off? == some 0 || off?.isNone then
            tgt :: expandRefAliasWholeVarsGo am tgt (fuel - 1)
          else []
        | .fieldPath tgt _ =>
          if off? == some 0 || off?.isNone then
            tgt :: expandRefAliasWholeVarsGo am tgt (fuel - 1)
          else []
        | .derefElem base baseOff? _ =>
          expandDerefAliasWholeVars am base (addOptInt baseOff? off?) (fuel - 1)
        | _ => []
      dedupStrings (refKs ++ ptrKs)
end

private def expandRefAliasWholeVars (am : MoveAliasMap) (nm : String)
    (fuel : Nat := 8) : List String :=
  (dedupStrings (expandRefAliasWholeVarsGo am nm fuel)).filter (· != nm)

mutual
  /-- Strict MUST-alias resolver for a reference variable `nm`: returns `some tgt` ONLY when
  `nm` unambiguously refers to the single whole local `tgt` on every path (never on MAY-alias,
  `.fieldPath`, non-local, or precision-lost branches). -/
  private partial def mustRefTargetWholeVar? (am : MoveAliasMap) (nm : String)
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
  private partial def mustDerefTargetWholeVar? (am : MoveAliasMap) (root : String)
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

private def isPtrOrSpanLocal (localTys : Std.HashMap String QualType) (nm : String) : Bool :=
  match localTys.get? nm with
  | some qt => qt.stripRef.isPtr || (qt.stripRef.ty matches .span _)
  | none => false

private def updateIndirectAliasMapForAssign (localTys : Std.HashMap String QualType)
    (am : MoveAliasMap) (lv : CppLVal) (rhs? : Option CppExpr) : MoveAliasMap := Id.run do
  let (tgts, mustTgt?) : List String × Option String := match lv with
    | .deref p =>
      match unwrapPtrArithRoot? localTys p with
      | some (root, off?) =>
        (expandDerefAliasWholeVars am root off?, mustDerefTargetWholeVar? am root off?)
      | none => ([], none)
    | .index a i =>
      match unwrapPtrArithRoot? localTys a with
      | some (root, baseOff?) =>
        let off? := addOptInt baseOff? (constIntLitOf? i)
        (expandDerefAliasWholeVars am root off?, mustDerefTargetWholeVar? am root off?)
      | none => ([], none)
    | .var nm =>
      if (localTys.get? nm).any (·.isAnyRef) then
        (expandRefAliasWholeVars am nm, mustRefTargetWholeVar? am nm)
      else ([], none)
    | _ => ([], none)
  if tgts.isEmpty then return am
  let computeKs (tgt : String) : List MoveConflictKey × Bool :=
    match rhs?, localTys.get? tgt with
    | some rhs, some ty =>
      if ty.stripRef.isPtr then ptrTargetsOfExpr localTys am rhs
      else if ty.stripRef.ty matches .span _ then spanTargetsOfExpr localTys am rhs
      else ([], false)
    | none, some ty =>
      if ty.stripRef.isPtr || (ty.stripRef.ty matches .span _) then ([], true) else ([], false)
    | _, none => ([], false)
  if let some tgt := mustTgt? then
    if isPtrOrSpanLocal localTys tgt then
      let (newKs, newUnk) := computeKs tgt
      let ptrA := if newKs.isEmpty then am.ptrAliases.erase tgt else am.ptrAliases.insert tgt newKs
      let unkA :=
        if newUnk || newKs.isEmpty then am.mayAliasUnknown.insert tgt
        else am.mayAliasUnknown.erase tgt
      return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }
  let mut ptrA := am.ptrAliases
  let mut unkA := am.mayAliasUnknown
  for tgt in tgts do
    if isPtrOrSpanLocal localTys tgt then
      let (newKs, _) := computeKs tgt
      if !newKs.isEmpty then
        ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) newKs)
      unkA := unkA.insert tgt
  return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }

private def updateAliasMapForCallArgs (localTys : Std.HashMap String QualType) (am : MoveAliasMap)
    (params? : Option (List ParamDecl)) (args : List CppExpr) : MoveAliasMap := Id.run do
  let allArgPtrKs := dedupConflictKeys (args.flatMap fun a => (ptrTargetsOfExpr localTys am a).1)
  let mut ptrA := am.ptrAliases
  let mut unkA := am.mayAliasUnknown
  for (a, idx) in args.zipIdx do
    let mut mutTgts : List String := []
    match peelCastsForAlias a with
    | .unary .addrOf (.var tgt) =>
      if isPtrOrSpanLocal localTys tgt then mutTgts := [tgt]
    | .var nm =>
      let isMutRefParam := match params?.bind (·[idx]?) with
        | some p => p.ty.isAnyRef && !p.ty.stripRef.isConst
        | none => false
      if isMutRefParam && isPtrOrSpanLocal localTys nm then
        mutTgts := [nm]
      else
        let dTgts := (expandDerefAliasWholeVars am nm (some 0)).filter (isPtrOrSpanLocal localTys)
        mutTgts := dTgts
    | other =>
      if let some (root, off?) := unwrapPtrArithRoot? localTys other then
        mutTgts := (expandDerefAliasWholeVars am root off?).filter (isPtrOrSpanLocal localTys)
    for tgt in mutTgts do
      let filteredKs := allArgPtrKs.filter fun k => k != .wholeVar tgt
      if !filteredKs.isEmpty then
        ptrA := ptrA.insert tgt (mergeKeyLists (ptrA.getD tgt []) filteredKs)
      unkA := unkA.insert tgt
  return { am with ptrAliases := ptrA, mayAliasUnknown := unkA }

/-! ## 3. Static Linear Ownership & Use-After-Move Dataflow Checker (`checkMoveUseAfterMove`) -/

def prettyMovedVarName (nm : String) : String :=
  if nm.endsWith "__iv_sz" then (nm.dropEnd 7).toString else nm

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
  for (lbl, ams) in gotos.toList do
    match ams with
    | [] => pure ()
    | h :: tl =>
      let merged := tl.foldl mergeMoveAliasMaps h
      let next := match out.get? lbl with
        | some old => mergeMoveAliasMaps old merged
        | none => merged
      out := out.insert lbl next
  return out

private def labelAliasMapEq (a b : Std.HashMap String MoveAliasMap) : Bool :=
  a.size == b.size && a.toList.all fun (k, va) =>
    match b.get? k with
    | some vb => moveAliasMapEq va vb
    | none => false

private structure MoveCheckCtx where
  sym : SymbolTable
  enclosingClass? : Option String := none
  thisIsConst : Bool := false
  retTy : QualType := QualType.plain .void
  localTys : Std.HashMap String QualType := {}
  aliasMap : MoveAliasMap := {}
  scopeShadowed : MoveEnv := {}
  breakEnvs : List MoveEnv := []
  contEnvs : List MoveEnv := []
  inLabelEnvs : Std.HashMap String MoveEnv := {}
  outGotoEnvs : Std.HashMap String (List MoveEnv) := {}
  inLabelAliases : Std.HashMap String MoveAliasMap := {}
  outGotoAliases : Std.HashMap String (List MoveAliasMap) := {}

private def recordShadowCheck (ctx : MoveCheckCtx) (env : MoveEnv) (nm : String) :
    MoveCheckCtx :=
  if ctx.scopeShadowed.contains nm then ctx
  else match env.get? nm with
    | some vOuter => { ctx with scopeShadowed := ctx.scopeShadowed.insert nm vOuter }
    | none => ctx

private def exitCheckScope (outerCtx : MoveCheckCtx) (entryEnv : MoveEnv)
    (innerCtx : MoveCheckCtx) (innerEnv : MoveEnv) (innerLabels : Std.HashSet String) :
    MoveCheckCtx × MoveEnv :=
  let snap := innerCtx.scopeShadowed
  let brk' := restoreNewExitEnvs outerCtx.breakEnvs.length innerCtx.breakEnvs snap
  let cnt' := restoreNewExitEnvs outerCtx.contEnvs.length innerCtx.contEnvs snap
  let goto' := restoreShadowedGotoMap outerCtx.outGotoEnvs innerCtx.outGotoEnvs innerLabels snap
  let gotoAm' := restoreShadowedGotoAliasMap outerCtx.aliasMap outerCtx.outGotoAliases
    innerCtx.outGotoAliases innerLabels snap
  let am' := restoreShadowedAliasMap outerCtx.aliasMap innerCtx.aliasMap snap
  let outCtx := {
    outerCtx with
    aliasMap := am', breakEnvs := brk', contEnvs := cnt'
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

private def requireTargetsLive (env : MoveEnv) (tgts : List String) : Except String Unit := do
  for t in tgts do
    requireVarLive env t

private def markTargetsConsumed (env : MoveEnv) (tgts : List String) : MoveEnv :=
  let liveTgts := tgts.filter env.contains
  match liveTgts with
  | [] => env
  | [t] => env.insert t .moved
  | _ =>
    liveTgts.foldl (fun e t => e.insert t ((e.getD t .live).join .maybeMoved)) env

private def reviveMustTarget (env : MoveEnv) (tgt? : Option String) : MoveEnv :=
  match tgt? with
  | some tgt => if env.contains tgt then env.insert tgt .live else env
  | none => env

private def requireLValDerefTargetsLive (ctx : MoveCheckCtx) (env : MoveEnv) :
    CppLVal → Except String Unit
  | .deref p =>
    match unwrapPtrArithRoot? ctx.localTys p with
    | some (root, off?) =>
      requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
    | none => pure ()
  | .index a i =>
    match unwrapPtrArithRoot? ctx.localTys a with
    | some (root, baseOff?) =>
      let off? := addOptInt baseOff? (constIntLitOf? i)
      requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
    | none => pure ()
  | _ => pure ()

private def reviveLValDerefTarget (ctx : MoveCheckCtx) (env : MoveEnv) : CppLVal → MoveEnv
  | .deref p =>
    match unwrapPtrArithRoot? ctx.localTys p with
    | some (root, off?) =>
      reviveMustTarget env (mustDerefTargetWholeVar? ctx.aliasMap root off?)
    | none => env
  | .index a i =>
    match unwrapPtrArithRoot? ctx.localTys a with
    | some (root, baseOff?) =>
      let off? := addOptInt baseOff? (constIntLitOf? i)
      reviveMustTarget env (mustDerefTargetWholeVar? ctx.aliasMap root off?)
    | none => env
  | _ => env

mutual
  private partial def checkMoveExpr (ctx : MoveCheckCtx) (env : MoveEnv) (consume : Bool)
      (e : CppExpr) : Except String MoveEnv := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
    | .thisExpr | .qualVar _ _ | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ =>
      pure env
    | .var nm =>
      requireVarLive env nm
      requireTargetsLive env (expandRefAliasWholeVars ctx.aliasMap nm)
      pure env
    | .stdMove (.var nm) =>
      requireVarLive env nm
      let refTgts := expandRefAliasWholeVars ctx.aliasMap nm
      requireTargetsLive env refTgts
      if consume then
        if let some lty := ctx.localTys.get? nm then
          if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
            throw s!"cannot std::move from const variable '{prettyMovedVarName nm}'"
        pure (markTargetsConsumed (env.insert nm .moved) refTgts)
      else
        pure env
    | .stdMove (.stdMove sub) =>
      checkMoveExpr ctx env consume (.stdMove sub)
    | .stdMove sub =>
      if consume then
        if let some vTy :=
            inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys sub then
          if vTy.isConst then
            throw s!"cannot std::move from const '{ppQualType vTy}'"
      let env1 ← checkMoveExpr ctx env false sub
      if consume then
        match exprAccessKey? ctx.localTys sub with
        | some (.derefElem root off? []) =>
          let tgts := expandDerefAliasWholeVars ctx.aliasMap root off?
          pure (markTargetsConsumed env1 tgts)
        | some (.wholeVar nm) =>
          let tgts := expandRefAliasWholeVars ctx.aliasMap nm
          pure (markTargetsConsumed (env1.insert nm .moved) tgts)
        | _ => pure env1
      else
        pure env1
    | .stdCall "__cpp_ivec_moved" [] [.var nm] =>
      pure (env.insert nm .moved)
    | .cast t s | .staticCast t s | .reinterpretCast t s =>
      checkCastMoveSafety ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys t s
      checkMoveExpr ctx env false s
    | .unary .deref sub =>
      if let some (root, off?) := unwrapPtrArithRoot? ctx.localTys sub then
        requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
      checkMoveExpr ctx env false sub
    | .arrow ptr _ =>
      if let some (root, off?) := unwrapPtrArithRoot? ctx.localTys ptr then
        requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
      checkMoveExpr ctx env false ptr
    | .unary _ s | .field s _ =>
      checkMoveExpr ctx env false s
    | .optSome _ s | .expErr _ _ s =>
      checkMoveExpr ctx env true s
    | .expOk _ _ (some s) => checkMoveExpr ctx env true s
    | .expOk _ _ none | .optNone _ => pure env
    | .binary .logand l r | .binary .logor l r =>
      let envL ← checkMoveExpr ctx env false l
      let envR ← checkMoveExpr ctx envL false r
      pure (mergeMoveEnvs envL envR)
    | .index a i =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, a), (false, i)] ctx.aliasMap
      if let some (root, baseOff?) := unwrapPtrArithRoot? ctx.localTys a then
        let off? := addOptInt baseOff? (constIntLitOf? i)
        requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
      let env1 ← checkMoveExpr ctx env false a
      checkMoveExpr ctx env1 false i
    | .binary _ l r | .spanMake _ l r =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, l), (false, r)] ctx.aliasMap
      let env1 ← checkMoveExpr ctx env false l
      checkMoveExpr ctx env1 false r
    | .ternary c t f =>
      checkTernaryMoveSafety ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys t f
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, c), (consume, t)] ctx.aliasMap
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, c), (consume, f)] ctx.aliasMap
      let envC ← checkMoveExpr ctx env false c
      let envT ← checkMoveExpr ctx envC consume t
      let envF ← checkMoveExpr ctx envC consume f
      pure (mergeMoveEnvs envT envF)
    | .call [fn] _ args =>
      let flags :=
        callArgConsumeFlags ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys fn args
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (flags.zip args) ctx.aliasMap
      let mut cur := env
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      match lookupCallTargetParams ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          fn args with
      | some (skipFirst, params) =>
        let checkArgs := if skipFirst then args.drop 1 else args
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          params checkArgs
      | none =>
        if fn.startsWith fnCallSentinelPfx then
          throw "cannot resolve function-pointer call signature for move/copy safety check"
      pure cur
    | .stdCall fn ts args =>
      if fn == "__cpp_placement_move" then
        if let [dstE, srcE] := args then
          checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            [(false, dstE), (true, srcE)] ctx.aliasMap
          let env1 ← checkMoveExpr ctx env false dstE
          return ← checkMoveExpr ctx env1 true srcE
      if fn == "__cpp_exp_take" || fn == "__cpp_exp_take_chk" ||
         fn == "__cpp_opt_take" || fn == "__cpp_opt_take_chk" then
        if let [recvE] := args then
          match recvE with
          | .var nm =>
            requireVarLive env nm
            let refTgts := expandRefAliasWholeVars ctx.aliasMap nm
            requireTargetsLive env refTgts
            return markTargetsConsumed (env.insert nm .moved) refTgts
          | _ =>
            return ← checkMoveExpr ctx env true recvE
      if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        if let [sp, idxE] := args then
          if let some (root, baseOff?) := unwrapPtrArithRoot? ctx.localTys sp then
            let off? := addOptInt baseOff? (constIntLitOf? idxE)
            requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
      if fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor" then
        if let [recvE, defE] := args then
          let recvCons := recvE matches .stdMove _
          checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            [(recvCons, recvE), (true, defE)] ctx.aliasMap
          let env1 ← checkMoveExpr ctx env recvCons recvE
          return ← checkMoveExpr ctx env1 true defE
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
      for a in args do
        cur ← checkMoveExpr ctx cur false a
      pure cur
    | .call _ _ args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·)) ctx.aliasMap
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur false a
      pure cur
    | .ctorCall _ args | .tupleLit args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·)) ctx.aliasMap
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur true a
      pure cur
    | .callExpr callee args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, callee) :: args.map (true, ·)) ctx.aliasMap
      let env1 ← checkMoveExpr ctx env false callee
      let mut cur := env1
      for a in args do
        cur ← checkMoveExpr ctx cur true a
      pure cur
    | .lambda _ _ _ _ _ _ =>
      throw "internal error: unlowered lambda expression reached MoveSem"
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ =>
      throw "internal error: uninstantiated template expression reached MoveSem"
    | .methodCall obj meth args =>
      let flags := methodArgConsumeFlags ctx.sym meth args.length
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, obj) :: flags.zip args) ctx.aliasMap
      let env1 ← checkMoveExpr ctx env false obj
      let mut cur := env1
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
      if let some (_, mi) := findMethodByMangled ctx.sym realM then
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          mi.params args
      pure cur
    | .arrowMethodCall ptr meth args =>
      let flags := methodArgConsumeFlags ctx.sym meth args.length
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, .unary .deref ptr) :: flags.zip args) ctx.aliasMap
      if let some (root, off?) := unwrapPtrArithRoot? ctx.localTys ptr then
        requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
      let env1 ← checkMoveExpr ctx env false ptr
      let mut cur := env1
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
      if let some (_, mi) := findMethodByMangled ctx.sym realM then
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          mi.params args
      pure cur

  private partial def checkMoveLValRead (ctx : MoveCheckCtx) (env : MoveEnv) (lv : CppLVal) :
      Except String MoveEnv := do
    match lv with
    | .var nm =>
      requireVarLive env nm
      requireTargetsLive env (expandRefAliasWholeVars ctx.aliasMap nm)
      pure env
    | .deref p | .exprDot p _ =>
      checkMoveExpr ctx env false p
    | .arrow p _ =>
      if let some (root, off?) := unwrapPtrArithRoot? ctx.localTys p then
        requireTargetsLive env (expandDerefAliasWholeVars ctx.aliasMap root off?)
      checkMoveExpr ctx env false p
    | .index a i =>
      let env1 ← checkMoveExpr ctx env false a
      checkMoveExpr ctx env1 false i
    | .dot b _ =>
      requireLValDerefTargetsLive ctx env b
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
          curEnv := curEnv.insert nm .live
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
        Except String (Option MoveEnv × List MoveEnv × Option MoveEnv ×
          Std.HashMap String (List MoveEnv) × Std.HashMap String (List MoveAliasMap) ×
          MoveAliasMap) := do
      let loopCtx : MoveCheckCtx := {
        ctx with
        aliasMap := inAlias, scopeShadowed := {}
        breakEnvs := [], contEnvs := []
        outGotoEnvs := gotosIn, outGotoAliases := gotoAmsIn
      }
      if isDoWhile then
        let (c1, envB, ftB) ← checkMoveScopedStmt loopCtx inEnv inReach body
        let preCondEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        match preCondEnvs with
        | [] => pure (none, c1.breakEnvs, none, c1.outGotoEnvs, c1.outGotoAliases, c1.aliasMap)
        | h :: tl =>
          let envPreCond := tl.foldl mergeMoveEnvs h
          let envAfterCond ← match cond? with
            | some ce => checkMoveExpr c1 envPreCond false ce
            | none => pure envPreCond
          let back? := if cond?.any isConstFalseCpp then none else some envAfterCond
          let condExit? := match cond? with
            | some ce => if isConstTrueCpp ce then none else some envAfterCond
            | none => none
          pure (condExit?, c1.breakEnvs, back?, c1.outGotoEnvs, c1.outGotoAliases, c1.aliasMap)
      else
        let envC ← match cond? with
          | some ce => if inReach then checkMoveExpr loopCtx inEnv false ce else pure inEnv
          | none => pure inEnv
        let bodyReach := inReach && !(cond?.any isConstFalseCpp)
        let (c1, envB, ftB) ← checkMoveScopedStmt loopCtx envC bodyReach body
        let preStepEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        let (back?, gotosOut, gotoAmsOut, aliasOut) ← match preStepEnvs with
          | [] => pure (none, c1.outGotoEnvs, c1.outGotoAliases, c1.aliasMap)
          | h :: tl =>
            let joined := tl.foldl mergeMoveEnvs h
            match step? with
            | some stS =>
              let (cSt, envSt, _) ← checkMoveScopedStmt c1 joined true stS
              pure (some envSt, cSt.outGotoEnvs, cSt.outGotoAliases, cSt.aliasMap)
            | none => pure (some joined, c1.outGotoEnvs, c1.outGotoAliases, c1.aliasMap)
        let condExit? :=
          if !inReach then none
          else match cond? with
            | some ce => if isConstTrueCpp ce then none else some envC
            | none => none
        pure (condExit?, c1.breakEnvs, back?, gotosOut, gotoAmsOut, aliasOut)
    let (condExit1?, brkEnvs1, back1?, gotos1, gotoAms1, am1) ←
      runOnce env0 reach0 ctx.aliasMap ctx.outGotoEnvs ctx.outGotoAliases
    let (headerEnv, condExitOut?, brkEnvsOut, gotosOut, gotoAmsOut, amOut) ← match back1? with
      | none => pure (env0, condExit1?, brkEnvs1, gotos1, gotoAms1, am1)
      | some b1 => do
        let mut hdr :=
          if reach0 then mergeMoveEnvs env0 (restrictMoveEnv env0 b1)
          else restrictMoveEnv env0 b1
        let mut hdrAm := mergeMoveAliasMaps ctx.aliasMap am1
        let mut accCondExit? := condExit1?
        let mut accBrkEnvs := brkEnvs1
        let mut accGotos := gotos1
        let mut accGotoAms := gotoAms1
        let maxIters := env0.size * 2 + 8
        let mut converged := false
        for _ in [:maxIters] do
          let (ce?, brk, back?, gOut, gaOut, aOut) ← runOnce hdr true hdrAm accGotos accGotoAms
          accCondExit? := mergeOptMoveEnv accCondExit? ce?
          accBrkEnvs := accBrkEnvs ++ brk
          accGotos := gOut
          accGotoAms := gaOut
          match back? with
          | none =>
            hdrAm := mergeMoveAliasMaps hdrAm aOut
            converged := true
            break
          | some bNext =>
            let nextHdr := mergeMoveEnvs hdr (restrictMoveEnv env0 bNext)
            let nextAm := mergeMoveAliasMaps hdrAm aOut
            if moveEnvEq hdr nextHdr && moveAliasMapEq hdrAm nextAm then
              hdr := nextHdr
              hdrAm := nextAm
              converged := true
              break
            hdr := nextHdr
            hdrAm := nextAm
        if !converged then
          throw "move analysis loop fixpoint did not converge"
        pure (hdr, accCondExit?, accBrkEnvs, accGotos, accGotoAms, hdrAm)
    let exitEnvs : List MoveEnv := condExitOut?.toList ++ brkEnvsOut
    let outAm := mergeMoveAliasMaps ctx.aliasMap amOut
    match exitEnvs with
    | [] => pure (restrictMoveEnv env0 headerEnv, false, gotosOut, gotoAmsOut, outAm)
    | h :: tl =>
      let merged := tl.foldl mergeMoveEnvs h
      pure (restrictMoveEnv env0 merged, true, gotosOut, gotoAmsOut, outAm)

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
      let env1 ← match init with
        | .zeroInit => pure env
        | .expr e => checkMoveExpr ctx env (!ty.isRef) e
        | .ctorArgs es =>
          let items := es.map fun e => (!(e matches .call _ _ _), e)
          checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            items ctx.aliasMap
          let mut cur := env
          for (cFlag, e) in items do
            cur ← checkMoveExpr ctx cur cFlag e
          pure cur
      let am' := match init with
        | .zeroInit => ctx.aliasMap.eraseVar nm
        | .expr e => updateAliasMapForExprInit ctx.sym ctx.localTys ctx.aliasMap ty nm e
        | .ctorArgs es => updateAliasMapForArgsInit ctx.sym ctx.localTys ctx.aliasMap ty nm es
      let ctx1 := recordShadowCheck ctx env1 nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty, aliasMap := am' }
      pure (ctx', env1.insert nm .live, true)
    | .autoDecl ty nm e =>
      checkQualTypeMoveRules ctx.sym s!"variable '{nm}'" ty
      if ty.isRValRef then
        checkClassCanMoveConstruct ctx.sym ty s!"rvalue-reference variable '{nm}'"
        let inner := ty.stripRef
        if let some cls := classNameOfQualType? ctx.sym inner then
          if inner.isConst && isMoveSensitiveClass ctx.sym cls then
            throw s!"variable '{nm}' cannot have type 'const {cls} &&' for move-only/RAII class"
      let env1 ← checkMoveExpr ctx env (!ty.isRef) e
      let am' := updateAliasMapForExprInit ctx.sym ctx.localTys ctx.aliasMap ty nm e
      let ctx1 := recordShadowCheck ctx env1 nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty, aliasMap := am' }
      pure (ctx', env1.insert nm .live, true)
    | .ctorDecl ty nm args =>
      checkQualTypeMoveRules ctx.sym s!"variable '{nm}'" ty
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·)) ctx.aliasMap
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur true a
      let am' := updateAliasMapForArgsInit ctx.sym ctx.localTys ctx.aliasMap ty nm args
      let ctx1 := recordShadowCheck ctx cur nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty, aliasMap := am' }
      pure (ctx', cur.insert nm .live, true)
    | .structBindDecl _ _ vars e =>
      let mut cur ← checkMoveExpr ctx env true e
      let mut ctx' := ctx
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
      let env1 ← checkMoveExpr ctx env true rhs
      if isRef then
        let am' := match ctx.localTys.get? nm with
          | some lty => updateRefPointeeAliasMap ctx.localTys ctx.aliasMap lty nm rhs
          | none => ctx.aliasMap
        let env2 := reviveMustTarget (env1.insert nm .live)
          (mustRefTargetWholeVar? ctx.aliasMap nm)
        pure ({ ctx with aliasMap := am' }, env2, true)
      else
        let am' := match ctx.localTys.get? nm with
          | some lty => updateAliasMapForExprInit ctx.sym ctx.localTys ctx.aliasMap lty nm rhs
          | none => ctx.aliasMap.eraseVar nm
        pure ({ ctx with aliasMap := am' }, env1.insert nm .live, true)
    | .assign (.var nm) (some _) rhs =>
      requireVarLive env nm
      requireTargetsLive env (expandRefAliasWholeVars ctx.aliasMap nm)
      checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (.var nm) true rhs ctx.aliasMap
      let env1 ← checkMoveExpr ctx env false rhs
      pure (ctx, env1, true)
    | .assign lv op? rhs =>
      checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        lv op?.isSome rhs ctx.aliasMap
      if op?.isSome then
        requireLValDerefTargetsLive ctx env lv
      let env1 ← checkMoveLValRead ctx env lv
      let env2 ← checkMoveExpr ctx env1 op?.isNone rhs
      let env3 := if op?.isNone then reviveLValDerefTarget ctx env2 lv else env2
      let am' :=
        if op?.isNone then updateIndirectAliasMapForAssign ctx.localTys ctx.aliasMap lv (some rhs)
        else ctx.aliasMap
      pure ({ ctx with aliasMap := am' }, env3, true)
    | .incDec lv _ =>
      requireLValDerefTargetsLive ctx env lv
      let env1 ← checkMoveLValRead ctx env lv
      pure (ctx, env1, true)
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ =>
      let env1 ← checkMoveExpr ctx env false e
      let am' := match e with
        | .call [fn] _ args =>
          let params? := (lookupCallTargetParams ctx.sym ctx.enclosingClass? ctx.thisIsConst
            ctx.localTys fn args).map fun (skipFirst, ps) =>
              if skipFirst then { ty := QualType.plain .void } :: ps else ps
          updateAliasMapForCallArgs ctx.localTys ctx.aliasMap params? args
        | .call _ _ args | .callExpr _ args =>
          updateAliasMapForCallArgs ctx.localTys ctx.aliasMap none args
        | .methodCall obj meth args | .arrowMethodCall obj meth args =>
          let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
          let params? := (findMethodByMangled ctx.sym realM).map fun (_, mi) =>
            { ty := QualType.plain .void } :: mi.params
          updateAliasMapForCallArgs ctx.localTys ctx.aliasMap params? (obj :: args)
        | _ => ctx.aliasMap
      pure ({ ctx with aliasMap := am' }, env1, true)
    | .callStmt tgts [fn] _ args =>
      let flags :=
        callArgConsumeFlags ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys fn args
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (flags.zip args) ctx.aliasMap
      let mut cur := env
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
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
      let mut ctx' := {
        ctx with
        aliasMap := updateAliasMapForCallArgs ctx.localTys ctx.aliasMap effParams? args
      }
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
          cur := cur.insert nm .live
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
              | some lty => updateRefPointeeAliasMap ctx'.localTys ctx'.aliasMap lty nm callExprRep
              | none => ctx'.aliasMap
            cur := reviveMustTarget (cur.insert nm .live)
              (mustRefTargetWholeVar? ctx'.aliasMap nm)
            ctx' := { ctx' with aliasMap := amUpd }
          else
            let amUpd := match ctx'.localTys.get? nm with
              | some lty =>
                updateAliasMapForExprInit ctx'.sym ctx'.localTys ctx'.aliasMap lty nm callExprRep
              | none => ctx'.aliasMap.eraseVar nm
            ctx' := { ctx' with aliasMap := amUpd }
            cur := cur.insert nm .live
        | .lval lv =>
          for (a, cFlag) in args.zip flags do
            let consKeys := collectConsumedMoveKeysInExpr ctx.sym ctx.enclosingClass?
              ctx.thisIsConst ctx.localTys cFlag a ctx.aliasMap
            let lhsKeys := collectLValAddrReadKeys ctx.localTys ctx.aliasMap lv
            for ck in consKeys do
              if lhsKeys.any (fun rk => moveKeyConflict rk ck) then
                throw (s!"cannot read and std::move '{prettyConflictKey ck}' in the same " ++
                  "call statement (evaluate read before move in a separate statement)")
          cur ← checkMoveLValRead ctx' cur lv
          cur := reviveLValDerefTarget ctx' cur lv
          let amUpd := updateIndirectAliasMapForAssign ctx'.localTys ctx'.aliasMap lv
            (some callExprRep)
          ctx' := { ctx' with aliasMap := amUpd }
      pure (ctx', cur, true)
    | .callStmt _ _ _ args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·)) ctx.aliasMap
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur false a
      pure (ctx, cur, true)
    | .ifStmt cond thn els? =>
      let envC ← if reach then checkMoveExpr ctx env false cond else pure env
      let (cT, envT, ftT) ← checkMoveScopedStmt ctx envC reach thn
      let (cE, envE, ftE) ←
        match els? with
        | some els => checkMoveScopedStmt { cT with aliasMap := ctx.aliasMap } envC reach els
        | none => pure ({ cT with aliasMap := ctx.aliasMap }, envC, reach)
      let res :=
        match ftT, ftE with
        | true, true =>
          ({ cE with aliasMap := mergeMoveAliasMaps cT.aliasMap cE.aliasMap },
            mergeMoveEnvs envT envE, true)
        | true, false => ({ cE with aliasMap := cT.aliasMap }, envT, true)
        | false, true => (cE, envE, true)
        | false, false => ({ cE with aliasMap := ctx.aliasMap }, envC, false)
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
      let envS ← if reach then checkMoveExpr ctx env false scrut else pure env
      let mut brkExits : List MoveEnv := []
      let mut fallEnv? : Option MoveEnv := none
      let mut outConts := ctx.contEnvs
      let mut outGotos := ctx.outGotoEnvs
      let mut outGotoAms := ctx.outGotoAliases
      let mut outAm := ctx.aliasMap
      for arm in arms do
        let hasDirect := reach && (!arm.vals.isEmpty || arm.hasDefault)
        let (armEnv, armReach) := match hasDirect, fallEnv? with
          | true, some fe => (mergeMoveEnvs envS fe, true)
          | true, none => (envS, true)
          | false, some fe => (fe, true)
          | false, none => (envS, false)
        let armCtx : MoveCheckCtx := {
          ctx with
          aliasMap := outAm, scopeShadowed := {}, breakEnvs := []
          contEnvs := outConts, outGotoEnvs := outGotos, outGotoAliases := outGotoAms
        }
        let (cA, envA, ftA) ← checkMoveStmtList armCtx armEnv armReach arm.body
        let armLbls := arm.body.foldl collectLabelsInMoveStmt {}
        let snap := cA.scopeShadowed
        outConts := restoreNewExitEnvs outConts.length cA.contEnvs snap
        outGotos := restoreShadowedGotoMap outGotos cA.outGotoEnvs armLbls snap
        outGotoAms := restoreShadowedGotoAliasMap ctx.aliasMap outGotoAms cA.outGotoAliases
          armLbls snap
        outAm := mergeMoveAliasMaps outAm (restoreShadowedAliasMap ctx.aliasMap cA.aliasMap snap)
        brkExits := brkExits ++ (cA.breakEnvs.map fun e => restoreShadowedEnv e snap)
        fallEnv? := if ftA then some (restrictMoveEnv envS envA snap) else none
      let exitEnvs : List MoveEnv :=
        (if reach && !(arms.any (·.hasDefault)) then [envS] else []) ++
        brkExits ++ fallEnv?.toList
      let outCtx := {
        ctx with
        contEnvs := outConts, outGotoEnvs := outGotos, outGotoAliases := outGotoAms
        aliasMap := outAm
      }
      match exitEnvs with
      | [] => pure (outCtx, envS, false)
      | h :: tl => pure (outCtx, restrictMoveEnv env (tl.foldl mergeMoveEnvs h), true)
    | .breakStmt =>
      pure ({ ctx with breakEnvs := env :: ctx.breakEnvs }, env, false)
    | .continueStmt =>
      pure ({ ctx with contEnvs := env :: ctx.contEnvs }, env, false)
    | .retStmt vals =>
      if vals.length > 1 then
        let retItems : List (Bool × CppExpr) := match ctx.retTy.ty with
          | .tuple ts => (vals.zip ts).map fun (v, t) => (!t.isRef, v)
          | _ => vals.map fun v => (!ctx.retTy.isRef, v)
        checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          retItems ctx.aliasMap
      let mut cur := env
      match ctx.retTy.ty with
      | .tuple ts =>
        for (v, t) in vals.zip ts do
          cur ← checkMoveExpr ctx cur (!t.isRef) v
      | _ =>
        let cFlag := !ctx.retTy.isRef
        for v in vals do cur ← checkMoveExpr ctx cur cFlag v
      pure (ctx, cur, false)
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

/-- Run static linear use-after-move verification on a single body with `params`. -/
def checkMoveBody (sym : SymbolTable) (params : List ParamDecl) (body : List CppStmt)
    (enclosingClass? : Option String := none) (retTy : QualType := QualType.plain .void)
    (thisIsConst : Bool := false) (maxGotoRounds? : Option Nat := none) : Except String Unit := do
  let mut initEnv : MoveEnv := {}
  let mut initTys : Std.HashMap String QualType := {}
  for p in params do
    if let some nm := p.name then
      initEnv := initEnv.insert nm .live
      initTys := initTys.insert nm p.ty
  runMoveStmtListFixpoint { sym, enclosingClass?, thisIsConst, retTy, localTys := initTys }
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
              let mut env0 : MoveEnv := {}
              let mut tys0 : Std.HashMap String QualType := {}
              for p in c.params do
                if let some nm := p.name then
                  env0 := env0.insert nm .live
                  tys0 := tys0.insert nm p.ty
              let mctx : MoveCheckCtx := {
                sym, enclosingClass? := some cd.name, thisIsConst := false
                retTy := QualType.plain .void, localTys := tys0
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
                  env0 ← checkMoveExpr mctx env0 cFlag a
              runMoveStmtListFixpoint mctx env0 body
        if let some dt := cd.dtor then
          if let some body := dt.body then
            checkMoveBody sym [] body (some cd.name) (QualType.plain .void) false
    | _ => pure ()

end LeanQbe.T.Frontend.C0.Cpp
