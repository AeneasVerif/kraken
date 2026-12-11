/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Perceus.InsertRC
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Sound
public import LeanQbe.T.LeanLCNF.Perceus.LowerSoundMut

/-!
# End-to-End Perceus RC Insertion, FBIP Reuse/Mutation, and Lowering Soundness (`Perceus.Sound`)

Composes `LeanQbe.T.LeanLCNF.Passes.ResetReuse` (`insertResetReuseMod`, `expandResetReuseMod`,
`fbipMod`), expanded-`isShared` join-point specialization (`specializeExpandedMod`), verified
Perceus RC insertion (`insertRC`), and first-order FBIP lowering (`LowerSoundMut`) into end-to-end
theorems:
1. **`insertRC` certification & soundness**:
   - `insertRC_rcCheck_ok`, `insertRC_pmoduleOk`, `insertRC_pmoduleOkIdx`,
   - `insertRC_sound`, `insertRC_sound_idx` (Tier-P → Tier-H via `perceus_sound{,_idx}`).
2. **Full Perceus FBIP pipeline (`compilePerceusMut`: `insertResetReuseMod → expandResetReuseMod →
   specializeExpandedMod → insertRC`)**:
   - `compilePerceusMut_rcCheck_ok`, `compilePerceusMut_pmoduleOk`,
     `compilePerceusMut_pmoduleOkIdx`, `compilePerceusMut_sound`, `compilePerceusMut_sound_idx`.
3. **End-to-end Tier-P → Perceus → `LeanQbe.T` (`ModuleOk`, `ModuleSccOk`, `Env.semScc`)**:
   - `perceus_lower_moduleOk{,_idx,_semScc}` and `perceus_lower_moduleOk{,_idx,_semScc}_osetOnly`,
   - `insertRC_lower_moduleOk{,_idx,_semScc}` and `insertRC_lower_moduleOk{,_idx,_semScc}_osetOnly`,
   - `compilePerceusMut_lower_moduleOk{,_idx,_semScc}` and `*_osetOnly`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Perceus

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes
open LeanQbe.T.LeanLCNF.Passes.ResetReuse

/-! ## 0. Expanded `ResetReuse` Join-Point Specialization for Perceus `RcCheck` -/

/-- Rename free occurrences of `src` to `dst` in an `LcArg`. -/
@[expose] public def renameArg (src dst : Nat) : LcArg → LcArg
  | .erased => .erased
  | .var y => .var (if y == src then dst else y)

/-- Rename free occurrences of `src` to `dst` across a list of `LcArg`s. -/
@[expose] public def renameArgs (src dst : Nat) : List LcArg → List LcArg
  | [] => []
  | a :: as => renameArg src dst a :: renameArgs src dst as

/-- Rename free occurrences of `src` to `dst` in an `LcVal`. -/
@[expose] public def renameVal (src dst : Nat) : LcVal → LcVal
  | .lit l => .lit l
  | .erased => .erased
  | .ap f as => .ap (if f == src then dst else f) (renameArgs src dst as)
  | .ctor ci as => .ctor ci (renameArgs src dst as)
  | .oproj i y => .oproj i (if y == src then dst else y)
  | .uproj i y => .uproj i (if y == src then dst else y)
  | .sproj n off y => .sproj n off (if y == src then dst else y)
  | .fap f as => .fap f (renameArgs src dst as)
  | .pap f as => .pap f (renameArgs src dst as)
  | .reset n y => .reset n (if y == src then dst else y)
  | .reuse y ci upd as => .reuse (if y == src then dst else y) ci upd (renameArgs src dst as)
  | .box t y => .box t (if y == src then dst else y)
  | .unbox y => .unbox (if y == src then dst else y)
  | .isShared y => .isShared (if y == src then dst else y)

mutual
/-- Rename free occurrences of `src` to `dst` throughout `LcCode` (including mutation targets). -/
@[expose] public def renameVarCode (src dst : Nat) : LcCode → LcCode
  | .let_ z ty v k =>
    .let_ z ty (renameVal src dst v) (if z == src then k else renameVarCode src dst k)
  | .jp j ps body k =>
    let body' := if paramsHasId src ps then body else renameVarCode src dst body
    .jp j ps body' (renameVarCode src dst k)
  | .jmp j as => .jmp j (renameArgs src dst as)
  | .cases x alts => .cases (if x == src then dst else x) (renameVarAlts src dst alts)
  | .ret a => .ret (renameArg src dst a)
  | .unreach => .unreach
  | .oset x i a k =>
    .oset (if x == src then dst else x) i (renameArg src dst a) (renameVarCode src dst k)
  | .uset x i y k =>
    .uset (if x == src then dst else x) i (if y == src then dst else y) (renameVarCode src dst k)
  | .sset x n off y ty k =>
    .sset (if x == src then dst else x) n off (if y == src then dst else y) ty
      (renameVarCode src dst k)
  | .setTag x cidx k =>
    .setTag (if x == src then dst else x) cidx (renameVarCode src dst k)
  | .inc x n chk k =>
    .inc (if x == src then dst else x) n chk (renameVarCode src dst k)
  | .dec x n chk k =>
    .dec (if x == src then dst else x) n chk (renameVarCode src dst k)
  | .del x k =>
    .del (if x == src then dst else x) (renameVarCode src dst k)

/-- `renameVarCode` across `cases` alternatives. -/
@[expose] public def renameVarAlts (src dst : Nat) : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest => (pat, renameVarCode src dst b) :: renameVarAlts src dst rest
end

mutual
/-- Replace non-shadowed `.jmp j [a]` jumps with `.ret a`. -/
@[expose] public def substJmpToRet (j : Nat) : LcCode → LcCode
  | .let_ z ty v k => .let_ z ty v (substJmpToRet j k)
  | .jp j' ps body k =>
    if j' == j then .jp j' ps body k
    else .jp j' ps (substJmpToRet j body) (substJmpToRet j k)
  | .jmp j' as =>
    if j' == j then
      match as with
      | [a] => .ret a
      | _ => .jmp j' as
    else .jmp j' as
  | .cases x alts => .cases x (substJmpToRetAlts j alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i a k => .oset x i a (substJmpToRet j k)
  | .uset x i y k => .uset x i y (substJmpToRet j k)
  | .sset x n off y ty k => .sset x n off y ty (substJmpToRet j k)
  | .setTag x cidx k => .setTag x cidx (substJmpToRet j k)
  | .inc x n chk k => .inc x n chk (substJmpToRet j k)
  | .dec x n chk k => .dec x n chk (substJmpToRet j k)
  | .del x k => .del x (substJmpToRet j k)

/-- `substJmpToRet` across `cases` alternatives. -/
@[expose] public def substJmpToRetAlts (j : Nat) : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest => (pat, substJmpToRet j b) :: substJmpToRetAlts j rest
end

/-- Helper matching `[p]` and `.ret (.var p.id)`. -/
@[expose] public def isSingleParamRetBody (ps : List LcParam) (body : LcCode) : Bool :=
  match ps, body with
  | [p], .ret (.var pid) => pid == p.id
  | _, _ => false

mutual
/-- Inline trivial `.jp j [p] (.ret (.var p.id)) k` join points emitted by `expandResetReuseMod`. -/
@[expose] public def inlineTrivialRetJp : LcCode → LcCode
  | .let_ z ty v k => .let_ z ty v (inlineTrivialRetJp k)
  | .jp j ps body k =>
    let body' := inlineTrivialRetJp body
    let k' := inlineTrivialRetJp k
    if isSingleParamRetBody ps body' then substJmpToRet j k'
    else .jp j ps body' k'
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (inlineTrivialRetJpAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i a k => .oset x i a (inlineTrivialRetJp k)
  | .uset x i y k => .uset x i y (inlineTrivialRetJp k)
  | .sset x n off y ty k => .sset x n off y ty (inlineTrivialRetJp k)
  | .setTag x cidx k => .setTag x cidx (inlineTrivialRetJp k)
  | .inc x n chk k => .inc x n chk (inlineTrivialRetJp k)
  | .dec x n chk k => .dec x n chk (inlineTrivialRetJp k)
  | .del x k => .del x (inlineTrivialRetJp k)

/-- `inlineTrivialRetJp` across `cases` alternatives. -/
@[expose] public def inlineTrivialRetJpAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest => (pat, inlineTrivialRetJp b) :: inlineTrivialRetJpAlts rest
end

/-- Pick arm `0` or `1` from an already-folded 2-arm Boolean `cases` list. -/
@[expose] public def pickKnownBoolArm (discr : Nat) (isTrue : Bool)
    (alts : List (LcPat × LcCode)) : LcCode :=
  match isTrue, alts with
  | false, (.ctor 0 _, b0) :: _ => b0
  | true, (.ctor 0 _, _) :: (.ctor 1 _, b1) :: _ => b1
  | _, _ => .cases discr alts

mutual
/-- Fold 2-arm Boolean `.cases shVar [(.ctor 0 _, b0), (.ctor 1 _, b1)]` under known tag `0`/`1`. -/
@[expose] public def foldKnownBool (shVar : Nat) (isTrue : Bool) : LcCode → LcCode
  | .let_ z ty v k =>
    if z == shVar then .let_ z ty v k
    else .let_ z ty v (foldKnownBool shVar isTrue k)
  | .jp j ps body k =>
    let body' := if paramsHasId shVar ps then body else foldKnownBool shVar isTrue body
    .jp j ps body' (foldKnownBool shVar isTrue k)
  | .jmp j as => .jmp j as
  | .cases discr alts =>
    let alts' := foldKnownBoolAlts shVar isTrue alts
    if discr == shVar then pickKnownBoolArm discr isTrue alts'
    else .cases discr alts'
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i a k =>
    if x == shVar then .oset x i a k else .oset x i a (foldKnownBool shVar isTrue k)
  | .uset x i y k =>
    if x == shVar then .uset x i y k else .uset x i y (foldKnownBool shVar isTrue k)
  | .sset x n off y ty k =>
    if x == shVar then .sset x n off y ty k
    else .sset x n off y ty (foldKnownBool shVar isTrue k)
  | .setTag x cidx k =>
    if x == shVar then .setTag x cidx k else .setTag x cidx (foldKnownBool shVar isTrue k)
  | .inc x n chk k => .inc x n chk (foldKnownBool shVar isTrue k)
  | .dec x n chk k => .dec x n chk (foldKnownBool shVar isTrue k)
  | .del x k => .del x (foldKnownBool shVar isTrue k)

/-- `foldKnownBool` across `cases` alternatives. -/
@[expose] public def foldKnownBoolAlts (shVar : Nat) (isTrue : Bool) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest => (pat, foldKnownBool shVar isTrue b) :: foldKnownBoolAlts shVar isTrue rest
end

/-- Match `releaseFieldsM orig 0 n (.jmp resetJp [.var orig, .var shVar])`, extracting released
field indices `[0, ..., n - 1]`. -/
@[expose] public def extractReleaseFields (orig resetJp shVar : Nat) : LcCode → Option (List Nat)
  | .jmp j [.var o1, .var s1] =>
    if j == resetJp && o1 == orig && s1 == shVar then some [] else none
  | .let_ t .tobject (.oproj fi o1) (.dec t2 1 true (.oset o2 fi2 .erased rest)) =>
    if o1 == orig && t2 == t && o2 == orig && fi2 == fi &&
        t != orig && t != shVar && !codeUsesVar t rest then
      (extractReleaseFields orig resetJp shVar rest).map (fi :: ·)
    else none
  | _ => none

/-- Emit sequential `.oset orig fi .erased` writes for `fields`. -/
@[expose] public def emitOsetErased (orig : Nat) : List Nat → LcCode → LcCode
  | [], k => k
  | fi :: rest, k => .oset orig fi .erased (emitOsetErased orig rest k)

/-- Match the slow-path `.let_ origObj .object (.box .object orig) (.dec origObj 1 false
(.jmp resetJp [.erased, .var shVar]))` arm emitted by `expandResetReuseM`. -/
@[expose] public def isSlowBoxDec (orig resetJp shVar : Nat) : LcCode → Bool
  | .let_ origObj .object (.box .object o1) (.dec o2 1 false (.jmp j [.erased, .var s1])) =>
    o1 == orig && o2 == origObj && j == resetJp && s1 == shVar && origObj != shVar
  | _ => false

/-- Try to specialize a single `(resetJp, ps, kProc1, k1)` node. -/
@[expose] public def trySpecializeResetJp (resetJp : Nat) (ps : List LcParam)
    (kProc1 k1 : LcCode) : LcCode :=
  match ps, k1 with
  | [pTok, pSh],
    .let_ shVar .uint8 (.isShared orig)
      (.cases discr [(.ctor 0 nFalse, fast), (.ctor 1 nTrue, slow)]) =>
    let tok := pTok.id
    let shParam := pSh.id
    let kSh := renameVarCode shParam shVar kProc1
    match extractReleaseFields orig resetJp shVar fast with
    | some fields =>
      if discr == shVar && tok != shParam && tok != shVar && orig != shVar &&
          !codeUsesJp resetJp kProc1 &&
          !codeUsesVar shVar kProc1 && !codeBindsOrMutates shVar kProc1 &&
          !codeUsesVar orig kSh && !codeBindsOrMutates orig kSh &&
          isSlowBoxDec orig resetJp shVar slow then
        let kOrig := renameVarCode tok orig kSh
        let kFalse0 := foldKnownBool shVar false kOrig
        let kFalse1 := if codeUsesVar tok kProc1 then kFalse0 else .del orig kFalse0
        let armFalse := emitOsetErased orig fields kFalse1
        let kTrue0 := foldKnownBool shVar true kSh
        let armTrue :=
          if codeUsesVar tok kTrue0 then .let_ tok pTok.ty .erased kTrue0 else kTrue0
        .let_ shVar .uint8 (.isShared orig)
          (.cases shVar [(.ctor 0 nFalse, armFalse), (.ctor 1 nTrue, armTrue)])
      else .jp resetJp ps kProc1 k1
    | none => .jp resetJp ps kProc1 k1
  | _, _ => .jp resetJp ps kProc1 k1

mutual
/-- Specialize `resetJp` diamonds emitted by `Passes.ResetReuse.expandResetReuseMod` into direct
`isShared` branches so `RcCheck` tracks exclusivity (`excl = true`) into mutations. -/
@[expose] public def specializeResetJpCode : LcCode → LcCode
  | .let_ z ty v k => .let_ z ty v (specializeResetJpCode k)
  | .jp resetJp ps kProc k =>
    let kProc1 := inlineTrivialRetJp (specializeResetJpCode kProc)
    let k1 := specializeResetJpCode k
    trySpecializeResetJp resetJp ps kProc1 k1
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (specializeResetJpAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i a k => .oset x i a (specializeResetJpCode k)
  | .uset x i y k => .uset x i y (specializeResetJpCode k)
  | .sset x n off y ty k => .sset x n off y ty (specializeResetJpCode k)
  | .setTag x cidx k => .setTag x cidx (specializeResetJpCode k)
  | .inc x n chk k => .inc x n chk (specializeResetJpCode k)
  | .dec x n chk k => .dec x n chk (specializeResetJpCode k)
  | .del x k => .del x (specializeResetJpCode k)

/-- `specializeResetJpCode` across `cases` alternatives. -/
@[expose] public def specializeResetJpAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest => (pat, specializeResetJpCode b) :: specializeResetJpAlts rest
end

mutual
/-- Whether `LcCode` contains `.isShared obj`. -/
@[expose] public def codeHasIsSharedOf (obj : Nat) : LcCode → Bool
  | .let_ _ _ (.isShared y) k => y == obj || codeHasIsSharedOf obj k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasIsSharedOf obj k
  | .jp _ _ b k => codeHasIsSharedOf obj b || codeHasIsSharedOf obj k
  | .cases _ alts => altsHaveIsSharedOf obj alts
  | .jmp _ _ | .ret _ | .unreach => false

/-- `codeHasIsSharedOf` across `cases` alternatives. -/
@[expose] public def altsHaveIsSharedOf (obj : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasIsSharedOf obj b || altsHaveIsSharedOf obj rest
end

mutual
/-- Whether `LcCode` contains any `.fap` call. -/
@[expose] public def codeHasFap : LcCode → Bool
  | .let_ _ _ (.fap _ _) _ => true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasFap k
  | .jp _ _ b k => codeHasFap b || codeHasFap k
  | .cases _ alts => altsHaveFap alts
  | .jmp _ _ | .ret _ | .unreach => false

/-- `codeHasFap` across `cases` alternatives. -/
@[expose] public def altsHaveFap : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasFap b || altsHaveFap rest
end

/-- Helper wrapping `.let_ x ty v k'` in a 1-arg owned join point when `v = .oproj i obj` at
`ty = .tobject` and `k'` both checks `.isShared obj` and performs `.fap` calls. -/
@[expose] public def wrapDetachedLet (baseSeed x : Nat) (ty : LcTy)
    (v : LcVal) (k' : LcCode) : LcCode :=
  match ty, v with
  | .tobject, .oproj i obj =>
    if x != obj && codeHasIsSharedOf obj k' && codeHasFap k' then
      let jFresh := Nat.max baseSeed (codeMaxId k' + 1)
      let xFresh := jFresh + 1
      if !codeUsesJp jFresh k' && !codeUsesVar xFresh k' && !codeBindsOrMutates xFresh k' then
        .let_ x .tobject (.oproj i obj)
          (.jp jFresh [{ id := xFresh, ty := .tobject, borrow := false }]
            (renameVarCode x xFresh k')
            (.jmp jFresh [.var x]))
      else .let_ x .tobject (.oproj i obj) k'
    else .let_ x .tobject (.oproj i obj) k'
  | _, _ => .let_ x ty v k'

mutual
/-- Detach `.oproj` bindings from `obj` via a 1-arg owned join point when the continuation both
tests `.isShared obj` and performs `.fap` calls, clearing `parent? = some obj` before calls. -/
@[expose] public def detachOprojBeforeSharedCall (baseSeed : Nat) : LcCode → LcCode
  | .let_ x ty v k => wrapDetachedLet baseSeed x ty v (detachOprojBeforeSharedCall baseSeed k)
  | .jp j ps body k =>
    .jp j ps (detachOprojBeforeSharedCall baseSeed body) (detachOprojBeforeSharedCall baseSeed k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (detachOprojAlts baseSeed alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i a k => .oset x i a (detachOprojBeforeSharedCall baseSeed k)
  | .uset x i y k => .uset x i y (detachOprojBeforeSharedCall baseSeed k)
  | .sset x n off y ty k => .sset x n off y ty (detachOprojBeforeSharedCall baseSeed k)
  | .setTag x cidx k => .setTag x cidx (detachOprojBeforeSharedCall baseSeed k)
  | .inc x n chk k => .inc x n chk (detachOprojBeforeSharedCall baseSeed k)
  | .dec x n chk k => .dec x n chk (detachOprojBeforeSharedCall baseSeed k)
  | .del x k => .del x (detachOprojBeforeSharedCall baseSeed k)

/-- `detachOprojBeforeSharedCall` across `cases` alternatives. -/
@[expose] public def detachOprojAlts (baseSeed : Nat) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest =>
    (pat, detachOprojBeforeSharedCall baseSeed b) :: detachOprojAlts baseSeed rest
end

/-- Specialize one expanded `LcDecl` for Perceus RC synthesis. -/
@[expose] public def specializeExpandedDecl (d : LcDecl) : LcDecl :=
  let c1 := inlineTrivialRetJp (specializeResetJpCode d.body)
  let seed := Nat.max (declMaxId d + 1) (codeMaxId c1 + 1)
  { d with body := detachOprojBeforeSharedCall seed c1 }

/-- Specialize all declarations of an expanded `LcModule` for Perceus RC synthesis. -/
@[expose] public def specializeExpandedMod (m : LcModule) : LcModule :=
  { m with decls := m.decls.map specializeExpandedDecl }

/-- Module-level constructor-reset layout & token well-formedness contract for
`Passes.ResetReuse.expandResetReuse_pModuleOk`. -/
@[expose] public def ModuleResetLayoutOk (Δp : PEnv) (m : LcModule) : Prop :=
  (∀ d ∈ m.decls, NoOrphanReuse [] d.body = true) ∧
  (∀ d ∈ m.decls, ExpandPureWf d.body = true) ∧
  PModuleResetOk Δp m

/-- Measure-indexed module-level constructor-reset layout & token well-formedness contract for
`Passes.ResetReuse.expandResetReuse_pModuleOkIdx`. -/
@[expose] public def ModuleResetLayoutOkIdx (Δp : Nat → PEnv) (m : LcModule) : Prop :=
  (∀ d ∈ m.decls, NoOrphanReuse [] d.body = true) ∧
  (∀ d ∈ m.decls, ExpandPureWf d.body = true) ∧
  PModuleResetOkIdx Δp m

/-- Expand `.reset`/`.reuse` via `Passes.ResetReuse.expandResetReuseMod`, specialize the expanded
`isShared` diamond, and synthesize Perceus RC via `insertRC`. -/
@[expose] public def compilePerceusExpandRC (m : LcModule) (inferBorrows : Bool := true) :
    Except String LcModule :=
  insertRC (specializeExpandedMod (expandResetReuseMod m)) inferBorrows

/-- Full Perceus FBIP pass pipeline:
`Passes.ResetReuse.insertResetReuseMod` → `Passes.ResetReuse.expandResetReuseMod` (`fbipMod`) →
`specializeExpandedMod` → `insertRC` (with borrow inference & `RcCheck` gate). -/
@[expose] public def compilePerceusMut (m : LcModule) (inferBorrows : Bool := true) :
    Except String LcModule :=
  insertRC (specializeExpandedMod (fbipMod m)) inferBorrows

/-! ## 0b. Tier-P Soundness of `specializeExpandedMod` -/

section PWpEqs
variable {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}

private theorem pwp_eq_1 {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} :
    PWp ar Δ J ρ Q X (.let_ x ty v k) =
      PVal.wp ar Δ ρ ty v (fun r => PWp ar Δ J (ρ.set x r) Q X k) X := rfl
private theorem pwp_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    PWp ar Δ J ρ Q X (.jp j ps body k) =
      ∀ (Jj : List PVal → Prop),
        (∀ as, as.length = ps.length →
          PWp ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X body → Jj as) →
        PWp ar Δ (J.set j Jj) ρ Q X k := rfl
private theorem pwp_eq_3 {j : Nat} {as : List LcArg} :
    PWp ar Δ J ρ Q X (.jmp j as) =
      match ρ.evalArgs as with | some vs => J j vs | none => False := rfl
private theorem pwp_eq_4 {x : Nat} {alts : List (LcPat × LcCode)} :
    PWp ar Δ J ρ Q X (.cases x alts) =
      match (ρ x).bind PVal.tag? with
      | some tag => PWpCtorAlts ar Δ J ρ Q X tag alts (PWpDfltAlts ar Δ J ρ Q X alts)
      | none => False := rfl
private theorem pwp_eq_5 {a : LcArg} :
    PWp ar Δ J ρ Q X (.ret a) =
      match ρ.evalArg a with | some v => Q v | none => False := rfl
private theorem pwp_eq_6 : PWp ar Δ J ρ Q X .unreach = X panicUnreachable := rfl
private theorem pwp_eq_7 {x i : Nat} {y : LcArg} {k : LcCode} :
    PWp ar Δ J ρ Q X (.oset x i y k) =
      match ρ x, ρ.evalArg y with
      | some xv, some yv =>
        match xv.setObj i yv with
        | some xv' => PWp ar Δ J (ρ.set x xv') Q X k
        | none => False
      | _, _ => False := rfl
private theorem pwp_eq_8 {x i y : Nat} {k : LcCode} :
    PWp ar Δ J ρ Q X (.uset x i y k) =
      match ρ x, ρ y with
      | some xv, some yv =>
        match xv.setUsize i yv with
        | some xv' => PWp ar Δ J (ρ.set x xv') Q X k
        | none => False
      | _, _ => False := rfl
private theorem pwp_eq_9 {x n off y : Nat} {ty : LcTy} {k : LcCode} :
    PWp ar Δ J ρ Q X (.sset x n off y ty k) =
      match ρ x, ρ y with
      | some xv, some yv =>
        match xv.setScalar n off ty yv with
        | some xv' => PWp ar Δ J (ρ.set x xv') Q X k
        | none => False
      | _, _ => False := rfl
private theorem pwp_eq_10 {x cidx : Nat} {k : LcCode} :
    PWp ar Δ J ρ Q X (.setTag x cidx k) =
      match (ρ x).bind (·.setTag cidx) with
      | some xv' => PWp ar Δ J (ρ.set x xv') Q X k
      | none => False := rfl
private theorem pwp_eq_11 {x n : Nat} {chk : Bool} {k : LcCode} :
    PWp ar Δ J ρ Q X (.inc x n chk k) = PWp ar Δ J ρ Q X k := rfl
private theorem pwp_eq_12 {x n : Nat} {chk : Bool} {k : LcCode} :
    PWp ar Δ J ρ Q X (.dec x n chk k) = PWp ar Δ J ρ Q X k := rfl
private theorem pwp_eq_13 {x : Nat} {k : LcCode} :
    PWp ar Δ J ρ Q X (.del x k) = PWp ar Δ J ρ Q X k := rfl
private theorem pwpCtorAlts_eq_1 {tag : Nat} {kDflt : Prop} :
    PWpCtorAlts ar Δ J ρ Q X tag [] kDflt = kDflt := rfl
private theorem pwpCtorAlts_eq_2 {tag ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : Prop} :
    PWpCtorAlts ar Δ J ρ Q X tag ((.ctor ci nm, b) :: rest) kDflt =
      if ci = tag then PWp ar Δ J ρ Q X b
      else PWpCtorAlts ar Δ J ρ Q X tag rest kDflt := rfl
private theorem pwpCtorAlts_eq_3 {tag : Nat} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : Prop} :
    PWpCtorAlts ar Δ J ρ Q X tag ((.dflt, b) :: rest) kDflt =
      PWpCtorAlts ar Δ J ρ Q X tag rest kDflt := rfl
private theorem pwpDfltAlts_eq_1 : PWpDfltAlts ar Δ J ρ Q X [] = False := rfl
private theorem pwpDfltAlts_eq_2 {b : LcCode} {rest : List (LcPat × LcCode)} :
    PWpDfltAlts ar Δ J ρ Q X ((.dflt, b) :: rest) = PWp ar Δ J ρ Q X b := rfl
private theorem pwpDfltAlts_eq_3 {ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} :
    PWpDfltAlts ar Δ J ρ Q X ((.ctor ci nm, b) :: rest) = PWpDfltAlts ar Δ J ρ Q X rest := rfl
end PWpEqs

private theorem renameVar_lookup {src dst y : Nat} {ρ₁ ρ₂ : PValEnv}
    (hsrc : ρ₁ src = ρ₂ dst) (hrest : ∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w)
    (hne : y ≠ dst) :
    ρ₁ y = ρ₂ (if y == src then dst else y) := by
  by_cases hys : y = src
  · subst hys; simp [hsrc]
  · simp [beq_false_of_ne hys, hrest y hys hne]

private theorem renameArg_eval {src dst : Nat} {ρ₁ ρ₂ : PValEnv} {a : LcArg}
    (hsrc : ρ₁ src = ρ₂ dst) (hrest : ∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w)
    (hna : argUsesVar dst a = false) :
    ρ₁.evalArg a = ρ₂.evalArg (renameArg src dst a) := by
  cases a with
  | erased => rfl
  | var y =>
    have hne : y ≠ dst := fun h => by subst h; simp [argUsesVar] at hna
    exact renameVar_lookup hsrc hrest hne

private theorem renameArgs_eval {src dst : Nat} {ρ₁ ρ₂ : PValEnv}
    (hsrc : ρ₁ src = ρ₂ dst) (hrest : ∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w) :
    ∀ {as : List LcArg}, argsUseVar dst as = false →
      ρ₁.evalArgs as = ρ₂.evalArgs (renameArgs src dst as)
  | [], _ => rfl
  | a :: as, hna => by
    dsimp only [argsUseVar] at hna; simp only [Bool.or_eq_false_iff] at hna
    dsimp only [renameArgs, PValEnv.evalArgs]
    simp only [renameArg_eval hsrc hrest hna.1, renameArgs_eval hsrc hrest hna.2]

private theorem renameVal_pwp {ar : PArity} {Δ : PEnv} {src dst : Nat} {ρ₁ ρ₂ : PValEnv}
    {ty : LcTy} {v : LcVal} {K₁ K₂ : PPost} {X : PXPost}
    (hsrc : ρ₁ src = ρ₂ dst) (hrest : ∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w)
    (hnv : valUsesVar dst v = false) (hK : ∀ r, K₁ r → K₂ r)
    (h : PVal.wp ar Δ ρ₁ ty v K₁ X) :
    PVal.wp ar Δ ρ₂ ty (renameVal src dst v) K₂ X := by
  have h1 : PVal.wp ar Δ ρ₁ ty v K₂ X :=
    PVal.wp_conseq (PEnv.le_refl Δ) hK (fun _ hx => hx) h
  suffices heq : PVal.wp ar Δ ρ₁ ty v K₂ X = PVal.wp ar Δ ρ₂ ty (renameVal src dst v) K₂ X by
    rwa [← heq]
  have hvar : ∀ y, (y == dst) = false → ρ₁ y = ρ₂ (if y == src then dst else y) := fun y hy =>
    renameVar_lookup hsrc hrest (beq_eq_false_iff_ne.mp hy)
  cases v with
  | lit l => cases l <;> rfl
  | erased => rfl
  | ap f as =>
    dsimp only [valUsesVar] at hnv; simp only [Bool.or_eq_false_iff] at hnv
    dsimp only [renameVal, PVal.wp]
    simp only [hvar f hnv.1, renameArgs_eval hsrc hrest hnv.2]
  | ctor ci as =>
    dsimp only [valUsesVar] at hnv
    dsimp only [renameVal, PVal.wp]; simp only [renameArgs_eval hsrc hrest hnv]
  | oproj i y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]
  | uproj i y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]
  | sproj n off y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]
  | fap f as =>
    dsimp only [valUsesVar] at hnv
    dsimp only [renameVal, PVal.wp]; simp only [renameArgs_eval hsrc hrest hnv]
  | pap f as =>
    dsimp only [valUsesVar] at hnv
    dsimp only [renameVal, PVal.wp]; simp only [renameArgs_eval hsrc hrest hnv]
  | reset n y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]
  | reuse y ci upd as =>
    dsimp only [valUsesVar] at hnv; simp only [Bool.or_eq_false_iff] at hnv
    dsimp only [renameVal, PVal.wp]
    simp only [hvar y hnv.1, renameArgs_eval hsrc hrest hnv.2]
  | box t y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]
  | unbox y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]
  | isShared y =>
    dsimp only [valUsesVar] at hnv; dsimp only [renameVal, PVal.wp]; simp only [hvar y hnv]

private theorem bindAll_rename_rel {src dst : Nat} :
    ∀ (ps : List LcParam) (as : List PVal) {ρ₁ ρ₂ : PValEnv},
      paramsHasId dst ps = false → paramsHasId src ps = false →
      ρ₁ src = ρ₂ dst → (∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w) →
      (ρ₁.bindAll ps as) src = (ρ₂.bindAll ps as) dst ∧
        (∀ w, w ≠ src → w ≠ dst → (ρ₁.bindAll ps as) w = (ρ₂.bindAll ps as) w)
  | [], _, _, _, _, _, hsrc, hrest => ⟨hsrc, hrest⟩
  | _ :: _, [], _, _, _, _, hsrc, hrest => ⟨hsrc, hrest⟩
  | p :: ps, v :: vs, ρ₁, ρ₂, hnd, hns, hsrc, hrest => by
    simp only [paramsHasId, Bool.or_eq_false_iff] at hnd hns
    have hpd : p.id ≠ dst := beq_eq_false_iff_ne.mp hnd.1
    have hps : p.id ≠ src := beq_eq_false_iff_ne.mp hns.1
    refine bindAll_rename_rel ps vs hnd.2 hns.2 ?_ ?_
    · simp [PValEnv.set, Ne.symm hps, Ne.symm hpd, hsrc]
    · intro w hws hwd
      by_cases hwp : w = p.id
      · subst hwp; simp [PValEnv.set]
      · simp [PValEnv.set, hwp, hrest w hws hwd]

mutual
private theorem renameVarCode_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (src dst : Nat) :
    ∀ (c : LcCode) {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      codeUsesVar dst c = false → codeBindsOrMutates dst c = false →
      ρ₁ src = ρ₂ dst → (∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w) →
      PWp ar Δ J ρ₁ Q X c → PWp ar Δ J ρ₂ Q X (renameVarCode src dst c)
  | .let_ z ty v k, J, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hb
    have hzd : z ≠ dst := beq_eq_false_iff_ne.mp hb.1
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    have hkU : codeUsesVar dst k = false := by
      simpa [bne_iff_ne.mpr hzd] using hu.2
    dsimp only [renameVarCode]; rw [pwp_eq_1] at h ⊢
    refine renameVal_pwp hsrc hrest hu.1 (fun r hk => ?_) h
    by_cases hzs : (z == src) = true
    · have hzEq : z = src := beq_iff_eq.mp hzs
      subst hzEq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine PWp_env_agree k (fun w hw => ?_) (fun _ _ _ hj => hj) hk
      have hwd : w ≠ dst := fun he => by subst he; rw [hkU] at hw; cases hw
      by_cases hws : w = z
      · subst hws; simp [PValEnv.set]
      · simp [PValEnv.set, hws, hrest w hws hwd]
    · have hzsF := Bool.eq_false_iff.mpr hzs
      have hzne : z ≠ src := beq_eq_false_iff_ne.mp hzsF
      simp only [hzsF, Bool.false_eq_true, ↓reduceIte]
      refine renameVarCode_pwp src dst k hkU hb.2
        (by simp [PValEnv.set, Ne.symm hzne, Ne.symm hzd, hsrc]) (fun w hws hwd => ?_) hk
      by_cases hwz : w = z
      · subst hwz; simp [PValEnv.set]
      · simp [PValEnv.set, hwz, hrest w hws hwd]
  | .jp j ps body k, J, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hb
    rcases hb with ⟨⟨hbPs, hbBody⟩, hbK⟩
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    have hbU : codeUsesVar dst body = false := by simpa [hbPs] using hu.1
    dsimp only [renameVarCode]; rw [pwp_eq_2] at h ⊢
    intro Jj hcl
    refine renameVarCode_pwp src dst k hu.2 hbK hsrc hrest (h Jj fun as hlen hbody => ?_)
    refine hcl as hlen ?_
    by_cases hps : paramsHasId src ps = true
    · simp only [hps, ↓reduceIte]
      refine PWp_env_agree body (fun w hw => ?_) (fun _ _ _ hj => hj) hbody
      have hwd : w ≠ dst := fun he => by subst he; rw [hbU] at hw; cases hw
      by_cases hwm : paramsHasId w ps = true
      · exact PValEnv.bindAll_eq_of_mem hlen hwm
      · have hwmF := Bool.eq_false_iff.mpr hwm
        have hws : w ≠ src := fun he => by subst he; rw [hps] at hwmF; cases hwmF
        exact PValEnv.bindAll_agree hlen fun _ => hrest w hws hwd
    · have hpsF := Bool.eq_false_iff.mpr hps
      simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
      have hrel := bindAll_rename_rel ps as hbPs hpsF hsrc hrest
      exact renameVarCode_pwp src dst body hbU hbBody hrel.1 hrel.2 hbody
  | .jmp j as, _, ρ₁, ρ₂, hu, _, hsrc, hrest, h => by
    simp only [codeUsesVar] at hu
    dsimp only [renameVarCode]; rw [pwp_eq_3] at h ⊢
    rwa [← renameArgs_eval hsrc hrest hu]
  | .cases x alts, J, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    simp only [codeBindsOrMutates] at hb
    have hxd : x ≠ dst := beq_eq_false_iff_ne.mp hu.1
    dsimp only [renameVarCode]; rw [pwp_eq_4] at h ⊢
    rw [← renameVar_lookup hsrc hrest hxd]
    cases ht : (ρ₁ x).bind PVal.tag? <;> simp only [ht] at h ⊢
    have ihA := renameVarAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) src dst alts
      (J := J) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hu.2 hb hsrc hrest
    exact ihA.1 _ ihA.2 h
  | .ret a, _, ρ₁, ρ₂, hu, _, hsrc, hrest, h => by
    simp only [codeUsesVar] at hu
    dsimp only [renameVarCode]; rw [pwp_eq_5] at h ⊢
    rwa [← renameArg_eval hsrc hrest hu]
  | .unreach, _, _, _, _, _, _, _, h => by
    dsimp only [renameVarCode]; rw [pwp_eq_6] at h ⊢; exact h
  | .oset x i a k, _, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hb
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    have hxd : x ≠ dst := beq_eq_false_iff_ne.mp hb.1
    dsimp only [renameVarCode]; rw [pwp_eq_7] at h ⊢
    rw [← renameVar_lookup hsrc hrest hxd, ← renameArg_eval hsrc hrest hu.1.2]
    cases h1 : ρ₁ x <;> cases h2 : ρ₁.evalArg a <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp only [hs] at h ⊢
    rename_i xv'
    by_cases hxs : (x == src) = true
    · have hxEq : x = src := beq_iff_eq.mp hxs
      subst hxEq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine renameVarCode_pwp x dst k hu.2 hb.2 (by simp [PValEnv.set]) (fun w hws hwd => ?_) h
      simp [PValEnv.set, hws, hwd, hrest w hws hwd]
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hxne : x ≠ src := beq_eq_false_iff_ne.mp hxsF
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      refine renameVarCode_pwp src dst k hu.2 hb.2
        (by simp [PValEnv.set, Ne.symm hxne, Ne.symm hxd, hsrc]) (fun w hws hwd => ?_) h
      by_cases hwx : w = x
      · subst hwx; simp [PValEnv.set]
      · simp [PValEnv.set, hwx, hrest w hws hwd]
  | .uset x i y k, _, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hb
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    have hxd : x ≠ dst := beq_eq_false_iff_ne.mp hb.1
    have hyd : y ≠ dst := beq_eq_false_iff_ne.mp hu.1.2
    dsimp only [renameVarCode]; rw [pwp_eq_8] at h ⊢
    rw [← renameVar_lookup hsrc hrest hxd, ← renameVar_lookup hsrc hrest hyd]
    cases h1 : ρ₁ x <;> cases h2 : ρ₁ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp only [hs] at h ⊢
    rename_i xv'
    by_cases hxs : (x == src) = true
    · have hxEq : x = src := beq_iff_eq.mp hxs
      subst hxEq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine renameVarCode_pwp x dst k hu.2 hb.2 (by simp [PValEnv.set]) (fun w hws hwd => ?_) h
      simp [PValEnv.set, hws, hwd, hrest w hws hwd]
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hxne : x ≠ src := beq_eq_false_iff_ne.mp hxsF
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      refine renameVarCode_pwp src dst k hu.2 hb.2
        (by simp [PValEnv.set, Ne.symm hxne, Ne.symm hxd, hsrc]) (fun w hws hwd => ?_) h
      by_cases hwx : w = x
      · subst hwx; simp [PValEnv.set]
      · simp [PValEnv.set, hwx, hrest w hws hwd]
  | .sset x n off y ty k, _, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hb
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    have hxd : x ≠ dst := beq_eq_false_iff_ne.mp hb.1
    have hyd : y ≠ dst := beq_eq_false_iff_ne.mp hu.1.2
    dsimp only [renameVarCode]; rw [pwp_eq_9] at h ⊢
    rw [← renameVar_lookup hsrc hrest hxd, ← renameVar_lookup hsrc hrest hyd]
    cases h1 : ρ₁ x <;> cases h2 : ρ₁ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv <;> simp only [hs] at h ⊢
    rename_i xv'
    by_cases hxs : (x == src) = true
    · have hxEq : x = src := beq_iff_eq.mp hxs
      subst hxEq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine renameVarCode_pwp x dst k hu.2 hb.2 (by simp [PValEnv.set]) (fun w hws hwd => ?_) h
      simp [PValEnv.set, hws, hwd, hrest w hws hwd]
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hxne : x ≠ src := beq_eq_false_iff_ne.mp hxsF
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      refine renameVarCode_pwp src dst k hu.2 hb.2
        (by simp [PValEnv.set, Ne.symm hxne, Ne.symm hxd, hsrc]) (fun w hws hwd => ?_) h
      by_cases hwx : w = x
      · subst hwx; simp [PValEnv.set]
      · simp [PValEnv.set, hwx, hrest w hws hwd]
  | .setTag x cidx k, _, ρ₁, ρ₂, hu, hb, hsrc, hrest, h => by
    simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hb
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    have hxd : x ≠ dst := beq_eq_false_iff_ne.mp hb.1
    dsimp only [renameVarCode]; rw [pwp_eq_10] at h ⊢
    rw [← renameVar_lookup hsrc hrest hxd]
    cases hs : (ρ₁ x).bind (·.setTag cidx) <;> simp only [hs] at h ⊢
    rename_i xv'
    by_cases hxs : (x == src) = true
    · have hxEq : x = src := beq_iff_eq.mp hxs
      subst hxEq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine renameVarCode_pwp x dst k hu.2 hb.2 (by simp [PValEnv.set]) (fun w hws hwd => ?_) h
      simp [PValEnv.set, hws, hwd, hrest w hws hwd]
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hxne : x ≠ src := beq_eq_false_iff_ne.mp hxsF
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      refine renameVarCode_pwp src dst k hu.2 hb.2
        (by simp [PValEnv.set, Ne.symm hxne, Ne.symm hxd, hsrc]) (fun w hws hwd => ?_) h
      by_cases hwx : w = x
      · subst hwx; simp [PValEnv.set]
      · simp [PValEnv.set, hwx, hrest w hws hwd]
  | .inc _ _ _ k, _, _, _, hu, hb, hsrc, hrest, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    dsimp only [renameVarCode]; rw [pwp_eq_11] at h ⊢
    exact renameVarCode_pwp src dst k hu.2 hb hsrc hrest h
  | .dec _ _ _ k, _, _, _, hu, hb, hsrc, hrest, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    dsimp only [renameVarCode]; rw [pwp_eq_12] at h ⊢
    exact renameVarCode_pwp src dst k hu.2 hb hsrc hrest h
  | .del _ k, _, _, _, hu, hb, hsrc, hrest, h => by
    simp only [codeUsesVar, Bool.or_eq_false_iff] at hu
    dsimp only [renameVarCode]; rw [pwp_eq_13] at h ⊢
    exact renameVarCode_pwp src dst k hu.2 hb hsrc hrest h

private theorem renameVarAlts_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (src dst : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      altsUseVar dst alts = false → altsBindOrMutate dst alts = false →
      ρ₁ src = ρ₂ dst → (∀ w, w ≠ src → w ≠ dst → ρ₁ w = ρ₂ w) →
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ₁ Q X tag alts d₁ →
        PWpCtorAlts ar Δ J ρ₂ Q X tag (renameVarAlts src dst alts) d₂) ∧
      (PWpDfltAlts ar Δ J ρ₁ Q X alts →
        PWpDfltAlts ar Δ J ρ₂ Q X (renameVarAlts src dst alts))
  | [], _, _, _, _, _, _, _ => by
    dsimp only [renameVarAlts]
    refine ⟨fun _ _ _ hd h => ?_, fun h => h⟩
    rw [pwpCtorAlts_eq_1] at h ⊢; exact hd h
  | (pat, b) :: rest, J, ρ₁, ρ₂, hu, hb, hsrc, hrest => by
    simp only [altsUseVar, Bool.or_eq_false_iff] at hu
    simp only [altsBindOrMutate, Bool.or_eq_false_iff] at hb
    have ihB : PWp ar Δ J ρ₁ Q X b → PWp ar Δ J ρ₂ Q X (renameVarCode src dst b) :=
      renameVarCode_pwp src dst b hu.1 hb.1 hsrc hrest
    have ihR := renameVarAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) src dst rest
      (J := J) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hu.2 hb.2 hsrc hrest
    dsimp only [renameVarAlts]
    refine ⟨fun tag _ _ hd hct => ?_, fun hdf => ?_⟩
    · cases pat with
      | ctor ci _ =>
        rw [pwpCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [pwpCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [pwpDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [pwpDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

private def retJpPred (Q : PPost) : List PVal → Prop
  | [v] => Q v
  | _ => False

private theorem pjEnv_set_comm {J : PJEnv} {j₁ j₂ : Nat} (hne : j₁ ≠ j₂)
    (P₁ P₂ : List PVal → Prop) :
    (J.set j₁ P₁).set j₂ P₂ = (J.set j₂ P₂).set j₁ P₁ := by
  funext i
  by_cases h2 : i = j₂
  · subst h2; simp [PJEnv.set, Ne.symm hne]
  · by_cases h1 : i = j₁
    · subst h1; simp [PJEnv.set, h2]
    · simp [PJEnv.set, h1, h2]

private theorem pjEnv_set_idem {J : PJEnv} (j : Nat) (P₁ P₂ : List PVal → Prop) :
    (J.set j P₁).set j P₂ = J.set j P₂ := by
  funext i
  by_cases hi : i = j <;> simp [PJEnv.set, hi]

mutual
private theorem substJmpToRet_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} (j : Nat) :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ (J.set j (retJpPred Q)) ρ Q X c →
      PWp ar Δ J ρ Q X (substJmpToRet j c)
  | .let_ z ty v k, _, _, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_1] at h ⊢
    exact PVal.wp_conseq (PEnv.le_refl Δ) (fun _ hk => substJmpToRet_pwp j k hk) (fun _ hx => hx) h
  | .jp j' ps body k, J, _, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_2] at h
    by_cases hjj : (j' == j) = true
    · have hjEq : j' = j := beq_iff_eq.mp hjj
      subst hjEq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [pwp_eq_2]
      intro Jj hcl
      have hrw := pjEnv_set_idem (J := J) j' (retJpPred Q) Jj
      exact hrw ▸ h Jj (fun as hlen hb => hcl as hlen (hrw ▸ hb))
    · have hjjF := Bool.eq_false_iff.mpr hjj
      have hne : j ≠ j' := Ne.symm (beq_eq_false_iff_ne.mp hjjF)
      simp only [hjjF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_2]
      intro Jj hcl
      have hcomm := pjEnv_set_comm (J := J) hne (retJpPred Q) Jj
      exact substJmpToRet_pwp j k (hcomm ▸ h Jj fun as hlen hb =>
        hcl as hlen (substJmpToRet_pwp j body (hcomm ▸ hb)))
  | .jmp j' as, J, ρ, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_3] at h
    by_cases hjj : (j' == j) = true
    · have hjEq : j' = j := beq_iff_eq.mp hjj
      subst hjEq
      simp only [beq_self_eq_true, ↓reduceIte]
      simp only [PJEnv.set, ↓reduceIte] at h
      cases as with
      | nil => dsimp only [PValEnv.evalArgs] at h; simp [retJpPred] at h
      | cons a rest =>
        cases rest with
        | nil =>
          rw [pwp_eq_5]
          dsimp only [PValEnv.evalArgs] at h
          cases ha : ρ.evalArg a <;> simp [ha, retJpPred] at h ⊢
          exact h
        | cons b tl =>
          dsimp only [PValEnv.evalArgs] at h
          cases ha : ρ.evalArg a <;> cases hb : ρ.evalArg b <;>
            cases htl : ρ.evalArgs tl <;> simp [ha, hb, htl, retJpPred] at h
    · have hjjF := Bool.eq_false_iff.mpr hjj
      have hne : j' ≠ j := beq_eq_false_iff_ne.mp hjjF
      simp only [hjjF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_3]
      simpa [PJEnv.set, hne] using h
  | .cases x alts, J, ρ, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_4] at h ⊢
    cases ht : (ρ x).bind PVal.tag? <;> simp only [ht] at h ⊢
    have ihA := substJmpToRetAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) j alts (J := J) (ρ := ρ)
    exact ihA.1 _ ihA.2 h
  | .ret _, _, _, h => by dsimp only [substJmpToRet]; rw [pwp_eq_5] at h ⊢; exact h
  | .unreach, _, _, h => by dsimp only [substJmpToRet]; rw [pwp_eq_6] at h ⊢; exact h
  | .oset x i a k, _, ρ, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_7] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ.evalArg a <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp only [hs] at h ⊢
    exact substJmpToRet_pwp j k h
  | .uset x i y k, _, ρ, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_8] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp only [hs] at h ⊢
    exact substJmpToRet_pwp j k h
  | .sset x n off y ty k, _, ρ, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_9] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv <;> simp only [hs] at h ⊢
    exact substJmpToRet_pwp j k h
  | .setTag x cidx k, _, ρ, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_10] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) <;> simp only [hs] at h ⊢
    exact substJmpToRet_pwp j k h
  | .inc _ _ _ k, _, _, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_11] at h ⊢; exact substJmpToRet_pwp j k h
  | .dec _ _ _ k, _, _, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_12] at h ⊢; exact substJmpToRet_pwp j k h
  | .del _ k, _, _, h => by
    dsimp only [substJmpToRet]; rw [pwp_eq_13] at h ⊢; exact substJmpToRet_pwp j k h

private theorem substJmpToRetAlts_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv},
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpCtorAlts ar Δ (J.set j (retJpPred Q)) ρ Q X tag alts d₁ →
        PWpCtorAlts ar Δ J ρ Q X tag (substJmpToRetAlts j alts) d₂) ∧
      (PWpDfltAlts ar Δ (J.set j (retJpPred Q)) ρ Q X alts →
        PWpDfltAlts ar Δ J ρ Q X (substJmpToRetAlts j alts))
  | [], _, _ => by
    dsimp only [substJmpToRetAlts]
    refine ⟨fun _ _ _ hd h => ?_, fun h => h⟩
    rw [pwpCtorAlts_eq_1] at h ⊢; exact hd h
  | (pat, b) :: rest, J, ρ => by
    have ihB : PWp ar Δ (J.set j (retJpPred Q)) ρ Q X b → PWp ar Δ J ρ Q X (substJmpToRet j b) :=
      substJmpToRet_pwp j b
    have ihR := substJmpToRetAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) j rest (J := J) (ρ := ρ)
    dsimp only [substJmpToRetAlts]
    refine ⟨fun tag _ _ hd hct => ?_, fun hdf => ?_⟩
    · cases pat with
      | ctor ci _ =>
        rw [pwpCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [pwpCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [pwpDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [pwpDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

mutual
private theorem inlineTrivialRetJp_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (inlineTrivialRetJp c)
  | .let_ z ty v k, _, _, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_1] at h ⊢
    exact PVal.wp_conseq (PEnv.le_refl Δ) (fun _ hk => inlineTrivialRetJp_pwp k hk)
      (fun _ hx => hx) h
  | .jp j ps body k, J, ρ, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_2] at h
    have h1 : PWp ar Δ J ρ Q X (.jp j ps (inlineTrivialRetJp body) (inlineTrivialRetJp k)) := by
      rw [pwp_eq_2]
      intro Jj hcl
      exact inlineTrivialRetJp_pwp k
        (h Jj fun as hlen hb => hcl as hlen (inlineTrivialRetJp_pwp body hb))
    generalize inlineTrivialRetJp body = body' at h1
    generalize inlineTrivialRetJp k = k' at h1
    by_cases htriv : isSingleParamRetBody ps body' = true
    · simp only [htriv, ↓reduceIte]
      rcases ps with _ | ⟨p, _ | _⟩
      · cases htriv
      · cases body' <;> try cases htriv
        rename_i a
        cases a with
        | erased => cases htriv
        | var pid =>
          dsimp only [isSingleParamRetBody] at htriv
          have hpEq : pid = p.id := beq_iff_eq.mp htriv
          subst hpEq
          rw [pwp_eq_2] at h1
          refine substJmpToRet_pwp j k' (h1 (retJpPred Q) fun as hlen hb => ?_)
          cases as with
          | nil => simp at hlen
          | cons v tl =>
            cases tl with
            | cons _ _ => simp at hlen
            | nil =>
              rw [pwp_eq_5] at hb
              simpa [PValEnv.bindAll, PValEnv.evalArg, PValEnv.set, retJpPred] using hb
      · cases htriv
    · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
      exact h1
  | .jmp _ _, _, _, h => h
  | .cases x alts, J, ρ, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_4] at h ⊢
    cases ht : (ρ x).bind PVal.tag? <;> simp only [ht] at h ⊢
    have ihA := inlineTrivialRetJpAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) alts
      (J := J) (ρ := ρ)
    exact ihA.1 _ ihA.2 h
  | .ret _, _, _, h => h
  | .unreach, _, _, h => h
  | .oset x i a k, _, ρ, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_7] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ.evalArg a <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp only [hs] at h ⊢
    exact inlineTrivialRetJp_pwp k h
  | .uset x i y k, _, ρ, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_8] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp only [hs] at h ⊢
    exact inlineTrivialRetJp_pwp k h
  | .sset x n off y ty k, _, ρ, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_9] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv <;> simp only [hs] at h ⊢
    exact inlineTrivialRetJp_pwp k h
  | .setTag x cidx k, _, ρ, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_10] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) <;> simp only [hs] at h ⊢
    exact inlineTrivialRetJp_pwp k h
  | .inc _ _ _ k, _, _, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_11] at h ⊢; exact inlineTrivialRetJp_pwp k h
  | .dec _ _ _ k, _, _, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_12] at h ⊢; exact inlineTrivialRetJp_pwp k h
  | .del _ k, _, _, h => by
    dsimp only [inlineTrivialRetJp]; rw [pwp_eq_13] at h ⊢; exact inlineTrivialRetJp_pwp k h

private theorem inlineTrivialRetJpAlts_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv},
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ →
        PWpCtorAlts ar Δ J ρ Q X tag (inlineTrivialRetJpAlts alts) d₂) ∧
      (PWpDfltAlts ar Δ J ρ Q X alts →
        PWpDfltAlts ar Δ J ρ Q X (inlineTrivialRetJpAlts alts))
  | [], _, _ => by
    dsimp only [inlineTrivialRetJpAlts]
    refine ⟨fun _ _ _ hd h => ?_, fun h => h⟩
    rw [pwpCtorAlts_eq_1] at h ⊢; exact hd h
  | (pat, b) :: rest, J, ρ => by
    have ihB : PWp ar Δ J ρ Q X b → PWp ar Δ J ρ Q X (inlineTrivialRetJp b) :=
      inlineTrivialRetJp_pwp b
    have ihR := inlineTrivialRetJpAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) rest
      (J := J) (ρ := ρ)
    dsimp only [inlineTrivialRetJpAlts]
    refine ⟨fun tag _ _ hd hct => ?_, fun hdf => ?_⟩
    · cases pat with
      | ctor ci _ =>
        rw [pwpCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [pwpCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [pwpDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [pwpDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

private theorem pickKnownBoolArm_pwp {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {discr : Nat} {isTrue : Bool} {alts : List (LcPat × LcCode)}
    (hsh : (ρ discr).bind PVal.tag? = some (if isTrue then 1 else 0))
    (h : PWp ar Δ J ρ Q X (.cases discr alts)) :
    PWp ar Δ J ρ Q X (pickKnownBoolArm discr isTrue alts) := by
  unfold pickKnownBoolArm
  cases isTrue with
  | false =>
    cases alts with
    | nil => exact h
    | cons arm0 rest0 =>
      rcases arm0 with ⟨pat0, b0⟩
      cases pat0 with
      | dflt => exact h
      | ctor c0 nm0 =>
        cases c0 with
        | succ _ => exact h
        | zero =>
          rw [pwp_eq_4, hsh] at h
          dsimp only at h
          rw [pwpCtorAlts_eq_2, ite_eq_left (by decide)] at h
          exact h
  | true =>
    cases alts with
    | nil => exact h
    | cons arm0 rest0 =>
      rcases arm0 with ⟨pat0, b0⟩
      cases pat0 with
      | dflt => exact h
      | ctor c0 nm0 =>
        cases c0 with
        | succ _ => exact h
        | zero =>
          cases rest0 with
          | nil => exact h
          | cons arm1 rest1 =>
            rcases arm1 with ⟨pat1, b1⟩
            cases pat1 with
            | dflt => exact h
            | ctor c1 nm1 =>
              cases c1 with
              | zero => exact h
              | succ c1' =>
                cases c1' with
                | succ _ => exact h
                | zero =>
                  rw [pwp_eq_4, hsh] at h
                  dsimp only at h
                  rw [pwpCtorAlts_eq_2, ite_eq_right (by decide),
                    pwpCtorAlts_eq_2, ite_eq_left rfl] at h
                  exact h

mutual
private theorem foldKnownBool_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (shVar : Nat) (isTrue : Bool) :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      (ρ shVar).bind PVal.tag? = some (if isTrue then 1 else 0) →
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (foldKnownBool shVar isTrue c)
  | .let_ z ty v k, _, ρ, hsh, h => by
    dsimp only [foldKnownBool]
    by_cases hzs : (z == shVar) = true
    · simp only [hzs, ↓reduceIte]; exact h
    · have hzsF := Bool.eq_false_iff.mpr hzs
      have hne : shVar ≠ z := Ne.symm (beq_eq_false_iff_ne.mp hzsF)
      simp only [hzsF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_1] at h ⊢
      exact PVal.wp_conseq (PEnv.le_refl Δ)
        (fun r hk => foldKnownBool_pwp shVar isTrue k (by simp [PValEnv.set, hne, hsh]) hk)
        (fun _ hx => hx) h
  | .jp j ps body k, _, ρ, hsh, h => by
    dsimp only [foldKnownBool]; rw [pwp_eq_2] at h ⊢
    intro Jj hcl
    refine foldKnownBool_pwp shVar isTrue k hsh (h Jj fun as hlen hb => hcl as hlen ?_)
    by_cases hps : paramsHasId shVar ps = true
    · simp only [hps, ↓reduceIte]; exact hb
    · have hpsF := Bool.eq_false_iff.mpr hps
      simp only [hpsF, Bool.false_eq_true, ↓reduceIte]
      have hshB : ((ρ.bindAll ps as) shVar).bind PVal.tag? = some (if isTrue then 1 else 0) := by
        rwa [PValEnv.bindAll_of_not_mem hpsF]
      exact foldKnownBool_pwp shVar isTrue body hshB hb
  | .jmp _ _, _, _, _, h => h
  | .cases discr alts, J, ρ, hsh, h => by
    dsimp only [foldKnownBool]
    have hdef : PWp ar Δ J ρ Q X (.cases discr (foldKnownBoolAlts shVar isTrue alts)) := by
      rw [pwp_eq_4] at h ⊢
      cases ht : (ρ discr).bind PVal.tag? <;> simp only [ht] at h ⊢
      have ihA := foldKnownBoolAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) shVar isTrue alts
        (J := J) (ρ := ρ) hsh
      exact ihA.1 _ ihA.2 h
    by_cases hds : (discr == shVar) = true
    · have hdEq : discr = shVar := beq_iff_eq.mp hds
      subst hdEq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact pickKnownBoolArm_pwp hsh hdef
    · simp only [hds, Bool.false_eq_true, ↓reduceIte]; exact hdef
  | .ret _, _, _, _, h => h
  | .unreach, _, _, _, h => h
  | .oset x i a k, _, ρ, hsh, h => by
    dsimp only [foldKnownBool]
    by_cases hxs : (x == shVar) = true
    · simp only [hxs, ↓reduceIte]; exact h
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hne : shVar ≠ x := Ne.symm (beq_eq_false_iff_ne.mp hxsF)
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_7] at h ⊢
      cases h1 : ρ x <;> cases h2 : ρ.evalArg a <;> simp only [h1, h2] at h ⊢
      rename_i xv yv
      cases hs : xv.setObj i yv <;> simp only [hs] at h ⊢
      exact foldKnownBool_pwp shVar isTrue k (by simp [PValEnv.set, hne, hsh]) h
  | .uset x i y k, _, ρ, hsh, h => by
    dsimp only [foldKnownBool]
    by_cases hxs : (x == shVar) = true
    · simp only [hxs, ↓reduceIte]; exact h
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hne : shVar ≠ x := Ne.symm (beq_eq_false_iff_ne.mp hxsF)
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_8] at h ⊢
      cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
      rename_i xv yv
      cases hs : xv.setUsize i yv <;> simp only [hs] at h ⊢
      exact foldKnownBool_pwp shVar isTrue k (by simp [PValEnv.set, hne, hsh]) h
  | .sset x n off y ty k, _, ρ, hsh, h => by
    dsimp only [foldKnownBool]
    by_cases hxs : (x == shVar) = true
    · simp only [hxs, ↓reduceIte]; exact h
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hne : shVar ≠ x := Ne.symm (beq_eq_false_iff_ne.mp hxsF)
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_9] at h ⊢
      cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
      rename_i xv yv
      cases hs : xv.setScalar n off ty yv <;> simp only [hs] at h ⊢
      exact foldKnownBool_pwp shVar isTrue k (by simp [PValEnv.set, hne, hsh]) h
  | .setTag x cidx k, _, ρ, hsh, h => by
    dsimp only [foldKnownBool]
    by_cases hxs : (x == shVar) = true
    · simp only [hxs, ↓reduceIte]; exact h
    · have hxsF := Bool.eq_false_iff.mpr hxs
      have hne : shVar ≠ x := Ne.symm (beq_eq_false_iff_ne.mp hxsF)
      simp only [hxsF, Bool.false_eq_true, ↓reduceIte]
      rw [pwp_eq_10] at h ⊢
      cases hs : (ρ x).bind (·.setTag cidx) <;> simp only [hs] at h ⊢
      exact foldKnownBool_pwp shVar isTrue k (by simp [PValEnv.set, hne, hsh]) h
  | .inc _ _ _ k, _, _, hsh, h => by
    dsimp only [foldKnownBool]; rw [pwp_eq_11] at h ⊢; exact foldKnownBool_pwp shVar isTrue k hsh h
  | .dec _ _ _ k, _, _, hsh, h => by
    dsimp only [foldKnownBool]; rw [pwp_eq_12] at h ⊢; exact foldKnownBool_pwp shVar isTrue k hsh h
  | .del _ k, _, _, hsh, h => by
    dsimp only [foldKnownBool]; rw [pwp_eq_13] at h ⊢; exact foldKnownBool_pwp shVar isTrue k hsh h

private theorem foldKnownBoolAlts_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (shVar : Nat) (isTrue : Bool) :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv},
      (ρ shVar).bind PVal.tag? = some (if isTrue then 1 else 0) →
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ →
        PWpCtorAlts ar Δ J ρ Q X tag (foldKnownBoolAlts shVar isTrue alts) d₂) ∧
      (PWpDfltAlts ar Δ J ρ Q X alts →
        PWpDfltAlts ar Δ J ρ Q X (foldKnownBoolAlts shVar isTrue alts))
  | [], _, _, _ => by
    dsimp only [foldKnownBoolAlts]
    refine ⟨fun _ _ _ hd h => ?_, fun h => h⟩
    rw [pwpCtorAlts_eq_1] at h ⊢; exact hd h
  | (pat, b) :: rest, J, ρ, hsh => by
    have ihB : PWp ar Δ J ρ Q X b → PWp ar Δ J ρ Q X (foldKnownBool shVar isTrue b) :=
      foldKnownBool_pwp shVar isTrue b hsh
    have ihR := foldKnownBoolAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) shVar isTrue rest
      (J := J) (ρ := ρ) hsh
    dsimp only [foldKnownBoolAlts]
    refine ⟨fun tag _ _ hd hct => ?_, fun hdf => ?_⟩
    · cases pat with
      | ctor ci _ =>
        rw [pwpCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [pwpCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [pwpDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [pwpDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

private def resetJpPred (ar : PArity) (Δ : PEnv) (J : PJEnv) (ρ : PValEnv)
    (Q : PPost) (X : PXPost) (tok shParam : Nat) (kProc : LcCode) : List PVal → Prop
  | [vTok, vSh] => PWp ar Δ J ((ρ.set tok vTok).set shParam vSh) Q X kProc
  | _ => False

private theorem extractReleaseFields_inv {orig resetJp shVar : Nat} {fast : LcCode}
    {fields : List Nat} (hex : extractReleaseFields orig resetJp shVar fast = some fields) :
    (fields = [] ∧ fast = .jmp resetJp [.var orig, .var shVar]) ∨
      ∃ t fi rest restFields,
        fields = fi :: restFields ∧
        fast = .let_ t .tobject (.oproj fi orig)
          (.dec t 1 true (.oset orig fi .erased rest)) ∧
        t ≠ orig ∧ t ≠ shVar ∧ codeUsesVar t rest = false ∧
        extractReleaseFields orig resetJp shVar rest = some restFields := by
  cases fast <;> try cases hex
  · rename_i t ty v k1
    cases ty <;> try cases hex
    cases v <;> try cases hex
    rename_i fi o1
    cases k1 <;> try cases hex
    rename_i t2 n chk k2
    cases n with
    | zero => cases hex
    | succ n' =>
      cases n' with
      | succ _ => cases hex
      | zero =>
        cases chk with
        | false => cases hex
        | true =>
          cases k2 <;> try cases hex
          rename_i o2 fi2 a3 rest
          cases a3 with
          | var _ => cases hex
          | erased =>
            change (if o1 == orig && t2 == t && o2 == orig && fi2 == fi &&
                t != orig && t != shVar && !codeUsesVar t rest then
                (extractReleaseFields orig resetJp shVar rest).map (fi :: ·)
              else none) = some fields at hex
            by_cases hcond : (o1 == orig && t2 == t && o2 == orig && fi2 == fi &&
                t != orig && t != shVar && !codeUsesVar t rest) = true
            · simp only [hcond, ↓reduceIte] at hex
              cases hrec : extractReleaseFields orig resetJp shVar rest with
              | none => simp [hrec] at hex
              | some restFields =>
                simp only [hrec, Option.map_some, Option.some.injEq] at hex
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
                rcases hcond with ⟨⟨⟨⟨⟨⟨ho1, ht2⟩, ho2⟩, hfi2⟩, htOrig⟩, htSh⟩, htRest⟩
                subst o1 t2 o2 fi2
                exact Or.inr ⟨t, fi, rest, restFields, hex.symm, rfl, htOrig, htSh, htRest, hrec⟩
            · simp [hcond] at hex
  · rename_i j as
    cases as with
    | nil => cases hex
    | cons a1 tl1 =>
      cases a1 with
      | erased => cases hex
      | var o1 =>
        cases tl1 with
        | nil => cases hex
        | cons a2 tl2 =>
          cases a2 with
          | erased => cases hex
          | var s1 =>
            cases tl2 with
            | cons _ _ => cases hex
            | nil =>
              change (if j == resetJp && o1 == orig && s1 == shVar then some [] else none) =
                some fields at hex
              by_cases hcond : (j == resetJp && o1 == orig && s1 == shVar) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq] at hex
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
                exact Or.inl ⟨hex.symm, rfl⟩
              · simp [hcond] at hex

private theorem extractReleaseFields_pwp {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost} {ρBase : PValEnv} {orig resetJp shVar : Nat}
    {Jj : List PVal → Prop} (horigNeSh : orig ≠ shVar) {kEnd : LcCode}
    (hend : ∀ (vOrig : PVal) (ρEnd : PValEnv),
      ρEnd orig = some vOrig → ρEnd shVar = some (PVal.bool false) →
      (∀ w, w ≠ orig → w ≠ shVar → ρEnd w = ρBase w) →
      Jj [vOrig, PVal.bool false] →
      PWp ar Δ J ρEnd Q X kEnd) :
    ∀ (fields : List Nat) (fast : LcCode) (ρCur : PValEnv),
      extractReleaseFields orig resetJp shVar fast = some fields →
      ρCur shVar = some (PVal.bool false) →
      (∀ w, w ≠ orig → w ≠ shVar → ρCur w = ρBase w) →
      PWp ar Δ (J.set resetJp Jj) ρCur Q X fast →
      PWp ar Δ J ρCur Q X (emitOsetErased orig fields kEnd)
  | [], fast, ρCur, hex, hsh, hagr, hfast => by
    rcases extractReleaseFields_inv hex with ⟨_, rfl⟩ | ⟨_, _, _, _, hnil, _⟩
    · rw [pwp_eq_3] at hfast
      dsimp only [PValEnv.evalArgs, PValEnv.evalArg] at hfast
      rw [hsh] at hfast
      cases ho : ρCur orig with
      | none => simp [ho] at hfast
      | some vOrig =>
        simp only [ho, PJEnv.set, ↓reduceIte] at hfast
        exact hend vOrig ρCur ho hsh hagr hfast
    · cases hnil
  | fi :: restFields, fast, ρCur, hex, hsh, hagr, hfast => by
    rcases extractReleaseFields_inv hex with
      ⟨hnil, _⟩ | ⟨t, fi', rest, rf', hcons, rfl, htOrig, htSh, htRest, hrec⟩
    · cases hnil
    · cases hcons
      rw [pwp_eq_1] at hfast; dsimp only [PVal.wp] at hfast
      cases hproj : (ρCur orig).bind (·.getObj? fi) with
      | none => simp [hproj] at hfast
      | some vFi =>
        simp only [hproj] at hfast
        rw [pwp_eq_12] at hfast
        have hstrip : PWp ar Δ (J.set resetJp Jj) ρCur Q X (.oset orig fi .erased rest) := by
          refine PWp_env_agree (.oset orig fi .erased rest) (fun w hw => ?_)
            (fun _ _ _ hj => hj) hfast
          have hwt : w ≠ t := fun he => by
            subst he
            simp [codeUsesVar, argUsesVar, beq_false_of_ne (Ne.symm htOrig), htRest] at hw
          simp [PValEnv.set, hwt]
        rw [pwp_eq_7] at hstrip
        dsimp only [emitOsetErased]
        rw [pwp_eq_7]
        have her : ρCur.evalArg .erased = some .erased := rfl
        rw [her] at hstrip ⊢
        cases ho : ρCur orig with
        | none => simp [ho] at hstrip
        | some xv =>
          simp only [ho] at hstrip ⊢
          cases hs : xv.setObj fi .erased with
          | none => simp [hs] at hstrip
          | some xv' =>
            simp only [hs] at hstrip ⊢
            exact extractReleaseFields_pwp horigNeSh hend restFields rest (ρCur.set orig xv')
              hrec (by simp [PValEnv.set, Ne.symm horigNeSh, hsh])
              (fun w hwo hws => by simp [PValEnv.set, hwo, hagr w hwo hws]) hstrip

private theorem isSlowBoxDec_pwp {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost} {orig resetJp shVar : Nat} {Jj : List PVal → Prop}
    {ρ₁ : PValEnv} {slow : LcCode}
    (hslow : isSlowBoxDec orig resetJp shVar slow = true)
    (hsh : ρ₁ shVar = some (PVal.bool true))
    (hwp : PWp ar Δ (J.set resetJp Jj) ρ₁ Q X slow) :
    Jj [.erased, PVal.bool true] := by
  cases slow <;> try cases hslow
  rename_i origObj ty v k1
  cases ty <;> try cases hslow
  cases v <;> try cases hslow
  rename_i bty o1
  cases bty <;> try cases hslow
  cases k1 <;> try cases hslow
  rename_i o2 n chk k2
  cases n with
  | zero => cases hslow
  | succ n' =>
    cases n' with
    | succ _ => cases hslow
    | zero =>
      cases chk with
      | true => cases hslow
      | false =>
        cases k2 <;> try cases hslow
        rename_i j as
        cases as with
        | nil => cases hslow
        | cons a1 tl1 =>
          cases a1 with
          | var _ => cases hslow
          | erased =>
            cases tl1 with
            | nil => cases hslow
            | cons a2 tl2 =>
              cases a2 with
              | erased => cases hslow
              | var s1 =>
                cases tl2 with
                | cons _ _ => cases hslow
                | nil =>
                  dsimp only [isSlowBoxDec] at hslow
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hslow
                  rcases hslow with ⟨⟨⟨⟨ho1, ho2⟩, hj⟩, hs1⟩, hoNeSh⟩
                  subst o1 o2 j s1
                  rw [pwp_eq_1] at hwp; dsimp only [PVal.wp] at hwp
                  cases hbox : (ρ₁ orig).bind (PVal.box .object) with
                  | none => simp [hbox] at hwp
                  | some rBox =>
                    simp only [hbox] at hwp
                    rw [pwp_eq_12, pwp_eq_3] at hwp
                    have hev : (ρ₁.set origObj rBox).evalArgs [.erased, .var shVar] =
                        some [.erased, PVal.bool true] := by
                      dsimp only [PValEnv.evalArgs, PValEnv.evalArg]
                      simp [PValEnv.set, Ne.symm hoNeSh, hsh]
                    rw [hev] at hwp
                    simpa [PJEnv.set] using hwp

private theorem trySpecializeResetJp_pwp {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (resetJp : Nat) (ps : List LcParam) (kProc1 k1 : LcCode)
    (hbase : PWp ar Δ J ρ Q X (.jp resetJp ps kProc1 k1)) :
    PWp ar Δ J ρ Q X (trySpecializeResetJp resetJp ps kProc1 k1) := by
  rcases ps with _ | ⟨pTok, _ | ⟨pSh, _ | _⟩⟩ <;> try exact hbase
  cases k1 <;> try exact hbase
  rename_i shVar ty v k2
  cases ty <;> try exact hbase
  cases v <;> try exact hbase
  rename_i orig
  cases k2 <;> try exact hbase
  rename_i discr alts
  cases alts with
  | nil => exact hbase
  | cons arm0 tl1 =>
    rcases arm0 with ⟨pat0, fast⟩
    cases pat0 with
    | dflt => exact hbase
    | ctor c0 nFalse =>
      cases c0 with
      | succ _ => exact hbase
      | zero =>
        cases tl1 with
        | nil => exact hbase
        | cons arm1 tl2 =>
          rcases arm1 with ⟨pat1, slow⟩
          cases pat1 with
          | dflt => exact hbase
          | ctor c1 nTrue =>
            cases c1 with
            | zero => exact hbase
            | succ c1' =>
              cases c1' with
              | succ _ => exact hbase
              | zero =>
                cases tl2 with
                | cons _ _ => exact hbase
                | nil =>
                  rw [show (0 + 1 : Nat) = 1 from rfl] at hbase ⊢
                  let k1Full : LcCode :=
                    .let_ shVar .uint8 (.isShared orig)
                      (.cases discr [(.ctor 0 nFalse, fast), (.ctor 1 nTrue, slow)])
                  let kSh := renameVarCode pSh.id shVar kProc1
                  change PWp ar Δ J ρ Q X
                    (match extractReleaseFields orig resetJp shVar fast with
                    | some fields =>
                      if discr == shVar && pTok.id != pSh.id && pTok.id != shVar &&
                          orig != shVar && !codeUsesJp resetJp kProc1 &&
                          !codeUsesVar shVar kProc1 && !codeBindsOrMutates shVar kProc1 &&
                          !codeUsesVar orig kSh && !codeBindsOrMutates orig kSh &&
                          isSlowBoxDec orig resetJp shVar slow then
                        let kOrig := renameVarCode pTok.id orig kSh
                        let kFalse0 := foldKnownBool shVar false kOrig
                        let kFalse1 :=
                          if codeUsesVar pTok.id kProc1 then kFalse0 else .del orig kFalse0
                        let armFalse := emitOsetErased orig fields kFalse1
                        let kTrue0 := foldKnownBool shVar true kSh
                        let armTrue :=
                          if codeUsesVar pTok.id kTrue0 then
                            .let_ pTok.id pTok.ty .erased kTrue0
                          else kTrue0
                        .let_ shVar .uint8 (.isShared orig)
                          (.cases shVar [(.ctor 0 nFalse, armFalse), (.ctor 1 nTrue, armTrue)])
                      else .jp resetJp [pTok, pSh] kProc1 k1Full
                    | none => .jp resetJp [pTok, pSh] kProc1 k1Full)
                  cases hex : extractReleaseFields orig resetJp shVar fast with
            | none => exact hbase
            | some fields =>
              dsimp only
              by_cases hcond :
                (discr == shVar && pTok.id != pSh.id && pTok.id != shVar && orig != shVar &&
                  !codeUsesJp resetJp kProc1 &&
                  !codeUsesVar shVar kProc1 && !codeBindsOrMutates shVar kProc1 &&
                  !codeUsesVar orig (renameVarCode pSh.id shVar kProc1) &&
                  !codeBindsOrMutates orig (renameVarCode pSh.id shVar kProc1) &&
                  isSlowBoxDec orig resetJp shVar slow) = true
              · rw [ite_eq_left hcond]
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
                rcases hcond with
                  ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, htokNeShP⟩, htokNeShV⟩, horigNeShV⟩,
                    hnoJp⟩, hnoShU⟩, hnoShB⟩, hnoOrigU⟩, hnoOrigB⟩, hslow⟩
                let Jj := resetJpPred ar Δ J ρ Q X pTok.id pSh.id kProc1
                rw [pwp_eq_2] at hbase
                have hk1 := hbase Jj fun as hlen hb => by
                  cases as with
                  | nil => simp at hlen
                  | cons v1 tl1 =>
                    cases tl1 with
                    | nil => simp at hlen
                    | cons v2 tl2 =>
                      cases tl2 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        dsimp only [Jj, resetJpPred]
                        dsimp only [PValEnv.bindAll] at hb
                        exact PWp_env_agree kProc1 (fun _ _ => rfl)
                          (fun j hj _ hJ => by
                            have hne : j ≠ resetJp := fun he => by
                              subst he; rw [hnoJp] at hj; cases hj
                            simpa [PJEnv.set, hne] using hJ) hb
                rw [pwp_eq_1] at hk1 ⊢
                dsimp only [PVal.wp] at hk1 ⊢
                refine ⟨hk1.1, fun b => ?_⟩
                have hb := hk1.2 b
                rw [pwp_eq_4] at hb ⊢
                cases b with
                | false =>
                  have htag0 :
                      ((ρ.set discr (PVal.bool false)) discr).bind PVal.tag? = some 0 := by
                    simp [PValEnv.set, PVal.bool, PVal.tag?]
                  rw [htag0] at hb ⊢
                  dsimp only at hb ⊢
                  rw [pwpCtorAlts_eq_2, ite_eq_left rfl] at hb ⊢
                  refine extractReleaseFields_pwp (ρBase := ρ) horigNeShV
                    (fun vOrig ρEnd hoEnd hshEnd hagrEnd hJj => ?_)
                    fields fast (ρ.set discr (PVal.bool false)) hex
                    (by simp [PValEnv.set]) (fun w _ hws => by simp [PValEnv.set, hws]) hb
                  dsimp only [Jj, resetJpPred] at hJj
                  let ρMid := (ρ.set pTok.id vOrig).set discr (PVal.bool false)
                  have hSh : PWp ar Δ J ρMid Q X (renameVarCode pSh.id discr kProc1) :=
                    renameVarCode_pwp pSh.id discr kProc1 hnoShU hnoShB
                      (by simp [ρMid, PValEnv.set])
                      (fun w hwp hwd => by simp [ρMid, PValEnv.set, hwp, hwd]) hJj
                  have hOrig : PWp ar Δ J ρEnd Q X
                      (renameVarCode pTok.id orig (renameVarCode pSh.id discr kProc1)) :=
                    renameVarCode_pwp pTok.id orig _ hnoOrigU hnoOrigB
                      (by simp [ρMid, PValEnv.set, htokNeShV, hoEnd])
                      (fun w hwt hwo => by
                        by_cases hwd : w = discr
                        · subst hwd; simp [ρMid, PValEnv.set, hshEnd]
                        · simp [ρMid, PValEnv.set, hwd, hwt, hagrEnd w hwo hwd]) hSh
                  have hFold : PWp ar Δ J ρEnd Q X
                      (foldKnownBool discr false
                        (renameVarCode pTok.id orig (renameVarCode pSh.id discr kProc1))) :=
                    foldKnownBool_pwp discr false _ (by simp [hshEnd, PVal.bool, PVal.tag?]) hOrig
                  cases codeUsesVar pTok.id kProc1 with
                  | true => simpa using hFold
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [pwp_eq_13]
                    exact hFold
                | true =>
                  have htag1 :
                      ((ρ.set discr (PVal.bool true)) discr).bind PVal.tag? = some 1 := by
                    simp [PValEnv.set, PVal.bool, PVal.tag?]
                  rw [htag1] at hb ⊢
                  dsimp only at hb ⊢
                  rw [pwpCtorAlts_eq_2, ite_eq_right (by decide),
                    pwpCtorAlts_eq_2, ite_eq_left rfl] at hb ⊢
                  have hJj := isSlowBoxDec_pwp hslow (by simp [PValEnv.set]) hb
                  dsimp only [Jj, resetJpPred] at hJj
                  let ρMid := (ρ.set discr (PVal.bool true)).set pTok.id .erased
                  have hSh : PWp ar Δ J ρMid Q X (renameVarCode pSh.id discr kProc1) :=
                    renameVarCode_pwp pSh.id discr kProc1 hnoShU hnoShB
                      (by simp [ρMid, PValEnv.set, Ne.symm htokNeShV])
                      (fun w hwp hwd => by
                        by_cases hwt : w = pTok.id
                        · subst hwt; simp [ρMid, PValEnv.set, htokNeShP]
                        · simp [ρMid, PValEnv.set, hwp, hwd, hwt]) hJj
                  have hFold : PWp ar Δ J ρMid Q X
                      (foldKnownBool discr true (renameVarCode pSh.id discr kProc1)) :=
                    foldKnownBool_pwp discr true _
                      (by simp [ρMid, PValEnv.set, Ne.symm htokNeShV, PVal.bool, PVal.tag?]) hSh
                  by_cases huse :
                      codeUsesVar pTok.id
                        (foldKnownBool discr true (renameVarCode pSh.id discr kProc1)) = true
                  · rw [ite_eq_left huse]
                    rw [pwp_eq_1]; dsimp only [PVal.wp]
                    exact hFold
                  · rw [ite_eq_right huse]
                    have huseF := Bool.eq_false_iff.mpr huse
                    refine PWp_env_agree _ (fun w hw => ?_) (fun _ _ _ hj => hj) hFold
                    have hwt : w ≠ pTok.id := fun he => by subst he; rw [huseF] at hw; cases hw
                    simp [ρMid, PValEnv.set, hwt]
              · rw [ite_eq_right hcond]
                exact hbase

mutual
private theorem specializeResetJpCode_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (specializeResetJpCode c)
  | .let_ z ty v k, _, _, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_1] at h ⊢
    exact PVal.wp_conseq (PEnv.le_refl Δ) (fun _ hk => specializeResetJpCode_pwp k hk)
      (fun _ hx => hx) h
  | .jp resetJp ps kProc k, _, _, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_2] at h
    refine trySpecializeResetJp_pwp resetJp ps _ _ ?_
    rw [pwp_eq_2]
    intro Jj hcl
    exact specializeResetJpCode_pwp k (h Jj fun as hlen hb =>
      hcl as hlen (inlineTrivialRetJp_pwp _ (specializeResetJpCode_pwp kProc hb)))
  | .jmp _ _, _, _, h => h
  | .cases x alts, J, ρ, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_4] at h ⊢
    cases ht : (ρ x).bind PVal.tag? <;> simp only [ht] at h ⊢
    have ihA := specializeResetJpAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) alts
      (J := J) (ρ := ρ)
    exact ihA.1 _ ihA.2 h
  | .ret _, _, _, h => h
  | .unreach, _, _, h => h
  | .oset x i a k, _, ρ, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_7] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ.evalArg a <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp only [hs] at h ⊢
    exact specializeResetJpCode_pwp k h
  | .uset x i y k, _, ρ, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_8] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp only [hs] at h ⊢
    exact specializeResetJpCode_pwp k h
  | .sset x n off y ty k, _, ρ, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_9] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv <;> simp only [hs] at h ⊢
    exact specializeResetJpCode_pwp k h
  | .setTag x cidx k, _, ρ, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_10] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) <;> simp only [hs] at h ⊢
    exact specializeResetJpCode_pwp k h
  | .inc _ _ _ k, _, _, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_11] at h ⊢
    exact specializeResetJpCode_pwp k h
  | .dec _ _ _ k, _, _, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_12] at h ⊢
    exact specializeResetJpCode_pwp k h
  | .del _ k, _, _, h => by
    dsimp only [specializeResetJpCode]; rw [pwp_eq_13] at h ⊢
    exact specializeResetJpCode_pwp k h

private theorem specializeResetJpAlts_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv},
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ →
        PWpCtorAlts ar Δ J ρ Q X tag (specializeResetJpAlts alts) d₂) ∧
      (PWpDfltAlts ar Δ J ρ Q X alts →
        PWpDfltAlts ar Δ J ρ Q X (specializeResetJpAlts alts))
  | [], _, _ => by
    dsimp only [specializeResetJpAlts]
    refine ⟨fun _ _ _ hd h => ?_, fun h => h⟩
    rw [pwpCtorAlts_eq_1] at h ⊢; exact hd h
  | (pat, b) :: rest, J, ρ => by
    have ihB : PWp ar Δ J ρ Q X b → PWp ar Δ J ρ Q X (specializeResetJpCode b) :=
      specializeResetJpCode_pwp b
    have ihR := specializeResetJpAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) rest
      (J := J) (ρ := ρ)
    dsimp only [specializeResetJpAlts]
    refine ⟨fun tag _ _ hd hct => ?_, fun hdf => ?_⟩
    · cases pat with
      | ctor ci _ =>
        rw [pwpCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [pwpCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [pwpDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [pwpDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

private theorem wrapDetachedLet_pwp {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (baseSeed x : Nat) (ty : LcTy) (v : LcVal) (k' : LcCode)
    (hk' : PWp ar Δ J ρ Q X (.let_ x ty v k')) :
    PWp ar Δ J ρ Q X (wrapDetachedLet baseSeed x ty v k') := by
  cases ty <;> try exact hk'
  cases v <;> try exact hk'
  rename_i i obj
  dsimp only [wrapDetachedLet]
  by_cases hc1 : (x != obj && codeHasIsSharedOf obj k' && codeHasFap k') = true
  · simp only [hc1, ↓reduceIte]
    let jFresh := Nat.max baseSeed (codeMaxId k' + 1)
    let xFresh := jFresh + 1
    by_cases hc2 :
        (!codeUsesJp jFresh k' && !codeUsesVar xFresh k' &&
          !codeBindsOrMutates xFresh k') = true
    · simp only [show Nat.max baseSeed (codeMaxId k' + 1) = jFresh from rfl,
        show jFresh + 1 = xFresh from rfl, hc2, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc2
      rcases hc2 with ⟨⟨hnoJp, hnoU⟩, hnoB⟩
      rw [pwp_eq_1] at hk' ⊢
      refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) hk'
      rw [pwp_eq_2]
      intro Jj hcl
      rw [pwp_eq_3]
      have hev : (ρ.set x r).evalArgs [.var x] = some [r] := by
        dsimp only [PValEnv.evalArgs, PValEnv.evalArg]
        simp [PValEnv.set]
      rw [hev]
      simp only [PJEnv.set, ↓reduceIte]
      refine hcl [r] rfl ?_
      dsimp only [PValEnv.bindAll]
      have hkJ : PWp ar Δ (J.set jFresh Jj) (ρ.set x r) Q X k' :=
        PWp_env_agree k' (fun _ _ => rfl)
          (fun j hj _ hJ => by
            have hne : j ≠ jFresh := fun he => by subst he; rw [hnoJp] at hj; cases hj
            simp [PJEnv.set, hne, hJ]) hk
      exact renameVarCode_pwp x xFresh k' hnoU hnoB (by simp [PValEnv.set])
        (fun w hwx hwf => by simp [PValEnv.set, hwx, hwf]) hkJ
    · simp only [show Nat.max baseSeed (codeMaxId k' + 1) = jFresh from rfl,
        show jFresh + 1 = xFresh from rfl, hc2, Bool.false_eq_true, ↓reduceIte]
      exact hk'
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    exact hk'

mutual
private theorem detachOprojBeforeSharedCall_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (baseSeed : Nat) :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (detachOprojBeforeSharedCall baseSeed c)
  | .let_ x ty v k, _, _, h => by
    dsimp only [detachOprojBeforeSharedCall]
    refine wrapDetachedLet_pwp baseSeed x ty v _ ?_
    rw [pwp_eq_1] at h ⊢
    exact PVal.wp_conseq (PEnv.le_refl Δ)
      (fun _ hk => detachOprojBeforeSharedCall_pwp baseSeed k hk) (fun _ hx => hx) h
  | .jp j ps body k, _, _, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_2] at h ⊢
    intro Jj hcl
    exact detachOprojBeforeSharedCall_pwp baseSeed k
      (h Jj fun as hlen hb => hcl as hlen (detachOprojBeforeSharedCall_pwp baseSeed body hb))
  | .jmp _ _, _, _, h => h
  | .cases x alts, J, ρ, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_4] at h ⊢
    cases ht : (ρ x).bind PVal.tag? <;> simp only [ht] at h ⊢
    have ihA := detachOprojAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) baseSeed alts
      (J := J) (ρ := ρ)
    exact ihA.1 _ ihA.2 h
  | .ret _, _, _, h => h
  | .unreach, _, _, h => h
  | .oset x i a k, _, ρ, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_7] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ.evalArg a <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp only [hs] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h
  | .uset x i y k, _, ρ, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_8] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp only [hs] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h
  | .sset x n off y ty k, _, ρ, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_9] at h ⊢
    cases h1 : ρ x <;> cases h2 : ρ y <;> simp only [h1, h2] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv <;> simp only [hs] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h
  | .setTag x cidx k, _, ρ, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_10] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) <;> simp only [hs] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h
  | .inc _ _ _ k, _, _, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_11] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h
  | .dec _ _ _ k, _, _, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_12] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h
  | .del _ k, _, _, h => by
    dsimp only [detachOprojBeforeSharedCall]; rw [pwp_eq_13] at h ⊢
    exact detachOprojBeforeSharedCall_pwp baseSeed k h

private theorem detachOprojAlts_pwp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (baseSeed : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {J : PJEnv} {ρ : PValEnv},
      (∀ (tag : Nat) {d₁ d₂ : Prop}, (d₁ → d₂) →
        PWpCtorAlts ar Δ J ρ Q X tag alts d₁ →
        PWpCtorAlts ar Δ J ρ Q X tag (detachOprojAlts baseSeed alts) d₂) ∧
      (PWpDfltAlts ar Δ J ρ Q X alts →
        PWpDfltAlts ar Δ J ρ Q X (detachOprojAlts baseSeed alts))
  | [], _, _ => by
    dsimp only [detachOprojAlts]
    refine ⟨fun _ _ _ hd h => ?_, fun h => h⟩
    rw [pwpCtorAlts_eq_1] at h ⊢; exact hd h
  | (pat, b) :: rest, J, ρ => by
    have ihB : PWp ar Δ J ρ Q X b → PWp ar Δ J ρ Q X (detachOprojBeforeSharedCall baseSeed b) :=
      detachOprojBeforeSharedCall_pwp baseSeed b
    have ihR := detachOprojAlts_pwp (ar := ar) (Δ := Δ) (Q := Q) (X := X) baseSeed rest
      (J := J) (ρ := ρ)
    dsimp only [detachOprojAlts]
    refine ⟨fun tag _ _ hd hct => ?_, fun hdf => ?_⟩
    · cases pat with
      | ctor ci _ =>
        rw [pwpCtorAlts_eq_2] at hct ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at hct ⊢; exact ihB hct
        · rw [ite_eq_right hci] at hct ⊢; exact ihR.1 tag hd hct
      | dflt =>
        rw [pwpCtorAlts_eq_3] at hct ⊢; exact ihR.1 tag hd hct
    · cases pat with
      | dflt => rw [pwpDfltAlts_eq_2] at hdf ⊢; exact ihB hdf
      | ctor _ _ => rw [pwpDfltAlts_eq_3] at hdf ⊢; exact ihR.2 hdf
end

private theorem modArityOf_specializeExpandedMod (m : LcModule) :
    modArityOf (specializeExpandedMod m) = modArityOf m := by
  funext f
  dsimp only [modArityOf, specializeExpandedMod]
  generalize m.decls = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.find?_cons]
    have hnm : (specializeExpandedDecl d).name = d.name := rfl
    have hps : (specializeExpandedDecl d).params = d.params := rfl
    rw [hnm]
    cases d.name == f
    · exact ih
    · simp [hps]

/-- Tier-P `PModuleOk` preservation for `specializeExpandedMod`. -/
public theorem specializeExpandedMod_pmoduleOk {Δp : PEnv} {m : LcModule} (hp : PModuleOk Δp m) :
    PModuleOk Δp (specializeExpandedMod m) := by
  intro d' hd' as Q X hlen hΔ
  rw [modArityOf_specializeExpandedMod]
  dsimp only [specializeExpandedMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [specializeExpandedDecl] at hlen hΔ ⊢
  exact detachOprojBeforeSharedCall_pwp _ _
    (inlineTrivialRetJp_pwp _ (specializeResetJpCode_pwp _ (hp d hd as Q X hlen hΔ)))

/-- Measure-indexed Tier-P `PModuleOkIdx` preservation for `specializeExpandedMod`. -/
public theorem specializeExpandedMod_pmoduleOkIdx {Δp : Nat → PEnv} {m : LcModule}
    (hp : PModuleOkIdx Δp m) :
    PModuleOkIdx Δp (specializeExpandedMod m) := by
  refine ⟨hp.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rw [modArityOf_specializeExpandedMod]
  dsimp only [specializeExpandedMod] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  dsimp only [specializeExpandedDecl] at hlen hΔ ⊢
  exact detachOprojBeforeSharedCall_pwp _ _
    (inlineTrivialRetJp_pwp _ (specializeResetJpCode_pwp _ (hp.2 k d hd as Q X hlen hΔ)))

/-! ## 1. Certified `insertRC` Properties & Tier-P → Tier-H Soundness -/

/-- Whenever `insertRC m inferBorrows = .ok m'`, `m'` equals `synthesizeModuleRC m inferBorrows`
and satisfies both `RcCheck m' = true` and `perceusModWf m' = true`. -/
public theorem insertRC_rcCheck_ok {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') :
    m' = synthesizeModuleRC m inferBorrows ∧ RcCheck m' = true ∧ perceusModWf m' = true := by
  unfold insertRC at hok
  cases hrc : checkModuleRc (synthesizeModuleRC m inferBorrows) with
  | error e =>
    rcases e with ⟨fn, msg⟩
    simp [hrc, throw, throwThe, MonadExceptOf.throw] at hok
  | ok u =>
    cases u
    simp only [hrc] at hok
    by_cases hwf : perceusModWf (synthesizeModuleRC m inferBorrows) = true
    · simp only [hwf, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      exact ⟨rfl, by simp [RcCheck, hrc], hwf⟩
    · simp [hwf, throw, throwThe, MonadExceptOf.throw] at hok

/-- `insertRC` preserves Tier-P `PModuleOk` identically. -/
public theorem insertRC_pmoduleOk_iff {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') :
    PModuleOk Δp m' ↔ PModuleOk Δp m := by
  obtain ⟨rfl, _, _⟩ := insertRC_rcCheck_ok hok
  exact synthesizeModuleRC_pmoduleOk_iff Δp m inferBorrows

/-- Forward Tier-P `PModuleOk` preservation for `insertRC`. -/
public theorem insertRC_pmoduleOk {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') (hp : PModuleOk Δp m) :
    PModuleOk Δp m' :=
  (insertRC_pmoduleOk_iff hok).mpr hp

/-- `insertRC` preserves measure-indexed Tier-P `PModuleOkIdx` identically. -/
public theorem insertRC_pmoduleOkIdx_iff {Δp : Nat → PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') :
    PModuleOkIdx Δp m' ↔ PModuleOkIdx Δp m := by
  obtain ⟨rfl, _, _⟩ := insertRC_rcCheck_ok hok
  exact synthesizeModuleRC_pmoduleOkIdx_iff Δp m inferBorrows

/-- Forward measure-indexed Tier-P `PModuleOkIdx` preservation for `insertRC`. -/
public theorem insertRC_pmoduleOkIdx {Δp : Nat → PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') (hp : PModuleOkIdx Δp m) :
    PModuleOkIdx Δp m' :=
  (insertRC_pmoduleOkIdx_iff hok).mpr hp

/-- Tier-P → Tier-H Perceus soundness for `insertRC`: a pure `PModuleOk Δp m` proof lifts
directly to `HModuleOk (hOfP m' Δp) m'` on the RC-synthesized module `m'`. -/
public theorem insertRC_sound {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') (hp : PModuleOk Δp m) :
    HModuleOk (hOfP m' Δp) m' := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_sound hrc hwf (insertRC_pmoduleOk hok hp)

/-- Measure-indexed Tier-P → Tier-H Perceus soundness for `insertRC` (supporting recursive and
self-tail loop modules). -/
public theorem insertRC_sound_idx {Δp : Nat → PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m') (hp : PModuleOkIdx Δp m) :
    HModuleOkIdx (hOfPIdx m' Δp) m' := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_sound_idx hrc hwf (insertRC_pmoduleOkIdx hok hp)

/-! ## 2. Composed FBIP Pipeline Soundness (`compilePerceusExpandRC`, `compilePerceusMut`) -/

/-- `compilePerceusExpandRC` guarantees `RcCheck` and `perceusModWf` on output `m'`. -/
public theorem compilePerceusExpandRC_rcCheck_ok {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusExpandRC m inferBorrows = .ok m') :
    RcCheck m' = true ∧ perceusModWf m' = true := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact ⟨hrc, hwf⟩

/-- Tier-P `PModuleOk` preservation for `compilePerceusExpandRC`
(`Passes.ResetReuse.expandResetReuseMod → specializeExpandedMod → insertRC`). -/
public theorem compilePerceusExpandRC_pmoduleOk {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusExpandRC m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOk Δp m) :
    PModuleOk Δp m' :=
  insertRC_pmoduleOk hok
    (specializeExpandedMod_pmoduleOk (expandResetReuse_pModuleOk hlay.1 hlay.2.1 hlay.2.2))

/-- Indexed Tier-P `PModuleOkIdx` preservation for `compilePerceusExpandRC`. -/
public theorem compilePerceusExpandRC_pmoduleOkIdx {Δp : Nat → PEnv} {m m' : LcModule}
    {inferBorrows : Bool} (hok : compilePerceusExpandRC m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp m) :
    PModuleOkIdx Δp m' :=
  insertRC_pmoduleOkIdx hok
    (specializeExpandedMod_pmoduleOkIdx (expandResetReuse_pModuleOkIdx hlay.1 hlay.2.1 hlay.2.2))

/-- Tier-P → Tier-H Perceus soundness for `compilePerceusExpandRC`. -/
public theorem compilePerceusExpandRC_sound {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusExpandRC m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOk Δp m) :
    HModuleOk (hOfP m' Δp) m' :=
  insertRC_sound hok
    (specializeExpandedMod_pmoduleOk (expandResetReuse_pModuleOk hlay.1 hlay.2.1 hlay.2.2))

/-- Indexed Tier-P → Tier-H Perceus soundness for `compilePerceusExpandRC`. -/
public theorem compilePerceusExpandRC_sound_idx {Δp : Nat → PEnv} {m m' : LcModule}
    {inferBorrows : Bool}
    (hok : compilePerceusExpandRC m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp m) :
    HModuleOkIdx (hOfPIdx m' Δp) m' :=
  insertRC_sound_idx hok
    (specializeExpandedMod_pmoduleOkIdx (expandResetReuse_pModuleOkIdx hlay.1 hlay.2.1 hlay.2.2))

/-- `compilePerceusMut` (`insertResetReuseMod → expandResetReuseMod → specializeExpandedMod →
insertRC`) guarantees `RcCheck` and `perceusModWf` on output `m'`. -/
public theorem compilePerceusMut_rcCheck_ok {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m') :
    RcCheck m' = true ∧ perceusModWf m' = true := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact ⟨hrc, hwf⟩

/-- Tier-P `PModuleOk` preservation for `compilePerceusMut`, chaining
`Passes.ResetReuse.insertResetReuse_pModuleOk` and
`Passes.ResetReuse.expandResetReuse_pModuleOk`. -/
public theorem compilePerceusMut_pmoduleOk {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOk Δp (insertResetReuseMod m)) (hp : PModuleOk Δp m) :
    PModuleOk Δp m' := by
  have _ : PModuleOk Δp (insertResetReuseMod m) := insertResetReuse_pModuleOk hp
  exact insertRC_pmoduleOk hok
    (specializeExpandedMod_pmoduleOk (expandResetReuse_pModuleOk hlay.1 hlay.2.1 hlay.2.2))

/-- Indexed Tier-P `PModuleOkIdx` preservation for `compilePerceusMut`, chaining
`Passes.ResetReuse.insertResetReuse_pModuleOkIdx` and
`Passes.ResetReuse.expandResetReuse_pModuleOkIdx`. -/
public theorem compilePerceusMut_pmoduleOkIdx {Δp : Nat → PEnv} {m m' : LcModule}
    {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp (insertResetReuseMod m)) (hp : PModuleOkIdx Δp m) :
    PModuleOkIdx Δp m' := by
  have _ : PModuleOkIdx Δp (insertResetReuseMod m) := insertResetReuse_pModuleOkIdx hp
  exact insertRC_pmoduleOkIdx hok
    (specializeExpandedMod_pmoduleOkIdx (expandResetReuse_pModuleOkIdx hlay.1 hlay.2.1 hlay.2.2))

/-- Tier-P → Tier-H Perceus soundness for `compilePerceusMut`. -/
public theorem compilePerceusMut_sound {Δp : PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOk Δp (insertResetReuseMod m)) (hp : PModuleOk Δp m) :
    HModuleOk (hOfP m' Δp) m' := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_sound hrc hwf (compilePerceusMut_pmoduleOk hok hlay hp)

/-- Indexed Tier-P → Tier-H Perceus soundness for `compilePerceusMut`. -/
public theorem compilePerceusMut_sound_idx {Δp : Nat → PEnv} {m m' : LcModule} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp (insertResetReuseMod m)) (hp : PModuleOkIdx Δp m) :
    HModuleOkIdx (hOfPIdx m' Δp) m' := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_sound_idx hrc hwf (compilePerceusMut_pmoduleOkIdx hok hlay hp)

/-! ## 3. End-to-End Tier-P → Perceus → `LeanQbe.T` (`ModuleOk`, `ModuleSccOk`, `Env.semScc`) -/

private theorem symsNodup_of_inFirstOrderMutFragment {m : LcModule}
    (hfrag : m.inFirstOrderMutFragment = true) :
    symsNodup (m.decls.map (·.name)) = true := by
  simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true] at hfrag
  exact hfrag.1.1

/-- End-to-end Tier-P → `LeanQbe.T` `ModuleOk` for loop-free acyclic FBIP modules across all 6
mutation & exclusivity operations (`.isShared`, `.oset`, `.uset`, `.sset`, `.setTag`, `.del`). -/
public theorem perceus_lower_moduleOk {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : PEnv}
    (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true)
    (hfrag : m.inFirstOrderMutFragment = true)
    (hsafe : m.objsWfSafe = true)
    (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hnoLoop : ∀ d ∈ m.decls, hasSelfTail d.name d.params.length d.body = false)
    (hpure : PModuleOk Δp m) :
    ModuleOk (linkRtC0Env (liftEnv m (hOfP m Δp))) (linkLcnfWithRtC0 progTfs) :=
  lowerModuleMut_moduleOk hfrag hlow hacyc
    (hOfP_retTyped (symsNodup_of_inFirstOrderMutFragment hfrag) Δp)
    (hModuleOk_hOfP_to_hModuleMutOk hsafe (perceus_sound hrc hmwf hpure))
    hnoLoop

/-- End-to-end Tier-P → `LeanQbe.T` `ModuleOk` for acyclic FBIP modules including self-tail loop
functions, via measure-indexed `PModuleOkIdx`. -/
public theorem perceus_lower_moduleOk_idx {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv}
    (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true)
    (hfrag : m.inFirstOrderMutFragment = true)
    (hsafe : m.objsWfSafe = true)
    (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hpure : PModuleOkIdx Δp m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m (hOfPIdx m Δp k))) (linkLcnfWithRtC0 progTfs) :=
  lowerModuleMut_moduleOk_idx hfrag hlow hacyc
    (hOfPIdx_retTyped (symsNodup_of_inFirstOrderMutFragment hfrag) Δp)
    (hModuleOkIdx_hOfPIdx_to_hModuleMutOkIdx hsafe (perceus_sound_idx hrc hmwf hpure))
    k

/-- End-to-end Tier-P → `LeanQbe.T` fixed-point `Env.semScc` soundness for arbitrary mutually
recursive FBIP modules across all 6 mutation & exclusivity operations. -/
public theorem perceus_lower_semScc {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv}
    (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true)
    (hfrag : m.inFirstOrderMutFragment = true)
    (hsafe : m.objsWfSafe = true)
    (hlow : lowerModule m = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hpure : PModuleOkIdx Δp m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m (hOfPIdx m Δp k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m) d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (hOfPIdx m Δp k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) :=
  lowerModuleMut_semScc hfrag hlow hcyc
    (hOfPIdx_retTyped (symsNodup_of_inFirstOrderMutFragment hfrag) Δp)
    (hModuleOkIdx_hOfPIdx_to_hModuleMutOkIdx hsafe (perceus_sound_idx hrc hmwf hpure))
    Γext

/-- End-to-end Tier-P → `LeanQbe.T` `ModuleOk` for `.isShared` + `.oset` modules (allowing all
80 built-in runtime primitives without `objsWfSafe`). -/
public theorem perceus_lower_moduleOk_osetOnly {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : PEnv}
    (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true)
    (hfrag : m.inFirstOrderMutFragment = true)
    (hoset : m.isOsetOnlyMut = true)
    (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hnoLoop : ∀ d ∈ m.decls, hasSelfTail d.name d.params.length d.body = false)
    (hpure : PModuleOk Δp m) :
    ModuleOk (linkRtC0Env (liftEnv m (hOfP m Δp))) (linkLcnfWithRtC0 progTfs) :=
  lowerModuleMut_moduleOk hfrag hlow hacyc
    (hOfP_retTyped (symsNodup_of_inFirstOrderMutFragment hfrag) Δp)
    (hModuleOk_to_hModuleMutOk_of_osetOnly hoset (perceus_sound hrc hmwf hpure))
    hnoLoop

/-- End-to-end indexed `ModuleOk` for `.isShared` + `.oset` modules (including self-tail loops). -/
public theorem perceus_lower_moduleOk_idx_osetOnly {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv}
    (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true)
    (hfrag : m.inFirstOrderMutFragment = true)
    (hoset : m.isOsetOnlyMut = true)
    (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hpure : PModuleOkIdx Δp m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m (hOfPIdx m Δp k))) (linkLcnfWithRtC0 progTfs) :=
  lowerModuleMut_moduleOk_idx hfrag hlow hacyc
    (hOfPIdx_retTyped (symsNodup_of_inFirstOrderMutFragment hfrag) Δp)
    (hModuleOkIdx_to_hModuleMutOkIdx_of_osetOnly hoset (perceus_sound_idx hrc hmwf hpure))
    k

/-- End-to-end fixed-point `Env.semScc` soundness for mutually recursive `.isShared` + `.oset`
modules across all 80 built-in runtime primitives. -/
public theorem perceus_lower_semScc_osetOnly {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv}
    (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true)
    (hfrag : m.inFirstOrderMutFragment = true)
    (hoset : m.isOsetOnlyMut = true)
    (hlow : lowerModule m = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hpure : PModuleOkIdx Δp m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m (hOfPIdx m Δp k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m) d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (hOfPIdx m Δp k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) :=
  lowerModuleMut_semScc hfrag hlow hcyc
    (hOfPIdx_retTyped (symsNodup_of_inFirstOrderMutFragment hfrag) Δp)
    (hModuleOkIdx_to_hModuleMutOkIdx_of_osetOnly hoset (perceus_sound_idx hrc hmwf hpure))
    Γext

/-! ## 4. Composed `insertRC` & `compilePerceusMut` → `LeanQbe.T` Theorems -/

/-- End-to-end `insertRC` + `lowerModule` → `ModuleOk` across all 6 FBIP ops (`objsWfSafe`). -/
public theorem insertRC_lower_moduleOk {m m' : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : PEnv} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m')
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hsafe : m'.objsWfSafe = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hnoLoop : ∀ d ∈ m'.decls, hasSelfTail d.name d.params.length d.body = false)
    (hpure : PModuleOk Δp m) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfP m' Δp))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_lower_moduleOk hrc hwf hfrag hsafe hlow hacyc hnoLoop (insertRC_pmoduleOk hok hpure)

/-- End-to-end indexed `insertRC` + `lowerModule` → `ModuleOk` (supporting self-tail loops). -/
public theorem insertRC_lower_moduleOk_idx {m m' : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m')
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hsafe : m'.objsWfSafe = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hpure : PModuleOkIdx Δp m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfPIdx m' Δp k))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_lower_moduleOk_idx hrc hwf hfrag hsafe hlow hacyc
    (insertRC_pmoduleOkIdx hok hpure) k

/-- End-to-end `insertRC` + `lowerModule` → fixed-point `Env.semScc` across all 6 FBIP ops. -/
public theorem insertRC_lower_semScc {m m' : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m')
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hsafe : m'.objsWfSafe = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hpure : PModuleOkIdx Δp m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m' (hOfPIdx m' Δp k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m'.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m') d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (hOfPIdx m' Δp k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_lower_semScc hrc hwf hfrag hsafe hlow hcyc (insertRC_pmoduleOkIdx hok hpure) Γext

/-- End-to-end `insertRC` + `lowerModule` → `ModuleOk` for `.isShared` + `.oset` modules. -/
public theorem insertRC_lower_moduleOk_osetOnly {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : PEnv} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m')
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hoset : m'.isOsetOnlyMut = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hnoLoop : ∀ d ∈ m'.decls, hasSelfTail d.name d.params.length d.body = false)
    (hpure : PModuleOk Δp m) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfP m' Δp))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_lower_moduleOk_osetOnly hrc hwf hfrag hoset hlow hacyc hnoLoop
    (insertRC_pmoduleOk hok hpure)

/-- End-to-end indexed `insertRC` + `lowerModule` → `ModuleOk` for `.isShared` + `.oset` modules. -/
public theorem insertRC_lower_moduleOk_idx_osetOnly {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m')
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hoset : m'.isOsetOnlyMut = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hpure : PModuleOkIdx Δp m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfPIdx m' Δp k))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_lower_moduleOk_idx_osetOnly hrc hwf hfrag hoset hlow hacyc
    (insertRC_pmoduleOkIdx hok hpure) k

/-- End-to-end `insertRC` + `lowerModule` → `Env.semScc` for `.isShared` + `.oset` modules. -/
public theorem insertRC_lower_semScc_osetOnly {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : insertRC m inferBorrows = .ok m')
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hoset : m'.isOsetOnlyMut = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hpure : PModuleOkIdx Δp m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m' (hOfPIdx m' Δp k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m'.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m') d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (hOfPIdx m' Δp k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) := by
  obtain ⟨_, hrc, hwf⟩ := insertRC_rcCheck_ok hok
  exact perceus_lower_semScc_osetOnly hrc hwf hfrag hoset hlow hcyc
    (insertRC_pmoduleOkIdx hok hpure) Γext

/-- End-to-end `compilePerceusMut` (`insertResetReuseMod → expandResetReuseMod →
specializeExpandedMod → insertRC`) + `lowerModule` → `ModuleOk` across all 6 FBIP ops. -/
public theorem compilePerceusMut_lower_moduleOk {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : PEnv} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOk Δp (insertResetReuseMod m))
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hsafe : m'.objsWfSafe = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hnoLoop : ∀ d ∈ m'.decls, hasSelfTail d.name d.params.length d.body = false)
    (hpure : PModuleOk Δp m) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfP m' Δp))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_lower_moduleOk hrc hwf hfrag hsafe hlow hacyc hnoLoop
    (compilePerceusMut_pmoduleOk hok hlay hpure)

/-- End-to-end indexed `compilePerceusMut` + `lowerModule` → `ModuleOk` (including self-tail
loops). -/
public theorem compilePerceusMut_lower_moduleOk_idx {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp (insertResetReuseMod m))
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hsafe : m'.objsWfSafe = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hpure : PModuleOkIdx Δp m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfPIdx m' Δp k))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_lower_moduleOk_idx hrc hwf hfrag hsafe hlow hacyc
    (compilePerceusMut_pmoduleOkIdx hok hlay hpure) k

/-- End-to-end `compilePerceusMut` + `lowerModule` → fixed-point `Env.semScc` for mutually
recursive FBIP modules across all 6 FBIP ops (`objsWfSafe`). -/
public theorem compilePerceusMut_lower_semScc {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp (insertResetReuseMod m))
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hsafe : m'.objsWfSafe = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hpure : PModuleOkIdx Δp m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m' (hOfPIdx m' Δp k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m'.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m') d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (hOfPIdx m' Δp k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_lower_semScc hrc hwf hfrag hsafe hlow hcyc
    (compilePerceusMut_pmoduleOkIdx hok hlay hpure) Γext

/-- End-to-end `compilePerceusMut` + `lowerModule` → `ModuleOk` for `.isShared` + `.oset`
modules across all 80 runtime primitives. -/
public theorem compilePerceusMut_lower_moduleOk_osetOnly {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δp : PEnv} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOk Δp (insertResetReuseMod m))
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hoset : m'.isOsetOnlyMut = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hnoLoop : ∀ d ∈ m'.decls, hasSelfTail d.name d.params.length d.body = false)
    (hpure : PModuleOk Δp m) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfP m' Δp))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_lower_moduleOk_osetOnly hrc hwf hfrag hoset hlow hacyc hnoLoop
    (compilePerceusMut_pmoduleOk hok hlay hpure)

/-- End-to-end indexed `compilePerceusMut` + `lowerModule` → `ModuleOk` for `.isShared` + `.oset`
modules. -/
public theorem compilePerceusMut_lower_moduleOk_idx_osetOnly {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp (insertResetReuseMod m))
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hoset : m'.isOsetOnlyMut = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hpure : PModuleOkIdx Δp m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m' (hOfPIdx m' Δp k))) (linkLcnfWithRtC0 progTfs) := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_lower_moduleOk_idx_osetOnly hrc hwf hfrag hoset hlow hacyc
    (compilePerceusMut_pmoduleOkIdx hok hlay hpure) k

/-- End-to-end `compilePerceusMut` + `lowerModule` → `Env.semScc` for mutually recursive
`.isShared` + `.oset` modules across all 80 runtime primitives. -/
public theorem compilePerceusMut_lower_semScc_osetOnly {m m' : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δp : Nat → PEnv} {inferBorrows : Bool}
    (hok : compilePerceusMut m inferBorrows = .ok m')
    (hlay : ModuleResetLayoutOkIdx Δp (insertResetReuseMod m))
    (hfrag : m'.inFirstOrderMutFragment = true)
    (hoset : m'.isOsetOnlyMut = true)
    (hlow : lowerModule m' = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hpure : PModuleOkIdx Δp m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m' (hOfPIdx m' Δp k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m'.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m') d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (hOfPIdx m' Δp k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) := by
  obtain ⟨hrc, hwf⟩ := compilePerceusMut_rcCheck_ok hok
  exact perceus_lower_semScc_osetOnly hrc hwf hfrag hoset hlow hcyc
    (compilePerceusMut_pmoduleOkIdx hok hlay hpure) Γext

end LeanQbe.T.LeanLCNF.Perceus
