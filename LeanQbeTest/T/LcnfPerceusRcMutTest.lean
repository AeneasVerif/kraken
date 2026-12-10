/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.Perceus.Sound
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.LeanLCNF.Perceus.Sound
import LeanQbe.T.LeanLCNF.Sem.PAdequacy
meta import LeanQbe.T.LeanLCNF.Sem.PAdequacy

/-!
# Verified Perceus RC Insertion, FBIP Reuse/Mutation, and Lowering Test Suite

End-to-end verification tests for `LeanQbe.T.LeanLCNF.Perceus`:
1. **Borrow inference & Perceus RC synthesis (`InsertRC`)**:
   - Automatic `@&` borrow inference on read-only parameters, join-point RC alignment, projected
     field `.inc` before owned consumption, and fail-closed `insertRC` rejection on unguarded
     mutation.
2. **Full FBIP constructor reuse pipeline (`compilePerceusMut`: `insertResetReuse` →
   `expandResetReuse` → `insertRC` → `lowerModule`)**:
   - Same-tag reuse (`swapPairRawMod` → `.isShared` + `.oset`, lowered to `ModuleOk` via both
     `compilePerceusMut_lower_moduleOk` and `compilePerceusMut_lower_moduleOk_osetOnly`),
   - Cross-tag reuse & dead-reset reclamation (`flipAndDropRawMod` → `.isShared` + `.setTag` +
     `.oset` + `.del`, lowered to `ModuleOk` via `compilePerceusMut_lower_moduleOk`),
   - Concrete non-vacuous Tier-H `HWpMut` execution on an explicit heap `Pair(13, 29)` cell
     exercising in-place `.oset` overwrite (`rc = 1`).
3. **Scalar field in-place mutation (`.uset` & `.sset`)**:
   - `scalarMutRawMod` (`ScalarRec` with object + `usize` + `uint32` fields, `USize.add`,
     `UInt32.add`, borrow inference, `insertRC_lower_moduleOk`).
4. **Self-tail loop (`ModuleOk` via `_idx`) & recursive FBIP (`Env.semScc`)**:
   - `sumU32ListRawMod`: self-tail loop (`hasSelfTail = true`) lowered to a zero-call C0 loop via
     `insertRC_lower_moduleOk_idx`,
   - `mapSwapListRawMod`: recursive FBIP list-of-pairs in-place mapper compiled via
     `compilePerceusMut` and verified to fixed-point `Env.semScc` via
     `compilePerceusMut_lower_semScc`.
5. **Compile-time `#assert_std3` kernel & TCB audit (`<= std3`)** across all Perceus theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LcnfPerceusRcMutTest

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes.ResetReuse
open LeanQbe.T.LeanLCNF.Perceus
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 1. AST Inspection Helpers & Constructor Fixtures -/

def mkMod (name : String) (decls : List LcDecl) : LcModule :=
  { name := name, roots := decls.map (·.name), decls := decls, externs := [], snaps := [] }

mutual
def codeHasSetTag : LcCode → Bool
  | .setTag _ _ _ => true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasSetTag k
  | .jp _ _ b k => codeHasSetTag b || codeHasSetTag k
  | .cases _ alts => altsHaveSetTag alts
  | .jmp _ _ | .ret _ | .unreach => false

def altsHaveSetTag : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasSetTag b || altsHaveSetTag rest
end

mutual
def codeHasOset : LcCode → Bool
  | .oset _ _ _ _ => true
  | .let_ _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasOset k
  | .jp _ _ b k => codeHasOset b || codeHasOset k
  | .cases _ alts => altsHaveOset alts
  | .jmp _ _ | .ret _ | .unreach => false

def altsHaveOset : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasOset b || altsHaveOset rest
end

mutual
def codeHasDel : LcCode → Bool
  | .del _ _ => true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k => codeHasDel k
  | .jp _ _ b k => codeHasDel b || codeHasDel k
  | .cases _ alts => altsHaveDel alts
  | .jmp _ _ | .ret _ | .unreach => false

def altsHaveDel : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasDel b || altsHaveDel rest
end

def ctorPair : LcCtor := LcCtor.mk "Pair" 0 2 0 0
def ctorLeft : LcCtor := LcCtor.mk "LeftPair" 0 2 0 0
def ctorRight : LcCtor := LcCtor.mk "RightPair" 1 2 0 0
def ctorScalarRec : LcCtor := LcCtor.mk "ScalarRec" 0 1 1 4
def ctorNil : LcCtor := LcCtor.mk "Nil" 0 0 0 0
def ctorCons : LcCtor := LcCtor.mk "Cons" 1 2 0 0
def ctorConsU32 : LcCtor := LcCtor.mk "ConsU32" 1 1 0 4

def extractOkMod (r : Except String LcModule) : LcModule :=
  match r with
  | .ok m => m
  | .error _ => mkMod "invalid" []

def extractOkTfs (r : Except String (List Frontend.C0.TFlatFn)) : List Frontend.C0.TFlatFn :=
  match r with
  | .ok tfs => tfs
  | .error _ => []

theorem extractOkMod_ok {r : Except String LcModule} (hok : r.isOk = true) :
    r = .ok (extractOkMod r) := by
  dsimp only [extractOkMod]
  cases h : r with
  | error _ => rw [h] at hok; cases hok
  | ok _ => rfl

theorem extractOkTfs_ok {r : Except String (List Frontend.C0.TFlatFn)} (hok : r.isOk = true) :
    r = .ok (extractOkTfs r) := by
  dsimp only [extractOkTfs]
  cases h : r with
  | error _ => rw [h] at hok; cases hok
  | ok _ => rfl

def tagSmallNat (n : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 n <<< 1) ||| 1#64

/-! ## 2. Borrow Inference, Join-Point RC Alignment, and Negative Controls -/

/-- Raw Pre-RC module with unannotated `borrow = false` parameters and a join point merging two
branches. `inferBorrowModule` infers `p.borrow = true` (read-only via `oproj`) and normalizes
join-point parameter `20` to owned (`borrow = false`), while `insertRC` duplicates `20` for
`Pair(x, x)`. -/
def projJoinRawDecl : LcDecl :=
  { name := "projJoin"
    params := [{ id := 1, ty := .object, borrow := false },
               { id := 2, ty := .uint8, borrow := false }]
    retTy := .object
    body :=
      .jp 10 [{ id := 20, ty := .tobject, borrow := true }]
        (.let_ 21 .object (.ctor ctorPair [.var 20, .var 20])
          (.ret (.var 21)))
        (.cases 2
          [ (.ctor 0 "Bool.false",
              .let_ 3 .tobject (.oproj 0 1)
                (.jmp 10 [.var 3]))
          , (.ctor 1 "Bool.true",
              .let_ 4 .tobject (.oproj 1 1)
                (.jmp 10 [.var 4])) ]) }

def projJoinRawMod : LcModule := mkMod "ProjJoinRaw" [projJoinRawDecl]
def projJoinRcMod : LcModule := extractOkMod (insertRC projJoinRawMod true)
def projJoinTfs : List Frontend.C0.TFlatFn := extractOkTfs (lowerModule projJoinRcMod)

#guard (insertRC projJoinRawMod true).isOk
#guard (projJoinRcMod.decls.head?.bind (fun d => d.params.head?.map (·.borrow))) == some true
#guard RcCheck projJoinRcMod == true
#guard perceusModWf projJoinRcMod == true
#guard projJoinRcMod.inFirstOrderMutFragment == true
#guard projJoinRcMod.objsWfSafe == true
#guard (lowerModule projJoinRcMod).isOk
#guard (linkLcnfWithRtC0 projJoinTfs).checkAcyclic == true
#guard PEval 20 projJoinRcMod "projJoin"
    [.ctor 0 [.nat 7, .nat 9] [], .bool false] false ==
  some (.ret (.ctor 0 [.nat 7, .nat 7] []))
#guard PEval 20 projJoinRcMod "projJoin"
    [.ctor 0 [.nat 7, .nat 9] [], .bool true] true ==
  some (.ret (.ctor 0 [.nat 9, .nat 9] []))

/-- Negative fail-closed check: unguarded `.oset` without `.isShared` exclusivity is rejected. -/
def badUnguardedMutMod : LcModule :=
  mkMod "BadUnguardedMut"
    [{ name := "badMut"
       params := [{ id := 1, ty := .object, borrow := false },
                  { id := 2, ty := .tobject, borrow := false }]
       retTy := .object
       body := .oset 1 0 (.var 2) (.ret (.var 1)) }]

#guard !(insertRC badUnguardedMutMod true).isOk

theorem projJoinRcMod_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv projJoinRcMod
      (hOfP projJoinRcMod (PEvalInf projJoinRawMod false))))
      (linkLcnfWithRtC0 projJoinTfs) := by
  have hok : insertRC projJoinRawMod true = .ok projJoinRcMod := rfl
  have hlow : lowerModule projJoinRcMod = .ok projJoinTfs := rfl
  have hpure : PModuleOk (PEvalInf projJoinRawMod false) projJoinRawMod :=
    PModuleOk_PEvalInf (by decide) (by
      intro d hd; rcases List.mem_singleton.mp hd with rfl; rfl) false
  have hnoLoop : ∀ d ∈ projJoinRcMod.decls,
      hasSelfTail d.name d.params.length d.body = false := by
    decide
  exact insertRC_lower_moduleOk hok (by decide) (by decide) hlow (by decide) hnoLoop hpure

/-! ## 3. Same-Tag FBIP Constructor Reuse (`swapPair`: `compilePerceusMut` → `ModuleOk`) -/

def swapPairRawDecl : LcDecl :=
  { name := "swapPair"
    params := [{ id := 1, ty := .object, borrow := false }]
    retTy := .object
    body :=
      .cases 1
        [ (.ctor 0 "Pair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ 4 .object (.ctor ctorPair [.var 3, .var 2])
                  (.ret (.var 4))))) ] }

def swapPairRawMod : LcModule := mkMod "SwapPairRaw" [swapPairRawDecl]
def swapPairMutMod : LcModule := extractOkMod (compilePerceusMut swapPairRawMod true)
def swapPairTfs : List Frontend.C0.TFlatFn := extractOkTfs (lowerModule swapPairMutMod)

#guard (compilePerceusMut swapPairRawMod true).isOk
#guard swapPairMutMod.decls.any (fun d => codeHasOset d.body)
#guard !swapPairMutMod.decls.any (fun d => codeHasSetTag d.body)
#guard swapPairMutMod.inFirstOrderMutFragment == true
#guard swapPairMutMod.isOsetOnlyMut == true
#guard swapPairMutMod.objsWfSafe == true
#guard (lowerModule swapPairMutMod).isOk
#guard (linkLcnfWithRtC0 swapPairTfs).checkAcyclic == true
#guard PEval 20 swapPairMutMod "swapPair" [.ctor 0 [.nat 13, .nat 29] []] false ==
  some (.ret (.ctor 0 [.nat 29, .nat 13] []))
#guard PEval 20 swapPairMutMod "swapPair" [.ctor 0 [.nat 13, .nat 29] []] true ==
  some (.ret (.ctor 0 [.nat 29, .nat 13] []))

def swapPairPEnv : PEnv :=
  fun fn as Q _ =>
    fn = "swapPair" ∧ ∃ v1 v2, as = [.ctor 0 [v1, v2] []] ∧ Q (.ctor 0 [v2, v1] [])

theorem swapPairRawMod_pModuleOk : PModuleOk swapPairPEnv swapPairRawMod := by
  intro d hd as Q X _ ⟨_, v1, v2, has, hq⟩
  subst has
  rcases List.mem_singleton.mp hd with rfl
  dsimp only [swapPairRawDecl, PWp, PVal.wp, PWpCtorAlts, PWpDfltAlts]
  simp only [PValEnv.bindAll, PValEnv.set, PVal.getObj?, PValEnv.evalArgs, PValEnv.evalArg,
    PVal.mkCtor, ctorPair, LcCtor.isScalar, LcTy.isScalar, ↓reduceIte]
  exact hq

def swapPairInsertedDecl : LcDecl :=
  { swapPairRawDecl with
    body :=
      .cases 1
        [ (.ctor 0 "Pair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ 5 .tobject (.reset 2 1)
                  (.let_ 4 .object (.reuse 5 ctorPair false [.var 3, .var 2])
                    (.ret (.var 4)))))) ] }

def swapPairInsertedMod : LcModule := mkMod "SwapPairRaw" [swapPairInsertedDecl]

private theorem insertAtDeathPreRc_proj2_eq (a b seed : Nat) (ci : LcCtor) (relaxed : Bool)
    (tail : LcCode) (ha1 : (a == 1) = false) (hb1 : (b == 1) = false)
    (hgoTail : (insertAtDeathPreRcGo 1 ci relaxed tail).run seed = ((tail, false), seed)) :
    (insertAtDeathPreRc 1 ci relaxed
      (.let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail))).run seed =
    let sc := substReuse false seed ci relaxed tail
    (.let_ a .tobject (.oproj 0 1)
      (.let_ b .tobject (.oproj 1 1)
        (if sc.2 then .let_ seed .tobject (.reset ci.size 1) sc.1 else tail)),
     seed + 1) := by
  unfold insertAtDeathPreRc
  rw [Passes.passM_bind_run, insertAtDeathPreRcGo.eq_3]
  simp only [valIsCtorUsing, ha1, Bool.false_eq_true, ↓reduceIte, Passes.passM_bind_run]
  rw [insertAtDeathPreRcGo.eq_3]
  simp only [valIsCtorUsing, hb1, Bool.false_eq_true, ↓reduceIte, Passes.passM_bind_run, hgoTail,
    valIsOwnedUse, Passes.valUsesVar, beq_self_eq_true]
  unfold tryInsertPreRc
  simp only [Passes.passM_bind_run, Passes.freshId_run]
  by_cases hch : (substReuse false seed ci relaxed tail).2 = true
  · simp only [hch, ↓reduceIte, Passes.passM_pure_run]
  · have hchF := Bool.eq_false_iff.mpr hch
    simp only [hchF, Bool.false_eq_true, ↓reduceIte, Passes.passM_pure_run]

private theorem insertPass1_cases1_eq (ctors : List LcCtor) (cname : String) (ci : LcCtor)
    (a b seed : Nat) (tail : LcCode)
    (hlu : lookupCtor ctors 0 cname = some ci) (hns : ci.isScalar = false)
    (ha1 : (a == 1) = false) (hb1 : (b == 1) = false)
    (hb1Pass : (insertResetReusePassM ctors false false [1]
      (.let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail))).run seed =
      (.let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail), seed))
    (hgoTail : (insertAtDeathPreRcGo 1 ci false tail).run seed = ((tail, false), seed)) :
    (insertResetReusePassM ctors false false []
      (.cases 1 [(.ctor 0 cname,
        .let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail))])).run seed =
    let sc := substReuse false seed ci false tail
    (.cases 1 [(.ctor 0 cname,
      .let_ a .tobject (.oproj 0 1)
        (.let_ b .tobject (.oproj 1 1)
          (if sc.2 then .let_ seed .tobject (.reset ci.size 1) sc.1 else tail)))],
     seed + 1) := by
  rw [insertResetReusePassM.eq_1, Passes.passM_bind_run]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [insertResetReuseAltsM.eq_2, Passes.passM_bind_run, hb1Pass]
  simp only [Bool.false_eq_true, ↓reduceIte, hlu, hns, Passes.passM_bind_run,
    insertAtDeathPreRc_proj2_eq a b seed ci false tail ha1 hb1 hgoTail,
    insertResetReuseAltsM.eq_1, Passes.passM_pure_run]

private theorem insertPass1_cases2_eq (ctors : List LcCtor)
    (cname0 : String) (ci0 : LcCtor) (b0 : LcCode)
    (cname1 : String) (ci1 : LcCtor) (a b seed : Nat) (tail : LcCode)
    (hlu0 : lookupCtor ctors 0 cname0 = some ci0) (hsc0 : ci0.isScalar = true)
    (hb0Pass : (insertResetReusePassM ctors false false [1] b0).run seed = (b0, seed))
    (hlu1 : lookupCtor ctors 1 cname1 = some ci1) (hns1 : ci1.isScalar = false)
    (ha1 : (a == 1) = false) (hb1 : (b == 1) = false)
    (hb1Pass : (insertResetReusePassM ctors false false [1]
      (.let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail))).run seed =
      (.let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail), seed))
    (hgoTail : (insertAtDeathPreRcGo 1 ci1 false tail).run seed = ((tail, false), seed)) :
    (insertResetReusePassM ctors false false []
      (.cases 1
        [ (.ctor 0 cname0, b0)
        , (.ctor 1 cname1,
            .let_ a .tobject (.oproj 0 1) (.let_ b .tobject (.oproj 1 1) tail)) ])).run seed =
    let sc := substReuse false seed ci1 false tail
    (.cases 1
      [ (.ctor 0 cname0, b0)
      , (.ctor 1 cname1,
          .let_ a .tobject (.oproj 0 1)
            (.let_ b .tobject (.oproj 1 1)
              (if sc.2 then .let_ seed .tobject (.reset ci1.size 1) sc.1 else tail))) ],
     seed + 1) := by
  rw [insertResetReusePassM.eq_1, Passes.passM_bind_run]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [insertResetReuseAltsM.eq_2, Passes.passM_bind_run, hb0Pass]
  simp only [Bool.false_eq_true, ↓reduceIte, hlu0, hsc0, Passes.passM_pure_run,
    Passes.passM_bind_run]
  rw [insertResetReuseAltsM.eq_2, Passes.passM_bind_run, hb1Pass]
  simp only [Bool.false_eq_true, ↓reduceIte, hlu1, hns1, Passes.passM_bind_run,
    insertAtDeathPreRc_proj2_eq a b seed ci1 false tail ha1 hb1 hgoTail,
    insertResetReuseAltsM.eq_1, Passes.passM_pure_run]

theorem swapPairRawMod_insert_eq :
    insertResetReuseMod swapPairRawMod = swapPairInsertedMod := by
  have hmr : mayReuse false ctorPair ctorPair = true := by
    simp [mayReuse, ctorPair, LcCtor.isScalar]
  have hsub : substReuse false 5 ctorPair false
      (.let_ 4 .object (.ctor ctorPair [.var 3, .var 2]) (.ret (.var 4))) =
      (.let_ 4 .object (.reuse 5 ctorPair false [.var 3, .var 2]) (.ret (.var 4)), true) := by
    unfold substReuse; rw [hmr]; rfl
  have hr1 : (insertResetReusePassM (modCollectCtors swapPairRawMod) false false []
      swapPairRawDecl.body).run 5 = (swapPairInsertedDecl.body, 6) := by
    dsimp only [swapPairRawDecl]
    rw [insertPass1_cases1_eq (modCollectCtors swapPairRawMod) "Pair" ctorPair 2 3 5 _
      rfl rfl rfl rfl rfl rfl, hsub]
    rfl
  change mkMod "SwapPairRaw"
    [ { swapPairRawDecl with
        body :=
          (match (insertResetReusePassM (modCollectCtors swapPairRawMod) false false []
              swapPairRawDecl.body).run 5 with
           | (c1, n1) =>
             (insertResetReusePassM (modCollectCtors swapPairRawMod) false true
               (codeCollectResets c1) c1).run n1).1 } ] = swapPairInsertedMod
  rw [hr1]; rfl

def swapPairConcreteMutMod : LcModule :=
  extractOkMod (compilePerceusExpandRC swapPairInsertedMod true)

theorem swapPairMutMod_eq : swapPairMutMod = swapPairConcreteMutMod := by
  unfold swapPairMutMod swapPairConcreteMutMod compilePerceusMut compilePerceusExpandRC fbipMod
  rw [swapPairRawMod_insert_eq]

theorem swapPairRawMod_resetLayoutOk :
    ModuleResetLayoutOk swapPairPEnv (insertResetReuseMod swapPairRawMod) := by
  rw [swapPairRawMod_insert_eq]
  refine ⟨by decide, by decide, ?_⟩
  intro d hd as Q X _ ⟨_, v1, v2, has, hq⟩
  subst has
  rcases List.mem_singleton.mp hd with rfl
  change PWpResetOk (modArityOf swapPairInsertedMod) swapPairPEnv PJEnv.empty
    (PValEnv.empty.set 1 (.ctor 0 [v1, v2] [])) Q X swapPairInsertedDecl.body
  dsimp only [swapPairInsertedDecl]
  rw [PWpResetOk.eq_4]
  have ht : ((PValEnv.empty.set 1 (.ctor 0 [v1, v2] [])) 1).bind PVal.tag? = some 0 := rfl
  rw [ht]; dsimp only
  rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
  have hp0 : ((PValEnv.empty.set 1 (.ctor 0 [v1, v2] [])) 1).bind (·.getObj? 0) = some v1 := rfl
  rw [hp0]; dsimp only
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
  have hp1 : (((PValEnv.empty.set 1 (.ctor 0 [v1, v2] [])).set 2 v1) 1).bind (·.getObj? 1) =
      some v2 := rfl
  rw [hp1]; dsimp only
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
  refine ⟨0, [v1, v2], by simp [PValEnv.set], rfl, ?_⟩
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro origTag origFields h5
    simp only [PValEnv.set, ↓reduceIte, Option.some.injEq, PVal.ctor.injEq] at h5
    rcases h5 with ⟨rfl, rfl, _⟩
    exact ⟨rfl, Or.inr rfl⟩
  · have h5 : ((((PValEnv.empty.set 1 (.ctor 0 [v1, v2] [])).set 2 v1).set 3 v2).set 5
        (.ctor 0 [v1, v2] [])) 5 = some (.ctor 0 [v1, v2] []) := by simp [PValEnv.set]
    have hev : ((((PValEnv.empty.set 1 (.ctor 0 [v1, v2] [])).set 2 v1).set 3 v2).set 5
        (.ctor 0 [v1, v2] [])).evalArgs [.var 3, .var 2] = some [v2, v1] := by
      simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
    have hmk : PVal.mkCtor .object ctorPair [v2, v1] = some (.ctor 0 [v2, v1] []) := rfl
    rw [h5, hev]; dsimp only; rw [hmk]; dsimp only
    rw [PWpResetOk.eq_5]
    simpa [PValEnv.evalArg, PValEnv.set] using hq

/-- End-to-end `compilePerceusMut` + `lowerModule` → `ModuleOk` via `objsWfSafe`. -/
theorem swapPairMutMod_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv swapPairMutMod (hOfP swapPairMutMod swapPairPEnv)))
      (linkLcnfWithRtC0 swapPairTfs) := by
  have hok : compilePerceusMut swapPairRawMod true = .ok swapPairConcreteMutMod := by
    unfold compilePerceusMut fbipMod; rw [swapPairRawMod_insert_eq]; rfl
  have hTfs : swapPairTfs = extractOkTfs (lowerModule swapPairConcreteMutMod) := by
    unfold swapPairTfs; rw [swapPairMutMod_eq]
  rw [swapPairMutMod_eq, hTfs]
  have hlow : lowerModule swapPairConcreteMutMod =
      .ok (extractOkTfs (lowerModule swapPairConcreteMutMod)) := rfl
  have hnoLoop : ∀ d ∈ swapPairConcreteMutMod.decls,
      hasSelfTail d.name d.params.length d.body = false := by decide
  exact compilePerceusMut_lower_moduleOk hok swapPairRawMod_resetLayoutOk
    (by decide) (by decide) hlow (by decide) hnoLoop swapPairRawMod_pModuleOk

/-- Companion `isOsetOnlyMut` lowering theorem on `swapPairMutMod`. -/
theorem swapPairMutMod_moduleOk_osetOnly :
    ModuleOk (linkRtC0Env (liftEnv swapPairMutMod (hOfP swapPairMutMod swapPairPEnv)))
      (linkLcnfWithRtC0 swapPairTfs) := by
  have hok : compilePerceusMut swapPairRawMod true = .ok swapPairConcreteMutMod := by
    unfold compilePerceusMut fbipMod; rw [swapPairRawMod_insert_eq]; rfl
  have hTfs : swapPairTfs = extractOkTfs (lowerModule swapPairConcreteMutMod) := by
    unfold swapPairTfs; rw [swapPairMutMod_eq]
  rw [swapPairMutMod_eq, hTfs]
  have hlow : lowerModule swapPairConcreteMutMod =
      .ok (extractOkTfs (lowerModule swapPairConcreteMutMod)) := rfl
  have hnoLoop : ∀ d ∈ swapPairConcreteMutMod.decls,
      hasSelfTail d.name d.params.length d.body = false := by decide
  exact compilePerceusMut_lower_moduleOk_osetOnly hok swapPairRawMod_resetLayoutOk
    (by decide) (by decide) hlow (by decide) hnoLoop swapPairRawMod_pModuleOk

/-- Concrete non-vacuous Tier-H `HWpMut` execution of `swapPairMutMod` on an explicit 1-cell
`Pair(13, 29)` heap state at `rc = 1` (proving in-place `.oset` overwrite at `testPairAddr`). -/
def mkPairObj (addr : BitVec 64) (rc : BitVec 32) (a b : Nat) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 24
    other := 2
    tag := 0
    fields := [tagSmallNat a, tagSmallNat b]
    scalarData := [] }

def testRt : BitVec 64 := 0x10000#64
def testPairAddr : BitVec 64 := 0x20000#64

def mkPairHState (rc : BitVec 32) : HState :=
  { st := initRtC0State testRt 8 256 (by decide) (by decide)
    objs := [mkPairObj testPairAddr rc 13 29]
    scr := 0x10000#64 + 64
    scrLimbs := List.replicate 32 0#64 }

def swapPairMutDecl : LcDecl :=
  swapPairMutMod.decls.headD swapPairRawDecl

theorem swapPairMutDecl_nonvac_hwpMut_excl :
    HWpMut (hOfP swapPairMutMod swapPairPEnv) testRt swapPairMutDecl.retTy HJEnv.empty
      (HValEnv.empty.bindAll swapPairMutDecl.params [Word.i64 testPairAddr])
      (fun rw σ' =>
        ∃ o ∈ σ'.objs, rw = Word.i64 o.addr ∧ o.addr = testPairAddr ∧
          o.fields = [tagSmallNat 29, tagSmallNat 13])
      (fun _ _ => False) swapPairMutDecl.body (mkPairHState 1#32) := by
  have hdDeclEq : swapPairMutDecl = swapPairConcreteMutMod.decls.headD swapPairRawDecl := by
    unfold swapPairMutDecl; rw [swapPairMutMod_eq]
  have hdEq : swapPairMutDecl.body =
      .cases 1
        [ (.ctor 0 "Pair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ 8 .uint8 (.isShared 1)
                  (.cases 8
                    [ (.ctor 0 "Bool.false",
                        .oset 1 0 .erased
                          (.oset 1 1 .erased
                            (.inc 3 1 true
                              (.oset 1 0 (.var 3)
                                (.inc 2 1 true
                                  (.oset 1 1 (.var 2)
                                    (.ret (.var 1))))))))
                    , (.ctor 1 "Bool.true",
                        .inc 2 1 true
                          (.inc 3 1 true
                            (.dec 1 1 false
                              (.let_ 11 .object (.ctor ctorPair [.var 3, .var 2])
                                (.ret (.var 11)))))) ])))) ] := by
    rw [hdDeclEq]; rfl
  have hdParams : swapPairMutDecl.params = [{ id := 1, ty := .object, borrow := false }] := by
    rw [hdDeclEq]; rfl
  have hdRet : swapPairMutDecl.retTy = .object := by
    rw [hdDeclEq]; rfl
  rw [hdEq, hdParams, hdRet]
  have hoWf : (mkPairObj testPairAddr 1#32 13 29).Wf := by
    unfold LcnfObj.Wf LcnfObj.totalBytes mkPairObj closureTag arrayTag sarrayTag stringTag mpzTag
      rtMinObjBytes rtMaxObjBytes
    decide
  rw [HWpMut]
  refine ⟨0, ?_, ?_⟩
  · exact ⟨rfl, rfl, mkPairObj testPairAddr 1#32 13 29, List.mem_singleton.mpr rfl, rfl, hoWf, rfl⟩
  · dsimp only [HWpMutCtorAlts]
    rw [ite_eq_left rfl]
    rw [HWpMut]
    dsimp only [HVal.wp]
    refine ⟨mkPairObj testPairAddr 1#32 13 29, List.mem_singleton.mpr rfl, rfl, by decide,
      by decide, ?_⟩
    rw [HWpMut]
    dsimp only [HVal.wp]
    refine ⟨mkPairObj testPairAddr 1#32 13 29, List.mem_singleton.mpr rfl, rfl, by decide,
      by decide, ?_⟩
    rw [HWpMut]
    dsimp only [HVal.wp]
    refine ⟨mkPairObj testPairAddr 1#32 13 29, List.mem_singleton.mpr rfl, rfl, ?_⟩
    have hnotSh : ¬((1#32 : BitVec 32) ≠ 1#32) := by decide
    have hrcEq : (mkPairObj testPairAddr 1#32 13 29).rc = 1#32 := rfl
    have hf0 : (mkPairObj testPairAddr 1#32 13 29).fields[0]'(by decide) = tagSmallNat 13 := rfl
    have hf1 : (mkPairObj testPairAddr 1#32 13 29).fields[1]'(by decide) = tagSmallNat 29 := rfl
    rw [hrcEq, ite_eq_right hnotSh, hf0, hf1]
    rw [HWpMut]
    refine ⟨0, ⟨rfl, rfl⟩, ?_⟩
    dsimp only [HWpMutCtorAlts]
    rw [ite_eq_left rfl]
    rw [HWpMut]
    refine ⟨0, by decide, rfl, by decide, by decide, ?_⟩
    rw [HWpMut]
    refine ⟨0, by decide, rfl, by decide, by decide, ?_⟩
    rw [HWpMut]
    have htag29 : (tagSmallNat 29 &&& 1#64) ≠ 0#64 := by decide
    have htag13 : (tagSmallNat 13 &&& 1#64) ≠ 0#64 := by decide
    have hget3 : (((HValEnv.empty.bindAll [{ id := 1, ty := .object, borrow := false }]
        [Word.i64 testPairAddr]).set 2 .tobject (Word.i64 (tagSmallNat 13))
        |>.set 3 .tobject (Word.i64 (tagSmallNat 29))
        |>.set 8 .uint8 (Word.i8 0#8)).getTypedBV64? 3) = some (.tobject, tagSmallNat 29) := rfl
    rw [hget3]
    dsimp only
    rw [ite_eq_left htag29]
    refine ⟨rfl, rfl, ?_⟩
    rw [HWpMut]
    refine ⟨0, by decide, rfl, by decide, by decide, ?_⟩
    rw [HWpMut]
    have hget2 : (((HValEnv.empty.bindAll [{ id := 1, ty := .object, borrow := false }]
        [Word.i64 testPairAddr]).set 2 .tobject (Word.i64 (tagSmallNat 13))
        |>.set 3 .tobject (Word.i64 (tagSmallNat 29))
        |>.set 8 .uint8 (Word.i8 0#8)).getTypedBV64? 2) = some (.tobject, tagSmallNat 13) := rfl
    rw [hget2]
    dsimp only
    rw [ite_eq_left htag13]
    refine ⟨rfl, rfl, ?_⟩
    rw [HWpMut]
    refine ⟨0, by decide, rfl, by decide, by decide, ?_⟩
    rw [HWpMut]
    exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩

/-! ## 4. Cross-Tag Reuse & Dead-Reset Reclamation (`.setTag` + `.oset` + `.del` → `ModuleOk`) -/

def mkLeftRawDecl : LcDecl :=
  { name := "mkLeft"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false }]
    retTy := .object
    body := .let_ 3 .object (.ctor ctorLeft [.var 1, .var 2]) (.ret (.var 3)) }

def flipTagRawDecl : LcDecl :=
  { name := "flipTag"
    params := [{ id := 1, ty := .object, borrow := false }]
    retTy := .object
    body :=
      .cases 1
        [ (.ctor 0 "LeftPair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ 4 .object (.ctor ctorRight [.var 3, .var 2])
                  (.ret (.var 4))))) ] }

def dropCellRawDecl : LcDecl :=
  { name := "dropCell"
    params := [{ id := 1, ty := .object, borrow := false }]
    retTy := .uint64
    body :=
      .cases 1
        [ (.ctor 0 "LeftPair",
            .let_ 2 .object (.reset 2 1)
              (.let_ 3 .uint64 (.lit (.scalar 42))
                (.ret (.var 3)))) ] }

def flipAndDropRawMod : LcModule :=
  mkMod "FlipAndDropRaw" [mkLeftRawDecl, flipTagRawDecl, dropCellRawDecl]
def flipAndDropMutMod : LcModule := extractOkMod (compilePerceusMut flipAndDropRawMod true)
def flipAndDropTfs : List Frontend.C0.TFlatFn := extractOkTfs (lowerModule flipAndDropMutMod)

#guard (compilePerceusMut flipAndDropRawMod true).isOk
#guard flipAndDropMutMod.decls.any (fun d => codeHasSetTag d.body)
#guard flipAndDropMutMod.decls.any (fun d => codeHasOset d.body)
#guard flipAndDropMutMod.decls.any (fun d => codeHasDel d.body)
#guard flipAndDropMutMod.inFirstOrderMutFragment == true
#guard flipAndDropMutMod.objsWfSafe == true
#guard (lowerModule flipAndDropMutMod).isOk
#guard (linkLcnfWithRtC0 flipAndDropTfs).checkAcyclic == true
#guard PEval 20 flipAndDropMutMod "flipTag" [.ctor 0 [.nat 11, .nat 22] []] false ==
  some (.ret (.ctor 1 [.nat 22, .nat 11] []))
#guard PEval 20 flipAndDropMutMod "flipTag" [.ctor 0 [.nat 11, .nat 22] []] true ==
  some (.ret (.ctor 1 [.nat 22, .nat 11] []))
#guard PEval 20 flipAndDropMutMod "dropCell" [.ctor 0 [.nat 11, .nat 22] []] false ==
  some (.ret (.bits 64 42))
#guard PEval 20 flipAndDropMutMod "dropCell" [.ctor 0 [.nat 11, .nat 22] []] true ==
  some (.ret (.bits 64 42))

def flipAndDropPEnv : PEnv :=
  fun fn as Q _ =>
    (fn = "mkLeft" ∧ ∃ a b, as = [a, b] ∧ Q (.ctor 0 [a, b] [])) ∨
    (fn = "flipTag" ∧ ∃ a b, as = [.ctor 0 [a, b] []] ∧ Q (.ctor 1 [b, a] [])) ∨
    (fn = "dropCell" ∧ ∃ a b, as = [.ctor 0 [a, b] []] ∧ Q (.bits 64 42))

theorem flipAndDropRawMod_pModuleOk : PModuleOk flipAndDropPEnv flipAndDropRawMod := by
  intro d hd as Q X _ hspec
  simp only [flipAndDropRawMod, mkMod, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rcases hspec with ⟨_, a, b, has, hq⟩ | ⟨hfn, _⟩ | ⟨hfn, _⟩
    · subst has
      dsimp only [mkLeftRawDecl, PWp, PVal.wp]
      simp only [PValEnv.bindAll, PValEnv.set, PValEnv.evalArgs, PValEnv.evalArg,
        PVal.mkCtor, ctorLeft, LcCtor.isScalar, LcTy.isScalar, ↓reduceIte]
      exact hq
    · exact absurd hfn (by decide)
    · exact absurd hfn (by decide)
  · rcases hspec with ⟨hfn, _⟩ | ⟨_, a, b, has, hq⟩ | ⟨hfn, _⟩
    · exact absurd hfn (by decide)
    · subst has
      dsimp only [flipTagRawDecl, PWp, PVal.wp, PWpCtorAlts, PWpDfltAlts]
      simp only [PValEnv.bindAll, PValEnv.set, PVal.getObj?,
        PValEnv.evalArgs, PValEnv.evalArg, PVal.mkCtor, ctorRight, LcCtor.isScalar, LcTy.isScalar,
        ↓reduceIte]
      exact hq
    · exact absurd hfn (by decide)
  · rcases hspec with ⟨hfn, _⟩ | ⟨hfn, _⟩ | ⟨_, a, b, has, hq⟩
    · exact absurd hfn (by decide)
    · exact absurd hfn (by decide)
    · subst has
      dsimp only [dropCellRawDecl, PWp, PVal.wp, PWpCtorAlts, PWpDfltAlts]
      simp only [PValEnv.bindAll, PValEnv.set, PValEnv.evalArg, LcTy.width, ↓reduceIte]
      exact hq

def flipTagInsertedDecl (tok : Nat) : LcDecl :=
  { flipTagRawDecl with
    body :=
      .cases 1
        [ (.ctor 0 "LeftPair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ tok .tobject (.reset 2 1)
                  (.let_ 4 .object (.reuse tok ctorRight true [.var 3, .var 2])
                    (.ret (.var 4)))))) ] }

def flipAndDropInsertedMod (tok : Nat) : LcModule :=
  mkMod "FlipAndDropRaw" [mkLeftRawDecl, flipTagInsertedDecl tok, dropCellRawDecl]

theorem flipAndDropRawMod_insert_cases :
    insertResetReuseMod flipAndDropRawMod = flipAndDropInsertedMod 5 ∨
      insertResetReuseMod flipAndDropRawMod = flipAndDropInsertedMod 6 := by
  cases hmr : mayReuse false ctorLeft ctorRight with
  | true =>
    left
    have hsub : substReuse false 5 ctorLeft false
        (.let_ 4 .object (.ctor ctorRight [.var 3, .var 2]) (.ret (.var 4))) =
        (.let_ 4 .object (.reuse 5 ctorRight true [.var 3, .var 2]) (.ret (.var 4)), true) := by
      unfold substReuse; rw [hmr]; rfl
    have hr1 : (insertResetReusePassM (modCollectCtors flipAndDropRawMod) false false []
        flipTagRawDecl.body).run 5 = ((flipTagInsertedDecl 5).body, 6) := by
      dsimp only [flipTagRawDecl]
      rw [insertPass1_cases1_eq (modCollectCtors flipAndDropRawMod) "LeftPair" ctorLeft 2 3 5 _
        rfl rfl rfl rfl rfl rfl, hsub]
      rfl
    change mkMod "FlipAndDropRaw"
      [ mkLeftRawDecl
      , { flipTagRawDecl with
          body :=
            (match (insertResetReusePassM (modCollectCtors flipAndDropRawMod) false false []
                flipTagRawDecl.body).run 5 with
             | (c1, n1) =>
               (insertResetReusePassM (modCollectCtors flipAndDropRawMod) false true
                 (codeCollectResets c1) c1).run n1).1 }
      , dropCellRawDecl ] = flipAndDropInsertedMod 5
    rw [hr1]; rfl
  | false =>
    right
    have hsub : substReuse false 5 ctorLeft false
        (.let_ 4 .object (.ctor ctorRight [.var 3, .var 2]) (.ret (.var 4))) =
        (.let_ 4 .object (.ctor ctorRight [.var 3, .var 2]) (.ret (.var 4)), false) := by
      unfold substReuse; rw [hmr]; rfl
    have hr1 : (insertResetReusePassM (modCollectCtors flipAndDropRawMod) false false []
        flipTagRawDecl.body).run 5 = (flipTagRawDecl.body, 6) := by
      dsimp only [flipTagRawDecl]
      rw [insertPass1_cases1_eq (modCollectCtors flipAndDropRawMod) "LeftPair" ctorLeft 2 3 5 _
        rfl rfl rfl rfl rfl rfl, hsub]
      rfl
    change mkMod "FlipAndDropRaw"
      [ mkLeftRawDecl
      , { flipTagRawDecl with
          body :=
            (match (insertResetReusePassM (modCollectCtors flipAndDropRawMod) false false []
                flipTagRawDecl.body).run 5 with
             | (c1, n1) =>
               (insertResetReusePassM (modCollectCtors flipAndDropRawMod) false true
                 (codeCollectResets c1) c1).run n1).1 }
      , dropCellRawDecl ] = flipAndDropInsertedMod 6
    rw [hr1]; rfl

private theorem flipAndDropInsertedMod_resetLayoutOk (tok : Nat) (htok : tok = 5 ∨ tok = 6) :
    ModuleResetLayoutOk flipAndDropPEnv (flipAndDropInsertedMod tok) := by
  have horph : ∀ d ∈ (flipAndDropInsertedMod tok).decls, NoOrphanReuse [] d.body = true := by
    rcases htok with rfl | rfl <;> decide
  have hwf : ∀ d ∈ (flipAndDropInsertedMod tok).decls, ExpandPureWf d.body = true := by
    rcases htok with rfl | rfl <;> decide
  refine ⟨horph, hwf, ?_⟩
  intro d hd as Q X _ hspec
  simp only [flipAndDropInsertedMod, mkMod, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rcases hspec with ⟨_, a, b, has, hq⟩ | ⟨hfn, _⟩ | ⟨hfn, _⟩
    · subst has
      change PWpResetOk _ flipAndDropPEnv PJEnv.empty
        ((PValEnv.empty.set 1 a).set 2 b) Q X mkLeftRawDecl.body
      dsimp only [mkLeftRawDecl]
      rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
      have hev12 : ((PValEnv.empty.set 1 a).set 2 b).evalArgs [.var 1, .var 2] = some [a, b] := by
        simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
      have hmkL : PVal.mkCtor .object ctorLeft [a, b] = some (.ctor 0 [a, b] []) := rfl
      rw [hev12]; dsimp only; rw [hmkL]; dsimp only
      rw [PWpResetOk.eq_5]
      simpa [PValEnv.evalArg, PValEnv.set] using hq
    · exact absurd hfn (by decide)
    · exact absurd hfn (by decide)
  · rcases hspec with ⟨hfn, _⟩ | ⟨_, a, b, has, hq⟩ | ⟨hfn, _⟩
    · dsimp only [flipTagInsertedDecl] at hfn; exact absurd hfn (by decide)
    · subst has
      rcases htok with rfl | rfl
      · change PWpResetOk _ flipAndDropPEnv PJEnv.empty
          (PValEnv.empty.set 1 (.ctor 0 [a, b] [])) Q X (flipTagInsertedDecl 5).body
        dsimp only [flipTagInsertedDecl]
        rw [PWpResetOk.eq_4]
        have ht : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind PVal.tag? = some 0 := rfl
        rw [ht]; dsimp only
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hp0 : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind (·.getObj? 0) = some a := rfl
        rw [hp0]; dsimp only
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hp1 : (((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a) 1).bind (·.getObj? 1) =
            some b := rfl
        rw [hp1]; dsimp only
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
        refine ⟨0, [a, b], by simp [PValEnv.set], rfl, ?_⟩
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · intro origTag origFields h5
          simp only [PValEnv.set, ↓reduceIte, Option.some.injEq, PVal.ctor.injEq] at h5
          rcases h5 with ⟨rfl, rfl, _⟩
          exact ⟨rfl, Or.inl rfl⟩
        · have h5 : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 5
              (.ctor 0 [a, b] [])) 5 = some (.ctor 0 [a, b] []) := by simp [PValEnv.set]
          have hev : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 5
              (.ctor 0 [a, b] [])).evalArgs [.var 3, .var 2] = some [b, a] := by
            simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
          have hmk : PVal.mkCtor .object ctorRight [b, a] = some (.ctor 1 [b, a] []) := rfl
          rw [h5, hev]; dsimp only; rw [hmk]; dsimp only
          rw [PWpResetOk.eq_5]
          simpa [PValEnv.evalArg, PValEnv.set] using hq
      · change PWpResetOk _ flipAndDropPEnv PJEnv.empty
          (PValEnv.empty.set 1 (.ctor 0 [a, b] [])) Q X (flipTagInsertedDecl 6).body
        dsimp only [flipTagInsertedDecl]
        rw [PWpResetOk.eq_4]
        have ht : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind PVal.tag? = some 0 := rfl
        rw [ht]; dsimp only
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hp0 : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind (·.getObj? 0) = some a := rfl
        rw [hp0]; dsimp only
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hp1 : (((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a) 1).bind (·.getObj? 1) =
            some b := rfl
        rw [hp1]; dsimp only
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
        refine ⟨0, [a, b], by simp [PValEnv.set], rfl, ?_⟩
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · intro origTag origFields h6
          simp only [PValEnv.set, ↓reduceIte, Option.some.injEq, PVal.ctor.injEq] at h6
          rcases h6 with ⟨rfl, rfl, _⟩
          exact ⟨rfl, Or.inl rfl⟩
        · have h6 : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 6
              (.ctor 0 [a, b] [])) 6 = some (.ctor 0 [a, b] []) := by simp [PValEnv.set]
          have hev : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 6
              (.ctor 0 [a, b] [])).evalArgs [.var 3, .var 2] = some [b, a] := by
            simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
          have hmk : PVal.mkCtor .object ctorRight [b, a] = some (.ctor 1 [b, a] []) := rfl
          rw [h6, hev]; dsimp only; rw [hmk]; dsimp only
          rw [PWpResetOk.eq_5]
          simpa [PValEnv.evalArg, PValEnv.set] using hq
    · dsimp only [flipTagInsertedDecl] at hfn; exact absurd hfn (by decide)
  · rcases hspec with ⟨hfn, _⟩ | ⟨hfn, _⟩ | ⟨_, a, b, has, hq⟩
    · exact absurd hfn (by decide)
    · exact absurd hfn (by decide)
    · subst has
      change PWpResetOk _ flipAndDropPEnv PJEnv.empty
        (PValEnv.empty.set 1 (.ctor 0 [a, b] [])) Q X dropCellRawDecl.body
      dsimp only [dropCellRawDecl]
      rw [PWpResetOk.eq_4]
      have ht : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind PVal.tag? = some 0 := rfl
      rw [ht]; dsimp only
      rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
      rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
      refine ⟨0, [a, b], by simp [PValEnv.set], rfl, ?_⟩
      rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp, LcTy.width]
      rw [PWpResetOk.eq_5]
      simpa [PValEnv.evalArg, PValEnv.set] using hq

theorem flipAndDropRawMod_resetLayoutOk :
    ModuleResetLayoutOk flipAndDropPEnv (insertResetReuseMod flipAndDropRawMod) := by
  rcases flipAndDropRawMod_insert_cases with h5 | h6
  · rw [h5]; exact flipAndDropInsertedMod_resetLayoutOk 5 (Or.inl rfl)
  · rw [h6]; exact flipAndDropInsertedMod_resetLayoutOk 6 (Or.inr rfl)

def flipAndDropConc5 : LcModule :=
  extractOkMod (compilePerceusExpandRC (flipAndDropInsertedMod 5) true)
def flipAndDropTfs5 : List Frontend.C0.TFlatFn :=
  extractOkTfs (lowerModule flipAndDropConc5)

def flipAndDropConc6 : LcModule :=
  extractOkMod (compilePerceusExpandRC (flipAndDropInsertedMod 6) true)
def flipAndDropTfs6 : List Frontend.C0.TFlatFn :=
  extractOkTfs (lowerModule flipAndDropConc6)

/-- End-to-end `compilePerceusMut` + `lowerModule` → `ModuleOk` covering `.isShared`, `.setTag`,
`.oset`, and `.del`. -/
theorem flipAndDropMutMod_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv flipAndDropMutMod (hOfP flipAndDropMutMod flipAndDropPEnv)))
      (linkLcnfWithRtC0 flipAndDropTfs) := by
  rcases flipAndDropRawMod_insert_cases with hIns | hIns
  · have hmEq : flipAndDropMutMod = flipAndDropConc5 := by
      unfold flipAndDropMutMod flipAndDropConc5 compilePerceusMut compilePerceusExpandRC fbipMod
      rw [hIns]
    have htEq : flipAndDropTfs = flipAndDropTfs5 := by
      unfold flipAndDropTfs flipAndDropTfs5; rw [hmEq]
    have hok : compilePerceusMut flipAndDropRawMod true = .ok flipAndDropConc5 := by
      unfold compilePerceusMut fbipMod; rw [hIns]; rfl
    rw [hmEq, htEq]
    have hlow : lowerModule flipAndDropConc5 = .ok flipAndDropTfs5 := rfl
    have hnoLoop : ∀ d ∈ flipAndDropConc5.decls,
        hasSelfTail d.name d.params.length d.body = false := by decide
    exact compilePerceusMut_lower_moduleOk hok flipAndDropRawMod_resetLayoutOk
      (by decide) (by decide) hlow (by decide) hnoLoop flipAndDropRawMod_pModuleOk
  · have hmEq : flipAndDropMutMod = flipAndDropConc6 := by
      unfold flipAndDropMutMod flipAndDropConc6 compilePerceusMut compilePerceusExpandRC fbipMod
      rw [hIns]
    have htEq : flipAndDropTfs = flipAndDropTfs6 := by
      unfold flipAndDropTfs flipAndDropTfs6; rw [hmEq]
    have hok : compilePerceusMut flipAndDropRawMod true = .ok flipAndDropConc6 := by
      unfold compilePerceusMut fbipMod; rw [hIns]; rfl
    rw [hmEq, htEq]
    have hlow : lowerModule flipAndDropConc6 = .ok flipAndDropTfs6 := rfl
    have hnoLoop : ∀ d ∈ flipAndDropConc6.decls,
        hasSelfTail d.name d.params.length d.body = false := by decide
    exact compilePerceusMut_lower_moduleOk hok flipAndDropRawMod_resetLayoutOk
      (by decide) (by decide) hlow (by decide) hnoLoop flipAndDropRawMod_pModuleOk

/-! ## 5. Scalar Field In-Place Mutation (`.uset` & `.sset` + Borrow Inference → `ModuleOk`) -/

def mkScalarRecRawDecl : LcDecl :=
  { name := "mkScalarRec"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .usize, borrow := false },
               { id := 3, ty := .uint32, borrow := false }]
    retTy := .object
    body :=
      .let_ 4 .object (.ctor ctorScalarRec [.var 1])
        (.uset 4 1 2
          (.sset 4 2 0 3 .uint32
            (.ret (.var 4)))) }

def bumpScalarRecRawDecl : LcDecl :=
  { name := "bumpScalarRec"
    params := [{ id := 1, ty := .object, borrow := false },
               { id := 2, ty := .usize, borrow := false },
               { id := 3, ty := .uint32, borrow := false }]
    retTy := .object
    body :=
      .let_ 4 .tobject (.oproj 0 1)
        (.let_ 5 .usize (.uproj 1 1)
          (.let_ 6 .uint32 (.sproj 2 0 1)
            (.let_ 7 .usize (.fap "USize.add" [.var 5, .var 2])
              (.let_ 8 .uint32 (.fap "UInt32.add" [.var 6, .var 3])
                (.let_ 9 .object (.fap "mkScalarRec" [.var 4, .var 7, .var 8])
                  (.ret (.var 9))))))) }

def scalarMutRawMod : LcModule :=
  mkMod "ScalarMutRaw" [mkScalarRecRawDecl, bumpScalarRecRawDecl]
def scalarMutMod : LcModule := extractOkMod (insertRC scalarMutRawMod true)
def scalarMutTfs : List Frontend.C0.TFlatFn := extractOkTfs (lowerModule scalarMutMod)

#guard (insertRC scalarMutRawMod true).isOk
#guard (scalarMutMod.decls[0]?.bind (fun d => d.params.head?.map (·.borrow))) == some false
#guard (scalarMutMod.decls[1]?.bind (fun d => d.params.head?.map (·.borrow))) == some true
#guard scalarMutMod.inFirstOrderMutFragment == true
#guard scalarMutMod.objsWfSafe == true
#guard (lowerModule scalarMutMod).isOk
#guard (linkLcnfWithRtC0 scalarMutTfs).checkAcyclic == true
#guard PEval 20 scalarMutMod "bumpScalarRec"
    [.ctor 0 [.nat 5] (writeNatLE 100 8 ++ writeNatLE 7 4),
     .bits 64 25, .bits 32 35] false ==
  some (.ret (.ctor 0 [.nat 5] (writeNatLE 125 8 ++ writeNatLE 42 4)))

theorem scalarMutMod_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv scalarMutMod
      (hOfP scalarMutMod (PEvalInf scalarMutRawMod false))))
      (linkLcnfWithRtC0 scalarMutTfs) := by
  have hok : insertRC scalarMutRawMod true = .ok scalarMutMod := rfl
  have hlow : lowerModule scalarMutMod = .ok scalarMutTfs := rfl
  have hpure : PModuleOk (PEvalInf scalarMutRawMod false) scalarMutRawMod :=
    PModuleOk_PEvalInf (by decide) (by
      intro d hd
      simp only [scalarMutRawMod, mkMod, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl) false
  have hnoLoop : ∀ d ∈ scalarMutMod.decls,
      hasSelfTail d.name d.params.length d.body = false := by
    decide
  exact insertRC_lower_moduleOk hok (by decide) (by decide) hlow (by decide) hnoLoop hpure

/-! ## 6. Self-Tail Loop Lowering (`sumU32ListAcc`: `insertRC_lower_moduleOk_idx`) -/

def mkNilU32RawDecl : LcDecl :=
  { name := "mkNilU32"
    params := [{ id := 1, ty := .uint8, borrow := false }]
    retTy := .tobject
    body := .let_ 2 .tobject (.ctor ctorNil []) (.ret (.var 2)) }

def mkConsU32RawDecl : LcDecl :=
  { name := "mkConsU32"
    params := [{ id := 1, ty := .uint32, borrow := false },
               { id := 2, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 3 .tobject (.ctor ctorConsU32 [.var 2])
        (.sset 3 1 0 1 .uint32 (.ret (.var 3))) }

def sumU32ListRawDecl : LcDecl :=
  { name := "sumU32ListAcc"
    params := [{ id := 1, ty := .tobject, borrow := true },
               { id := 2, ty := .uint32, borrow := false }]
    retTy := .uint32
    body :=
      .cases 1
        [ (.ctor 0 "Nil", .ret (.var 2))
        , (.ctor 1 "ConsU32",
            .let_ 3 .tobject (.oproj 0 1)
              (.let_ 4 .uint32 (.sproj 1 0 1)
                (.let_ 5 .uint32 (.fap "UInt32.add" [.var 2, .var 4])
                  (.let_ 6 .uint32 (.fap "sumU32ListAcc" [.var 3, .var 5])
                    (.ret (.var 6)))))) ] }

def sumU32ListRawMod : LcModule :=
  mkMod "SumU32ListRaw" [mkNilU32RawDecl, mkConsU32RawDecl, sumU32ListRawDecl]
def sumU32ListMod : LcModule := extractOkMod (insertRC sumU32ListRawMod true)
def sumU32ListTfs : List Frontend.C0.TFlatFn := extractOkTfs (lowerModule sumU32ListMod)

#guard (insertRC sumU32ListRawMod true).isOk
#guard sumU32ListMod.decls.any (fun d => hasSelfTail d.name d.params.length d.body)
#guard sumU32ListMod.inFirstOrderMutFragment == true
#guard sumU32ListMod.objsWfSafe == true
#guard (lowerModule sumU32ListMod).isOk
#guard (linkLcnfWithRtC0 sumU32ListTfs).checkAcyclic == true
#guard PEval 30 sumU32ListMod "sumU32ListAcc"
    [.ctor 1 [.ctor 1 [.ctor 0 [] []] (writeNatLE 25 4)] (writeNatLE 17 4),
     .bits 32 0] false ==
  some (.ret (.bits 32 42))

def fuelPEnv (m : LcModule) : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn as Q X =>
    fuelPEnv m k fn as Q X ∨
    ∃ d ∈ m.decls, d.name = fn ∧ as.length = d.params.length ∧
      PWp (modArityOf m) (fuelPEnv m k) PJEnv.empty
        (PValEnv.empty.bindAll d.params as) Q X d.body

theorem fuelPEnv_le (m : LcModule) (k : Nat) :
    (fuelPEnv m k).le (fuelPEnv m (k + 1)) :=
  fun _ _ _ _ h => Or.inl h

theorem fuelPEnv_pModuleOkIdx (m : LcModule) (hmwf : perceusModWf m = true) :
    PModuleOkIdx (fuelPEnv m) m := by
  refine ⟨fuelPEnv_le m, fun k d hd as Q X hlen hΔ => ?_⟩
  obtain ⟨hnd, _⟩ := perceusModWf_facts hmwf
  induction k generalizing d as Q X with
  | zero => exact False.elim hΔ
  | succ k ih =>
    rcases hΔ with hprev | ⟨d', hd', hnm, _, hwp⟩
    · have hp := ih d hd as Q X hlen hprev
      refine PWp_env_mono (fun _ _ _ _ h => ?_) hp
      cases k with
      | zero => exact False.elim h
      | succ _ => exact Or.inl h
    · obtain rfl := mod_decl_unique hnd hd hd' hnm
      exact hwp

/-- Self-tail loop `sumU32ListMod` compiled through `insertRC` + `lowerModule` satisfies
whole-module `ModuleOk` at every step index `k` via `insertRC_lower_moduleOk_idx`. -/
theorem sumU32ListMod_moduleOk_idx (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv sumU32ListMod
      (hOfPIdx sumU32ListMod (fuelPEnv sumU32ListMod) k)))
      (linkLcnfWithRtC0 sumU32ListTfs) := by
  have hok : insertRC sumU32ListRawMod true = .ok sumU32ListMod := rfl
  have hlow : lowerModule sumU32ListMod = .ok sumU32ListTfs := rfl
  have hpIdxMod : PModuleOkIdx (fuelPEnv sumU32ListMod) sumU32ListMod :=
    fuelPEnv_pModuleOkIdx sumU32ListMod (by decide)
  have hpIdxRaw : PModuleOkIdx (fuelPEnv sumU32ListMod) sumU32ListRawMod :=
    (insertRC_pmoduleOkIdx_iff hok).mp hpIdxMod
  exact insertRC_lower_moduleOk_idx hok (by decide) (by decide) hlow (by decide) hpIdxRaw k

/-! ## 7. Recursive FBIP List-of-Pairs Reuse (`mapSwapList`: `compilePerceusMut_lower_semScc`) -/

def mkNilPairRawDecl : LcDecl :=
  { name := "mkNilPair"
    params := [{ id := 1, ty := .uint8, borrow := false }]
    retTy := .tobject
    body := .let_ 2 .tobject (.ctor ctorNil []) (.ret (.var 2)) }

def swapPairTObjRawDecl : LcDecl :=
  { name := "swapPairT"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .cases 1
        [ (.ctor 0 "Pair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ 4 .tobject (.ctor ctorPair [.var 3, .var 2])
                  (.ret (.var 4))))) ] }

def mapSwapListRawDecl : LcDecl :=
  { name := "mapSwapList"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .cases 1
        [ (.ctor 0 "Nil",
            .let_ 2 .tobject (.ctor ctorNil [])
              (.ret (.var 2)))
        , (.ctor 1 "Cons",
            .let_ 3 .tobject (.oproj 0 1)
              (.let_ 4 .tobject (.oproj 1 1)
                (.let_ 5 .tobject (.fap "swapPairT" [.var 3])
                  (.let_ 6 .tobject (.fap "mapSwapList" [.var 4])
                    (.let_ 7 .tobject (.ctor ctorCons [.var 5, .var 6])
                      (.ret (.var 7))))))) ] }

def mapSwapListRawMod : LcModule :=
  mkMod "MapSwapListRaw" [mkNilPairRawDecl, swapPairTObjRawDecl, mapSwapListRawDecl]
def mapSwapListMutMod : LcModule := extractOkMod (compilePerceusMut mapSwapListRawMod true)
def mapSwapListTfs : List Frontend.C0.TFlatFn := extractOkTfs (lowerModule mapSwapListMutMod)

-- Both `swapPairT` AND recursive `mapSwapList` get in-place `.isShared` + `.oset` reuse!
#guard (compilePerceusMut mapSwapListRawMod true).isOk
#guard (mapSwapListMutMod.decls.filter (fun d => codeHasOset d.body)).length == 2
#guard mapSwapListMutMod.inFirstOrderMutFragment == true
#guard mapSwapListMutMod.isOsetOnlyMut == true
#guard mapSwapListMutMod.objsWfSafe == true
#guard (lowerModule mapSwapListMutMod).isOk
#guard LinkRec.checkCyclic (linkLcnfWithRtC0 mapSwapListTfs) == true
#guard PEval 40 mapSwapListMutMod "mapSwapList"
    [.ctor 1 [.ctor 0 [.nat 1, .nat 2] [],
      .ctor 1 [.ctor 0 [.nat 3, .nat 4] [], .ctor 0 [] []] []] []] false ==
  some (.ret (.ctor 1 [.ctor 0 [.nat 2, .nat 1] [],
    .ctor 1 [.ctor 0 [.nat 4, .nat 3] [], .ctor 0 [] []] []] []))
#guard PEval 40 mapSwapListMutMod "mapSwapList"
    [.ctor 1 [.ctor 0 [.nat 1, .nat 2] [],
      .ctor 1 [.ctor 0 [.nat 3, .nat 4] [], .ctor 0 [] []] []] []] true ==
  some (.ret (.ctor 1 [.ctor 0 [.nat 2, .nat 1] [],
    .ctor 1 [.ctor 0 [.nat 4, .nat 3] [], .ctor 0 [] []] []] []))

/-- Structural inductive relation between an input list of pairs `xs` of length `< k` and its
pair-swapped output list `ys`. -/
inductive IsSwappedPairList : Nat → PVal → PVal → Prop where
  | nil {k : Nat} :
    IsSwappedPairList (k + 1) (.ctor 0 [] []) (.ctor 0 [] [])
  | cons {k : Nat} {a b tl tl' : PVal} :
    IsSwappedPairList k tl tl' →
    IsSwappedPairList (k + 1)
      (.ctor 1 [.ctor 0 [a, b] [], tl] [])
      (.ctor 1 [.ctor 0 [b, a] [], tl'] [])

theorem isSwappedPairList_mono {k : Nat} {xs ys : PVal}
    (h : IsSwappedPairList k xs ys) : IsSwappedPairList (k + 1) xs ys := by
  induction h with
  | nil => exact .nil
  | cons _ ih => exact .cons ih

def mapSwapPEnvIdx : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn as Q _ =>
    (fn = "mkNilPair" ∧ ∃ u, as = [u] ∧ Q (.ctor 0 [] [])) ∨
    (fn = "swapPairT" ∧ ∃ a b, as = [.ctor 0 [a, b] []] ∧ Q (.ctor 0 [b, a] [])) ∨
    (fn = "mapSwapList" ∧
      ((as = [.ctor 0 [] []] ∧ Q (.ctor 0 [] [])) ∨
       (0 < k ∧ ∃ a b tl tl',
          IsSwappedPairList k tl tl' ∧
          as = [.ctor 1 [.ctor 0 [a, b] [], tl] []] ∧
          Q (.ctor 1 [.ctor 0 [b, a] [], tl'] []))))

theorem mapSwapPEnvIdx_le (k : Nat) :
    (mapSwapPEnvIdx k).le (mapSwapPEnvIdx (k + 1)) := by
  intro fn as Q X h
  cases k with
  | zero => exact False.elim h
  | succ k' =>
    rcases h with h1 | h2 | ⟨hfn, hnil | ⟨_, a, b, tl, tl', hsw, has, hq⟩⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨hfn, Or.inl hnil⟩)
    · exact Or.inr (Or.inr ⟨hfn, Or.inr
        ⟨Nat.succ_pos k', a, b, tl, tl', isSwappedPairList_mono hsw, has, hq⟩⟩)

theorem mapSwapListRawMod_pModuleOkIdx :
    PModuleOkIdx mapSwapPEnvIdx mapSwapListRawMod := by
  refine ⟨mapSwapPEnvIdx_le, fun k d hd as Q X _ hspec => ?_⟩
  cases k with
  | zero => exact False.elim hspec
  | succ k' =>
    simp only [mapSwapListRawMod, mkMod, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · rcases hspec with ⟨_, u, has, hq⟩ | ⟨hfn, _⟩ | ⟨hfn, _⟩
      · subst has
        dsimp only [mkNilPairRawDecl, PWp, PVal.wp]
        simp only [PValEnv.set, PValEnv.evalArgs, PValEnv.evalArg,
          PVal.mkCtor, ctorNil, LcCtor.isScalar, LcTy.isScalar, ↓reduceIte]
        exact hq
      · exact absurd hfn (by decide)
      · exact absurd hfn (by decide)
    · rcases hspec with ⟨hfn, _⟩ | ⟨_, a, b, has, hq⟩ | ⟨hfn, _⟩
      · exact absurd hfn (by decide)
      · subst has
        dsimp only [swapPairTObjRawDecl, PWp, PVal.wp, PWpCtorAlts, PWpDfltAlts]
        simp only [PValEnv.bindAll, PValEnv.set, PVal.getObj?,
          PValEnv.evalArgs, PValEnv.evalArg, PVal.mkCtor, ctorPair, LcCtor.isScalar, LcTy.isScalar,
          ↓reduceIte]
        exact hq
      · exact absurd hfn (by decide)
    · rcases hspec with ⟨hfn, _⟩ | ⟨hfn, _⟩ | ⟨_, hnil | ⟨hkpos, a, b, tl, tl', hsw, has, hq⟩⟩
      · exact absurd hfn (by decide)
      · exact absurd hfn (by decide)
      · rcases hnil with ⟨has, hq⟩
        subst has
        dsimp only [mapSwapListRawDecl, PWp, PVal.wp, PWpCtorAlts, PWpDfltAlts]
        simp only [PValEnv.bindAll, PValEnv.set, PValEnv.evalArgs,
          PValEnv.evalArg, PVal.mkCtor, ctorNil, LcCtor.isScalar, LcTy.isScalar, ↓reduceIte]
        exact hq
      · subst has
        cases k' with
        | zero => omega
        | succ k'' =>
          have hcallSwap : mapSwapPEnvIdx (k'' + 1) "swapPairT"
              [.ctor 0 [a, b] []] (fun r => r = .ctor 0 [b, a] []) X :=
            Or.inr (Or.inl ⟨rfl, a, b, rfl, rfl⟩)
          have hcallRec : mapSwapPEnvIdx (k'' + 1) "mapSwapList"
              [tl] (fun r => r = tl') X := by
            cases hsw with
            | nil => exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
            | cons hsw2 =>
              cases k'' with
              | zero => cases hsw2
              | succ k4 =>
                exact Or.inr (Or.inr ⟨rfl, Or.inr
                  ⟨Nat.succ_pos k4, _, _, _, _, hsw2, rfl, rfl⟩⟩)
          dsimp only [mapSwapListRawDecl, PWp, PVal.wp, PWpCtorAlts, PWpDfltAlts]
          have hbind1 : PValEnv.empty.bindAll
              [{ id := 1, ty := .tobject, borrow := false }]
              [.ctor 1 [.ctor 0 [a, b] [], tl] []] =
              PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] []) := rfl
          rw [hbind1]
          have htag1 : ((PValEnv.empty.set 1
              (.ctor 1 [.ctor 0 [a, b] [], tl] [])) 1).bind PVal.tag? = some 1 := rfl
          change match ((PValEnv.empty.set 1
              (.ctor 1 [.ctor 0 [a, b] [], tl] [])) 1).bind PVal.tag? with | _ => _
          rw [htag1]
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_left rfl]
          have hop0 : ((PValEnv.empty.set 1
              (.ctor 1 [.ctor 0 [a, b] [], tl] [])) 1).bind (·.getObj? 0) =
              some (.ctor 0 [a, b] []) := rfl
          rw [hop0]
          dsimp only
          have hop1 : (((PValEnv.empty.set 1
              (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3 (.ctor 0 [a, b] [])) 1).bind
              (·.getObj? 1) = some tl := rfl
          rw [hop1]
          dsimp only
          have hev3 : (((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3
              (.ctor 0 [a, b] [])).set 4 tl).evalArgs [.var 3] = some [.ctor 0 [a, b] []] := rfl
          rw [hev3]
          dsimp only
          have hnotOob1 : ¬(("swapPairT" == "outOfBounds._redArg") = true) := by decide
          have hnotPrim1 : ¬(pIsPrimName "swapPairT" = true) := by decide
          rw [ite_eq_right hnotOob1, ite_eq_right hnotPrim1]
          refine ⟨fun r => r = .ctor 0 [b, a] [], X, hcallSwap, ?_, fun _ h => h⟩
          rintro _ rfl
          have hev4 : ((((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3
              (.ctor 0 [a, b] [])).set 4 tl).set 5 (.ctor 0 [b, a] [])).evalArgs [.var 4] =
              some [tl] := rfl
          rw [hev4]
          dsimp only
          have hnotOob2 : ¬(("mapSwapList" == "outOfBounds._redArg") = true) := by decide
          have hnotPrim2 : ¬(pIsPrimName "mapSwapList" = true) := by decide
          rw [ite_eq_right hnotOob2, ite_eq_right hnotPrim2]
          refine ⟨fun r => r = tl', X, hcallRec, ?_, fun _ h => h⟩
          intro r3 hr3
          subst hr3
          have hev56 : (((((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3
              (.ctor 0 [a, b] [])).set 4 tl).set 5 (.ctor 0 [b, a] [])).set 6 r3).evalArgs
              [.var 5, .var 6] = some [.ctor 0 [b, a] [], r3] := rfl
          rw [hev56]
          dsimp only
          have hmkCons : PVal.mkCtor .tobject ctorCons [.ctor 0 [b, a] [], r3] =
              some (.ctor 1 [.ctor 0 [b, a] [], r3] []) := rfl
          rw [hmkCons]
          dsimp only
          have hret7 : ((((((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3
              (.ctor 0 [a, b] [])).set 4 tl).set 5 (.ctor 0 [b, a] [])).set 6 r3).set 7
              (.ctor 1 [.ctor 0 [b, a] [], r3] [])).evalArg (.var 7) =
              some (.ctor 1 [.ctor 0 [b, a] [], r3] []) := rfl
          rw [hret7]
          exact hq

def swapPairTObjInsertedDecl : LcDecl :=
  { swapPairTObjRawDecl with
    body :=
      .cases 1
        [ (.ctor 0 "Pair",
            .let_ 2 .tobject (.oproj 0 1)
              (.let_ 3 .tobject (.oproj 1 1)
                (.let_ 5 .tobject (.reset 2 1)
                  (.let_ 4 .tobject (.reuse 5 ctorPair false [.var 3, .var 2])
                    (.ret (.var 4)))))) ] }

def mapSwapListInsertedDecl : LcDecl :=
  { mapSwapListRawDecl with
    body :=
      .cases 1
        [ (.ctor 0 "Nil",
            .let_ 2 .tobject (.ctor ctorNil []) (.ret (.var 2)))
        , (.ctor 1 "Cons",
            .let_ 3 .tobject (.oproj 0 1)
              (.let_ 4 .tobject (.oproj 1 1)
                (.let_ 8 .tobject (.reset 2 1)
                  (.let_ 5 .tobject (.fap "swapPairT" [.var 3])
                    (.let_ 6 .tobject (.fap "mapSwapList" [.var 4])
                      (.let_ 7 .tobject (.reuse 8 ctorCons false [.var 5, .var 6])
                        (.ret (.var 7)))))))) ] }

def mapSwapListInsertedMod : LcModule :=
  mkMod "MapSwapListRaw" [mkNilPairRawDecl, swapPairTObjInsertedDecl, mapSwapListInsertedDecl]

theorem mapSwapListRawMod_insert_eq :
    insertResetReuseMod mapSwapListRawMod = mapSwapListInsertedMod := by
  have hmrP : mayReuse false ctorPair ctorPair = true := by
    simp [mayReuse, ctorPair, LcCtor.isScalar]
  have hmrC : mayReuse false ctorCons ctorCons = true := by
    simp [mayReuse, ctorCons, LcCtor.isScalar]
  have hsubP : substReuse false 5 ctorPair false
      (.let_ 4 .tobject (.ctor ctorPair [.var 3, .var 2]) (.ret (.var 4))) =
      (.let_ 4 .tobject (.reuse 5 ctorPair false [.var 3, .var 2]) (.ret (.var 4)), true) := by
    unfold substReuse; rw [hmrP]; rfl
  have hsubC : substReuse false 8 ctorCons false
      (.let_ 5 .tobject (.fap "swapPairT" [.var 3])
        (.let_ 6 .tobject (.fap "mapSwapList" [.var 4])
          (.let_ 7 .tobject (.ctor ctorCons [.var 5, .var 6]) (.ret (.var 7))))) =
      (.let_ 5 .tobject (.fap "swapPairT" [.var 3])
        (.let_ 6 .tobject (.fap "mapSwapList" [.var 4])
          (.let_ 7 .tobject (.reuse 8 ctorCons false [.var 5, .var 6]) (.ret (.var 7)))),
       true) := by
    unfold substReuse
    dsimp only
    unfold substReuse
    dsimp only
    unfold substReuse
    rw [hmrC]; rfl
  have hr1P : (insertResetReusePassM (modCollectCtors mapSwapListRawMod) false false []
      swapPairTObjRawDecl.body).run 5 = (swapPairTObjInsertedDecl.body, 6) := by
    dsimp only [swapPairTObjRawDecl]
    rw [insertPass1_cases1_eq (modCollectCtors mapSwapListRawMod) "Pair" ctorPair 2 3 5 _
      rfl rfl rfl rfl rfl rfl, hsubP]
    rfl
  have hr1C : (insertResetReusePassM (modCollectCtors mapSwapListRawMod) false false []
      mapSwapListRawDecl.body).run 8 = (mapSwapListInsertedDecl.body, 9) := by
    dsimp only [mapSwapListRawDecl]
    rw [insertPass1_cases2_eq (modCollectCtors mapSwapListRawMod)
      "Nil" ctorNil _ "Cons" ctorCons 3 4 8 _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsubC]
    rfl
  change mkMod "MapSwapListRaw"
    [ mkNilPairRawDecl
    , { swapPairTObjRawDecl with
        body :=
          (match (insertResetReusePassM (modCollectCtors mapSwapListRawMod) false false []
              swapPairTObjRawDecl.body).run 5 with
           | (c1, n1) =>
             (insertResetReusePassM (modCollectCtors mapSwapListRawMod) false true
               (codeCollectResets c1) c1).run n1).1 }
    , { mapSwapListRawDecl with
        body :=
          (match (insertResetReusePassM (modCollectCtors mapSwapListRawMod) false false []
              mapSwapListRawDecl.body).run 8 with
           | (c1, n1) =>
             (insertResetReusePassM (modCollectCtors mapSwapListRawMod) false true
               (codeCollectResets c1) c1).run n1).1 } ] = mapSwapListInsertedMod
  rw [hr1P, hr1C]; rfl

def mapSwapListConcreteMutMod : LcModule :=
  extractOkMod (compilePerceusExpandRC mapSwapListInsertedMod true)

theorem mapSwapListMutMod_eq : mapSwapListMutMod = mapSwapListConcreteMutMod := by
  unfold mapSwapListMutMod mapSwapListConcreteMutMod compilePerceusMut
    compilePerceusExpandRC fbipMod
  rw [mapSwapListRawMod_insert_eq]

theorem mapSwapListRawMod_resetLayoutOkIdx :
    ModuleResetLayoutOkIdx mapSwapPEnvIdx (insertResetReuseMod mapSwapListRawMod) := by
  rw [mapSwapListRawMod_insert_eq]
  refine ⟨by decide, by decide, mapSwapPEnvIdx_le, fun k d hd as Q X _ hspec => ?_⟩
  cases k with
  | zero => exact False.elim hspec
  | succ k' =>
    simp only [mapSwapListInsertedMod, mkMod, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · rcases hspec with ⟨_, u, has, hq⟩ | ⟨hfn, _⟩ | ⟨hfn, _⟩
      · subst has
        change PWpResetOk _ (mapSwapPEnvIdx k') PJEnv.empty
          (PValEnv.empty.set 1 u) Q X mkNilPairRawDecl.body
        dsimp only [mkNilPairRawDecl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hevNil : (PValEnv.empty.set 1 u).evalArgs [] = some [] := rfl
        have hmkNil : PVal.mkCtor .tobject ctorNil [] = some (.ctor 0 [] []) := rfl
        rw [hevNil]; dsimp only; rw [hmkNil]; dsimp only
        rw [PWpResetOk.eq_5]
        simpa [PValEnv.evalArg, PValEnv.set] using hq
      · exact absurd hfn (by decide)
      · exact absurd hfn (by decide)
    · rcases hspec with ⟨hfn, _⟩ | ⟨_, a, b, has, hq⟩ | ⟨hfn, _⟩
      · exact absurd hfn (by decide)
      · subst has
        change PWpResetOk _ (mapSwapPEnvIdx k') PJEnv.empty
          (PValEnv.empty.set 1 (.ctor 0 [a, b] [])) Q X swapPairTObjInsertedDecl.body
        dsimp only [swapPairTObjInsertedDecl]
        rw [PWpResetOk.eq_4]
        have ht : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind PVal.tag? = some 0 := rfl
        rw [ht]; dsimp only
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hp0 : ((PValEnv.empty.set 1 (.ctor 0 [a, b] [])) 1).bind (·.getObj? 0) = some a := rfl
        rw [hp0]; dsimp only
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hp1 : (((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a) 1).bind (·.getObj? 1) =
            some b := rfl
        rw [hp1]; dsimp only
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
        refine ⟨0, [a, b], by simp [PValEnv.set], rfl, ?_⟩
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · intro origTag origFields h5
          simp only [PValEnv.set, ↓reduceIte, Option.some.injEq, PVal.ctor.injEq] at h5
          rcases h5 with ⟨rfl, rfl, _⟩
          exact ⟨rfl, Or.inr rfl⟩
        · have h5 : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 5
              (.ctor 0 [a, b] [])) 5 = some (.ctor 0 [a, b] []) := by simp [PValEnv.set]
          have hev : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 5
              (.ctor 0 [a, b] [])).evalArgs [.var 3, .var 2] = some [b, a] := by
            simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
          have hmk : PVal.mkCtor .tobject ctorPair [b, a] = some (.ctor 0 [b, a] []) := rfl
          rw [h5, hev]; dsimp only; rw [hmk]; dsimp only
          rw [PWpResetOk.eq_5]
          simpa [PValEnv.evalArg, PValEnv.set] using hq
      · exact absurd hfn (by decide)
    · rcases hspec with ⟨hfn, _⟩ | ⟨hfn, _⟩ | ⟨_, hnil | ⟨hkpos, a, b, tl, tl', hsw, has, hq⟩⟩
      · exact absurd hfn (by decide)
      · exact absurd hfn (by decide)
      · rcases hnil with ⟨has, hq⟩
        subst has
        change PWpResetOk (modArityOf mapSwapListInsertedMod)
          (mapSwapPEnvIdx k') PJEnv.empty (PValEnv.empty.set 1 (.ctor 0 [] [])) Q X
          mapSwapListInsertedDecl.body
        dsimp only [mapSwapListInsertedDecl]
        rw [PWpResetOk.eq_4]
        have ht : ((PValEnv.empty.set 1 (.ctor 0 [] [])) 1).bind PVal.tag? = some 0 := rfl
        rw [ht]; dsimp only
        rw [PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
        rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
        have hevNil : (PValEnv.empty.set 1 (.ctor 0 [] [])).evalArgs [] = some [] := rfl
        have hmkNil : PVal.mkCtor .tobject ctorNil [] = some (.ctor 0 [] []) := rfl
        rw [hevNil]; dsimp only; rw [hmkNil]; dsimp only
        rw [PWpResetOk.eq_5]
        simpa [PValEnv.evalArg, PValEnv.set] using hq
      · subst has
        cases k' with
        | zero => omega
        | succ k'' =>
          have hcallSwap : mapSwapPEnvIdx (k'' + 1) "swapPairT"
              [.ctor 0 [a, b] []] (fun r => r = .ctor 0 [b, a] []) X :=
            Or.inr (Or.inl ⟨rfl, a, b, rfl, rfl⟩)
          have hcallRec : mapSwapPEnvIdx (k'' + 1) "mapSwapList"
              [tl] (fun r => r = tl') X := by
            cases hsw with
            | nil => exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
            | cons hsw2 =>
              cases k'' with
              | zero => cases hsw2
              | succ k4 =>
                exact Or.inr (Or.inr ⟨rfl, Or.inr
                  ⟨Nat.succ_pos k4, _, _, _, _, hsw2, rfl, rfl⟩⟩)
          let ar := modArityOf mapSwapListInsertedMod
          change PWpResetOk ar (mapSwapPEnvIdx (k'' + 1)) PJEnv.empty
            (PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])) Q X
            mapSwapListInsertedDecl.body
          dsimp only [mapSwapListInsertedDecl]
          rw [PWpResetOk.eq_4]
          have ht : ((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])) 1).bind
              PVal.tag? = some 1 := rfl
          rw [ht]; dsimp only
          rw [PWpResetOkCtorAlts.eq_2, ite_eq_right (by decide),
            PWpResetOkCtorAlts.eq_2, ite_eq_left rfl]
          rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
          have hp0 : ((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])) 1).bind
              (·.getObj? 0) = some (.ctor 0 [a, b] []) := rfl
          rw [hp0]; dsimp only
          rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
          have hp1 : (((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3
              (.ctor 0 [a, b] [])) 1).bind (·.getObj? 1) = some tl := rfl
          rw [hp1]; dsimp only
          rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
          refine ⟨1, [.ctor 0 [a, b] [], tl], by simp [PValEnv.set], rfl, ?_⟩
          rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
          let ρ4 := (((PValEnv.empty.set 1 (.ctor 1 [.ctor 0 [a, b] [], tl] [])).set 3
            (.ctor 0 [a, b] [])).set 4 tl).set 8 (.ctor 1 [.ctor 0 [a, b] [], tl] [])
          have hev3 : ρ4.evalArgs [.var 3] = some [.ctor 0 [a, b] []] := rfl
          rw [hev3]; dsimp only
          have hnotOob1 : ¬(("swapPairT" == "outOfBounds._redArg") = true) := by decide
          have hnotPrim1 : ¬(pIsPrimName "swapPairT" = true) := by decide
          rw [ite_eq_right hnotOob1, ite_eq_right hnotPrim1]
          refine ⟨fun r => r = .ctor 0 [b, a] [], X, hcallSwap, ?_, fun _ h => h⟩
          intro r2 hr2
          subst r2
          rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
          let ρ5 := ρ4.set 5 (.ctor 0 [b, a] [])
          have hev4 : ρ5.evalArgs [.var 4] = some [tl] := rfl
          rw [hev4]; dsimp only
          have hnotOob2 : ¬(("mapSwapList" == "outOfBounds._redArg") = true) := by decide
          have hnotPrim2 : ¬(pIsPrimName "mapSwapList" = true) := by decide
          rw [ite_eq_right hnotOob2, ite_eq_right hnotPrim2]
          refine ⟨fun r => r = tl', X, hcallRec, ?_, fun _ h => h⟩
          intro r3 hr3
          subst r3
          rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
          let ρ6 := ρ5.set 6 tl'
          change !ctorCons.isScalar = true ∧ ctorCons.usize = 0 ∧ ctorCons.ssize = 0 ∧
            (∀ origTag origFields, ρ6 8 = some (.ctor origTag origFields []) →
              ctorCons.size = origFields.length ∧ (false = true ∨ origTag = ctorCons.cidx)) ∧
            match ρ6 8, ρ6.evalArgs [.var 5, .var 6] with
            | some _, some vs =>
              match PVal.mkCtor .tobject ctorCons vs with
              | some r => PWpResetOk ar (mapSwapPEnvIdx (k'' + 1)) PJEnv.empty (ρ6.set 7 r) Q X
                  (.ret (.var 7))
              | none => False
            | _, _ => False
          refine ⟨rfl, rfl, rfl, ?_, ?_⟩
          · intro origTag origFields h8
            have h8Eq : ρ6 8 = some (.ctor 1 [.ctor 0 [a, b] [], tl] []) := rfl
            rw [h8Eq] at h8
            injection h8 with h8
            injection h8 with htag hfs _
            subst htag hfs
            exact ⟨rfl, Or.inr rfl⟩
          · have h8 : ρ6 8 = some (.ctor 1 [.ctor 0 [a, b] [], tl] []) := rfl
            have hev56 : ρ6.evalArgs [.var 5, .var 6] = some [.ctor 0 [b, a] [], tl'] := rfl
            have hmk : PVal.mkCtor .tobject ctorCons [.ctor 0 [b, a] [], tl'] =
                some (.ctor 1 [.ctor 0 [b, a] [], tl'] []) := rfl
            rw [h8, hev56]; dsimp only; rw [hmk]; dsimp only
            rw [PWpResetOk.eq_5]
            simpa [ρ6, ρ5, ρ4, PValEnv.evalArg, PValEnv.set] using hq

set_option maxRecDepth 8192 in
/-- End-to-end recursive FBIP `compilePerceusMut` + `lowerModule` → fixed-point `Env.semScc`
soundness for `mapSwapListMutMod` (`swapPairT` + recursive `mapSwapList`). -/
theorem mapSwapListMutMod_semScc :
    (∀ k, HCallEnvOk mapSwapListMutMod
      (hOfPIdx mapSwapListMutMod mapSwapPEnvIdx k)
      (Env.semScc (linkLcnfWithRtC0 mapSwapListTfs) (fun _ _ _ _ _ _ _ => False))) ∧
    (∀ d ∈ mapSwapListMutMod.decls, ∀ tf ∈ mapSwapListTfs,
      lowerDecl (firstOrderLEnv mapSwapListMutMod) d = .ok tf →
      ∀ k xs mem Q X,
        liftDeclSpec (hOfPIdx mapSwapListMutMod mapSwapPEnvIdx k d.name)
          d.params d.retTy xs mem Q X →
        ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
          (hr : tf.toFn.rs = [d.retTy.toTTy]),
          Func.wp (Env.semScc (linkLcnfWithRtC0 mapSwapListTfs) (fun _ _ _ _ _ _ _ => False))
            tf.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) := by
  have hok : compilePerceusMut mapSwapListRawMod true = .ok mapSwapListConcreteMutMod := by
    unfold compilePerceusMut fbipMod; rw [mapSwapListRawMod_insert_eq]; rfl
  have hTfs : mapSwapListTfs = extractOkTfs (lowerModule mapSwapListConcreteMutMod) := by
    unfold mapSwapListTfs; rw [mapSwapListMutMod_eq]
  rw [mapSwapListMutMod_eq, hTfs]
  have hlow : lowerModule mapSwapListConcreteMutMod =
      .ok (extractOkTfs (lowerModule mapSwapListConcreteMutMod)) := rfl
  exact compilePerceusMut_lower_semScc hok mapSwapListRawMod_resetLayoutOkIdx
    (by decide) (by decide) hlow (by decide) mapSwapListRawMod_pModuleOkIdx

/-- Concrete non-vacuity witness for `mapSwapPEnvIdx` on a 2-element list of pairs
`[(1, 2), (3, 4)] ↦ [(2, 1), (4, 3)]`. -/
theorem mapSwapPEnvIdx_nonvac_example :
    mapSwapPEnvIdx 4 "mapSwapList"
      [.ctor 1 [.ctor 0 [.nat 1, .nat 2] [],
        .ctor 1 [.ctor 0 [.nat 3, .nat 4] [], .ctor 0 [] []] []] []]
      (fun r => r = .ctor 1 [.ctor 0 [.nat 2, .nat 1] [],
        .ctor 1 [.ctor 0 [.nat 4, .nat 3] [], .ctor 0 [] []] []] [])
      (fun _ => False) :=
  Or.inr (Or.inr ⟨rfl, Or.inr
    ⟨by decide, .nat 1, .nat 2,
      .ctor 1 [.ctor 0 [.nat 3, .nat 4] [], .ctor 0 [] []] [],
      .ctor 1 [.ctor 0 [.nat 4, .nat 3] [], .ctor 0 [] []] [],
      .cons (.nil (k := 1)), rfl, rfl⟩⟩)

/-! ## 8. Strict `#assert_std3` Kernel Axiom & TCB Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.LeanLCNF.Perceus.synthesizeModuleRC_pmoduleOk_iff
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.synthesizeModuleRC_pmoduleOkIdx_iff
#assert_std3 LeanQbe.T.LeanLCNF.Passes.ResetReuse.insertResetReuse_pModuleOk
#assert_std3 LeanQbe.T.LeanLCNF.Passes.ResetReuse.insertResetReuse_pModuleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Passes.ResetReuse.expandResetReuse_pModuleOk
#assert_std3 LeanQbe.T.LeanLCNF.Passes.ResetReuse.expandResetReuse_pModuleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.specializeExpandedMod_pmoduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.specializeExpandedMod_pmoduleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lcnfObjMem_store_field
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lcnfObjMem_store_scalar
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lcnfObjMem_store_i8_tag
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerCodeMut_sound
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerDeclMut_sound
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerDeclMut_sound_loop
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerModuleMut_moduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerModuleMut_moduleOk_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerModuleMut_moduleSccOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.lowerModuleMut_semScc
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.hModuleOk_to_hModuleMutOk_of_osetOnly
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.hModuleOkIdx_to_hModuleMutOkIdx_of_osetOnly
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.hModuleOk_hOfP_to_hModuleMutOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.hModuleOkIdx_hOfPIdx_to_hModuleMutOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.hOfP_retTyped
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.hOfPIdx_retTyped
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_rcCheck_ok
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_pmoduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_pmoduleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_sound
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_sound_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusExpandRC_rcCheck_ok
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusExpandRC_pmoduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusExpandRC_pmoduleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusExpandRC_sound
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusExpandRC_sound_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_rcCheck_ok
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_pmoduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_pmoduleOkIdx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_sound
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_sound_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.perceus_lower_moduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.perceus_lower_moduleOk_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.perceus_lower_semScc
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_lower_moduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_lower_moduleOk_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.insertRC_lower_semScc
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_lower_moduleOk
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_lower_moduleOk_idx
#assert_std3 LeanQbe.T.LeanLCNF.Perceus.compilePerceusMut_lower_semScc
#assert_std3 projJoinRcMod_moduleOk
#assert_std3 swapPairMutMod_moduleOk
#assert_std3 swapPairMutMod_moduleOk_osetOnly
#assert_std3 swapPairMutDecl_nonvac_hwpMut_excl
#assert_std3 flipAndDropMutMod_moduleOk
#assert_std3 scalarMutMod_moduleOk
#assert_std3 sumU32ListMod_moduleOk_idx
#assert_std3 mapSwapListMutMod_semScc
#assert_std3 mapSwapPEnvIdx_nonvac_example

end LeanQbeTest.T.LcnfPerceusRcMutTest
