/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertFlat

/-!
# Staged Per-Pass `compileModuleFlat` Kernel Bridge Helpers (`MainCertSegFlat`)

Elab-only flat-path staging definitions and kernel bridge lemmas extracted out of `MainCertSeg.lean`
so `MainCertSeg` and downstream `Build/*` / `Claims/*` certificate consumers carry zero public
dependency on `MainCertFlat`, `MainFlat`, or `OptFlat*`:

* `stagedZpCfg24`, `stagedEarlyTail`, `stagedMemLoadGather`, `stagedCopyWidenAddrRange`,
  `stagedLicmDce`, `stagedLoopRot`, `stagedTailDup`, `stagedDceO2`.
* `earlyOptFlat_eq`, `midStageFlat_eq`, `midStageFlat_eq_clean_path`,
  `midStageFlatWith_eq_none`, `midStageFlatWith_eq_plans`, `midStageFlatWith_eq_plans_clean`.
* `compileModuleFlat_single`, `compileModuleFlat_cons`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Zero-peel configuration used by `earlyOptFlat` (`peelBudget := 24`). -/
@[expose] def stagedZpCfg24 : ZeroPeelConfig := { peelBudget := 24 }

/-- Post-`earlyCore` tail of `earlyOptFlat` (gating `ifOpt`/`zeroPeel`/extra `dceP` rounds). -/
@[expose] def stagedEarlyTail (as : List Ty) {rs : List Ty} (tf0 : TFlat rs) : TFlat rs :=
  let tf1 := if hasAnyGroup tf0 then OptFlatCfg.ifOptFlat false as tf0 else tf0
  let tf2 := simplifyGroupFastFlat as tf1
  let tf3 := peelFastWithFlat 24 40 as tf2
  let tf4 := if hasAnyGroup tf3 then TFlat.zeroPeelWith stagedZpCfg24 tf3 else tf3
  dcePFlatCfg OptConfig.o2 as (OptFlatValue.foldFlat as (OptFlatValue.copyFlat as tf4))

/-- `memLoad → loadGather` stage of `midStageFlat`. -/
@[expose] def stagedMemLoadGather (as : List Ty) {rs : List Ty} (tf1 : TFlat rs) : TFlat rs :=
  OptFlatLoadGather.loadGatherFlat as (OptFlatMem.memLoadFlat as tf1)

/-- Leaf-gated `copyWiden → addrRangeOpt` stage of `midStageFlat`. -/
@[expose] def stagedCopyWidenAddrRange (lt : LegalTarget) (as : List Ty) {rs : List Ty}
    (tf3e : TFlat rs) : TFlat rs :=
  let tf3c :=
    if hasAnyGroup tf3e then
      TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } tf3e
    else tf3e
  addrRangeOptFlatWith lt.foldAddrDisp as tf3c

/-- Leaf-gated `licm → dceP` stage of `midStageFlat`. -/
@[expose] def stagedLicmDce (as : List Ty) {rs : List Ty} (tf3 : TFlat rs) : TFlat rs :=
  dcePFlatCfg OptConfig.o2 as (if hasAnyGroup tf3 then licmFlat as tf3 else tf3)

/-- Leaf-gated `loopRotate` stage of `midStageFlat`. -/
@[expose] def stagedLoopRot (as : List Ty) {rs : List Ty} (tf4a : TFlat rs) : TFlat rs :=
  if 0 < tflatLoops tf4a then loopRotateFlat as tf4a else tf4a

/-- Post-`condThread` `fold → dceP → tailDup` stage of `midStageFlat`. -/
@[expose] def stagedTailDup (as : List Ty) {rs : List Ty} (tf5b : TFlat rs) : TFlat rs :=
  let tf := dcePFlatCfg OptConfig.o2 as (OptFlatValue.foldFlat as tf5b)
  if hasAnyGroup tf then tailDupFlat as tf else tf

/-- Multi-round `dcePWithFlat` used on the looping `lateTailClean` fast path. -/
@[expose] def stagedDceO2 (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatCfg.dcePWithFlat true false OptConfig.o2.dcePRounds as tf

private theorem hasAnyGroup_of_tflatLoops_pos {rs : List Ty} :
    ∀ (tf : TFlat rs), 0 < tflatLoops tf → hasAnyGroup tf = true
  | .let_ _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k, h =>
    hasAnyGroup_of_tflatLoops_pos k h
  | .jnz _ t e, h => by
    dsimp only [tflatLoops] at h
    dsimp only [hasAnyGroup]
    by_cases ht : 0 < tflatLoops t
    · rw [hasAnyGroup_of_tflatLoops_pos t ht]; rfl
    · have he : 0 < tflatLoops e := by omega
      rw [hasAnyGroup_of_tflatLoops_pos e he, Bool.or_true]
  | .group .., _ => rfl
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => nomatch h

/-- Decompose `earlyOptFlat f` into two kernel-checkable pass stages (`t0` and `t1`). -/
theorem earlyOptFlat_eq {f : TFlatFn} {t0 t1 : TFlat f.rs}
    (h0 : OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as
      (OptFlatValue.gvnFlat f.as (OptFlatValue.copyFlat f.as
        (OptFlatValue.canonFlat f.as (OptFlatValue.foldFlat f.as f.body))))) = t0)
    (h1 : stagedEarlyTail f.as t0 = t1) :
    earlyOptFlat f = ⟨f.name, f.as, f.rs, t1⟩ := by
  dsimp only [earlyOptFlat, earlyOptFlatWith]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or]
  rw [h0]
  exact congrArg (TFlatFn.mk f.name f.as f.rs) h1

/-- Decompose `midStageFlat lt ef` into staged per-pass equalities when `lateTailCleanFlat`
runs with post-`gvn` `pathCondOptFlat` (`tflatLoops t5c > 0 && tflatSize t5c ≥ 400`). -/
theorem midStageFlat_eq_clean_path {lt : LegalTarget} {ef : TFlatFn}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5c t5d t5e t5 : TFlat (lt.legalSig ef.rs)}
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : pathCondOptFlat (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5c : stagedTailDup (lt.legalSig ef.as) t5b = t5c)
    (hg : (tflatLoops t5c > 0 || tflatSize t5c ≥ 32) = true)
    (hp : (tflatLoops t5c > 0 && tflatSize t5c ≥ 400) = true)
    (h5d : OptFlatValue.foldFlat (lt.legalSig ef.as) (OptFlatLoop.licmPureFlat (lt.legalSig ef.as)
      (OptFlatMem.memLoadFlat (lt.legalSig ef.as)
        (OptFlatValue.gvnFlat (lt.legalSig ef.as) t5c))) = t5d)
    (h5e : pathCondOptFlat (lt.legalSig ef.as) t5d = t5e)
    (h5 : mergeRetsFlat (stagedDceO2 (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5e)) = t5) :
    midStageFlat lt ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  have hgrp : hasAnyGroup t5c = true :=
    hasAnyGroup_of_tflatLoops_pos t5c (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1)
  dsimp only [midStageFlat, midStageFlatCore, condThreadLateOptFlatWith, condThreadLateOptFlat,
    OptFlatPathCond.pathCondOptFlatWith]
  dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
    stagedTailDup, stagedDceO2, OptConfig.o2] at h2a h3b h4a h4 h5c h5
  dsimp only [pathCondOptFlat] at h5a h5e
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
    decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
  have h5c' : (if hasAnyGroup (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = true then
    tailDupFlat (lt.legalSig ef.as) (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b))
    else dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = t5c := h5c
  rw [h5c']
  dsimp only [lateTailCleanFlatWithCfg, OptFlatPathCond.pathCondOptFlatWith]
  simp only [hg, hp, hgrp, Bool.not_true, Bool.false_eq_true, Bool.true_and, Bool.and_false,
    Bool.false_or, ↓reduceIte, h5d, h5e]
  exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5

/-- Decompose `midStageFlat lt ef` into 13 kernel-checkable per-pass equalities (when post-`gvn`
`pathCondOptFlat` is not triggered). -/
theorem midStageFlat_eq {lt : LegalTarget} {ef : TFlatFn}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5 : TFlat (lt.legalSig ef.rs)}
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : pathCondOptFlat (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5 : mergeRetsFlat (lateTailCleanFlat (lt.legalSig ef.as)
      (stagedTailDup (lt.legalSig ef.as) t5b)) = t5) :
    midStageFlat lt ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  dsimp only [midStageFlat, midStageFlatCore, condThreadLateOptFlatWith, condThreadLateOptFlat,
    OptFlatPathCond.pathCondOptFlatWith]
  dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
    stagedTailDup, lateTailCleanFlat, lateTailCleanFlatWith, OptFlatPathCond.pathCondOptFlatWith,
    OptConfig.o2] at h2a h3b h4a h4 h5
  dsimp only [pathCondOptFlat] at h5a
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
    decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
  exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5

/-- Lift `midStageFlat lt ef = mf` to `midStageFlatWith lt crossData ef = mf` when
`decodeCrossPlans` returns `none` (including `crossData = []`). -/
theorem midStageFlatWith_eq_none {lt : LegalTarget} {crossData : List Nat} {ef mf : TFlatFn}
    (hdec : CondThreadOpt.decodeCrossPlans crossData = none)
    (hmf : midStageFlat lt ef = mf) :
    midStageFlatWith lt crossData ef = mf := by
  dsimp only [midStageFlatWith, midStageFlatWithCfg, midStageFlat] at hmf ⊢
  simp only [Bool.not_true, Bool.false_or]
  split
  · exact hmf
  · simp [hdec, hmf]

/-- Decompose `midStageFlatWith lt crossData ef` into staged per-pass equalities using decoded
precomputed `(p1, p2, some (p3, p4))` plans when post-`gvn` `pathCondOptFlatWith` is triggered. -/
theorem midStageFlatWith_eq_plans_clean {lt : LegalTarget} {crossData : List Nat} {ef : TFlatFn}
    {p1 p2 p3 p4 : CondThreadOpt.CrossPlan}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5c t5d t5e t5 : TFlat (lt.legalSig ef.rs)}
    (hdec : CondThreadOpt.decodeCrossPlans crossData = some (p1, p2, some (p3, p4)))
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : OptFlatPathCond.pathCondOptFlatWith (some (p1, p2)) (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5c : stagedTailDup (lt.legalSig ef.as) t5b = t5c)
    (hg : (tflatLoops t5c > 0 || tflatSize t5c ≥ 32) = true)
    (hp : (tflatLoops t5c > 0 && tflatSize t5c ≥ 400) = true)
    (h5d : OptFlatValue.foldFlat (lt.legalSig ef.as) (OptFlatLoop.licmPureFlat (lt.legalSig ef.as)
      (OptFlatMem.memLoadFlat (lt.legalSig ef.as)
        (OptFlatValue.gvnFlat (lt.legalSig ef.as) t5c))) = t5d)
    (h5e : OptFlatPathCond.pathCondOptFlatWith (some (p3, p4)) (lt.legalSig ef.as) t5d = t5e)
    (h5 : mergeRetsFlat (stagedDceO2 (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5e)) = t5) :
    midStageFlatWith lt crossData ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  have hgrp : hasAnyGroup t5c = true :=
    hasAnyGroup_of_tflatLoops_pos t5c (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1)
  dsimp only [midStageFlatWith, midStageFlatWithCfg]
  cases hcdEmpty : crossData.isEmpty
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdec]
    dsimp only [midStageFlatCore, condThreadLateOptFlatWith]
    dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
      stagedTailDup, stagedDceO2, OptConfig.o2] at h2a h3b h4a h4 h5c h5
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
      decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
    have h5c' : (if hasAnyGroup (dcePFlatCfg {} (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = true then
      tailDupFlat (lt.legalSig ef.as) (dcePFlatCfg {} (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b))
      else dcePFlatCfg {} (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = t5c := h5c
    rw [h5c']
    dsimp only [lateTailCleanFlatWithCfg]
    simp only [hg, hp, hgrp, Bool.not_true, Bool.false_eq_true, Bool.true_and, Bool.and_false,
      Bool.false_or, ↓reduceIte, h5d, h5e]
    exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5
  · exfalso
    rw [List.isEmpty_iff] at hcdEmpty
    subst hcdEmpty
    simp [CondThreadOpt.decodeCrossPlans] at hdec

/-- Decompose `midStageFlatWith lt crossData ef` into staged per-pass equalities using decoded
precomputed `(p1, p2, p34?)` plans (when post-`gvn` `pathCondOptFlatWith` is not triggered). -/
theorem midStageFlatWith_eq_plans {lt : LegalTarget} {crossData : List Nat} {ef : TFlatFn}
    {p1 p2 : CondThreadOpt.CrossPlan}
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5 : TFlat (lt.legalSig ef.rs)}
    (hdec : CondThreadOpt.decodeCrossPlans crossData = some (p1, p2, p34?))
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : OptFlatPathCond.pathCondOptFlatWith (some (p1, p2)) (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5 : mergeRetsFlat (lateTailCleanFlatWith p34? (lt.legalSig ef.as)
      (stagedTailDup (lt.legalSig ef.as) t5b)) = t5) :
    midStageFlatWith lt crossData ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  dsimp only [midStageFlatWith, midStageFlatWithCfg]
  cases hcdEmpty : crossData.isEmpty
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdec]
    dsimp only [midStageFlatCore, condThreadLateOptFlatWith]
    dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
      stagedTailDup, lateTailCleanFlatWith, OptConfig.o2] at h2a h3b h4a h4 h5
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
      decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
    exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5
  · exfalso
    rw [List.isEmpty_iff] at hcdEmpty
    subst hcdEmpty
    simp [CondThreadOpt.decodeCrossPlans] at hdec

/-- Assemble a singleton `compileModuleFlat` certificate from staged per-stage equalities. -/
theorem compileModuleFlat_single
    {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f ef mf : TFlatFn} {h : I.Hints} {ext : Rega.Ext}
    {code : List I.Directive} {b : Nat}
    (hwf : f.wfCheck = true)
    (hef : earlyOptFlat f = ef)
    (hsupp : ef.supportsSource lt = true)
    (hmf : midStageFlatWith lt h.crossData ef = mf)
    (hext : TFlat.ext mf.body = ext)
    (hlow : lowerFlatFnPost I h ext mf = .ok code)
    (hbnd : checkAndBoundExt I raBytes exits nX extCallees h ext = some b) :
    compileModuleFlat I lt raBytes extCallees exits nX [f] [h] =
      .ok (code, [(f.name, b)]) := by
  dsimp only [compileModuleFlat]
  rw [hwf, hef, hsupp, hmf, hext]
  dsimp only [lowerFlatFnPost] at hlow
  cases hl : Rega.lowerFlatFn I h ext mf with
  | error e => simp [hl] at hlow
  | ok c0 =>
    simp only [hl, Except.ok.injEq] at hlow
    subst hlow
    rw [hbnd]
    simp

/-- Prepend one staged function equality step onto a `compileModuleFlat` suffix certificate. -/
theorem compileModuleFlat_cons
    {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f ef mf : TFlatFn} {fs : List TFlatFn} {h : I.Hints} {hs : List I.Hints}
    {ext : Rega.Ext} {c : List I.Directive} {b : Nat}
    {cs : List I.Directive} {bs : List (Sym × Nat)}
    (hwf : f.wfCheck = true)
    (hef : earlyOptFlat f = ef)
    (hsupp : ef.supportsSource lt = true)
    (hmf : midStageFlatWith lt h.crossData ef = mf)
    (hext : TFlat.ext mf.body = ext)
    (hlow : lowerFlatFnPost I h ext mf = .ok c)
    (hbnd : checkAndBoundExt I raBytes exits nX extCallees h ext = some b)
    (hrest : compileModuleFlat I lt raBytes (((mf.name, mf.as, mf.rs), b) :: extCallees)
      exits nX fs hs = .ok (cs, bs)) :
    compileModuleFlat I lt raBytes extCallees exits nX (f :: fs) (h :: hs) =
      .ok (c ++ cs, (f.name, b) :: bs) := by
  dsimp only [compileModuleFlat]
  rw [hwf, hef, hsupp, hmf, hext]
  dsimp only [lowerFlatFnPost] at hlow
  cases hl : Rega.lowerFlatFn I h ext mf with
  | error e => simp [hl] at hlow
  | ok c0 =>
    simp only [hl, Except.ok.injEq] at hlow
    subst hlow
    rw [hbnd]
    simp [hrest]

end LeanQbe.T
