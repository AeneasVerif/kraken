/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D `IsDefEqCastB` + Polymorphic-`Frame` Foundation for `DefEq` Delta WPs (`Base`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-D Worker `SF-D5b` foundation
lifting `SF-2d` (`SingleFile/UnivTcDefEqDeltaWp{Base,2}.lean`) directly onto `SF-C2`'s 19-rule
`IsDefEqCastB` + `TcDefEqPairCastB` + `TcCastMeta` + `ConsumingStep2H` + polymorphic
`(Frame : Type)`:

1. **19-Rule `IsDefEqCastB` Pure Delta/Post-Delta Soundness & `TcDeltaCastMeta`**:
   - `fvar_after_delta_isDefEqCastB`, `const_after_delta_isDefEqCastB` (`isDefEqCastB_const_inv`
     and `TcCastMeta.metaCast.defeq_cast`, zero `CtxWF`!),
   - `trProj_inner_hasTypeCastB` (extracting inner `HasTypeCastB` via `app_inv`, zero 13-rule
     embedding!),
   - `TcDeltaCastMeta` + unconditional discharges from `WFStd3CastB` / `WFStd3B` / `TrProjCohB` /
     `noStruct` / concrete `Sort 0..8` empty environment,
   - `TcDefEqPairCastB` step/pullback algebra (`stepEqCastB_*`, `pairCastB_*`,
     `defeqCastB_pullback_pair`).
2. **`ConsumingStep2H` Handle-Replacement Algebra**:
   - `consumingStep2H_err_weaken`, `consumingStep2H_of_heapExt`, `consumingStep2H_replaceLeft`,
     `consumingStep2H_replaceRight`, `lkDecDropSafe_left_of_fresh`, `lkDecDropSafe_right_of_fresh`,
     `lkDecDropSafe_rawU_of_fresh2`, and `handlesSafe2_of_fresh2_consuming`.
3. **Frame-Polymorphic Concrete `LkLiveHeapInv` → Compiled-Spec Delta Layer**:
   - `liveExprIn_proj_ctorGet{0,1,2}_closed` (preserving `HeapClosed H S` child membership for
     `proj_match_after_delta_ok`),
   - `TcLiveHeapBackedCastH`, `tcLiveHeapBackedCastH_of_concreteHeapCore`,
     `TcLiveDeltaExternsCastH`, `TcDeltaLowerOpsCastH`, `tcDeltaLowerOpsCastH_of_liveHeap`
     (directly reusing `SF-2d`'s `tcDeltaLowerOpsH_of_liveHeap` on all 15 compiled specs!),
   - `TcLowerCicDeltaCastOpsH` and 1-line `tcLowerCicDeltaCastOpsH_of_cicInvH` directly from
     `SF-C2`'s `TcLowerCicInvH`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaCastBWpBase leaked arch imports: {arch.toList}"

private theorem heapReach_idem_sub_cb {H : LkHeapMap} {S0 S : BitVec 64 → Prop}
    (hcl : HeapClosed H S) (hsub : ∀ p, S0 p → S p) {q : BitVec 64}
    (hq : HeapReach H S0 q) : S q := by
  induction hq with
  | root h0 => exact hsub _ h0
  | step _ hch ih => exact hcl _ _ ih hch

private theorem list_eq_pair_or {α : Type} {x y p : α} :
    (∃ z ∈ [x, y], p = z) ↔ p = x ∨ p = y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

public section

/-! ## 1. 19-Rule `IsDefEqCastB` Pure Delta/Post-Delta Soundness & `TcDeltaCastMeta` -/

/-- Post-delta `.fvar` congruence directly under 19-rule `IsDefEqCastB` (ZERO `CtxWF`!). -/
theorem fvar_after_delta_isDefEqCastB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {id : LkName} {tN' sN' A : VExpr}
    (htrT : TrExprS env lkenv lps Δ (.fvar id) tN')
    (htrS : TrExprS env lkenv lps Δ (.fvar id) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A := by
  cases htrT with
  | fvar h1 =>
    cases htrS with
    | fvar h2 =>
      rw [h1] at h2
      cases Option.some.inj h2
      exact htT

/-- Post-delta `.const` congruence directly under 19-rule `IsDefEqCastB` from `TcCastMeta` +
`DefEqsConstInvB bud env` (discharged unconditionally for every `WFStd3CastB` / `WFStd3B`!). -/
theorem const_after_delta_isDefEqCastB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {nm : LkName} {l1 l2 : List LkLevel} {tN' sN' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hConst : DefEqsConstInvB bud env)
    (htrT : TrExprS env lkenv lps Δ (.const nm l1) tN')
    (htrS : TrExprS env lkenv lps Δ (.const nm l2) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hLeq : ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
      lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A := by
  cases htrT with
  | const hu1 =>
    cases htrS with
    | const hu2 =>
      have heq := hLeq _ _ hu1 hu2
      obtain ⟨ci, hc, hl1, hok⟩ := isDefEqCastB_const_inv hConst htT
      have hl2 : _ = ci.uvars := (VLevel.listEquiv_length heq).symm.trans hl1
      have hDF : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const (lkNameToVName nm) _) (.const (lkNameToVName nm) _) (ci.type.instL _) :=
        .constDF hc hl1 hl2 (lkLevelsToVLevels_wf hu1).2 (lkLevelsToVLevels_wf hu2).2 heq hok
      exact hmE.metaCast.defeq_cast hDF htT

/-- Extract `HasTypeCastB` for the projected inner term directly from `IsRecProjApp` via
`TcCastMeta.metaCast.app_inv` (zero 13-rule `VEnv.HasType → HasTypeCastB` conversion needed!). -/
theorem trProj_inner_hasTypeCastB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {snN idxN inner' innerTy proj' projTy A}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A) :
    ∃ innerTyB, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx inner' innerTyB := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfields⟩ := htrP
  obtain ⟨_, _, _, hrec⟩ := trProjFields_extract hfields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ := hrec
  rw [hEq, VExpr.apps_append] at hprojT
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at hprojT
  obtain ⟨B, _, _, hIn⟩ := hmE.metaCast.app_inv hprojT
  exact ⟨B, hIn⟩

/-- 19-rule `IsDefEqCastB` declarative delta metatheory bundle (Wave-D lift of `SF-2d`'s
`TcDeltaCicMeta`):
- `castMeta`: `SF-C2`'s `TcCastMeta` (unconditionally discharged from `WFStd3CastB` / `WFStd3B`,
  providing `defeq_cast`, `app_inv`, `pi_inv`, `sort_inv`, `tr_proj_{prop,sort,eqTy}` with ZERO
  `CtxWF` and ZERO Church-Rosser!),
- `const_inv`: `DefEqsConstInvB bud env` (unconditionally discharged from `WFStd3CastB` / `WFStd3B`
  by `wfStd3CastB_to_cum`!),
- `proj_congr`: `TrProj` congruence under `IsDefEqCastB` (discharged from `TrProjCohB` via
  `proj_congr_of_trProjCohB`, for `Prop` fields via `proj_congr_of_prop`, or unconditionally on
  1-ctor-inductive-free environments via `proj_congr_of_noStruct`). -/
structure TcDeltaCastMeta (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  castMeta : TcCastMeta InBound bud env oc lkenv
  const_inv : DefEqsConstInvB bud env
  proj_congr : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {snN : LkName} {idxN : Nat} {te' se' teTy seTy teTyB tN' sN' tProjTy sProjTy A Ts : VExpr},
    TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy →
    TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se' teTyB →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A

/-- Discharge `proj_congr` directly from `TcCastMeta` + `TrProjCohB` (using `tr_proj_prop`,
`tr_proj_sort`, or `tr_proj_eqTy` + `defeq_cast`). -/
theorem proj_congr_of_trProjCohB {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {snN : LkName} {idxN : Nat} {te' se' teTy teTyB tN' sN' tProjTy sProjTy A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hcoh : TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
      snN idxN te' se' teTy tN' sN' tProjTy sProjTy)
    (hTeSe : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se' teTyB)
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A := by
  obtain ⟨np, ni, nf, nrecs, ls1, recLs1, recLs2, ps1, ps2, idxs1, idxs2, fT1, iT1, fT2, iT2,
    m1, m2, min1, min2, uTy1, h1c, hps1, hidxs1, hps2, hidxs2, hf1, hir1, hf2, hir2,
    hmin1, hmin2, hpe1, hpe2, heTy1, hBu1, hEqTy1, hp1, hp2, hBranch⟩ := hcoh
  have he12 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se' teTy :=
    hmE.metaCast.defeq_cast hTeSe heTy1
  subst hpe1; subst hpe2
  rcases hBranch with ⟨hPT1, hPT2⟩ | ⟨u1, u2, hB1, hB2, rfl, rfl⟩ | ⟨s, hBs, hTyEq⟩
  · exact hmE.metaCast.defeq_cast
      (hmE.metaCast.tr_proj_prop h1c hps1 hidxs1 hps2 hidxs2 hf1 hir1 hf2 hir2 hmin1 hmin2
        he12 hBu1 hEqTy1 hPT1 hPT2 hp1 hp2) htT
  · exact hmE.metaCast.defeq_cast
      (hmE.metaCast.tr_proj_sort h1c hps1 hidxs1 hps2 hidxs2 hf1 hir1 hf2 hir2 hmin1 hmin2
        he12 hBu1 hB1 hB2 hEqTy1 hp1 hp2) htT
  · exact hmE.metaCast.defeq_cast
      (hmE.metaCast.tr_proj_eqTy h1c hps1 hidxs1 hps2 hidxs2 hf1 hir1 hf2 hir2 hmin1 hmin2
        he12 hBu1 hBs hEqTy1 hTyEq hp1 hp2) htT

/-- Discharge `proj_congr` directly from `TcCastMeta` for any non-recursive 1-ctor `Prop`-typed
projection pair. -/
theorem proj_congr_of_prop {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {snN : LkName} {idxN : Nat} {te' se' teTy seTy teTyB tN' sN' tProjTy sProjTy A Ts : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (htrPT : TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy)
    (htrPS : TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy)
    (h1c : ∀ iv ctorNm cv,
      lkenv.find? snN = some (.inductInfo iv) → iv.ctors = [ctorNm] →
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      iv.isRec = false ∧ oc (lkNameToVName snN) iv.numParams iv.numIndices cv.numFields 0 idxN)
    (hBu1 : ∀ uTy1 ls1 ps1 idxs1,
      env.IsDefEq lps.length Δ.toVCtx teTy
        (VExpr.apps (.const (lkNameToVName snN) ls1) (ps1 ++ idxs1)) (.sort uTy1) →
      InBound (uTy1.eval v) ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx teTyB
        (VExpr.apps (.const (lkNameToVName snN) ls1) (ps1 ++ idxs1)) (.sort uTy1))
    (hTeSe : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx te' se' teTyB)
    (hAP : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A (.sort .zero))
    (hTsP : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx Ts (.sort .zero))
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A := by
  obtain ⟨iv1, c1, cv1, _, ls1, ps1, idxs1, uTy1, _,
    hFind1, hCtors1, hCFind1, _, _, _, _, _, _, hps1, hidxs1, hEqTy1, _, hFields1⟩ := htrPT
  obtain ⟨iv2, c2, cv2, _, _, ps2, idxs2, _, _,
    hFind2, hCtors2, hCFind2, _, _, _, _, _, _, hps2, hidxs2, _, _, hFields2⟩ := htrPS
  rw [hFind1] at hFind2; injection hFind2 with hInfo; injection hInfo with hivEq; subst hivEq
  rw [hCtors1] at hCtors2; injection hCtors2 with hcEq; subst hcEq
  rw [hCFind1] at hCFind2; injection hCFind2 with hCInfo; injection hCInfo with hcvEq; subst hcvEq
  obtain ⟨hNonRec, hocMem⟩ := h1c iv1 c1 cv1 hFind1 hCtors1 hCFind1
  obtain ⟨_, _, _, _, recLs1, m1, min1, _, _, fT1, iT1,
    _, _, _, _, _, _, _, _, hf1, hnr1, hmin1, hpe1, _⟩ := trProjFields_extract hFields1
  obtain ⟨_, _, _, _, recLs2, m2, min2, _, _, fT2, iT2,
    _, _, _, _, _, _, _, _, hf2, hnr2, hmin2, hpe2, _⟩ := trProjFields_extract hFields2
  have hi1Nil : iT1 = [] := hnr1 hNonRec
  have hi2Nil : iT2 = [] := hnr2 hNonRec
  obtain ⟨hBu, hEqCast⟩ := hBu1 uTy1 ls1 ps1 idxs1 hEqTy1
  simp only [Nat.zero_add] at hmin1 hmin2
  subst hpe1; subst hpe2
  exact hmE.metaCast.tr_proj_prop hocMem hps1 hidxs1 hps2 hidxs2 hf1 (by simp [hi1Nil])
    hf2 (by simp [hi2Nil]) hmin1 hmin2 hTeSe hBu hEqCast hAP hTsP htT hsT

/-- Unconditional `proj_congr` discharge when `lkenv` has no 1-constructor inductive. -/
theorem proj_congr_of_noStruct {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hno : ∀ sn iv c, lkenv.find? sn = some (.inductInfo iv) → iv.ctors ≠ [c])
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
    {snN : LkName} {idxN : Nat} {te' teTy tN' sN' tProjTy A : VExpr}
    (htrPT : TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A := by
  obtain ⟨iv, ctorNm, _, _, _, _, _, _, _, hFind, hCtors, _⟩ := htrPT
  exact False.elim (hno snN iv ctorNm hFind hCtors)

/-- Construct `TcDeltaCastMeta` unconditionally from ANY `WFStd3CastB` + `proj_congr` (with
`castMeta` AND `DefEqsConstInvB` discharged automatically via `wfStd3CastB_to_cum`!). -/
theorem tcDeltaCastMeta_of_wfStd3CastB {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hproj : ∀ budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) →
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) →
      TcCastMeta InBound budC env oc lkenv →
      ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
        {snN : LkName} {idxN : Nat} {te' se' teTy seTy teTyB tN' sN' tProjTy sProjTy A Ts : VExpr},
      TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy →
      TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy →
      IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx te' se' teTyB →
      HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx tN' A →
      HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx sN' Ts →
      IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx tN' sN' A) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcDeltaCastMeta InBound budC env oc lkenv := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hpi, happ, hconst, hsort⟩ := wfStd3CastB_to_cum hwf
  have hmE : TcCastMeta InBound budC env oc lkenv :=
    ⟨hIB, tcEnvMetaCastB_of_wfStd3CastB_exact hwfC hpi happ hconst,
     hwfC.curIdx_lt, fun h => isDefEqCastB_sort_inv hsort h⟩
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, ⟨hmE, hconst, hproj budC hC hD hmE⟩⟩

/-- Construct `TcDeltaCastMeta` directly from ANY 13-rule `WFStd3B` + `proj_congr`. -/
theorem tcDeltaCastMeta_of_wfStd3B {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} (hIB : InBoundWf InBound) (hwf : WFStd3B InBound bud env)
    (hproj : ∀ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      (∀ c us, bud.okConst c us → budC.okConst c us) →
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) →
      TcCastMeta InBound budC env oc lkenv →
      ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
        {snN : LkName} {idxN : Nat} {te' se' teTy seTy teTyB tN' sN' tProjTy sProjTy A Ts : VExpr},
      TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy →
      TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy →
      IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx te' se' teTyB →
      HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx tN' A →
      HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx sN' Ts →
      IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx tN' sN' A) :
    ∃ budSubC budC oc,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcDeltaCastMeta InBound budC env oc lkenv := by
  obtain ⟨oc, hwfCast⟩ := wfStd3B_to_wfStd3CastB hwf
  obtain ⟨budSubC, budC, hC, hD, _, hwfC, hdm⟩ :=
    tcDeltaCastMeta_of_wfStd3CastB (lkenv := lkenv) hIB hwfCast
      (fun budC' hC' hD' hmE' => hproj budC' oc hC' hD' hmE')
  exact ⟨budSubC, budC, oc, hC, hD, hwfC, hdm⟩

/-- Concrete closed `Sort 0..8` inhabitant of `TcDeltaCastMeta` on `(Spec.VEnv.empty, {})`
(`0` extra hypotheses!). -/
theorem tcDeltaCastMeta_empty :
    ∃ budC, TcDeltaCastMeta (fun k => k ≤ 8) budC Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := by
  obtain ⟨_, budC, _, _, _, _, hdm⟩ :=
    tcDeltaCastMeta_of_wfStd3CastB (lkenv := {}) inBoundWf_le8
      (WFStd3CastB.empty (budSub := VBudget.empty) (bud := VBudget.empty) rfl (fun _ _ h => h))
      (fun _ _ _ _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} htrPT _ _ _ _ =>
        proj_congr_of_noStruct (fun _ _ _ hf => by simp [LkEnv.find?] at hf) htrPT)
  exact ⟨budC, hdm⟩

/-! ### `TcDefEqPairCastB` Step & Pullback Combinators -/

theorem stepEqCastB_refl (eE : LkExpr) (e' : VExpr) {P : Prop} : (eE = eE ∧ e' = e') ∨ P :=
  Or.inl ⟨rfl, rfl⟩

theorem stepEqCastB_trans {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {e0E e1E e2E : LkExpr} {e0' e1' e2' : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (h01 : (e1E = e0E ∧ e0' = e1') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e1' T)
    (h12 : (e2E = e1E ∧ e1' = e2') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1' e2' T) :
    (e2E = e0E ∧ e0' = e2') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e2' T := by
  rcases h01 with ⟨rfl, rfl⟩ | ⟨T, h1⟩
  · exact h12
  · rcases h12 with ⟨_, rfl⟩ | ⟨_, h2⟩
    · exact Or.inr ⟨T, h1⟩
    · exact Or.inr ⟨T, .trans h1 (hmE.metaCast.defeq_cast h2 (IsDefEqCastB.refl_r h1))⟩

theorem typedOrSortCastB_step {InBound bud env oc} {lps : List LkName} {v} {Δ : VLCtx}
    {e0E e1E : LkExpr} {e0' e1' : VExpr}
    (h0 : TcTypedOrSortCastB InBound bud env oc lps v Δ e0E e0')
    (hs : (e1E = e0E ∧ e0' = e1') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e1' T) :
    TcTypedOrSortCastB InBound bud env oc lps v Δ e1E e1' := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨T, h⟩
  · exact h0
  · exact Or.inl ⟨T, IsDefEqCastB.refl_r h⟩

theorem hasTypeCastB_step {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {e0E e1E : LkExpr} {e0' e1' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (h0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' A)
    (hs : (e1E = e0E ∧ e0' = e1') ∨
      ∃ T, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e0' e1' T) :
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1' A := by
  rcases hs with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact h0
  · exact IsDefEqCastB.refl_r (hmE.metaCast.defeq_cast h h0)

theorem pairCastB_after_step {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {a0E b0E aE bE : LkExpr} {a0' b0' a' b' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ a0E b0E a0' b0' A)
    (hA : (aE = a0E ∧ a0' = a') ∨
      ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a' Ta)
    (hB : (bE = b0E ∧ b0' = b') ∨
      ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b' Tb) :
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A := by
  rcases hpair with ⟨haA, hbT⟩ | ⟨hbA, haT⟩
  · exact Or.inl ⟨hasTypeCastB_step hmE haA hA, typedOrSortCastB_step hbT hB⟩
  · exact Or.inr ⟨hasTypeCastB_step hmE hbA hB, typedOrSortCastB_step haT hA⟩

theorem defeqCastB_pullback_pair {InBound bud env oc lkenv} {lps : List LkName} {v} {Δ : VLCtx}
    {a0E b0E aE bE : LkExpr} {a0' b0' a' b' A : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hA : (aE = a0E ∧ a0' = a') ∨
      ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' a' Ta)
    (hB : (bE = b0E ∧ b0' = b') ∨
      ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b0' b' Tb)
    (hAB : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' b0' A := by
  have h1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a0' b' A := by
    rcases hA with ⟨_, rfl⟩ | ⟨_, ha⟩
    · exact hAB
    · exact .trans (.symm (hmE.metaCast.defeq_cast (.symm ha) (IsDefEqCastB.refl_l hAB))) hAB
  rcases hB with ⟨_, rfl⟩ | ⟨_, hb⟩
  · exact h1
  · exact .trans h1 (hmE.metaCast.defeq_cast (.symm hb) (IsDefEqCastB.refl_r h1))

theorem pairCastB_left_typed_or_sort {InBound bud env oc lps v Δ aE bE a' b' A}
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A) :
    (∃ Ta, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta) ∨
      (∃ uE u', aE = .sort uE ∧ a' = .sort u' ∧ lkLevelToVLevel lps uE = some u') := by
  rcases hpair with ⟨haA, _⟩ | ⟨_, haT⟩
  · exact Or.inl ⟨A, haA⟩
  · exact haT

theorem pairCastB_right_typed_or_sort {InBound bud env oc lps v Δ aE bE a' b' A}
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A) :
    (∃ Tb, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb) ∨
      (∃ uE u', bE = .sort uE ∧ b' = .sort u' ∧ lkLevelToVLevel lps uE = some u') :=
  pairCastB_left_typed_or_sort hpair.symm

theorem pairCastB_left_typed_of_ne_sort {InBound bud env oc lps v Δ aE bE a' b' A}
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hna : ∀ uE, aE ≠ .sort uE) :
    ∃ Ta, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta := by
  rcases pairCastB_left_typed_or_sort hpair with h | ⟨uE, _, hEq, _⟩
  · exact h
  · exact False.elim (hna uE hEq)

theorem pairCastB_right_typed_of_ne_sort {InBound bud env oc lps v Δ aE bE a' b' A}
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hnb : ∀ uE, bE ≠ .sort uE) :
    ∃ Tb, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb :=
  pairCastB_left_typed_of_ne_sort hpair.symm hnb

theorem foldl_app_const_ne_sort {nm : LkName} {ls : List LkLevel} :
    ∀ {args : List LkExpr} {uE : LkLevel},
      args.foldl LkExpr.app (LkExpr.const nm ls) ≠ LkExpr.sort uE
  | [], _, h => by cases h
  | a :: rest, uE, h => by
    have hdec := congrArg (fun e => (lkExprAppDecomp e).1) h
    rw [lkExprAppDecomp_foldl_const] at hdec
    cases hdec

/-! ## 2. `ConsumingStep2H` Handle-Replacement & Drop Algebra -/

theorem lkDecStep_anti_castB {S1 S2 : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S1 p → S2 p) (h : LkDecStep S2 o H H') : LkDecStep S1 o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

theorem consumingStep2H_err_weaken {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {a b a1 b1 : BitVec 64} {err : BitVec 32}
    (h : ConsumingStep2H S H H' a b a1 b1 0#32) :
    ConsumingStep2H S H H' a b a1 b1 err :=
  ⟨h.1, fun S0 hs hfp0 hS0 hhs hab hba =>
    let ⟨h1, h2⟩ := h.2 S0 hs hfp0 hS0 hhs hab hba
    ⟨h1, fun _ => h2 rfl⟩⟩

theorem consumingStep2H_of_heapExt {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {a b : BitVec 64} {err : BitVec 32} (hext : LkHeapExt H H') :
    ConsumingStep2H S H H' a b a b err :=
  ⟨hext.1.to_on, fun _ _ _ _ _ hab hba =>
    ⟨lkHandlesSafe_mono_ext hext hab, fun _ => lkHandlesSafe_mono_ext hext hba⟩⟩

/-- Extract `LkDecDropSafe` for replacing the left handle `a` with freshly owned `a1`. -/
theorem lkDecDropSafe_left_of_fresh {H H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b a1 : BitVec 64}
    (hfp : LiveFootprint H S) (hwf1 : LkHeapWf H1) (hnd1 : LkHeapNoDanglingH H1)
    (hab : LkHandlesSafe H S [a, b])
    (hfrA1 : FreshOwnedH H H1 (HeapReach H (fun p => S p ∨ p = a ∨ p = b)) a1) :
    LkDecDropSafe H1 (HeapReach H1 (fun p => S p ∨ p = a1 ∨ p = b)) a := by
  have hSafe : LkHandlesSafe H1 S [a, a1, b] :=
    hfrA1.2.2 S [a] [b] hfp (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (fun x hx => by
        simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · exact TwoZoneReach.root (Or.inr (Or.inr rfl))) hab
  have h0 := (hSafe H1 hwf1 hnd1 (LkHeapExt.refl H1)).1
  have hEq : (fun p => S p ∨ ∃ z ∈ [a1, b], p = z) = (fun p => S p ∨ p = a1 ∨ p = b) := by
    funext p; exact propext (or_congr_right list_eq_pair_or)
  rwa [hEq] at h0

/-- Extract `LkDecDropSafe` for replacing the right handle `b` with freshly owned `b1`. -/
theorem lkDecDropSafe_right_of_fresh {H H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b b1 : BitVec 64}
    (hfp : LiveFootprint H S) (hwf1 : LkHeapWf H1) (hnd1 : LkHeapNoDanglingH H1)
    (hba : LkHandlesSafe H S [b, a])
    (hfrB1 : FreshOwnedH H H1 (HeapReach H (fun p => S p ∨ p = a ∨ p = b)) b1) :
    LkDecDropSafe H1 (HeapReach H1 (fun p => S p ∨ p = a ∨ p = b1)) b := by
  have hSafe : LkHandlesSafe H1 S [b, a, b1] :=
    hfrB1.2.2 S [b, a] [] hfp (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (fun x hx => by
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))) hba
  have h0 := (hSafe H1 hwf1 hnd1 (LkHeapExt.refl H1)).1
  have hEq : (fun p => S p ∨ ∃ z ∈ [a, b1], p = z) = (fun p => S p ∨ p = a ∨ p = b1) := by
    funext p; exact propext (or_congr_right list_eq_pair_or)
  rwa [hEq] at h0

/-- Replace the left owned handle `a` with freshly owned `a1` (protecting `S ∪ {a, b}`) and drop
`a` (protecting `S ∪ {a1, b}`): yields full `ConsumingStep2H S H H2 a b a1 b 0#32` for ALL outer
caller handle lists `hs`! -/
theorem consumingStep2H_replaceLeft {H H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b a1 : BitVec 64}
    (hwf1 : LkHeapWf H1) (hnd1 : LkHeapNoDanglingH H1)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfrA1 : FreshOwnedH H H1 (HeapReach H (fun p => S p ∨ p = a ∨ p = b)) a1)
    (hst : LkDecStep (HeapReach H1 (fun p => S p ∨ p = a1 ∨ p = b)) a H1 H2) :
    ConsumingStep2H S H H2 a b a1 b 0#32 := by
  let S1 : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = a ∨ p = b)
  let S2 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a1 ∨ p = b)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsub2 : ∀ p, S p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hcl2 : HeapClosed H1 S2 := heapClosed_reach H1 _
  refine ⟨LkHeapLeOn.trans (LkHeapLeOn.anti hSsub1 hfrA1.1.1) (LkHeapLeOn.anti hSsub2 hst.1),
    fun S0 hs hfp0 hS0 hhs hab _ => ?_⟩
  have hin1 : ∀ x ∈ [a] ++ (b :: hs), S1 x := fun x hx => by
    simp only [List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
    · exact hSsub1 x (hhs x hx')
  have hSafe1 : LkHandlesSafe H1 S0 (a :: a1 :: b :: hs) :=
    hfrA1.2.2 S0 [a] (b :: hs) hfp0 (fun p hp => hSsub1 p (hS0 p hp)) hin1 hab
  have hsubA1B : ∀ q, HeapReach H1 (fun p => S0 p ∨ ∃ z ∈ a1 :: b :: hs, p = z) q → S2 q :=
    fun _ hq => heapReach_idem_sub_cb hcl2 (fun p hp => by
      rcases hp with h0p | ⟨z, hz, rfl⟩
      · exact hSsub2 p (hS0 p h0p)
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
          · exact hSsub2 p (hhs p hz2)) hq
  have hOut1 : LkHandlesSafe H2 S0 (a1 :: b :: hs) :=
    (hSafe1 H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H2 hwf2 hnd2 (lkDecStep_anti_castB hsubA1B hst)
  have hin2 : ∀ x ∈ [a, b] ++ hs, S1 x := fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
    · exact hSsub1 x (hhs x hx')
  have hSafe2 : LkHandlesSafe H1 S0 (a :: b :: a1 :: hs) :=
    hfrA1.2.2 S0 [a, b] hs hfp0 (fun p hp => hSsub1 p (hS0 p hp)) hin2 hab
  have hsubBA1 : ∀ q, HeapReach H1 (fun p => S0 p ∨ ∃ z ∈ b :: a1 :: hs, p = z) q → S2 q :=
    fun _ hq => heapReach_idem_sub_cb hcl2 (fun p hp => by
      rcases hp with h0p | ⟨z, hz, rfl⟩
      · exact hSsub2 p (hS0 p h0p)
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · exact hSsub2 p (hhs p hz2)) hq
  have hOut2 : LkHandlesSafe H2 S0 (b :: a1 :: hs) :=
    (hSafe2 H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H2 hwf2 hnd2 (lkDecStep_anti_castB hsubBA1 hst)
  exact ⟨hOut1, fun _ => hOut2⟩

/-- Symmetric right-handle replacement: replace `b` with freshly owned `b1` (protecting
`S ∪ {a, b}`) and drop `b` (protecting `S ∪ {a, b1}`): yields
`ConsumingStep2H S H H2 a b a b1 0#32`! -/
theorem consumingStep2H_replaceRight {H H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b b1 : BitVec 64}
    (hwf1 : LkHeapWf H1) (hnd1 : LkHeapNoDanglingH H1)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfrB1 : FreshOwnedH H H1 (HeapReach H (fun p => S p ∨ p = a ∨ p = b)) b1)
    (hst : LkDecStep (HeapReach H1 (fun p => S p ∨ p = a ∨ p = b1)) b H1 H2) :
    ConsumingStep2H S H H2 a b a b1 0#32 := by
  let S1 : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = a ∨ p = b)
  let S2 : BitVec 64 → Prop := HeapReach H1 (fun p => S p ∨ p = a ∨ p = b1)
  have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsub2 : ∀ p, S p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hcl2 : HeapClosed H1 S2 := heapClosed_reach H1 _
  refine ⟨LkHeapLeOn.trans (LkHeapLeOn.anti hSsub1 hfrB1.1.1) (LkHeapLeOn.anti hSsub2 hst.1),
    fun S0 hs hfp0 hS0 hhs _ hba => ?_⟩
  have hin1 : ∀ x ∈ [b, a] ++ hs, S1 x := fun x hx => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
    · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · exact hSsub1 x (hhs x hx')
  have hSafe1 : LkHandlesSafe H1 S0 (b :: a :: b1 :: hs) :=
    hfrB1.2.2 S0 [b, a] hs hfp0 (fun p hp => hSsub1 p (hS0 p hp)) hin1 hba
  have hsubAB1 : ∀ q, HeapReach H1 (fun p => S0 p ∨ ∃ z ∈ a :: b1 :: hs, p = z) q → S2 q :=
    fun _ hq => heapReach_idem_sub_cb hcl2 (fun p hp => by
      rcases hp with h0p | ⟨z, hz, rfl⟩
      · exact hSsub2 p (hS0 p h0p)
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
          · exact hSsub2 p (hhs p hz2)) hq
  have hOut1 : LkHandlesSafe H2 S0 (a :: b1 :: hs) :=
    (hSafe1 H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H2 hwf2 hnd2 (lkDecStep_anti_castB hsubAB1 hst)
  have hin2 : ∀ x ∈ [b] ++ (a :: hs), S1 x := fun x hx => by
    simp only [List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
    · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · exact hSsub1 x (hhs x hx')
  have hSafe2 : LkHandlesSafe H1 S0 (b :: b1 :: a :: hs) :=
    hfrB1.2.2 S0 [b] (a :: hs) hfp0 (fun p hp => hSsub1 p (hS0 p hp)) hin2 hba
  have hsubB1A : ∀ q, HeapReach H1 (fun p => S0 p ∨ ∃ z ∈ b1 :: a :: hs, p = z) q → S2 q :=
    fun _ hq => heapReach_idem_sub_cb hcl2 (fun p hp => by
      rcases hp with h0p | ⟨z, hz, rfl⟩
      · exact hSsub2 p (hS0 p h0p)
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · exact hSsub2 p (hhs p hz2)) hq
  have hOut2 : LkHandlesSafe H2 S0 (b1 :: a :: hs) :=
    (hSafe2 H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H2 hwf2 hnd2 (lkDecStep_anti_castB hsubB1A hst)
  exact ⟨hOut1, fun _ => hOut2⟩

/-- Extract `LkDecDropSafe H2 (HeapReach H2 (S1 ∪ {rawW})) rawU` after creating `rawU` then `rawW`
(used inside `mTcUnfoldWhnfCore` right before `freshOwnedH_drop_keep_other`). -/
theorem lkDecDropSafe_rawU_of_fresh2 {H H1 H2 : LkHeapMap} {S1 : BitVec 64 → Prop}
    {rawU rawW : BitVec 64}
    (hfpS1 : LiveFootprint H S1) (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hfrU : FreshOwnedH H H1 S1 rawU)
    (hfrW : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S1 p ∨ p = rawU)) rawW) :
    LkDecDropSafe H2 (HeapReach H2 (fun p => S1 p ∨ p = rawW)) rawU := by
  have hSafe1 : LkHandlesSafe H1 S1 [rawU] := lkHandlesSafe_singleton_of_fresh hfpS1 hfrU
  have hfp1 : LiveFootprint H1 S1 := liveFootprint_mono_on hfpS1 hfrU.1.1
  have hSafe2 : LkHandlesSafe H2 S1 [rawU, rawW] :=
    hfrW.2.2 S1 [rawU] [] hfp1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (fun x hx => by simp only [List.append_nil, List.mem_singleton] at hx; subst hx
                      exact TwoZoneReach.root (Or.inr rfl)) hSafe1
  have h0 := (hSafe2 H2 hwf2 hnd2 (LkHeapExt.refl H2)).1
  have hEq : (fun p => S1 p ∨ ∃ z ∈ [rawW], p = z) = (fun p => S1 p ∨ p = rawW) := by
    funext p; simp only [List.mem_singleton, exists_eq_left]
  rwa [hEq] at h0

/-- Recover `LkHandlesSafe H3 S [a1, b1]` and `[b1, a1]` from two `FreshOwnedH` handles followed by
a `ConsumingStep2H` transition. -/
theorem handlesSafe2_of_fresh2_consuming_castB {H0 H1 H2 H3 : LkHeapMap} {S : BitVec 64 → Prop}
    {a b a1 b1 : BitVec 64} {err : BitVec 32}
    (hfp0 : LiveFootprint H0 S)
    (hfrA : FreshOwnedH H0 H1 S a)
    (hfrB : FreshOwnedH H1 H2 (HeapReach H1 (fun p => S p ∨ p = a)) b)
    (hc : ConsumingStep2H S H2 H3 a b a1 b1 err) :
    LkHandlesSafe H3 S [a1, b1] ∧ (err = 0#32 → LkHandlesSafe H3 S [b1, a1]) := by
  let Sa := HeapReach H1 (fun p => S p ∨ p = a)
  have hSsubA : ∀ p, S p → Sa p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have haSa : Sa a := TwoZoneReach.root (Or.inr rfl)
  have hSafe1 : LkHandlesSafe H1 S [a] := lkHandlesSafe_singleton_of_fresh hfp0 hfrA
  have hfp1 := liveFootprint_mono_on hfp0 hfrA.1.1
  have hSafe2ab : LkHandlesSafe H2 S [a, b] := by
    simpa only [List.singleton_append] using hfrB.2.2 S [a] [] hfp1 hSsubA
      (fun x hx => by simp only [List.append_nil, List.mem_singleton] at hx; subst hx; exact haSa)
      hSafe1
  have hSafe2ba : LkHandlesSafe H2 S [b, a] := by
    simpa only [List.nil_append] using hfrB.2.2 S [] [a] hfp1 hSsubA
      (fun x hx => by simp only [List.nil_append, List.mem_singleton] at hx; subst hx; exact haSa)
      hSafe1
  have hfp2 := liveFootprint_mono_on hfp1 (LkHeapLeOn.anti hSsubA hfrB.1.1)
  exact hc.2 S [] hfp2 (fun _ h => h) (fun _ h => nomatch h) hSafe2ab hSafe2ba

/-! ## 3. Frame-Polymorphic Concrete `LkLiveHeapInv` → Compiled-Spec Delta Layer -/

/-- Child-closedness-preserving `.proj` field-0 `lkCtorGetSpec` directly from `LkLiveHeapInv`. -/
theorem liveExprIn_proj_ctorGet0_closed {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ sp, (∀ {S}, HeapClosed H S → S p → S sp) → LiveNameIn H sp sn → Q (sp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, hsn, _, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide)
    (hQ sp (fun hcl hSp => hcl p sp hSp (Or.inl ⟨11, [sp, ip, ep], _, hc, by simp⟩)) hsn)

/-- Child-closedness-preserving `.proj` field-1 `lkCtorGetSpec` directly from `LkLiveHeapInv`. -/
theorem liveExprIn_proj_ctorGet1_closed {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ ip, (∀ {S}, HeapClosed H S → S p → S ip) → LiveNatIn H ip idx → Q (ip, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, _, hidx, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide)
    (hQ ip (fun hcl hSp => hcl p ip hSp (Or.inl ⟨11, [sp, ip, ep], _, hc, by simp⟩)) hidx)

/-- Child-closedness-preserving `.proj` field-2 `lkCtorGetSpec` directly from `LkLiveHeapInv`. -/
theorem liveExprIn_proj_ctorGet2_closed {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ ep, (∀ {S}, HeapClosed H S → S p → S ep) → LiveExprIn H ep e → Q (ep, ()) m) :
    lkCtorGetSpec (p, 2#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, _, _, he'⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 2) (by simp) (by decide)
    (hQ ep (fun hcl hSp => hcl p ep hSp (Or.inl ⟨11, [sp, ip, ep], _, hc, by simp⟩)) he')

/-- Frame-polymorphic `LkLiveHeapInv` backing contract (lifting `SF-2d`'s `TcLiveHeapBackedH`
directly to polymorphic `(Frame : Type)`). -/
structure TcLiveHeapBackedCastH (Frame : Type) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  inv_live : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    LkLiveHeapInv rt H m ∧ LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
    ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envP ⋆ R) m

theorem TcLiveHeapBackedCastH.atFrame {Frame : Type} {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hb : TcLiveHeapBackedCastH Frame rt pool st tc invH) (Fr : Frame) :
    TcLiveHeapBackedH rt pool st tc (fun H Δ lps k m => invH H Fr Δ lps k m) where
  inv_live := fun hm => hb.inv_live hm

theorem tcLiveHeapBackedCastH_of_concreteHeapCore {Frame : Type} {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hinv : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
      LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
      ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m) :
    TcLiveHeapBackedCastH Frame rt pool st tc invH where
  inv_live := fun hm =>
    (tcLiveHeapBackedH_of_concreteHeapCore (invH := fun H Δ lps k m => invH H _ Δ lps k m)
      (fun hm0 => hinv hm0)).inv_live hm

/-- Frame-polymorphic compiled lower-layer specs (`15` real C0 specs, lifting `SF-2d`'s
`TcLiveDeltaExternsH` directly to polymorphic `(Frame : Type)`). -/
structure TcLiveDeltaExternsCastH (Frame : Type) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (SLevEqv : Spec [i64, i64, i64, i64] [i32])
    (SFind : Spec [i64, i64, i64, i64] [i64]) (Γext : Env) : Prop where
  ctorGet_spec : Γext.Has "lk_ctor_get" lkCtorGetSpec
  tag_spec : Γext.Has "lk_obj_tag" lkObjTagSpec
  nameEq_spec : Γext.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec
  natBeq_spec : Γext.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec
  getAppFn_spec : Γext.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec
  cinfoName_spec : Γext.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0)
  cinfoHints_spec : Γext.Has "lk_cinfo_hints" lkCinfoHintsSpec
  rhCompare_spec : Γext.Has "lk_rh_compare" lkRhCompareSpec
  rhIsRegular_spec : Γext.Has "lk_rh_is_regular" (lkRhIsTagSpec 2#32)
  levelListEquiv_spec : Γext.Has "lk_tc_level_list_equiv" (lkTcLevelListEquivSpec SLevEqv)
  isDelta_spec : Γext.Has "lk_tc_is_delta" (lkTcIsDeltaSpec SFind)
  levEqv_ok : ∀ H Fr Δ lps k q1 q2 u1 u2 m (Q' : Post [i32]),
    invH H Fr Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveLevelIn H q1 u1 → LiveLevelIn H q2 u2 →
    lkLevelSize u1 < 2 ^ 60 → lkLevelSize u2 < 2 ^ 60 →
    (∀ r H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
        lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
      Q' (r, ()) m') →
    lkCps SLevEqv (rt, pool, q1, q2, ()) Q' m
  setErr_cps_spec : ∀ H Fr Δ lps k m (Q' : Post []), invH H Fr Δ lps k m →
    (∀ H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → Q' () m') →
    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m
  envFind_ok : ∀ H Fr Δ lps k envP nmP nm m (Q' : Post [i64]),
    invH H Fr Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R) m) →
    envP ≠ 0#64 → LiveNameIn H nmP nm →
    (∀ ci H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nm) →
      Q' (ci, ()) m') →
    lkCps SFind (rt, pool, envP, nmP, ()) Q' m
  psetContains_fail_ok : ∀ H Fr Δ lps k a b aE bE m (Q : Post [i32]),
    invH H Fr Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)

theorem TcLiveDeltaExternsCastH.atFrame {Frame : Type} {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {SLevEqv SFind Γext}
    (he : TcLiveDeltaExternsCastH Frame rt pool st tc invH SLevEqv SFind Γext) (Fr : Frame) :
    TcLiveDeltaExternsH rt pool st tc (fun H Δ lps k m => invH H Fr Δ lps k m)
      SLevEqv SFind Γext where
  ctorGet_spec := he.ctorGet_spec
  tag_spec := he.tag_spec
  nameEq_spec := he.nameEq_spec
  natBeq_spec := he.natBeq_spec
  getAppFn_spec := he.getAppFn_spec
  cinfoName_spec := he.cinfoName_spec
  cinfoHints_spec := he.cinfoHints_spec
  rhCompare_spec := he.rhCompare_spec
  rhIsRegular_spec := he.rhIsRegular_spec
  levelListEquiv_spec := he.levelListEquiv_spec
  isDelta_spec := he.isDelta_spec
  levEqv_ok := fun H Δ lps k => he.levEqv_ok H Fr Δ lps k
  setErr_cps_spec := fun H Δ lps k => he.setErr_cps_spec H Fr Δ lps k
  envFind_ok := fun H Δ lps k => he.envFind_ok H Fr Δ lps k
  psetContains_fail_ok := fun H Δ lps k => he.psetContains_fail_ok H Fr Δ lps k

/-- Frame-polymorphic concrete delta lower-layer extern bundle (`15` delta-specific externs +
child-closedness on `ctorGet_proj{0,1,2}`), discharged directly from `TcLiveHeapBackedCastH` +
`TcLiveDeltaExternsCastH` via `SF-2d`'s `tcDeltaLowerOpsH_of_liveHeap`! -/
structure TcDeltaLowerOpsCastH (Frame : Type) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env) : Prop where
  inv_wf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_ptrs : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    ∃ envP R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R) m
  ctorGet_const0 : ∀ H Fr Δ lps k o nm ls m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o (.const nm ls) →
    (∀ v, LiveNameIn H v nm → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_const1 : ∀ H Fr Δ lps k o nm ls m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o (.const nm ls) →
    (∀ v, LiveLevelsIn H v ls → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 1#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_fvar0 : ∀ H Fr Δ lps k o id m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o (.fvar id) →
    (∀ v, LiveNameIn H v id → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_proj0 : ∀ H Fr Δ lps k o sn i e m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o (.proj sn i e) →
    (∀ v, (∀ {S}, HeapClosed H S → S o → S v) → LiveNameIn H v sn → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_proj1 : ∀ H Fr Δ lps k o sn i e m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o (.proj sn i e) →
    (∀ v, (∀ {S}, HeapClosed H S → S o → S v) → LiveNatIn H v i → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 1#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_proj2 : ∀ H Fr Δ lps k o sn i e m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o (.proj sn i e) →
    (∀ v, (∀ {S}, HeapClosed H S → S o → S v) → LiveExprIn H v e → Q (v, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (o, 2#32, ()) m Q (fun _ _ _ _ => False)
  tag_expr_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE → Q (BitVec.ofNat 32 (lkExprTag eE), ()) m →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ H Fr Δ lps k pool' a b n1 n2 m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveNameIn H a n1 → LiveNameIn H b n2 →
    (∀ r, (r ≠ 0#32 → n1 = n2) → Q (r, ()) m) →
    Γext "lk_name_eq" t3 [i32] (pool', a, b, ()) m Q (fun _ _ _ _ => False)
  natBeq_ok : ∀ H Fr Δ lps k pool' a b i1 i2 m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H a i1 → LiveNatIn H b i2 →
    (∀ r, (r ≠ 0#64 → i1 = i2) → Q (r, ()) m) →
    Γext "lk_nat_beq" t3 t1 (pool', a, b, ()) m Q (fun _ _ _ _ => False)
  levelListEquiv_ok : ∀ H Fr Δ lps k tl sl l1 l2 m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveLevelsIn H tl l1 → LiveLevelsIn H sl l2 →
    (∀ r H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') →
    Γext "lk_tc_level_list_equiv" t3 [i32] (tc, tl, sl, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ f, LiveExprIn H f (lkExprAppDecomp eE).1 → Q (f, ()) m) →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  isDelta_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ ci H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ (ciV : LkConstInfo) (nm : LkName) (ls : List LkLevel) (args : List LkExpr),
        LiveCInfoIn H' ci ciV ∧ eE = args.foldl .app (.const nm ls) ∧ ciV.name = nm) →
      Q (ci, ()) m') →
    Γext "lk_tc_is_delta" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  cinfoName_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post t1), invH H Fr Δ lps k m → LiveCInfoIn H ci ciV →
    (∀ nm, LiveNameIn H nm ciV.name → Q (nm, ()) m) →
    Γext "lk_cinfo_name" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoHints_ok : ∀ H Fr Δ lps k ci ciV m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci ciV →
    (∀ hp, (∃ rh, LiveRhIn H hp rh) → Q (hp, ()) m) →
    Γext "lk_cinfo_hints" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  rhCompare_ok : ∀ H Fr Δ lps k h1 h2 rh1 rh2 m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveRhIn H h1 rh1 → LiveRhIn H h2 rh2 →
    (∀ r, Q (r, ()) m) →
    Γext "lk_rh_compare" t2 [i32] (h1, h2, ()) m Q (fun _ _ _ _ => False)
  rhIsRegular_ok : ∀ H Fr Δ lps k h rh m (Q : Post [i32]), invH H Fr Δ lps k m → LiveRhIn H h rh →
    (∀ r, Q (r, ()) m) →
    Γext "lk_rh_is_regular" t1 [i32] (h, ()) m Q (fun _ _ _ _ => False)
  psetContains_fail_ok : ∀ H Fr Δ lps k a b aE bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)

/-- **Frame-Polymorphic Concrete `LkLiveHeapInv` Discharge of `TcDeltaLowerOpsCastH`**:
directly reuses `SF-2d`'s `tcDeltaLowerOpsH_of_liveHeap` on ALL 15 real compiled C0 specs plus
child-closedness on `ctorGet_proj{0,1,2}`! -/
theorem tcDeltaLowerOpsCastH_of_liveHeap {Frame : Type} {rt pool st tc : BitVec 64}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {SLevEqv SFind} {Γext : Env}
    (hb : TcLiveHeapBackedCastH Frame rt pool st tc invH)
    (he : TcLiveDeltaExternsCastH Frame rt pool st tc invH SLevEqv SFind Γext) :
    TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext where
  inv_wf := fun {_ Fr _ _ _ _} hm =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).inv_wf hm
  inv_noDangling := fun {_ Fr _ _ _ _} hm =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).inv_noDangling hm
  inv_ptrs := fun {_ Fr _ _ _ _} hm =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).inv_ptrs hm
  ctorGet_const0 := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).ctorGet_const0 H Δ lps k
  ctorGet_const1 := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).ctorGet_const1 H Δ lps k
  ctorGet_fvar0 := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).ctorGet_fvar0 H Δ lps k
  ctorGet_proj0 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_proj_ctorGet0_closed (hb.inv_live hm).1 hd hQ)
  ctorGet_proj1 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_proj_ctorGet1_closed (hb.inv_live hm).1 hd hQ)
  ctorGet_proj2 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
    he.ctorGet_spec _ _ _ _ (liveExprIn_proj_ctorGet2_closed (hb.inv_live hm).1 hd hQ)
  tag_expr_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).tag_expr_ok H Δ lps k
  nameEq_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).nameEq_ok H Δ lps k
  natBeq_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).natBeq_ok H Δ lps k
  levelListEquiv_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).levelListEquiv_ok H Δ lps k
  getAppFn_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).getAppFn_ok H Δ lps k
  isDelta_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).isDelta_ok H Δ lps k
  cinfoName_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).cinfoName_ok H Δ lps k
  cinfoHints_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).cinfoHints_ok H Δ lps k
  rhCompare_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).rhCompare_ok H Δ lps k
  rhIsRegular_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).rhIsRegular_ok H Δ lps k
  psetContains_fail_ok := fun H Fr Δ lps k =>
    (tcDeltaLowerOpsH_of_liveHeap (hb.atFrame Fr) (he.atFrame Fr)).psetContains_fail_ok H Δ lps k

/-- Minimal frame-polymorphic TypeChecker runtime/state externs needed alongside
`TcDeltaLowerOpsCastH` to prove all 6 19-rule `IsDefEqCastB` delta/post-delta WPs
(discharged in 1 line from `SF-C2`'s `TcLowerCicInvH` via `tcLowerCicDeltaCastOpsH_of_cicInvH`!). -/
structure TcLowerCicDeltaCastOpsH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env) : Prop where
  inv_mono : ∀ {H Fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H Fr Δ lps k1 m → invH H Fr Δ lps k2 m
  inv_wf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_err : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_fuel : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ fl R, (cell64 (tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m' →
        invH H Fr Δ lps (fl.toNat - 1) m')
  setErr_ok : ∀ H S Fr Δ lps k c m (Q : Post []), invH H Fr Δ lps k m → LiveFootprint H S →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, 0#64, 0#64, 0#64, ()) m Q
      (fun _ _ _ _ => False)
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ H Fr Δ lps k m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H S Fr Δ lps k a b aE bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  psetInsert_fail_ok : ∀ H S Fr Δ lps k a b aE bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_insert" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ H Fr Δ lps k idxNat n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H idxNat n →
    (∀ idx m', invH H Fr Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxNat, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ nxt H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → FreshOwnedH H H' S nxt ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    Γext "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)

/-- Direct zero-boilerplate projection from `SF-C2`'s `TcLowerCicInvH` into
`TcLowerCicDeltaCastOpsH`! -/
theorem tcLowerCicDeltaCastOpsH_of_cicInvH
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext) :
    TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  inv_mono := hs.inv_mono
  inv_wf := hs.inv_wf
  inv_noDangling := hs.inv_noDangling
  inv_err := hs.inv_err
  inv_fuel := hs.inv_fuel
  setErr_ok := fun H S Fr Δ lps k c m Q hm hfp hQ =>
    hs.setErr_ok H S Fr Δ lps k c 0#64 0#64 0#64 m Q hm hfp
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hQ
  inc_ok := hs.inc_ok
  dec_scalar_ok := hs.dec_scalar_ok
  dec_drop_ok := hs.dec_drop_ok
  exprEqv_ok := fun H S Fr Δ lps k a b aE bE m Q hm hfp ha hb hQ =>
    hs.exprEqv_ok H S Fr Δ lps k a b aE bE m Q hm hfp ha hb fun r H' m' hbr hm' _ =>
      hQ r H' m' hbr hm'
  psetInsert_fail_ok := fun H S Fr Δ lps k a b aE bE m Q hm hfp ha hb hQ =>
    hs.psetInsert_ok H S Fr Δ lps k (st + 184#64) a aE b bE m Q hm hfp ha hb (Or.inr rfl)
      fun (r, ()) H' m' hbr hm' => hQ r H' m' hbr hm'
  toProjIdx_ok := hs.toProjIdx_ok
  unfoldDef_sound := hs.unfoldDef_sound

/-! ## 4. Callee Aliases, Framed CPS Combinators, & Post-Delta / `try_unfold_proj_app` WPs -/

/-- Framed callee contract for `lean__tc_quick_is_def_eq` matching `TcLowerDefEqInvH`. -/
@[expose] def TcCalleeQuickDefEqH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
    LiveFootprint H0 S0 → S0 x → S0 y → LiveExprIn H0 x xE → LiveExprIn H0 y yE →
    lkExprLC xE → lkExprLC yE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
    TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
    TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
    (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (ok = true → r = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
      Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed callee contract for `lean__tc_is_def_eq_args` matching `TcLowerDefEqInvH`. -/
@[expose] def TcCalleeDefEqArgsH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x y xE yE x' y' T m' Q'}, invH H0 Fr0 Δ lps k m' →
    LiveFootprint H0 S0 → S0 x → S0 y → SameAppHeadH lps H0 x y →
    LiveExprIn H0 x xE → LiveExprIn H0 y yE → lkExprLC xE → lkExprLC yE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ xE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ yE →
    TrExprS env lkenv lps Δ xE x' → TrExprS env lkenv lps Δ yE y' →
    TcDefEqPairCastB InBound bud env oc lps v Δ xE yE x' y' T →
    (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' y' T) →
      Q' (ok, eq, err, ()) m'') →
    Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed callee contract for `lean__tc_try_unfold_proj_app` (typed), matching `TcLowerDefEqInvH`.
-/
@[expose] def TcCalleeUnfoldProjH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
    (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
      Q' (ok, hv, r, err, ()) m'') →
    Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Postcondition shape for `lean__tc_lazy_delta_reduction_step` matching `TcLowerDefEqInvH`. -/
@[expose] def TcDeltaStepPostH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (H : LkHeapMap) (S : BitVec 64 → Prop) (Fr : Frame) (k : Nat) (Δ : VLCtx)
    (lps : List LkName) (v : Nat → Nat) (a b : BitVec 64) (aE bE : LkExpr)
    (a' b' A : VExpr) (Q : Post tDeltaRes) : Prop :=
  ∀ a1 b1 st err H' m', ConsumingStep2H S H H' a b a1 b1 err → invH H' Fr Δ lps k m' →
    LkLiveObjAtH H' b1 →
    (err = 0#32 →
      (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∧
      (st ≠ 2#32 →
        ∃ a1E b1E a1' b1',
          LiveExprIn H' a1 a1E ∧ LiveExprIn H' b1 b1E ∧ lkExprLC a1E ∧ lkExprLC b1E ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ a1E ∧
          TrExprCohSub InBound bud env oc lkenv lps v Δ b1E ∧
          TrExprS env lkenv lps Δ a1E a1' ∧ TrExprS env lkenv lps Δ b1E b1' ∧
          ((a1E = aE ∧ a' = a1') ∨
            ∃ Ta, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' Ta) ∧
          ((b1E = bE ∧ b' = b1') ∨
            ∃ Tb, IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' Tb))) →
    Q (a1, b1, st, err, ()) m'

/-- Framed callee contract for `lean__tc_lazy_delta_reduction_step` inside
`lazy_delta_proj_realizes` (exact `st ≠ 2#32 →` polarity!). -/
@[expose] def TcCalleeLazyDeltaStepH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 k' a b aE bE a' b' T1 T2 m' Q'}, k' ≤ k → invH H0 Fr0 Δ lps k' m' →
    LiveFootprint H0 S0 → LiveExprIn H0 a aE → LiveExprIn H0 b bE → lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' T1 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' T2 →
    LkHandlesSafe H0 S0 [a, b] → LkHandlesSafe H0 S0 [b, a] →
    (∀ a1 b1 st err H1 m'', ConsumingStep2H S0 H0 H1 a b a1 b1 err → invH H1 Fr0 Δ lps k' m'' →
      LkLiveObjAtH H1 b1 →
      (err = 0#32 →
        (st = 2#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' T1) ∧
        (st ≠ 2#32 →
          ∃ a1' b1', denVOfHC InBound bud env oc lkenv lps v H1 Δ a1 a1' ∧
            denVOfHC InBound bud env oc lkenv lps v H1 Δ b1 b1' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' a1' T1 ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx b' b1' T2)) →
      Q' (a1, b1, st, err, ()) m'') →
    Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
      (fun _ _ _ _ => False)

/-- Framed callee contract for `lk_tc_reduce_proj_core` inside `lazy_delta_proj_realizes`. -/
@[expose] def TcCalleeReduceProjCoreH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 k' c sn0 idx0 snN0 idxN0 inner' innerTy innerTyB c' proj' projTy T m' Q'},
    k' ≤ k → invH H0 Fr0 Δ lps k' m' → LiveFootprint H0 S0 → S0 c →
    denVOfHC InBound bud env oc lkenv lps v H0 Δ c c' → LiveNameIn H0 sn0 snN0 →
    idx0.toNat = idxN0 →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' c' innerTyB →
    TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' T →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k' m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj' r' T) →
      Q' (r, ()) m'') →
    Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed callee contract for `lean__tc_is_def_eq_core` inside `lazy_delta_proj_realizes`. -/
@[expose] def TcCalleeDefEqCoreH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 k' a b aE bE a' b' T m' Q'}, k' ≤ k → invH H0 Fr0 Δ lps k' m' →
    LiveFootprint H0 S0 → S0 a → S0 b → LiveExprIn H0 a aE → LiveExprIn H0 b bE →
    lkExprLC aE → lkExprLC bE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ aE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ bE →
    TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
    TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' T →
    (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k' m'' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' T) →
      Q' (ok, eq, err, ()) m'') →
    Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)

end

private theorem ext_mem_by_anyBase (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_extBase {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, hext (Extern.mk nm as bs) (ext_mem_by_anyBase _ hex) xs m cont (fun _ _ _ _ => False) h,
    fun _ _ hq => hq⟩

private theorem cCall_directBase {Γc : Env} {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {cont : Post bs} (h : Γc nm as bs xs m cont (fun _ _ _ _ => False)) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, h, fun _ _ hq => hq⟩

local macro "ecallB" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_extBase $hext ($h) (by decide)))

public section

theorem extFailCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr fl Δ lps c m} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (hcont : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' → cont ec m') :
    mTcFail Γc tc c 0#64 0#64 0#64 cont m := by
  dsimp only [mTcFail]
  ecallB hext hs.setErr_ok H S Fr Δ lps fl c m _ hm hfp fun H1 m1 hbr1 hm1 =>
    let ⟨err, R, hme⟩ := hs.inv_err H1 Fr Δ lps fl m1 hm1
    ⟨err, R, hme, hcont _ H1 m1 hbr1 hm1⟩

theorem extErrCodeCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr fl Δ lps fb m} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (hcont : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps fl m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err H Fr Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err H m (borrowStepH_refl S H) hm
  · rw [ite_eq_right he]; exact extFailCastH hs hext hm hfp hcont

theorem extDec1NCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr fl Δ lps} {cont : Mem 64 → Prop} :
    ∀ (n : Nat) {m}, invH H Fr Δ lps fl m →
      (∀ m', invH H Fr Δ lps fl m' → cont m') → cDec1N Γc rt n cont m
  | 0, m, hm, hc => hc m hm
  | n + 1, m, hm, hc => by
      dsimp only [cDec1N]
      ecallB hext hs.dec_scalar_ok H Fr Δ lps fl m _ hm fun _ m1 hm1 =>
        extDec1NCastH hs hext n hm1 hc

theorem extDropHandleCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr fl Δ lps o hs0 m} {cont : Mem 64 → Prop}
    (hm : invH H Fr Δ lps fl m) (hfp : LiveFootprint H S)
    (hLive : ∀ z ∈ hs0, LkLiveObjAtH H z) (hSafe : LkHandlesSafe H S (o :: hs0))
    (hcont : ∀ H' m', LkDecStep (HeapReach H (fun p => S p ∨ ∃ z ∈ hs0, p = z)) o H H' →
      invH H' Fr Δ lps fl m' → LkHandlesSafe H' S hs0 → cont m') :
    cDec Γc rt o cont m := by
  let S' := HeapReach H (fun p => S p ∨ ∃ z ∈ hs0, p = z)
  have hfp' : LiveFootprint H S' :=
    liveFootprint_reach (hs.inv_noDangling hm) fun p hp =>
      hp.elim (hfp.2 p) fun ⟨z, hz, hEq⟩ => hEq ▸ hLive z hz
  have h0 := hSafe H (hs.inv_wf hm) (hs.inv_noDangling hm) (LkHeapExt.refl H)
  ecallB hext hs.dec_drop_ok H S' Fr Δ lps fl o m _ hm hfp' h0.1 fun _ H' m' hst hm' =>
    hcont H' m' hst hm' (h0.2 H' (hs.inv_wf hm') (hs.inv_noDangling hm') hst)

theorem extAdoptTcResCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 H1 S Fr fl Δ lps raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1) (hm : invH H1 Fr Δ lps fl m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps fl m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H1 Fr Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  have hfp1 := liveFootprint_mono_on hfp0 hbr.1
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallB hext hs.dec_drop_ok H1 S Fr Δ lps fl raw m _ hm hfp1 (hfr hr).2.1
        fun _ H2 m2 hst2 hm2 =>
          let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Fr Δ lps fl m2 hm2
          ⟨e2, R2, hme2, herr e2 H2 m2
            (freshOwnedH_drop_to_borrow hfp0 (hs.inv_wf hm) (hs.inv_noDangling hm)
              (hs.inv_wf hm2) (hs.inv_noDangling hm2) (hfr hr) hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]
      exact extFailCastH hs hext hm hfp1 fun ec H' m' hbr' hm' =>
        herr ec H' m' (borrowStepH_trans hbr hbr') hm'
    · rw [ite_eq_right hr0]; exact hok hr0

theorem extAdoptTcOptResCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 H1 S Fr fl Δ lps raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onNone : Mem 64 → Prop}
    {onSome : BitVec 64 → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1) (hm : invH H1 Fr Δ lps fl m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps fl m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H1 Fr Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      have hfp1 := liveFootprint_mono_on hfp0 hbr.1
      ecallB hext hs.dec_drop_ok H1 S Fr Δ lps fl raw m _ hm hfp1 (hfr hr).2.1
        fun _ H2 m2 hst2 hm2 =>
          let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Fr Δ lps fl m2 hm2
          ⟨e2, R2, hme2, herr e2 H2 m2
            (freshOwnedH_drop_to_borrow hfp0 (hs.inv_wf hm) (hs.inv_noDangling hm)
              (hs.inv_wf hm2) (hs.inv_noDangling hm2) (hfr hr) hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr e1 H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

theorem extNameEqCastH {Frame : Type} {rt pool st tc invH Γext Γc}
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H Fr k Δ lps pool' a b n1 n2 m} {cont : Bool → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (ha : LiveNameIn H a n1) (hb : LiveNameIn H b n2)
    (hcont : ∀ eq, (eq = true → n1 = n2) → cont eq m) :
    mNameEq Γc pool' a b cont m := by
  dsimp only [mNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hcont true fun _ => liveNameIn_func (ho.inv_wf hm) ha hb
  · rw [ite_eq_right hab]
    ecallB hext ho.nameEq_ok H Fr Δ lps k pool' a b n1 n2 m _ hm ha hb fun r heq =>
      hcont (decide (r ≠ 0#32)) fun ht => heq (of_decide_eq_true ht)

theorem extLevelListEquivCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps tl sl l1 l2 m} {onErr : BitVec 32 → Mem 64 → Prop}
    {onOk : Bool → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (h1 : LiveLevelsIn H tl l1) (h2 : LiveLevelsIn H sl l2)
    (hErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hOk : ∀ leq H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (leq = true → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      onOk leq m') :
    mTcLevelListEquiv Γc tc tl sl onErr onOk m := by
  dsimp only [mTcLevelListEquiv]
  ecallB hext ho.levelListEquiv_ok H Fr Δ lps k tl sl l1 l2 m _ hm h1 h2
    fun r H1 m1 hext1 hm1 hle => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact extErrCodeCastH hs hext hm1 (liveFootprint_mono_on hfp hext1.1.to_on)
      fun ec H2 m2 hbr2 hm2 => hErr ec H2 m2 (borrowStepH_trans (borrowStepH_of_heapExt hext1) hbr2)
        hm2
  · rw [ite_eq_right hr2]
    exact hOk (decide (r = 1#32)) H1 m1 hext1 hm1 fun ht => hle (of_decide_eq_true ht)

theorem extPsetContainsFailCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc
    invH Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps a b aE bE m} {onErr : BitVec 32 → Mem 64 → Prop}
    {onOk : Bool → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hOk : ∀ r H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → onOk r m') :
    mTcPsetContains Γc rt tc (st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetContains, mTcStPool, mRd64]
  obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm
  refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, ?_⟩
  ecallB hext ho.psetContains_fail_ok H Fr Δ lps k a b aE bE m _ hm
    ⟨cell64 (st + 16#64) envP ⋆ R, by fperm hptrs⟩ ha hb fun r H1 m1 hext1 hm1 => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact extFailCastH hs hext hm1 (liveFootprint_mono_on hfp hext1.1.to_on)
      fun ec H2 m2 hbr2 hm2 =>
        hErr ec H2 m2 (borrowStepH_trans (borrowStepH_of_heapExt hext1) hbr2) hm2
  · rw [ite_eq_right hr2]; exact hOk (decide (r ≠ 0#32)) H1 m1 hext1 hm1

theorem extPsetInsertFailCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps a b aE bE m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hOk : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onOk m') :
    mTcPsetInsert Γc rt tc (st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetInsert, mTcStPool, mRd64]
  obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm
  refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, ?_⟩
  ecallB hext hs.psetInsert_fail_ok H S Fr Δ lps k a b aE bE m _ hm hfp ha hb
    fun r H1 m1 hbr1 hm1 => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact extFailCastH hs hext hm1 (liveFootprint_mono_on hfp hbr1.1)
      fun ec H2 m2 hbr2 hm2 => hErr ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
  · rw [ite_eq_right hr2]; exact hOk H1 m1 hbr1 hm1

theorem extUnfoldWhnfCoreCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S1 Fr k Δ lps x x' T m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfpS1 : LiveFootprint H S1)
    (hdx : denVOfHC InBound bud env oc lkenv lps v H Δ x x')
    (hxT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hErr : ∀ ec H' m', BorrowStepH S1 H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hOk : ∀ w H' m', FreshOwnedH H H' S1 w → invH H' Fr Δ lps k m' →
      (∃ w', denVOfHC InBound bud env oc lkenv lps v H' Δ w w' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' w' T) →
      onOk w m') :
    mTcUnfoldWhnfCore Γc rt tc x onErr onOk m := by
  dsimp only [mTcUnfoldWhnfCore]
  ecallB hext hs.unfoldDef_sound H S1 Fr Δ lps k x x' T m _ hv hm hfpS1 hdx hxT
    fun rawU H1 m1 hbr1 hm1 hunf => ?_
  refine extAdoptTcResCastH hs hext hfpS1 hbr1 hm1 (fun h0 => (hunf h0).1) hErr fun hu0 => ?_
  obtain ⟨hfrU, u', hdu, hEqU⟩ := hunf hu0
  have hfpS11 := liveFootprint_mono_on hfpS1 hbr1.1
  let S2 : BitVec 64 → Prop := HeapReach H1 (fun p => S1 p ∨ p = rawU)
  have hfpS2 : LiveFootprint H1 S2 :=
    liveFootprint_reach (hs.inv_noDangling hm1) fun p hp =>
      hp.elim (hfpS11.2 p) (· ▸ denVOfHC_liveObjAtH hdu)
  have hS1sub2 : ∀ p, S1 p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hUIn2 : S2 rawU := TwoZoneReach.root (Or.inr rfl)
  refine cCall_directBase (hWhnfCore hm1 hfpS2 hUIn2 hdu (IsDefEqCastB.refl_r hEqU)
    fun rawW H2 m2 hbr2 hm2 hwhnf => ?_)
  refine extAdoptTcResCastH hs hext hfpS2 hbr2 hm2 (fun h0 => (hwhnf h0).1)
    (fun ec H' m' hbr' hm' => by
      have hfrU' := freshOwnedH_comp_borrow hfpS1 hS1sub2 hUIn2 (hs.inv_wf hm')
        (hs.inv_noDangling hm') hfrU hbr'
      ecallB hext hs.dec_drop_ok H' S1 Fr Δ lps k rawU m' _ hm'
        (liveFootprint_mono_on hfpS1 hfrU'.1.1) hfrU'.2.1 fun _ H3 m3 hst3 hm3 =>
          hErr ec H3 m3
            (freshOwnedH_drop_to_borrow hfpS1 (hs.inv_wf hm') (hs.inv_noDangling hm')
              (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrU' hst3) hm3)
    fun hw0 => ?_
  obtain ⟨hfrW, w', hdw, hEqW⟩ := hwhnf hw0
  have hfpS12 :=
    liveFootprint_mono_on hfpS1 (LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.anti hS1sub2 hbr2.1))
  let Sw : BitVec 64 → Prop := HeapReach H2 (fun p => S1 p ∨ p = rawW)
  have hfpSw : LiveFootprint H2 Sw :=
    liveFootprint_reach (hs.inv_noDangling hm2) fun p hp =>
      hp.elim (hfpS12.2 p) (· ▸ denVOfHC_liveObjAtH hdw)
  have hDropU : LkDecDropSafe H2 Sw rawU :=
    lkDecDropSafe_rawU_of_fresh2 hfpS1 (hs.inv_wf hm2) (hs.inv_noDangling hm2) hfrU hfrW
  ecallB hext hs.dec_drop_ok H2 Sw Fr Δ lps k rawU m2 _ hm2 hfpSw hDropU fun _ H3 m3 hst3 hm3 => ?_
  have hfrOut : FreshOwnedH H H3 S1 rawW :=
    freshOwnedH_drop_keep_other hfpS1 (hs.inv_wf hm2) (hs.inv_noDangling hm2)
      (hs.inv_wf hm3) (hs.inv_noDangling hm3) hfrU hfrW hst3
  have hdw3 : denVOfHC InBound bud env oc lkenv lps v H3 Δ rawW w' :=
    denVOfHC_mono_on hst3.1 hfpSw.1 (TwoZoneReach.root (Or.inr rfl)) hdw
  exact hOk rawW H3 m3 hfrOut hm3 ⟨w', hdw3, .trans hEqU hEqW⟩

/-- Exact verbatim `UnivTcFullCicCic3.TcLowerDefEqInvH.const_after_delta_ok` proof directly over
19-rule `IsDefEqCastB` + `TcDeltaCastMeta` + `BorrowStepH` + polymorphic `Frame`! -/
theorem const_after_delta_okCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH
    Γext Γc}
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
    {onNoName onNoLvl onEq : Mem 64 → Prop}
    (_hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hdT : LiveExprIn H tN (.const n1 l1)) (hdS : LiveExprIn H sN (.const n2 l2))
    (htrT : TrExprS env lkenv lps Δ (.const n1 l1) tN')
    (htrS : TrExprS env lkenv lps Δ (.const n2 l2) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (_hsT : ∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sN' Ts)
    (hErr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hNoName : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNoName m')
    (hNoLvl : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNoLvl m')
    (hEq : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m := by
  ecallB hext ho.ctorGet_const0 H Fr Δ lps k tN n1 l1 m _ hm hdT fun tn htn => ?_
  ecallB hext ho.ctorGet_const0 H Fr Δ lps k sN n2 l2 m _ hm hdS fun sn hsn => ?_
  refine extNameEqCastH ho hext hm htn hsn fun neq hneq => ?_
  cases neq
  · simp only [↓reduceIte]; exact hNoName H m (borrowStepH_refl S H) hm
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hnEq : n1 = n2 := hneq rfl
    subst hnEq
    ecallB hext ho.ctorGet_const1 H Fr Δ lps k tN n1 l1 m _ hm hdT fun tl htl => ?_
    ecallB hext ho.ctorGet_const1 H Fr Δ lps k sN n1 l2 m _ hm hdS fun sl hsl => ?_
    refine extLevelListEquivCastH hs ho hext hm hfp htl hsl hErr fun leq H' m' hext' hm' hleq => ?_
    cases leq
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hNoLvl H' m' (borrowStepH_of_heapExt hext') hm'
    · simp only [↓reduceIte]
      exact hEq H' m' (borrowStepH_of_heapExt hext') hm'
        (const_after_delta_isDefEqCastB hdm.castMeta hdm.const_inv htrT htrS htT (hleq rfl))

/-- Exact verbatim `UnivTcFullCicCic3.TcLowerDefEqInvH.fvar_after_delta_ok` proof directly over
19-rule `IsDefEqCastB` + `BorrowStepH` + polymorphic `Frame`! -/
theorem fvar_after_delta_okCastH {Frame : Type} {InBound bud env oc lkenv v}
    {okV : List LkName → Prop} {rt pool st tc invH Γext Γc}
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps pool' tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop}
    (_hv : okV lps) (hm : invH H Fr Δ lps k m) (_hfp : LiveFootprint H S)
    (hdT : LiveExprIn H tN (.fvar id1)) (hdS : LiveExprIn H sN (.fvar id2))
    (htrT : TrExprS env lkenv lps Δ (.fvar id1) tN')
    (htrS : TrExprS env lkenv lps Δ (.fvar id2) sN')
    (htT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tN' A)
    (hNo : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m')
    (hEq : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tN' sN' A → onEq m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m := by
  ecallB hext ho.ctorGet_fvar0 H Fr Δ lps k tN id1 m _ hm hdT fun tn htn => ?_
  ecallB hext ho.ctorGet_fvar0 H Fr Δ lps k sN id2 m _ hm hdS fun sn hsn => ?_
  refine extNameEqCastH ho hext hm htn hsn fun neq hneq => ?_
  cases neq
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNo H m (borrowStepH_refl S H) hm
  · simp only [↓reduceIte]
    have hid : id1 = id2 := hneq rfl
    subst hid
    exact hEq H m (borrowStepH_refl S H) hm (fvar_after_delta_isDefEqCastB htrT htrS htT)

/-- Exact verbatim `UnivTcFullCicCic3.TcLowerDefEqInvH.proj_match_after_delta_ok` proof directly
over `BorrowStepH` + `HeapClosed H S` child witnesses + polymorphic `Frame`! -/
theorem proj_match_after_delta_okCastH {Frame : Type} {rt pool st tc invH Γext Γc}
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
    {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hStN : S tN) (hSsN : S sN)
    (hdT : LiveExprIn H tN (.proj sn1 i1 teE)) (hdS : LiveExprIn H sN (.proj sn2 i2 seE))
    (hNo : ∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onNo m')
    (hMatch : ∀ te se sn2P ti2P H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      S te → S se → S sn2P → S ti2P →
      LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
      sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool', ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m := by
  ecallB hext ho.ctorGet_proj0 H Fr Δ lps k tN sn1 i1 teE m _ hm hdT fun tn _ htn => ?_
  ecallB hext ho.ctorGet_proj0 H Fr Δ lps k sN sn2 i2 seE m _ hm hdS fun sn _ hsn => ?_
  refine extNameEqCastH ho hext hm htn hsn fun neq hneq => ?_
  cases neq
  · simp only [↓reduceIte]; exact hNo H m (borrowStepH_refl S H) hm
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hsnEq : sn1 = sn2 := hneq rfl
    ecallB hext ho.ctorGet_proj1 H Fr Δ lps k tN sn1 i1 teE m _ hm hdT fun ti _ hti => ?_
    ecallB hext ho.ctorGet_proj1 H Fr Δ lps k sN sn2 i2 seE m _ hm hdS fun si _ hsi => ?_
    ecallB hext ho.natBeq_ok H Fr Δ lps k pool' ti si i1 i2 m _ hm hti hsi fun ib hib => ?_
    dsimp only
    by_cases hib0 : ib = 0#64
    · rw [ite_eq_left hib0]; exact hNo H m (borrowStepH_refl S H) hm
    · rw [ite_eq_right hib0]
      have hiEq : i1 = i2 := hib hib0
      ecallB hext ho.ctorGet_proj2 H Fr Δ lps k tN sn1 i1 teE m _ hm hdT fun te hSte hte => ?_
      ecallB hext ho.ctorGet_proj2 H Fr Δ lps k sN sn2 i2 seE m _ hm hdS fun se hSse hse => ?_
      ecallB hext ho.ctorGet_proj0 H Fr Δ lps k tN sn1 i1 teE m _ hm hdT
        fun sn2P hSsn2 hsn2P => ?_
      ecallB hext ho.ctorGet_proj1 H Fr Δ lps k tN sn1 i1 teE m _ hm hdT
        fun ti2P hSti2 hti2P => ?_
      exact hMatch te se sn2P ti2P H m (borrowStepH_refl S H) hm
        (hSte hfp.1 hStN) (hSse hfp.1 hSsN) (hSsn2 hfp.1 hStN) (hSti2 hfp.1 hStN)
        hte hse hsn2P hti2P hsnEq hiEq

/-- Heap+Frame 19-rule `IsDefEqCastB` proof of `lean__tc_try_unfold_proj_app` over arbitrary
`ExtSub Γext Γc`, advancing `BorrowStepH S H H'` and returning `FreshOwnedH H H' S r`! -/
theorem try_unfold_proj_app_realizesCastH {Frame : Type} {InBound bud env oc lkenv v okV rt pool st
    tc invH Γext Γc}
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e e' A m Q} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnfCore : TcCalleeLkWhnfCoreH Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  dsimp only [leanTcTryUnfoldProjAppSpec]
  ecallB hext ho.getAppFn_ok H Fr Δ lps k e eE m _ hm hdE fun f hf => ?_
  ecallB hext ho.tag_expr_ok H Fr Δ lps k f (lkExprAppDecomp eE).1 m _ hm hf ?_
  dsimp only
  by_cases hft : BitVec.ofNat 32 (lkExprTag (lkExprAppDecomp eE).1) ≠ 11#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m (borrowStepH_refl S H) hm fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    refine cCall_directBase (hWhnfCore hm hfp hSe ⟨eE, hdE, hlc, hcoh, htrE⟩ heT
      fun rawEn H3 m3 hbr3 hm3 hen => ?_)
    refine extAdoptTcResCastH hs hext hfp hbr3 hm3 (fun h0 => (hen h0).1)
      (fun ec H' m' hbr' hm' => hQ false false 0#64 ec H' m' hbr' hm' fun hc => by cases hc)
      fun hne0 => ?_
    obtain ⟨hfrEn, en', ⟨enE, hdEn, hlcEn, hcohEn, htrEn⟩, hEqEn⟩ := hen hne0
    have hfp3 := liveFootprint_mono_on hfp hbr3.1
    by_cases hsame : rawEn = e
    · rw [ite_eq_left hsame]
      ecallB hext hs.dec_drop_ok H3 S Fr Δ lps k rawEn m3 _ hm3 hfp3 hfrEn.2.1
        fun _ H4 m4 hst4 hm4 =>
          hQ true false 0#64 0#32 H4 m4
            (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm3) (hs.inv_noDangling hm3)
              (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrEn hst4)
            hm4 fun _ hc => by cases hc
    · rw [ite_eq_right hsame]
      obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm3
      refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
        by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
        by fperm hptrs, ?_⟩
      let S1 := HeapReach H3 (fun p => S p ∨ p = rawEn)
      have hfpS1 : LiveFootprint H3 S1 :=
        liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
          hp.elim (hfp3.2 p) (· ▸ liveExprIn_liveObjAtH hdEn)
      have hSsub1 : ∀ p, S p → S1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hEnIn1 : S1 rawEn := TwoZoneReach.root (Or.inr rfl)
      ecallB hext hs.exprEqv_ok H3 S1 Fr Δ lps k rawEn e enE eE m3 _ hm3 hfpS1 hdEn
        (liveExprIn_mono_on hbr3.1 hfp.1 hSe hdE) fun eqv H4 m4 hbr4 hm4 => ?_
      have hfrEn4 := freshOwnedH_comp_borrow hfp hSsub1 hEnIn1 (hs.inv_wf hm4)
        (hs.inv_noDangling hm4) hfrEn hbr4
      dsimp only
      by_cases he2 : eqv = 2#32
      · rw [ite_eq_left he2]
        refine extFailCastH hs hext hm4 (liveFootprint_mono_on hfpS1 hbr4.1)
          fun ec H5' m5 hbr5' hm5 => ?_
        have hfrEn5 := freshOwnedH_comp_borrow hfp hSsub1 hEnIn1 (hs.inv_wf hm5)
          (hs.inv_noDangling hm5) hfrEn (borrowStepH_trans hbr4 hbr5')
        ecallB hext hs.dec_drop_ok H5' S Fr Δ lps k rawEn m5 _ hm5
          (liveFootprint_mono_on hfp hfrEn5.1.1) hfrEn5.2.1 fun _ H6 m6 hst6 hm6 =>
            hQ false false 0#64 ec H6 m6
              (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm5) (hs.inv_noDangling hm5)
                (hs.inv_wf hm6) (hs.inv_noDangling hm6) hfrEn5 hst6)
              hm6 fun hc => by cases hc
      · rw [ite_eq_right he2]
        by_cases he0 : eqv = 0#32
        · rw [ite_eq_left he0]
          exact hQ true true rawEn 0#32 H4 m4 hfrEn4.1 hm4 fun _ _ =>
            ⟨hfrEn4, en',
             ⟨enE, liveExprIn_mono_on hbr4.1 hfpS1.1 hEnIn1 hdEn, hlcEn, hcohEn, htrEn⟩, hEqEn⟩
        · rw [ite_eq_right he0]
          ecallB hext hs.dec_drop_ok H4 S Fr Δ lps k rawEn m4 _ hm4
            (liveFootprint_mono_on hfp hfrEn4.1.1) hfrEn4.2.1 fun _ H5 m5 hst5 hm5 =>
              hQ true false 0#64 0#32 H5 m5
                (freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4) (hs.inv_noDangling hm4)
                  (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrEn4 hst5)
                hm5 fun _ hc => by cases hc

/-- Bare-`.sort` fast-path proof of `lean__tc_try_unfold_proj_app`: returns `(true, false, 0, 0)`
immediately with ZERO `InBound` and ZERO `HasTypeCastB` assumptions! -/
theorem try_unfold_proj_app_sort_realizesCastH {Frame : Type} {rt pool st tc invH Γext Γc}
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e uE m Q} (hm : invH H Fr Δ lps k m) (hdE : LiveExprIn H e (.sort uE))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → hv = true → False) → Q (ok, hv, r, err, ()) m') :
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcTryUnfoldProjAppSpec]
  ecallB hext ho.getAppFn_ok H Fr Δ lps k e (.sort uE) m _ hm hdE fun f hf => ?_
  ecallB hext ho.tag_expr_ok H Fr Δ lps k f (lkExprAppDecomp (.sort uE)).1 m _ hm hf ?_
  dsimp only [lkExprAppDecomp, lkExprTag]
  rw [ite_eq_left (by decide : BitVec.ofNat 32 3 ≠ 11#32)]
  exact hQ true false 0#64 0#32 H m (borrowStepH_refl S H) hm fun _ hc => by cases hc

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 fvar_after_delta_isDefEqCastB
#assert_std3 const_after_delta_isDefEqCastB
#assert_std3 trProj_inner_hasTypeCastB
#assert_std3 TcDeltaCastMeta
#assert_std3 proj_congr_of_trProjCohB
#assert_std3 proj_congr_of_prop
#assert_std3 proj_congr_of_noStruct
#assert_std3 tcDeltaCastMeta_of_wfStd3CastB
#assert_std3 tcDeltaCastMeta_of_wfStd3B
#assert_std3 tcDeltaCastMeta_empty
#assert_std3 stepEqCastB_refl
#assert_std3 stepEqCastB_trans
#assert_std3 typedOrSortCastB_step
#assert_std3 hasTypeCastB_step
#assert_std3 pairCastB_after_step
#assert_std3 defeqCastB_pullback_pair
#assert_std3 pairCastB_left_typed_or_sort
#assert_std3 pairCastB_right_typed_or_sort
#assert_std3 pairCastB_left_typed_of_ne_sort
#assert_std3 pairCastB_right_typed_of_ne_sort
#assert_std3 foldl_app_const_ne_sort
#assert_std3 lkDecStep_anti_castB
#assert_std3 consumingStep2H_err_weaken
#assert_std3 consumingStep2H_of_heapExt
#assert_std3 lkDecDropSafe_left_of_fresh
#assert_std3 lkDecDropSafe_right_of_fresh
#assert_std3 consumingStep2H_replaceLeft
#assert_std3 consumingStep2H_replaceRight
#assert_std3 lkDecDropSafe_rawU_of_fresh2
#assert_std3 handlesSafe2_of_fresh2_consuming_castB
#assert_std3 liveExprIn_proj_ctorGet0_closed
#assert_std3 liveExprIn_proj_ctorGet1_closed
#assert_std3 liveExprIn_proj_ctorGet2_closed
#assert_std3 TcLiveHeapBackedCastH
#assert_std3 TcLiveHeapBackedCastH.atFrame
#assert_std3 tcLiveHeapBackedCastH_of_concreteHeapCore
#assert_std3 TcLiveDeltaExternsCastH
#assert_std3 TcLiveDeltaExternsCastH.atFrame
#assert_std3 TcDeltaLowerOpsCastH
#assert_std3 tcDeltaLowerOpsCastH_of_liveHeap
#assert_std3 TcLowerCicDeltaCastOpsH
#assert_std3 tcLowerCicDeltaCastOpsH_of_cicInvH
#assert_std3 TcCalleeQuickDefEqH
#assert_std3 TcCalleeDefEqArgsH
#assert_std3 TcCalleeUnfoldProjH
#assert_std3 TcDeltaStepPostH
#assert_std3 TcCalleeLazyDeltaStepH
#assert_std3 TcCalleeReduceProjCoreH
#assert_std3 TcCalleeDefEqCoreH
#assert_std3 extFailCastH
#assert_std3 extErrCodeCastH
#assert_std3 extDec1NCastH
#assert_std3 extDropHandleCastH
#assert_std3 extAdoptTcResCastH
#assert_std3 extAdoptTcOptResCastH
#assert_std3 extNameEqCastH
#assert_std3 extLevelListEquivCastH
#assert_std3 extPsetContainsFailCastH
#assert_std3 extPsetInsertFailCastH
#assert_std3 extUnfoldWhnfCoreCastH
#assert_std3 const_after_delta_okCastH
#assert_std3 fvar_after_delta_okCastH
#assert_std3 proj_match_after_delta_okCastH
#assert_std3 try_unfold_proj_app_realizesCastH
#assert_std3 try_unfold_proj_app_sort_realizesCastH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
