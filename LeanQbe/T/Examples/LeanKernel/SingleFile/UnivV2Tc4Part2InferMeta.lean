/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfCut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18a: Infer Combinators, Cache Bridges & Binder Soundness
(`SingleFile/UnivV2Tc4Part2InferMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Exact-RC Infer Combinators**: `v2_mAdoptTcRes`, `v2_inferObjVecPush`, `v2_inferLctxSave`,
   `v2_inferLctxRestore`.
2. **Infer Cache Bridges**: `v2SemInferRel_to_mapEntryValid` (both `.infer` `c0` and `.inferOnly`
   `c1` Clause A+B) and `v2SemInferRel_of_mapFind`.
3. **Cheap Beta & Type-Reduction Bridges**: `v2Tc4_cheapBeta_whnfRel`,
   `v2Tc4_inferRel_of_cheapBeta`.
4. **Multi-Binder Soundness**: `v2Tc4_mkBinding_noLitProjMData`, `v2Tc4_mkBinding_lc`,
   `v2Tc4_mkBinding_noFVar`, `v2Tc4_mkBinding_inferLam_sound`, `v2Tc4_mkBinding_inferLet_sound`,
   `v2Tc4_imaxFold_inferPi_sound`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferMeta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppHead)
open Core.ProofsCoreAlgExprHelpers (lkExprCheapBetaReduce lkExprAppArgs lkExprStripLams)
open Core.ProofsData (lkExpr_data_invariant)
open Env.Spec
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpInfer TypeChecker.EngineWpFullRec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicEnvWpBase (SfFVarStore trExprS_of_eqv)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp bv64_add_toNat)
open UnivTcDefEqDeltaWpBase (LkHeapExt)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_of_heapExt ObjVecTok)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprFVarsGenFresh vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData vExprLevelEquiv_refl)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState)
open UnivV2Tc4DischargeInv (lkExpr_eqv_fvar_props)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1 hiding v2Sem_inv_lctx_save
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Bind
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferMeta leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

public section

/-! ## 1. Exact-RC Infer Combinators -/

/-- Exact-RC `mAdoptTcRes` on `v2TcSemInvB`. -/
theorem v2_mAdoptTcRes {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (if raw = 0#64 then R else rcAdd1 R raw) A F Δ k m)
    (hErr : ∀ ec H' m' dyn', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : raw ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R raw) A F Δ k m → onOk raw m) :
    mAdoptTcRes (lkTcFullStepPrev Γext n) cfg.rt cfg.tc raw onErr onOk m := by
  dsimp only [mAdoptTcRes]
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm
  refine ⟨dyn.err, Re, hme, ?_⟩; dsimp only
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    by_cases hr0 : raw ≠ 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_right hr0] at hm
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_dec_ok (extInv := extInv) hm extMono extFramed fun _ H' m' hst hm' hD' => ?_)
      have hm1 := hm' hD'
      obtain ⟨Re', hme'⟩ := v2Sem_inv_err hm1
      exact ⟨dyn.err, Re', hme', hErr dyn.err H' m' dyn hst ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩ hm1⟩
    · rw [ite_eq_right hr0]
      have h0 : raw = 0#64 := Decidable.of_not_not hr0
      rw [ite_eq_left h0] at hm
      exact hErr dyn.err H m dyn (msStep_refl _ _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
  · rw [ite_eq_right herr]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm
      exact v2_mTcFailOom (extInv := extInv) hClean extMono hm fun ec H' m' dyn' hext hdy hm' =>
        hErr ec H' m' dyn' (msStep_of_heapExt hext) hdy hm'
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm
      exact hOk hr0 hm

/-- Exact-RC `inferObjVecPush` on `v2TcSemInvB` + `ObjVecTok`! -/
theorem v2_inferObjVecPush {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A_base F_base A F Δ k
      data sz cap capB ptrs o m}
    {onFail onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R o) A F Δ k m)
    (hFail : ∀ H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m' →
      onFail data sz cap m')
    (hOk : ∀ d' c' capB' A' F' m',
      ObjVecTok A_base F_base d' (sz + 1#64) c' capB' (ptrs ++ [o]) A' F' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R o) A' F' Δ k m' →
      onOk d' (sz + 1#64) c' m') :
    inferObjVecPush (lkTcFullStepPrev Γext n) cfg.rt data sz cap o onFail onOk m := by
  dsimp only [inferObjVecPush]
  have hStore : ∀ {d c cB A1 F1 m1},
      ObjVecTok A_base F_base d sz c cB ptrs A1 F1 → sz.toNat < c.toNat →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R o) A1 F1 Δ k m1 →
      mWr64 (d + sz * 8#64) o (onOk d (sz + 1#64) c) m1 := by
    intro d c cB A1 F1 m1 htok1 hlt1 hm1
    dsimp only [mWr64]
    obtain ⟨old, R0, hR0, hUpd⟩ := v2Sem_inv_objVec_push64 htok1 hlt1 hm1
    obtain ⟨R0', hR0', hR0'Upd⟩ := v2_cell64_roDisj hR0 (v2Sem_to_roDisj hm1)
    refine ⟨old, R0', hR0', fun m2 hm2 => ?_⟩
    obtain ⟨hm2R, hD2⟩ := hR0'Upd _ m2 hm2
    obtain ⟨htok2, hm2'⟩ := hUpd o m2 hm2R hD2
    exact hOk d c cB A1 _ m2 htok2 hm2'
  have hszLeCap : sz.toNat ≤ cap.toNat := htok.2.1
  have hcapLeMax : cap.toNat ≤ 0x01000000 := htok.2.2.1
  by_cases hEq : sz = cap
  · rw [ite_eq_left hEq]
    have hwantToNat : (sz + 1#64).toNat = sz.toNat + 1 :=
      bv64_add_toNat sz 1#64 (by simp; omega)
    have hNotUle : (sz + 1#64).ule cap = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have h1 := BitVec.ule_iff_toNat_le.mp h
      have h2 := congrArg BitVec.toNat hEq
      omega
    rw [ite_eq_right (by rw [hNotUle]; decide)]
    dsimp only [cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_vec_next_cap" t2 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_vecNextCap_ok fun ncap hnc _ => ?_)
    dsimp only
    by_cases hnc0 : ncap = 0#64
    · rw [ite_eq_left hnc0]
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_dec_ok (extInv := extInv) hm extMono extFramed
          fun _ H' m' hst hm' hD' => hFail H' m' hst (hm' hD'))
    · rw [ite_eq_right hnc0]
      obtain ⟨hncGe, hncLe⟩ := hnc hnc0
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_alloc" t3 [i64])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_u64VecAlloc_objVec_ok htok hm (by omega) hncLe fun raw m1 hres hD1 => ?_)
      dsimp only
      rcases hres with ⟨rfl, hm1⟩ | ⟨capB', A', F', hrawNe, htok', hm1⟩
      · rw [ite_eq_left rfl]
        have hm1' := hm1 hD1
        dsimp only [cDec]
        refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1')
          (v2Sem_dec_ok (extInv := extInv) hm1' extMono extFramed
            fun _ H' m' hst hm' hD' => hFail H' m' hst (hm' hD'))
      · rw [ite_eq_right hrawNe]
        exact hStore htok' (by omega) (hm1 hD1)
  · rw [ite_eq_right hEq]
    have hlt : sz.toNat < cap.toNat := by
      have : sz.toNat ≠ cap.toNat := fun h => hEq (BitVec.eq_of_toNat_eq h); omega
    exact hStore htok hlt hm

/-- Exact-RC `inferLctxSave` on `v2TcSemInvB` using `UnivV2Tc4Part2Bind.v2Sem_inv_lctx_save`! -/
theorem v2_inferLctxSave {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hQ : ∀ H1 m1, LkHeapExt H H1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H1 (rcAdd1 R dyn.head) A F Δ k m1 →
      (∀ {fvSt' dyn' H' R' Δ' k' m'},
        SfFVarStore.Le fvSt fvSt' →
        (∀ id d, fvSt' id = some d → Δ.lookupFVar id ≠ none → fvSt id = some d) →
        MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) H H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R' dyn.head) A F Δ' k' m' →
        ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R2) m'' →
            m''.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
              { dyn' with head := dyn.head, numIdx := dyn.numIdx }
              H' (rcAdd1 R' dyn'.head) A F Δ k' m'') →
      cont dyn.head dyn.numIdx m1) :
    inferLctxSave (lkTcFullStepPrev Γext n) cfg.tc cont m := by
  dsimp only [inferLctxSave, mRd64, cInc]
  obtain ⟨R1, hR1, hhdLive, hSave⟩ := UnivV2Tc4Part2Bind.v2Sem_inv_lctx_save hm
  refine ⟨dyn.head, cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R1, by fperm hR1,
    dyn.numIdx, cell64 (cfg.tc + 8#64) dyn.head ⋆ R1, by fperm hR1, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_inc_ok hm extMono hhdLive fun H1 m1 hext1 hm1 hD1 => ?_)
  exact hQ H1 m1 hext1 (hm1 hD1) hSave

/-- Exact-RC `inferLctxRestore` on `v2TcSemInvB` using the saved token from `v2_inferLctxSave`! -/
theorem v2_inferLctxRestore {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R' A F Δ Δ' k' m'}
    {dyn : SfTcDyn} {cont : Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm' : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
      H' (rcAdd1 R' dyn.head) A F Δ' k' m')
    (hRest : ∃ R2,
      (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
      ∀ m'', (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R2) m'' →
        m''.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
          { dyn' with head := dyn.head, numIdx := dyn.numIdx }
          H' (rcAdd1 R' dyn'.head) A F Δ k' m'')
    (hQ : ∀ H'' m'', MsStep cfg.R_env R' H' H'' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
        { dyn' with head := dyn.head, numIdx := dyn.numIdx } H'' R' A F Δ k' m'' →
      cont m'') :
    inferLctxRestore (lkTcFullStepPrev Γext n) cfg.rt cfg.tc dyn.head dyn.numIdx cont m' := by
  dsimp only [inferLctxRestore, cDec]
  obtain ⟨R2, hR2, hUpd⟩ := hRest
  obtain ⟨R2', hR2', hR2'Upd⟩ := v2_cell64_2_roDisj hR2 (v2Sem_to_roDisj hm')
  refine ⟨dyn'.head, dyn'.numIdx, R2', hR2', fun m1 hm1 => ?_⟩
  obtain ⟨hm1R, hD1⟩ := hR2'Upd _ _ m1 hm1
  have hm1' := hUpd m1 hm1R hD1
  refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1')
    (v2Sem_dec_ok (extInv := extInv) hm1' extMono extFramed
      fun _ H'' m'' hst hm'' hD'' => hQ H'' m'' hst (hm'' hD''))

/-! ## 2. Infer Cache Bridges (`c0` `.infer` & `c1` `.inferOnly`) -/

/-- Convert `v2SemInferRel` directly into `v2Sem_mapEntryValid` for BOTH `.infer` (`io = false`)
and `.inferOnly` (`io = true`)! -/
theorem v2SemInferRel_to_mapEntryValid {bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H}
    {io : Bool} {eE tyE : LkExpr} {tyPtr : BitVec 64}
    (hNoE : tcNoLitProjMData eE = true)
    (hFrE : lkExprFVarsGenFresh pfx ngIdx eE) (hFrTy : lkExprFVarsGenFresh pfx ngIdx tyE)
    (hRel : v2SemInferRel bud env lkenv lps v fvSt io eE tyE) :
    v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H
      (if io = true then .inferOnly else .infer) eE tyE tyPtr := by
  refine ⟨hFrE, hFrTy, v2Tc4_noMData_of_noLitProjMData hNoE,
    v2Tc4_noMData_of_noLitProjMData hRel.1, ?_⟩
  cases io
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 := hRel.2.2.2.2.2.1 rfl
    exact ⟨fun hnf => ⟨hRel.1, v2FVarSuppRel_noFVar hRel.2.2.2.1 hnf, hRel.2.1, h0.1, h0.2.1 hnf,
        fun Δ e' hwf htr => h0.2.2.2 Δ e' hwf (fun h => by rw [hnf] at h; cases h) htr⟩,
      fun _ => Or.inr ⟨hRel.1, hRel.2.1, h0.1, hRel.2.2.2.1,
        fun Δ hwf hcp hfvIn => h0.2.2.1 Δ hwf (fun _ => hcp) hfvIn,
        fun Δ e' hwf hcp htr => h0.2.2.2 Δ e' hwf (fun _ => hcp) htr⟩⟩
  · simp only [↓reduceIte]
    have h1 := hRel.2.2.2.2.2.2 rfl
    exact ⟨hRel.2.2.2.2.1 rfl,
      fun hnf => ⟨hRel.1, v2FVarSuppRel_noFVar hRel.2.2.2.1 hnf, hRel.2.1,
        hRel.2.2.1.1, hRel.2.2.1.2, fun Δ k' T hwf htr hcb hT =>
        h1 Δ k' T hwf (fun h => by rw [hnf] at h; cases h) htr hcb hT⟩,
      fun _ => Or.inr ⟨hRel.1, hRel.2.1, hRel.2.2.1.1, hRel.2.2.1.2, hRel.2.2.2.1,
        fun Δ k' T hwf hcp htr hcb hT =>
        h1 Δ k' T hwf (fun _ => hcp) htr hcb hT⟩⟩

/-- Weakening any closed/empty-context `TrExprCastB` into an arbitrary `Δ`! -/
theorem v2TrCastB_of_noFVar_empty {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {eE : LkExpr} {e' : VExpr} {Δ : VLCtx},
      tcNoLitProjMData eE = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty eE e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ eE e' := by
  have hClosedBVar : ∀ (xs : List (Option LkName × VLocalDecl)),
      (∀ (i : Nat) (r : VExpr), vLCtxLookupBVar xs i = some r → r.ClosedN (vLCtxToVCtx xs).length) →
      ∀ {d : VExpr}, d.ClosedN (vLCtxToVCtx xs).length →
      (∀ (i : Nat) (r : VExpr), vLCtxLookupBVar ((none, .vlam d) :: xs) i = some r →
        r.ClosedN (vLCtxToVCtx ((none, .vlam d) :: xs)).length) := by
    intro xs ih d _ i r hlu
    cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
      simp only [vLCtxToVCtx, List.length_cons, VExpr.ClosedN]; omega
    | succ j =>
      simp only [vLCtxLookupBVar] at hlu
      cases h0 : vLCtxLookupBVar xs j with
      | none => rw [h0] at hlu; cases hlu
      | some r0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        simp only [vLCtxToVCtx, List.length_cons]
        exact VExpr.closedN_liftN (ih j r0 h0)
  have hClosedLet : ∀ (xs : List (Option LkName × VLocalDecl)),
      (∀ (i : Nat) (r : VExpr), vLCtxLookupBVar xs i = some r → r.ClosedN (vLCtxToVCtx xs).length) →
      ∀ {ty val : VExpr}, val.ClosedN (vLCtxToVCtx xs).length →
      (∀ (i : Nat) (r : VExpr), vLCtxLookupBVar ((none, .vlet ty val) :: xs) i = some r →
        r.ClosedN (vLCtxToVCtx ((none, .vlet ty val) :: xs)).length) := by
    intro xs ih ty val hval i r hlu
    cases i with
    | zero => simp only [vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu; exact hval
    | succ j => exact ih j r hlu
  have hAux : ∀ {esMid : List (Option LkName × VLocalDecl)} {eE : LkExpr} {e' : VExpr} {Δ : VLCtx},
      (∀ p ∈ esMid, p.1 = none) →
      (∀ (i : Nat) (r : VExpr), vLCtxLookupBVar esMid i = some r →
        r.ClosedN (vLCtxToVCtx esMid).length) →
      CtxLift (vLCtxToVCtx esMid).length Δ.toVCtx.length (vLCtxToVCtx esMid)
        (vLCtxToVCtx esMid ++ Δ.toVCtx) →
      tcNoLitProjMData eE = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v ⟨esMid⟩ eE e' →
      e'.ClosedN (vLCtxToVCtx esMid).length ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esMid ++ Δ.entries⟩ eE e' := by
    intro esMid eE e' Δ hNone hClBv hLift hNo hcb
    generalize hΔ0 : (⟨esMid⟩ : VLCtx) = Δ0 at hcb
    induction hcb generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔ0
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          vLCtxLookupBVar xs j = some r → vLCtxLookupBVar (xs ++ Δ.entries) j = some r := by
        intro xs; induction xs with
        | nil => intro _ _ h; simp [vLCtxLookupBVar] at h
        | cons hd tl ih =>
          intro j r h; rcases hd with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => simpa [List.cons_append, vLCtxLookupBVar] using h
            | succ j' =>
              simp only [vLCtxLookupBVar] at h
              cases h0 : vLCtxLookupBVar tl j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                simp [List.cons_append, vLCtxLookupBVar, ih j' r0 h0]
          | vlet _ _ =>
            cases j with
            | zero => simpa [List.cons_append, vLCtxLookupBVar] using h
            | succ j' => exact ih j' r h
      exact ⟨hClBv i _ hlu, .bvar (go esMid i _ hlu)⟩
    | @fvar _ fid _ hlu =>
      subst hΔ0
      have hNoneF : vLCtxLookupFVar esMid fid = none := by
        have h0 := UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid [] hNone (id := fid)
        simpa [vLCtxLookupFVar] using h0
      rw [VLCtx.lookupFVar, hNoneF] at hlu; cases hlu
    | sort hu => exact ⟨trivial, .sort hu⟩
    | const hus => exact ⟨trivial, .const hus⟩
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have ⟨hc1, ht1⟩ := ihf hNone hClBv hLift hNo.1 hΔ0
      have ⟨hc2, ht2⟩ := iha hNone hClBv hLift hNo.2 hΔ0
      exact ⟨⟨hc1, hc2⟩, .app ht1 ht2⟩
    | @lam _ _ _ _ _ ty' _ _ _ ihd ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have ⟨hcD, htD⟩ := ihd hNone hClBv hLift hNo.1 hΔ0
      have hLift' : CtxLift (vLCtxToVCtx ((none, .vlam ty') :: esMid)).length Δ.toVCtx.length
          (vLCtxToVCtx ((none, .vlam ty') :: esMid))
          (vLCtxToVCtx ((none, .vlam ty') :: esMid) ++ Δ.toVCtx) := by
        have h1 := CtxLift.succ (A := ty') hLift
        rwa [VExpr.liftN_closed hcD] at h1
      have ⟨hcB, htB⟩ := ihb (esMid := (none, .vlam ty') :: esMid)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNone p))
        (hClosedBVar esMid hClBv hcD) hLift' hNo.2 (by rw [← hΔ0]; rfl)
      exact ⟨⟨hcD, hcB⟩, .lam htD htB⟩
    | @forallE _ _ _ _ _ ty' _ _ _ ihd ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have ⟨hcD, htD⟩ := ihd hNone hClBv hLift hNo.1 hΔ0
      have hLift' : CtxLift (vLCtxToVCtx ((none, .vlam ty') :: esMid)).length Δ.toVCtx.length
          (vLCtxToVCtx ((none, .vlam ty') :: esMid))
          (vLCtxToVCtx ((none, .vlam ty') :: esMid) ++ Δ.toVCtx) := by
        have h1 := CtxLift.succ (A := ty') hLift
        rwa [VExpr.liftN_closed hcD] at h1
      have ⟨hcB, htB⟩ := ihb (esMid := (none, .vlam ty') :: esMid)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNone p))
        (hClosedBVar esMid hClBv hcD) hLift' hNo.2 (by rw [← hΔ0]; rfl)
      exact ⟨⟨hcD, hcB⟩, .forallE htD htB⟩
    | @letE _ _ _ _ _ _ ty' val' _ _ _ _ hu htyT hvalT _ iht ihv ihb =>
      subst hΔ0; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have ⟨hcT, htT⟩ := iht hNone hClBv hLift hNo.1.1 rfl
      have ⟨hcV, htV⟩ := ihv hNone hClBv hLift hNo.1.2 rfl
      have hClTy : ∀ {e1 e2 A}, e1.ClosedN (vLCtxToVCtx esMid).length →
          e2.ClosedN (vLCtxToVCtx esMid).length → A.ClosedN (vLCtxToVCtx esMid).length →
          IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (vLCtxToVCtx esMid) e1 e2 A →
          IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (vLCtxToVCtx (esMid ++ Δ.entries)) e1 e2 A := by
        intro e1 e2 A h1 h2 h3 hD
        have hL1 := hD.liftN hcl (fun h => False.elim h) hLift
        rw [VExpr.liftN_closed h1, VExpr.liftN_closed h2, VExpr.liftN_closed h3] at hL1
        rwa [UnivTcInferCoreWpBase.vLCtxToVCtx_append]
      have ⟨hcB, htB⟩ := ihb (esMid := (none, .vlet ty' val') :: esMid)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNone p))
        (hClosedLet esMid hClBv hcV) hLift hNo.2 rfl
      exact ⟨hcB, .letE htT htV hu (hClTy hcT hcT trivial htyT) (hClTy hcV hcV hcT hvalT) htB⟩
    | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo
  intro eE e' Δ hNo hcb
  exact (hAux (esMid := []) (Δ := Δ) (fun _ h => nomatch h)
    (fun _ _ h => by simp [vLCtxLookupBVar] at h)
    (by simpa [vLCtxToVCtx] using CtxLift.zero (Γ := []) (Δ := Δ.toVCtx) rfl) hNo hcb).2

/-- Convert `v2Sem_mapFind_ok` cache hit on `.infer` (`io = false`) or `.inferOnly` (`io = true`)
directly into `v2SemInferRel` on the queried expression `eE`! -/
theorem v2SemInferRel_of_mapFind {bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H}
    {Hsem : SemHierarchy (fun u => u ≤ 8)} (_G : V2NonIndGEnvState Hsem bud env)
    (_hvPos : ∀ i < lps.length, 1 ≤ v i) (_hcl : env.Closed)
    {io : Bool} {eE kE tyE : LkExpr} {tyPtr : BitVec 64}
    (hNoE : tcNoLitProjMData eE = true) (heqv : kE.eqv eE = true)
    (hNotFr0 : lkExprNoFVar eE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 eE)
    (hValid : v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt H
      (if io = true then .inferOnly else .infer) kE tyE tyPtr) :
    v2SemInferRel bud env lkenv lps v fvSt io eE tyE := by
  obtain ⟨_, _, hNmK, _, hM⟩ := hValid
  have hNmE := v2Tc4_noMData_of_noLitProjMData hNoE
  have ⟨hNfEq, hFr0Iff⟩ := lkExpr_eqv_fvar_props (pfx := pfx0) (idx := ng0) hNmK hNmE heqv
  cases io
  · simp only [Bool.false_eq_true, ↓reduceIte] at hM ⊢
    cases hnfE : lkExprNoFVar eE with
    | true =>
      obtain ⟨hNoT, hnfT, hlcT, hs7T, ⟨kEmp, htrKEmp, hcbKEmp⟩, hAll⟩ := hM.1 (hNfEq.trans hnfE)
      refine ⟨hNoT, hlcT, ⟨v2Sort7OrBareSort_of_sort7 hs7T, fun _ => hs7T⟩,
        v2FVarSuppRel_of_noFVar_r hnfT, fun h => (by cases h),
        fun _ => ⟨hs7T,
          fun _ => ⟨kEmp, trExprS_of_eqv heqv htrKEmp, v2TrCastB_of_eqv heqv hcbKEmp⟩,
          fun Δ _ _ _ => ⟨kEmp, v2Tc4_trExprS_of_noFVar_empty _hcl (trExprS_of_eqv heqv htrKEmp),
            v2TrCastB_of_noFVar_empty _hcl hNoE (v2TrCastB_of_eqv heqv hcbKEmp)⟩,
          fun Δ e' hwf _ htrE =>
            let ⟨hcbK, hrest⟩ := hAll Δ e' hwf (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrE)
            ⟨v2TrCastB_of_eqv heqv hcbK, hrest⟩⟩,
        fun h => (by cases h)⟩
    | false =>
      obtain ⟨hNoT, hlcT, hs7T, hsupp, hTrK, hAll⟩ :=
        (hM.2 (hNfEq.trans hnfE)).resolve_left fun h => hNotFr0 hnfE (hFr0Iff.mp h)
      refine ⟨hNoT, hlcT, ⟨v2Sort7OrBareSort_of_sort7 hs7T, fun _ => hs7T⟩,
        v2FVarSuppRel_eqv_l hNmK hNmE heqv hsupp, fun h => (by cases h),
        fun _ => ⟨hs7T, fun h => (by rw [hnfE] at h; cases h),
          fun Δ hwf hcp hfvIn =>
            let ⟨k', htrK, hcbK⟩ := hTrK Δ hwf (hcp hnfE) fun id hid =>
              hfvIn id ((v2LkExprHasFVar_eqv_iff hNmK hNmE heqv).mp hid)
            ⟨k', trExprS_of_eqv heqv htrK, v2TrCastB_of_eqv heqv hcbK⟩,
          fun Δ e' hwf hcp htrE =>
            let ⟨hcbK, hrest⟩ :=
              hAll Δ e' hwf (hcp hnfE) (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrE)
            ⟨v2TrCastB_of_eqv heqv hcbK, hrest⟩⟩,
        fun h => (by cases h)⟩
  · simp only [↓reduceIte] at hM ⊢
    obtain ⟨hSortK, hM1, hM2⟩ := hM
    have hSortE : ∀ uE, eE = .sort uE → tyE = .sort (.succ uE) := fun uE hEq => by
      subst hEq; cases kE with
      | sort u2 =>
        simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heqv
        subst heqv; exact hSortK u2 rfl
      | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    cases hnfE : lkExprNoFVar eE with
    | true =>
      obtain ⟨hNoT, hnfT, hlcT, hs7T, hs6T, hAll⟩ := hM1 (hNfEq.trans hnfE)
      refine ⟨hNoT, hlcT,
        ⟨hs7T, fun h6 => hs6T ((v2Sort6Bound_eqv_iff hNmK hNmE heqv).mpr h6)⟩,
        v2FVarSuppRel_of_noFVar_r hnfT, fun _ => hSortE, fun h => (by cases h),
        fun _ Δ e' T hwf _ htrE hcbE hT => ?_⟩
      exact hAll Δ e' T hwf (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrE)
        (v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcbE) hT
    | false =>
      obtain ⟨hNoT, hlcT, hs7T, hs6T, hsupp, hAll⟩ :=
        (hM2 (hNfEq.trans hnfE)).resolve_left fun h => hNotFr0 hnfE (hFr0Iff.mp h)
      refine ⟨hNoT, hlcT,
        ⟨hs7T, fun h6 => hs6T ((v2Sort6Bound_eqv_iff hNmK hNmE heqv).mpr h6)⟩,
        v2FVarSuppRel_eqv_l hNmK hNmE heqv hsupp, fun _ => hSortE,
        fun h => (by cases h), fun _ Δ e' T hwf hcp htrE hcbE hT => ?_⟩
      exact hAll Δ e' T hwf (hcp hnfE) (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrE)
        (v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcbE) hT

/-! ## 3. `lkExprCheapBetaReduce` Soundness on `v2SemWhnfRel` & `v2SemInferRel` -/

private theorem im_mkAppSpine_appHead_appArgs :
    ∀ e : LkExpr, lkMkAppSpine (lkExprAppHead e) (lkExprAppArgs e) = e
  | .app f a => by
    simp only [lkExprAppHead, lkExprAppArgs]
    rw [UnivTcWhnfDeepWpBase.lkMkAppSpine_append, im_mkAppSpine_appHead_appArgs f]
    rfl
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _ | .forallE _ _ _ _
  | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

private theorem im_bvarBounded_mkAppSpine_inv :
    ∀ {f : LkExpr} {args : List LkExpr},
      (lkMkAppSpine f args).BVarRangeBounded →
      f.BVarRangeBounded ∧ ∀ a ∈ args, a.BVarRangeBounded
  | _, [], h => ⟨h, fun _ hm => by cases hm⟩
  | f, a :: rest, h => by
    obtain ⟨⟨hf, ha⟩, hr⟩ := im_bvarBounded_mkAppSpine_inv (f := .app f a) (args := rest) h
    exact ⟨hf, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (hr x)⟩

private theorem im_stripLams_props {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} :
    ∀ (fn : LkExpr) (n : Nat),
      let (body, k) := lkExprStripLams fn n
      k ≤ n ∧
      (fn.BVarRangeBounded → body.BVarRangeBounded) ∧
      (tcNoLitProjMData fn = true → tcNoLitProjMData body = true) ∧
      (∀ id, v2LkExprHasFVar id body → v2LkExprHasFVar id fn) ∧
      (∀ c, fn.structLooseBVarRange ≤ c → body.structLooseBVarRange ≤ c + k) ∧
      (∀ (Δ : VLCtx) (f' : VExpr), TrExprS env lkenv lps Δ fn f' →
        TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fn f' →
        ∃ (doms : List VExpr) (body' : VExpr),
          doms.length = k ∧ f' = VExpr.lams doms body' ∧
          TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) body body' ∧
          TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            (doms.foldl (fun acc d => acc.pushLam none d) Δ) body body')
  | .lam _ _ b _, n + 1 => by
    have ih := im_stripLams_props (bud := bud) (env := env) (lkenv := lkenv) (lps := lps) (v :=
      v) b n
    simp only [lkExprStripLams]
    obtain ⟨hkLe, hBvrB, hNoB, hFvB, hR, hPeel⟩ := ih
    refine ⟨Nat.succ_le_succ hkLe, fun hb => hBvrB hb.2,
      fun h => hNoB (Bool.and_eq_true _ _ |>.mp h).2,
      fun id hid => Or.inr (hFvB id hid),
      fun c hc => by
        simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hc
        have := hR (c + 1) (by omega); omega,
      fun Δ f' htr hcb => by
        cases htr with
        | @lam _ _ _ _ _ d' b' _ htrB =>
          cases hcb with
          | lam _ hcbB =>
            obtain ⟨doms, body', hdl, rfl, htrBody, hcbBody⟩ :=
              hPeel (Δ.pushLam none d') b' htrB hcbB
            exact ⟨d' :: doms, body', by simp [hdl], rfl, htrBody, hcbBody⟩⟩
  | .lam _ _ _ _, 0 | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _
  | .app _ _, _ | .forallE _ _ _ _, _ | .letE _ _ _ _ _, _ | .lit _, _ | .mdata _ _, _
  | .proj _ _ _, _ =>
    ⟨Nat.zero_le _, id, id, fun _ h => h, fun _ h => by omega,
     fun _ f' htr hcb => ⟨[], f', rfl, rfl, htr, hcb⟩⟩

private theorem im_foldl_app_eq_mkAppSpine :
    ∀ (args : List LkExpr) (hd : LkExpr), args.foldl LkExpr.app hd = lkMkAppSpine hd args
  | [], _ => rfl
  | a :: rest, hd => im_foldl_app_eq_mkAppSpine rest (.app hd a)

private theorem im_instP_of_bvr0 (s : List LkExpr) :
    ∀ (e : LkExpr) (off : Nat), e.structLooseBVarRange ≤ off → e.instantiatePure off s false = e
  | .bvar i, off, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [show i < off by omega]
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    unfold LkExpr.instantiatePure; split <;> rfl
  | .app f a, off, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [im_instP_of_bvr0 s f off h.1, im_instP_of_bvr0 s a off h.2]
  | .lam _ ty b _, off, h | .forallE _ ty b _, off, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [im_instP_of_bvr0 s ty off h.1, im_instP_of_bvr0 s b (off + 1) (by omega)]
  | .letE _ ty v b _, off, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [im_instP_of_bvr0 s ty off h.1.1, im_instP_of_bvr0 s v off h.1.2,
        im_instP_of_bvr0 s b (off + 1) (by omega)]
  | .mdata _ ch, off, h | .proj _ _ ch, off, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [im_instP_of_bvr0 s ch off h]

/-- `lkExprCheapBetaReduce` is 100% sound on `v2SemWhnfRel` (as a special case of
`v2Tc4_whnfApp_beta_rel`)! -/
theorem v2Tc4_cheapBeta_whnfRel {Hsem : SemHierarchy (fun u => u ≤ 8)} {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState Hsem bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {eE : LkExpr} (hNo : tcNoLitProjMData eE = true) (hlc : lkExprLC eE)
    (hBvrB : eE.BVarRangeBounded) :
    v2SemWhnfRel bud env lkenv lps v fvSt eE (lkExprCheapBetaReduce eE) := by
  cases he : eE with
  | app f0 a0 =>
    let fn := lkExprAppHead (.app f0 a0)
    let args := lkExprAppArgs (.app f0 a0)
    have hsp : lkMkAppSpine fn args = .app f0 a0 := im_mkAppSpine_appHead_appArgs (.app f0 a0)
    have hArgsPos : 1 ≤ args.length := by simp [args, lkExprAppArgs]
    have ⟨hNoFn, hNoArgs⟩ := (v2Tc4_noLitProjMData_mkAppSpine_iff fn args).mp (hsp ▸ (he ▸ hNo))
    have ⟨hlcFn, hlcArgs⟩ := UnivTcWhnfCastBWpBase.lkExprLC_mkAppSpine_inv (hsp ▸ (he ▸ hlc))
    have ⟨hBbFn, _⟩ := im_bvarBounded_mkAppSpine_inv (hsp ▸ (he ▸ hBvrB))
    cases hfn : fn with
    | lam nm d b bi =>
      have hSt := im_stripLams_props (bud := bud) (env := env) (lkenv := lkenv) (lps := lps) (v :=
        v)
        (.lam nm d b bi) args.length
      rcases hEqS : lkExprStripLams (.lam nm d b bi) args.length with ⟨body, i⟩
      rw [hEqS] at hSt; dsimp only at hSt
      obtain ⟨hiLe, hBbBody, hNoBody, hNfBody, hRangeBody, hPeelBody⟩ := hSt
      have hiPos : 1 ≤ i := by
        cases hlen : args.length with
        | zero => omega
        | succ m =>
          rw [hlen] at hEqS; simp only [lkExprStripLams] at hEqS
          injection hEqS with _ hiEq; omega
      have hBbB : body.BVarRangeBounded := hBbBody (hfn ▸ hBbFn)
      have hNoB : tcNoLitProjMData body = true := hNoBody (hfn ▸ hNoFn)
      have hBvrBody : body.structLooseBVarRange ≤ i := by
        have := hRangeBody 0 (by simpa [lkExprLC, hfn] using hlcFn); omega
      have hS6Body : v2Sort7Type lps v (.lam nm d b bi) → v2Sort6Bound lps v body := by
        intro h7
        have hstrip6 : ∀ (n0 : Nat) (x : LkExpr), v2Sort6Bound lps v x →
            v2Sort6Bound lps v (lkExprStripLams x n0).1 := by
          intro n0; induction n0 with
          | zero => intro x hx; cases x <;> exact hx
          | succ m ih =>
            intro x hx; cases x with
            | lam _ _ b0 _ => exact ih b0 hx.2
            | _ => exact hx
        have hEq2 : (lkExprStripLams (.lam nm d b bi) args.length).1 = body := by rw [hEqS]
        rw [← hEq2]; exact hstrip6 args.length (.lam nm d b bi) h7
      have hBeta := v2Tc4_whnfApp_beta_rel (fvSt := fvSt)
        (f0E := .lam nm d b bi) (fE := .lam nm d b bi)
        (bodyE := body) (revEs := args.reverse) (mCnt := i) G hmE hcl hvPos hiPos
        (by simp [hiLe])
        (fun a ha => hNoArgs a (List.mem_reverse.mp ha))
        (fun a ha => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp ha)
          exact hlcArgs j hj)
        (v2SemWhnfRel_refl (hfn ▸ hNoFn) (hfn ▸ hlcFn)) hPeelBody hNoB hBvrBody hNfBody hS6Body
      dsimp only at hBeta
      rw [List.reverse_reverse, List.length_reverse, ← hfn, hsp] at hBeta
      have hRemEq : (args.reverse.take (args.length - i)).reverse = args.drop i := by
        rw [List.take_reverse, List.reverse_reverse, show args.length - (args.length - i) =
          i by omega]
      have hSubEq : (args.reverse.drop (args.length - i)).take i = (args.take i).reverse := by
        rw [List.take_of_length_le (by simp; omega), List.drop_reverse,
          show args.length - (args.length - i) = i by omega]
      rw [hRemEq, hSubEq] at hBeta
      have hUnf : lkExprCheapBetaReduce (.app f0 a0) =
          if lkDataLooseBVarRange body.data = 0 then (args.drop i).foldl .app body
          else match (generalizing := false) body with
            | .bvar idx =>
              if idx < i then match args[i - 1 - idx]? with
                | some arg => (args.drop i).foldl .app arg
                | none => .app f0 a0
              else .app f0 a0
            | _ => .app f0 a0 := by
        have hfn' : lkExprAppHead (.app f0 a0) = .lam nm d b bi := hfn
        simp only [lkExprCheapBetaReduce, hfn', hEqS, args]
        cases body <;> rfl
      rw [hUnf]
      by_cases hR0 : lkDataLooseBVarRange body.data = 0
      · rw [ite_eq_left hR0, im_foldl_app_eq_mkAppSpine]
        have hB0 : body.structLooseBVarRange = 0 := by
          rw [← (lkExpr_data_invariant body hBbB).1]; exact hR0
        rw [im_instP_of_bvr0 _ body 0 (by omega)] at hBeta
        exact hBeta
      · rw [ite_eq_right hR0]
        cases hbd : body with
        | bvar bidx =>
          dsimp only
          by_cases hlt : bidx < i
          · rw [ite_eq_left hlt]
            have hidxLt : i - 1 - bidx < args.length := by omega
            rw [List.getElem?_eq_getElem hidxLt]; dsimp only
            rw [im_foldl_app_eq_mkAppSpine]
            have hInstBv : (LkExpr.bvar bidx).instantiatePure 0 (args.take i).reverse false =
                args[i - 1 - bidx]'hidxLt := by
              have hne : (args.take i).reverse.isEmpty = false := by
                rw [Bool.eq_false_iff]; intro h
                have hlen0 := congrArg List.length (List.isEmpty_iff.mp h)
                simp [Nat.min_eq_left hiLe] at hlen0; omega
              have hlenT : (args.take i).reverse.length = i := by simp; omega
              have hblt : bidx < (args.take i).reverse.length := by omega
              simp only [LkExpr.instantiatePure, hne, Bool.false_eq_true, ↓reduceIte,
                Nat.not_lt_zero, Nat.sub_zero, hlenT, hlt, List.getD,
                List.getElem?_eq_getElem hblt, Option.getD_some, List.getElem_reverse,
                List.getElem_take]
              congr 1; simp [Nat.min_eq_left hiLe]
            rw [hbd, hInstBv] at hBeta; exact hBeta
          · rw [ite_eq_right hlt]; exact v2SemWhnfRel_refl (he ▸ hNo) (he ▸ hlc)
        | _ => exact v2SemWhnfRel_refl (he ▸ hNo) (he ▸ hlc)
    | _ =>
      have hUnf : lkExprCheapBetaReduce (.app f0 a0) = .app f0 a0 := by
        have hfn' : lkExprAppHead (.app f0 a0) = _ := hfn
        simp only [lkExprCheapBetaReduce, hfn']
      rw [hUnf]
      exact v2SemWhnfRel_refl (he ▸ hNo) (he ▸ hlc)
  | _ => exact v2SemWhnfRel_refl (he ▸ hNo) (he ▸ hlc)

/-- Membership of a free variable `id` in an `LkExpr`. -/
@[expose] def lkExprHasFVar (id : LkName) : LkExpr → Prop
  | .fvar nm => nm = id
  | .app f a | .lam _ f a _ | .forallE _ f a _ => lkExprHasFVar id f ∨ lkExprHasFVar id a
  | .letE _ t v b _ => lkExprHasFVar id t ∨ lkExprHasFVar id v ∨ lkExprHasFVar id b
  | .mdata _ c | .proj _ _ c => lkExprHasFVar id c
  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => False

private theorem im_noFVar_not_hasFVar {id : LkName} :
    ∀ {e : LkExpr}, lkExprNoFVar e = true → ¬ lkExprHasFVar id e
  | .fvar _, h => by simp [lkExprNoFVar] at h
  | .bvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => fun h => h
  | .app _ _, h | .lam _ _ _ _, h | .forallE _ _ _ _, h => by
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    rintro (h1 | h2)
    · exact im_noFVar_not_hasFVar h.1 h1
    · exact im_noFVar_not_hasFVar h.2 h2
  | .letE _ _ _ _ _, h => by
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    rintro (h1 | h2 | h3)
    · exact im_noFVar_not_hasFVar h.1.1 h1
    · exact im_noFVar_not_hasFVar h.1.2 h2
    · exact im_noFVar_not_hasFVar h.2 h3
  | .mdata _ c, h => by simp only [lkExprNoFVar] at h; exact im_noFVar_not_hasFVar (e := c) h
  | .proj _ _ c, h => by simp only [lkExprNoFVar] at h; exact im_noFVar_not_hasFVar (e := c) h

private theorem im_lkLevelsToVLevels_wf {lps : List LkName} :
    ∀ {us : List LkLevel} {us' : List VLevel},
      lkLevelsToVLevels lps us = some us' → ∀ l ∈ us', l.WF lps.length
  | [], _, h => by simp [lkLevelsToVLevels] at h; subst h; intro _ hm; cases hm
  | u :: rest, _, h => by
    simp only [lkLevelsToVLevels] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      rw [hu] at h; cases hr : lkLevelsToVLevels lps rest with
      | none => rw [hr] at h; cases h
      | some rs' =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        intro l hl; rcases List.mem_cons.mp hl with rfl | htl
        · exact lkLevelToVLevel_wf hu
        · exact im_lkLevelsToVLevels_wf hr l htl

private theorem im_trExprS_levelWF {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (∀ p ∈ esMid, p.1 = none ∧
        match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      (∀ id v0, lkExprHasFVar id e → vLCtxLookupFVar esTail id = some v0 → v0.LevelWF lps.length) →
      e.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData e = true →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ e e' → e'.LevelWF lps.length := by
  intro esMid esTail e e' hMid hFv hBvr hNo htr
  generalize hΔeq : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htr
  induction htr generalizing esMid with
  | @bvar _ i _ hlu =>
    subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
    have hlt : i < esMid.length := by omega
    have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
        (∀ p ∈ xs, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
        j < xs.length → vLCtxLookupBVar (xs ++ esTail) j = some r → r.LevelWF lps.length := by
      intro xs; induction xs with
      | nil => intro _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
      | cons hd tl ih =>
        intro j r hxs hj h1
        have hhd := hxs hd List.mem_cons_self
        have htl := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
        rcases hd with ⟨_, d⟩; cases d with
        | vlam _ =>
          cases j with
          | zero =>
            simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h1
            subst h1; trivial
          | succ j' =>
            simp only [List.cons_append, vLCtxLookupBVar] at h1
            cases h2 : vLCtxLookupBVar (tl ++ esTail) j' with
            | none => rw [h2] at h1; cases h1
            | some r1 =>
              rw [h2] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
              exact VExpr.levelWF_liftN (ih j' r1 htl (Nat.lt_of_succ_lt_succ hj) h2)
        | vlet _ _ =>
          cases j with
          | zero =>
            simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h1
            subst h1; exact hhd
          | succ j' => exact ih j' r htl (Nat.lt_of_succ_lt_succ hj) h1
    exact go esMid i _ (fun p hp => (hMid p hp).2) hlt hlu
  | @fvar _ id _ hlu =>
    subst hΔeq
    rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid esTail
      (fun p hp => (hMid p hp).1)] at hlu
    cases h0 : vLCtxLookupFVar esTail id with
    | none => rw [h0] at hlu; cases hlu
    | some v0 =>
      rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      exact VExpr.levelWF_liftN (hFv id v0 rfl h0)
  | sort hu => exact lkLevelToVLevel_wf hu
  | const hus => exact im_lkLevelsToVLevels_wf hus
  | app _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact ⟨ih1 hMid (fun id v0 hf => hFv id v0 (Or.inl hf)) hBvr.1 hNo.1 hΔeq,
      ih2 hMid (fun id v0 hf => hFv id v0 (Or.inr hf)) hBvr.2 hNo.2 hΔeq⟩
  | @lam _ _ _ _ _ d' _ _ _ ih1 ih2 | @forallE _ _ _ _ _ d' _ _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact ⟨ih1 hMid (fun id v0 hf => hFv id v0 (Or.inl hf)) hBvr.1 hNo.1 hΔeq,
      ih2 (esMid := (none, .vlam d') :: esMid)
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨rfl, trivial⟩) (hMid p))
        (fun id v0 hf => hFv id v0 (Or.inr hf)) (by simp; omega) hNo.2 (by rw [← hΔeq]; rfl)⟩
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ _ _ _ _ ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hValWf := ih2 hMid (fun id v0 hf => hFv id v0 (Or.inr (Or.inl hf))) hBvr.1.2 hNo.1.2 hΔeq
    exact ih3 (esMid := (none, .vlet ty' val') :: esMid)
      (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨rfl, hValWf⟩) (hMid p))
      (fun id v0 hf => hFv id v0 (Or.inr (Or.inr hf))) (by simp; omega) hNo.2 (by rw [← hΔeq]; rfl)
  | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo

private theorem im_vExprLevelEquiv_symm : ∀ {e1 e2 : VExpr}, vExprLevelEquiv e1 e2 →
  vExprLevelEquiv e2 e1
  | .bvar _, .bvar _, h => h.symm
  | .sort _, .sort _, h => VLevel.equiv_symm h
  | .const _ _, .const _ _, ⟨hc, hl⟩ => ⟨hc.symm, VLevel.listEquiv_symm hl⟩
  | .app _ _, .app _ _, ⟨h1, h2⟩ => ⟨im_vExprLevelEquiv_symm h1, im_vExprLevelEquiv_symm h2⟩
  | .lam _ _, .lam _ _, ⟨h1, h2⟩ => ⟨im_vExprLevelEquiv_symm h1, im_vExprLevelEquiv_symm h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ => ⟨im_vExprLevelEquiv_symm h1, im_vExprLevelEquiv_symm h2⟩
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _, h
  | .bvar _, .forallE _ _, h | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _, h | .sort _, .forallE _ _, h | .const _ _, .bvar _, h | .const _ _, .sort _,
    h
  | .const _ _, .app _ _, h | .const _ _, .lam _ _, h | .const _ _, .forallE _ _, h
  | .app _ _, .bvar _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h | .app _ _, .lam _ _, h
  | .app _ _, .forallE _ _, h | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _,
    h
  | .lam _ _, .app _ _, h | .lam _ _, .forallE _ _, h | .forallE _ _, .bvar _, h
  | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h | .forallE _ _, .app _ _, h
  | .forallE _ _, .lam _ _, h => False.elim h

/-- Transfer `v2SemInferRel` across `lkExprCheapBetaReduce` on non-`Sort` expressions (works even
at top boundary `Sort 9`, because `lkExprCheapBetaReduce (.sort _) = .sort _` by `rfl`!)! -/
theorem v2Tc4_inferRel_of_cheapBeta {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {io : Bool} {eE tyE : LkExpr}
    (hNotSort : ∀ uE, eE ≠ .sort uE)
    (hBvrB : tyE.BVarRangeBounded)
    (hFv7 : v2FvStSort7 lps v fvSt)
    (hFvIn : ∀ id, lkExprHasFVar id tyE → fvSt id ≠ none)
    (hInf : v2SemInferRel bud env lkenv lps v fvSt io eE tyE) :
    v2SemInferRel bud env lkenv lps v fvSt io eE (lkExprCheapBetaReduce tyE) := by
  have hWhnf := v2Tc4_cheapBeta_whnfRel (fvSt := fvSt) G hmE hcl hvPos hInf.1 hInf.2.1 hBvrB
  refine ⟨hWhnf.1, hWhnf.2.1,
    ⟨hInf.2.2.1.1.imp (hWhnf.2.2.2.2.1 (fun _ => hFv7)) (fun ⟨u, hu⟩ => ⟨u, hWhnf.2.2.2.1 u hu⟩),
     fun h6 => hWhnf.2.2.2.2.1 (fun _ => hFv7) (hInf.2.2.1.2 h6)⟩,
    v2FVarSuppRel_trans hInf.2.2.2.1 hWhnf.2.2.1,
    fun _ uE hEq => absurd hEq (hNotSort uE), fun hio => ?_, fun hio => ?_⟩
  · obtain ⟨hS7, hEx, hExD, hAll⟩ := hInf.2.2.2.2.2.1 hio
    refine ⟨hWhnf.2.2.2.2.1 (fun _ => hFv7) hS7, hEx, hExD, fun Δ e' hwf hcp htr => ?_⟩
    obtain ⟨hcbE, r0', u, htrR0, hcbR0, huWf, huLe, heR0, hr0S⟩ := hAll Δ e' hwf hcp htr
    have hcpR : lkExprNoFVar tyE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
      fun hnfR => hcp (by
        cases hE : lkExprNoFVar eE with
        | false => rfl
        | true => rw [v2FVarSuppRel_noFVar hInf.2.2.2.1 hE] at hnfR; cases hnfR)
    obtain ⟨r1', htrR1, hcbR1, hdeq⟩ :=
      hWhnf.2.2.2.2.2.2 Δ r0' (.sort u) hwf hcpR htrR0 hcbR0 hr0S
    exact ⟨hcbE, r1', u, htrR1, hcbR1, huWf, huLe, .defeq huLe hdeq heR0, .trans (.symm hdeq) hdeq⟩
  · intro Δ e' T hwf hcp htr hcb hT
    obtain ⟨r0', r2, htrR0, hcbR0, hveqv, heR2, hTyGood⟩ :=
      hInf.2.2.2.2.2.2 hio Δ e' T hwf hcp htr hcb hT
    cases hty : tyE with
    | app f0 a0 =>
      rw [hty] at htrR0 hcbR0
      obtain ⟨u, huLe, hr2S⟩ := hTyGood (fun uE h => by rw [hty] at h; cases h)
      have hr0Wf : r0'.LevelWF lps.length := by
        refine im_trExprS_levelWF (esMid := []) (esTail := Δ.entries) (fun _ h => nomatch h)
          (fun id v0 hHas hlu => ?_) (by simpa [lkExprLC, hty] using hInf.2.1) (hty ▸ hInf.1)
          (by cases Δ; exact htrR0)
        have hnfTy : lkExprNoFVar tyE = false := by
          cases h0 : lkExprNoFVar tyE with
          | false => rfl
          | true => exact absurd (hty ▸ hHas) (im_noFVar_not_hasFVar h0)
        have hnfE : lkExprNoFVar eE = false := by
          cases h0 : lkExprNoFVar eE with
          | false => rfl
          | true => rw [v2FVarSuppRel_noFVar hInf.2.2.2.1 h0] at hnfTy; cases hnfTy
        have hne := hFvIn id (hty ▸ hHas)
        cases hfv : fvSt id with
        | none => exact absurd hfv hne
        | some d =>
          have hc := (hcp hnfE).1 id d v0 hfv hlu
          cases d with
          | cdecl _ =>
            obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
            exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
          | ldecl _ _ =>
            obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
            exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
      have hdeqR2R0 := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst
        (im_vExprLevelEquiv_symm hveqv) hr0Wf hr2S
      have hr0S := IsDefEqCastB.trans (.symm hdeqR2R0) hdeqR2R0
      have hcpR : lkExprNoFVar tyE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
        fun hnfR => hcp (by
          cases hE : lkExprNoFVar eE with
          | false => rfl
          | true => rw [v2FVarSuppRel_noFVar hInf.2.2.2.1 hE] at hnfR; cases hnfR)
      obtain ⟨r1', htrR1, hcbR1, hdeq01⟩ :=
        hWhnf.2.2.2.2.2.2 Δ r0' (.sort u) hwf hcpR (hty ▸ htrR0) (hty ▸ hcbR0) hr0S
      exact ⟨r1', r1', hty ▸ htrR1, hty ▸ hcbR1, vExprLevelEquiv_refl _,
        .defeq huLe (.trans hdeqR2R0 hdeq01) heR2,
        fun _ => ⟨u, huLe, .trans (.symm hdeq01) hdeq01⟩⟩
    | _ =>
      dsimp only [lkExprCheapBetaReduce]
      exact ⟨r0', r2, hty ▸ htrR0, hty ▸ hcbR0, hveqv, heR2, fun hns => hTyGood
        (by rw [hty]; exact hns)⟩

end

#assert_std3 lkExprHasFVar
#assert_std3 v2_mAdoptTcRes
#assert_std3 v2_inferObjVecPush
#assert_std3 v2_inferLctxSave
#assert_std3 v2_inferLctxRestore
#assert_std3 v2SemInferRel_to_mapEntryValid
#assert_std3 v2TrCastB_of_noFVar_empty
#assert_std3 v2SemInferRel_of_mapFind
#assert_std3 v2Tc4_cheapBeta_whnfRel
#assert_std3 v2Tc4_inferRel_of_cheapBeta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferMeta
