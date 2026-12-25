/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeRecArg
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTail
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorStage
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — `lk_v2_ind_build_minor` Stage D (Tail & Finish) & `xs`-Loop
  (`SingleFile/UnivV2IndObsFieldBridgeMinorIh`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Pure Helpers (`v2Obs_trExprS_weakTop`, `v2Obs_liftN_recField_to_vt`,
   `v2Obs_recFieldsOf_mem_spec`) & Cache-Ready Minor Postcondition (`v2Obs_bmMinorInertQ`).**
2. **Exact Fresh-Push Steppers (`v2Obs_bm_mkCdeclExact_step`, `v2Obs_bm_mkLocalForExact_step`):**
   step `lk_lctx_mk_cdecl_fresh` and `lk_v2_ind_mk_local_for` over `v2IndTcPre` while preserving
   `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt`.
3. **Stage-D Walkers (`v2Obs_bm_finish_inert_walk`, `v2Obs_bm_tail_inert_walk`):**
   walk `v2IndBuildMinorFinish` and `v2IndBuildMinorTail` preserving pure-data TC cache readiness.
4. **Stage-C `xs`-Loop Walker (`v2Obs_bm_xsLoop_inert_walk`):**
   constructively walks `v2IndBuildXsLoop` (`v2Obs_mkLocalForExact_of_canon` +
   `lk_expr_instantiate1` + `v2Obs_whnfInertAt_of_canon`) with **ZERO `hFieldBr` and ZERO
   semantic TC hypotheses**!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeMinorIh leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorTail UnivV2IndObsFinalCloseBuildMinorStage
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnf2a UnivV2IndObsFieldBridgeWhnf2
open UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean UnivV2IndObsFieldBridgeRecArg
open scoped LeanQbe.T.FC

/-! ## 0. Pure Helpers & Lift Commutation Lemmas -/

private theorem bmi_bv64_mul8 (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_ofNat])

private theorem bmi_liftN_comm_general (e : VExpr) (j d : Nat) :
    ∀ c m, c ≤ m → (e.liftN j m).liftN d c = (e.liftN d c).liftN j (m + d) := by
  induction e with
  | bvar i =>
    intro c m hcm; simp only [VExpr.liftN]
    by_cases h1 : m ≤ i
    · rw [ite_eq_left h1, VExpr.liftN, ite_eq_left (by omega : c ≤ i + j),
        ite_eq_left (by omega : c ≤ i), VExpr.liftN, ite_eq_left (by omega : m + d ≤ i + d)]
      congr 1; omega
    · rw [ite_eq_right h1, VExpr.liftN]
      by_cases h2 : c ≤ i
      · rw [ite_eq_left h2, VExpr.liftN, ite_eq_right (by omega : ¬ (m + d ≤ i + d))]
      · rw [ite_eq_right h2, VExpr.liftN, ite_eq_right (by omega : ¬ (m + d ≤ i))]
  | sort _ | const _ _ => intro _ _ _; rfl
  | app _ _ ihf iha => intro c m hcm; simp only [VExpr.liftN, ihf c m hcm, iha c m hcm]
  | lam _ _ iht ihb =>
    intro c m hcm; simp only [VExpr.liftN, iht c m hcm]
    have h1 := ihb (c + 1) (m + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
  | forallE _ _ iht ihb =>
    intro c m hcm; simp only [VExpr.liftN, iht c m hcm]
    have h1 := ihb (c + 1) (m + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

public section

theorem v2Obs_trExprS_weakTop {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δbase : VLCtx} {midFids : List LkName} {midVs : List VExpr} {e : LkExpr} {e' : VExpr}
    (hcl : env.Closed) (hml : midFids.length = midVs.length)
    (hFrB : ∀ f ∈ midFids, ∀ entry ∈ Δbase.entries, entry.1 ≠ some f)
    (hNd : midFids.Nodup) (hbvr : e.structLooseBVarRange = 0)
    (htr : TrExprS env lkenv lps Δbase e e') :
    TrExprS env lkenv lps (v2ObsPushLams Δbase midFids midVs) e (e'.liftN midVs.length 0) :=
  v2Obs_trExprS_weakMid hcl (topFids := []) (topVs := []) hml rfl hFrB
    (fun _ _ h => nomatch h) hNd hbvr htr

theorem v2Obs_liftN_recField_to_vt
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    {recArgs recIdxs : List VExpr} {F r t j : Nat}
    (hrLt : r < F) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let rawField := VExpr.foralls recArgs (VExpr.apps (.const vIt.name vd.indLvls)
      (VExpr.bvars params.length (r + recArgs.length) ++ recIdxs))
    let xsVs := recArgs.mapIdx (fun a dom =>
      ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (F - r) a).liftN t a).liftN j (F + t + a))
    let idxVs := recIdxs.map (fun idx =>
      ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (F - r) recArgs.length).liftN t
        recArgs.length).liftN j (F + t + recArgs.length))
    ((((vd.shiftRec rawField).liftN 1 r).liftN j r).liftN (F - r) 0).liftN t 0 =
      VExpr.foralls xsVs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
        (VExpr.bvars params.length (1 + j + F + t + recArgs.length) ++ idxVs)) := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  rw [v2Obs_bm_foralls_shiftRec, v2Obs_liftN_foralls, v2Obs_liftN_foralls,
    v2Obs_liftN_foralls, v2Obs_liftN_foralls]
  congr 1
  · apply List.ext_getElem (by simp)
    intro a h1 h2
    simp only [List.getElem_mapIdx, List.getElem_map, Nat.zero_add]
    rw [bmi_liftN_comm_general _ j (F - r) a (r + a) (by omega),
      show r + a + (F - r) = F + a by omega,
      bmi_liftN_comm_general _ j t a (F + a) (by omega),
      show F + a + t = F + t + a by omega]
  · simp only [List.length_mapIdx, List.length_map, Nat.zero_add]
    rw [v2Obs_bm_apps_shiftRec, v2Obs_bm_liftN_apps, v2Obs_bm_liftN_apps,
      v2Obs_bm_liftN_apps, v2Obs_bm_liftN_apps, v2Obs_bm_ctor_const_shiftRec]
    simp only [VExpr.liftN, List.map_append, v2Obs_bm_bvars_shiftRec,
      v2Obs_bm_bvars_liftN_ge params.length (r + recArgs.length) 1 (r + recArgs.length)
        (Nat.le_refl _),
      v2Obs_bm_bvars_liftN_ge params.length (r + recArgs.length + 1) j (r + recArgs.length)
        (by omega),
      v2Obs_bm_bvars_liftN_ge params.length (r + recArgs.length + 1 + j) (F - r) recArgs.length
        (by omega),
      v2Obs_bm_bvars_liftN_ge params.length (r + recArgs.length + 1 + j + (F - r)) t recArgs.length
        (by omega)]
    congr 1; congr 1
    · congr 1; omega
    · apply List.ext_getElem (by simp)
      intro q h1 h2
      simp only [List.getElem_map]
      rw [bmi_liftN_comm_general _ j (F - r) recArgs.length (r + recArgs.length) (by omega),
        show r + recArgs.length + (F - r) = F + recArgs.length by omega,
        bmi_liftN_comm_general _ j t recArgs.length (F + recArgs.length) (by omega),
        show F + recArgs.length + t = F + t + recArgs.length by omega]

end

private theorem bmi_rep_anon_step {Γc : Env} {st rt pool envRaw stRaw lh ln nmP pfxP : BitVec 64}
    {te : BitVec 32} {nm pfxN : LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hRep : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hNm : LiveNameIn H nmP nm)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) nmP)
    (hPfx : LiveNameIn H pfxP pfxN)
    (hPfxR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) pfxP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rN, LiveNameIn H' r rN) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γc "lk_name_replace_prefix" [i64, i64, i64, i64, i64] [i64] (rt, pool, nmP, pfxP, 1#64, ()) m Q
      (fun _ _ _ _ => False) := by
  have hInv1 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr 1#64) rest)))) := by
    have h1 := v2HeapInv_add_scalar (s := 1#64) hPre.2.2.2.2.2.2.2.2.1 (Or.inr (by decide))
    have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) 1#64 =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 1#64) rest))) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
        ↓reduceIte, bagSingle]; split <;> omega
    exact hEq ▸ h1
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr 1#64) rest) F m :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hInv1, hPre.2.2.2.2.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2⟩
  refine v2_rec_name_replace_pfx_step hRep hPre1 hNm
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hNmR)
    hPfx (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPfxR)
    (by rfl : LiveNameIn H 1#64 .anonymous)
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, show (1#64 : BitVec 64) ≠ 0#64 by decide,
        ↓reduceIte, bagSingle]; omega))
    fun r H' m' hle hrN hTc' => ?_
  have hInvW : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hTc'.2.2.2.2.2.2.2.2.1
  exact hQ r H' m'
    (hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
    hrN ⟨hTc'.1, hTc'.2.1, hTc'.2.2.1, hTc'.2.2.2.1, hTc'.2.2.2.2.1, hTc'.2.2.2.2.2.1,
      hTc'.2.2.2.2.2.2.1, hTc'.2.2.2.2.2.2.2.1, hInvW, hTc'.2.2.2.2.2.2.2.2.2.1,
      hTc'.2.2.2.2.2.2.2.2.2.2.1, hTc'.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem bmi_recFieldsOf_go_parse (vd : VInductDecl) :
    ∀ (fi : Nat) (fs : List VExpr) (entry : Nat × List VExpr × Nat × List VExpr),
      entry ∈ VInductDecl.recFieldsOf.go vd fi fs →
      ∃ hi : entry.1 - fi < fs.length,
        fi ≤ entry.1 ∧ vd.hasIndOcc (fs[entry.1 - fi]'hi) = true ∧
        vd.parseRecField entry.1 (fs[entry.1 - fi]'hi) =
          some (entry.2.1, entry.2.2.1, entry.2.2.2) := by
  intro fi fs; induction fs generalizing fi with
  | nil => intro _ hm; cases hm
  | cons f rest ih =>
    intro entry hm
    unfold VInductDecl.recFieldsOf.go at hm
    by_cases ho : vd.hasIndOcc f = true
    · rw [ite_eq_left ho] at hm
      cases hp : vd.parseRecField fi f with
      | none =>
        rw [hp] at hm
        obtain ⟨hi, hge, h1, h2⟩ := ih (fi + 1) entry hm
        have hSub : entry.1 - fi = (entry.1 - (fi + 1)) + 1 := by omega
        exact ⟨by simp; omega, by omega, by simpa [hSub] using h1, by simpa [hSub] using h2⟩
      | some p =>
        rcases p with ⟨rA, tJ, rI⟩; rw [hp] at hm
        rcases List.mem_cons.mp hm with rfl | htl
        · exact ⟨by simp, Nat.le_refl _, by simpa using ho, by simpa using hp⟩
        · obtain ⟨hi, hge, h1, h2⟩ := ih (fi + 1) entry htl
          have hSub : entry.1 - fi = (entry.1 - (fi + 1)) + 1 := by omega
          exact ⟨by simp; omega, by omega, by simpa [hSub] using h1, by simpa [hSub] using h2⟩
    · rw [ite_eq_right ho] at hm
      obtain ⟨hi, hge, h1, h2⟩ := ih (fi + 1) entry hm
      have hSub : entry.1 - fi = (entry.1 - (fi + 1)) + 1 := by omega
      exact ⟨by simp; omega, by omega, by simpa [hSub] using h1, by simpa [hSub] using h2⟩

public section

theorem v2Obs_recFieldsOf_mem_spec {vd : VInductDecl} {vC : VInductCtor}
    {entry : Nat × List VExpr × Nat × List VExpr} (h : entry ∈ vd.recFieldsOf vC) :
    ∃ hr : entry.1 < vC.fields.length,
      vd.hasIndOcc (vC.fields[entry.1]'hr) = true ∧
      vd.parseRecField entry.1 (vC.fields[entry.1]'hr) =
        some (entry.2.1, entry.2.2.1, entry.2.2.2) := by
  obtain ⟨hi, _, h1, h2⟩ := bmi_recFieldsOf_go_parse vd 0 vC.fields entry h
  exact ⟨by simpa using hi, by simpa using h1, by simpa using h2⟩

end

/-! ## 1. Cache-Ready Minor Postcondition & Exact Fresh-Push Steppers -/

public section

/-- Cache-ready postcondition predicate for compiled `lk_v2_ind_build_minor`, extending
`v2Obs_bmMinorQ` ONLY with pure-data `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and
`v2ObsTcCachesReadyAt`. -/
@[expose] def v2Obs_bmMinorInertQ (env : Spec.VEnv) (lps lpsRec : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv)
    (parFids minFids : List LkName) (mCFid pfxNm : LkName) (j : Nat)
    (hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length)
    (st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv : BitVec 64)
    (par minors lctx0 : List (BitVec 64)) (H0 : LkHeapMap) (ed0 : LkDecodeEnvData)
    (rest : Bag) (F : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
    (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
    (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
    (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
    ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
    uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
    ng'.toNat ≤ ng0.toNat + 20000 →
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
    v2ObsEnvSlotsMatch H' ed0 lkenv4 →
    v2ObsLctxAllCdecl H' lctxN' →
    v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
    v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxN' td' →
    (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh0 ∧ lctxN' = lctx0) →
    (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctx0 ∧
      v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
      (∀ fid' ty', v2ObsLctxFvarTy H0 lctx0 fid' ty' → fid' ≠ fid) ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δcur domE (vd.minorTele[j]'hjm)) →
    v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
      (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
      m' → Q (mfv, ()) m'

/-- Step `lk_lctx_mk_cdecl_fresh` (`v2ObsLctxMkCdeclExactSpec`) over `v2IndTcPre`, preserving
`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt`! -/
theorem v2Obs_bm_mkCdeclExact_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices
      unP tyP : BitVec 64} {te bi : BitVec 32}
    {par ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lkenv4 : LkEnv}
    {rest : Bag} {pfxNm unV : LkName} {tyE : LkExpr}
    {F : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hngLt : ng.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt pfxNm ng H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td)
    (hUn : LiveNameIn H unP unV)
    (hUnR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) unP)
    (hTy : LiveExprIn H tyP tyE)
    (hTyR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) tyP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) m)
    (hK : ∀ fv lh' ln' ng' H' lctxN' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      (ng' = ng ∨ ng' = ng + 1#64) →
      v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ng' = ng + 1#64 ∧ LiveExprIn H' fv (.fvar (.num pfxNm ng.toNat)) ∧
        lctxN' = lh' :: lctxN ∧ v2FvarInLctx H' lctxN' (.num pfxNm ng.toNat) ∧
        v2ObsLctxFvarTy H' lctxN' (.num pfxNm ng.toNat) tyE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' →
      K fv m') :
    v2Call1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
      (rt, st + 168#64, st + 192#64, unP, tyP, bi, ()) K m := by
  let Rmk := bagAdd td.bag (bagAdd ed.bag rest)
  have hInvMk : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by
    have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by
      funext q; simp only [Rmk, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  let Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hFrMk : LkExtFramed ext (sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest) := fun q c hq mx hmx =>
    hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Frest] at hmx; fperm hmx)
  have hmMk : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; dsimp only [Frest]; fperm hm
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun fv m' => ∃ lh' ln' ng' H' lctxN',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H H' ∧
      (ng' = ng ∨ ng' = ng + 1#64) ∧ LiveLctxChainMemSafe H' lctxN' lh' ∧
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
        (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
      (fv ≠ 0#64 → ng' = ng + 1#64 ∧
        LiveExprIn H' fv (.fvar (.num pfxNm ng.toNat)) ∧ lctxN' = lh' :: lctxN ∧
        v2FvarInLctx H' lctxN' (.num pfxNm ng.toNat) ∧
        v2ObsLctxFvarTy H' lctxN' (.num pfxNm ng.toNat) tyE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng' ⋆
        Frest) m') hMkCd
    ⟨lh, ln, pool, ngPfx, ng, H, ext, Rmk, lctxN, pfxNm, unV, tyE, Frest,
     hPre.2.2.1, hst192, hngLt, hPre.2.2.2.2.2.2.2.1, hPfx, hFr, hNd, hUn, hUnR, hTy, hTyR,
     hInvMk, hFrMk, hmMk,
     fun fv lh' ln' ng' H' lctxN' m' hle hng hLctx' hFr' hNd' hInv' h0f hne hm' =>
       ⟨lh', ln', ng', H', lctxN', hle, hng, hLctx', hFr', hNd', hInv', h0f, hne, hm'⟩⟩)
    fun fv m' ⟨lh', ln', ng', H', lctxN', hle, hng, hLctx', hFr', hNd', hInv', h0f, hne, hm'⟩ => ?_
  have hleAll : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rmk, rcSupp, bagAdd] at hx ⊢; omega) hq
  have hngLe : ng.toNat ≤ ng'.toNat := by
    rcases hng with rfl | rfl
    · exact Nat.le_refl _
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hInv1 : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rmk, bagAdd]; omega
    exact hEq ▸ hInv'
  have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h)) hInv1.1.1
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h))
  have hAr1 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hInv1.1.1
    (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd, bagEmpty] at hx ⊢; omega) hq)
  have hSpl1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) ln' ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx) fun mA hmA =>
      v2Obs_cell64_dom_eq (st + 176#64) ln ln'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) mA
        (by fperm hmA) fun mB hmB =>
      v2Obs_cell64_dom_eq (st + 200#64) ng ng'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆ F) mB
        (by unfold v2IndPosExtraMem sfNameGenMem at hmB
            unfold sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
            rw [BitVec.add_assoc st 192#64 8#64,
              show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB; fperm hmB)
        fun mC hmC => h0 mC (by
          unfold v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem
          rw [BitVec.add_assoc st 192#64 8#64,
            show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
          fperm hmC)
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx', hInv1,
     hSpl1, fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
       hSpl1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by have h0 : (td.mem (H, ext) stRaw rt pool envRaw ⋆
          (ed.mem (H, ext) envRaw ⋆
           (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F))))
                m' := by
          dsimp only [Frest] at hm'; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm'
        have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB := H')
          (fun _ _ _ _ hp => hp)) h0
        have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H')
          (fun _ _ hp => hp)) (by fperm h1 : (ed.mem (H, ext) envRaw ⋆
            (td.mem (H', ext) stRaw rt pool envRaw ⋆
             LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
               (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F))) m')
        unfold v2IndTcSliceMem; fperm h2⟩
  have hSlot' := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPre.2.2.2.1 hInv1.1.1
    (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
  have ⟨hAllCd', hRdy'⟩ : v2ObsLctxAllCdecl H' lctxN' ∧
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td := by
    by_cases hfv0 : fv = 0#64
    · obtain ⟨_, hlctxEq⟩ := h0f hfv0
      exact ⟨hlctxEq ▸ v2Obs_lctxAllCdecl_mono hleAll hPre.2.2.2.2.2.2.2.1
        (fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)) hAllCd,
        hlctxEq ▸ v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hPre.2.2.2.2.1
          hPre.2.2.2.2.2.2.2.1 hInv1.1.1 hleAll hngLe hRdy⟩
    · obtain ⟨_, _, hPush, _, hTy1, _⟩ := hne hfv0
      exact v2Obs_lctx_push_allCdecl_ready hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1 hLctx' hInv1.1.1
        hleAll hngLe hPush hFr hAllCd hRdy hTy1
  exact hK fv lh' ln' ng' H' lctxN' m' hleAll hng hSlot' hAllCd' hFr' hNd' hRdy' h0f hne hPre'

/-- Step `lk_v2_ind_mk_local_for` (`v2ObsMkLocalForExactSpec`) over `v2IndTcPre`, preserving
`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt`! -/
theorem v2Obs_bm_mkLocalForExact_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices piP : BitVec 64}
    {te : BitVec 32} {par ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lkenv4 : LkEnv}
    {rest : Bag} {pfxNm unV : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {F : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hngLt : ng.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt pfxNm ng H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td)
    (hPi : LiveExprIn H piP (.forallE unV domE bdE bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) piP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) m)
    (hK : ∀ fv lh' ln' ng' H' lctxN' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      (ng' = ng ∨ ng' = ng + 1#64) →
      v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ng' = ng + 1#64 ∧ LiveExprIn H' fv (.fvar (.num pfxNm ng.toNat)) ∧
        lctxN' = lh' :: lctxN ∧ v2FvarInLctx H' lctxN' (.num pfxNm ng.toNat) ∧
        v2ObsLctxFvarTy H' lctxN' (.num pfxNm ng.toNat) domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' →
      K fv m') :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piP, ()) K m := by
  let Rmk := bagAdd td.bag (bagAdd ed.bag rest)
  have hInvMk : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by
    have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by
      funext q; simp only [Rmk, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  let Frest := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hFrMk : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest) := fun q c hq mx hmx =>
    hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Frest] at hmx; fperm hmx)
  have hmMk : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; dsimp only [Frest]; fperm hm
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun fv m' => ∃ lh' ln' ng' H' lctxN',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H H' ∧
      (ng' = ng ∨ ng' = ng + 1#64) ∧ LiveLctxChainMemSafe H' lctxN' lh' ∧
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
        (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
      (fv ≠ 0#64 → ng' = ng + 1#64 ∧
        LiveExprIn H' fv (.fvar (.num pfxNm ng.toNat)) ∧ lctxN' = lh' :: lctxN ∧
        v2FvarInLctx H' lctxN' (.num pfxNm ng.toNat) ∧
        v2ObsLctxFvarTy H' lctxN' (.num pfxNm ng.toNat) domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng' ⋆
        Frest) m') hMkLoc
    ⟨rt, lh, ln, pool, ngPfx, ng, H, ext, Rmk, lctxN, pfxNm, unV, domE, bdE, bi, Frest,
     hPre.2.2.1, hst192, hngLt, hPre.2.2.2.2.2.2.2.1, hPfx, hFr, hNd, hPi, hPiR,
     hInvMk, hFrMk, hmMk,
     fun fv lh' ln' ng' H' lctxN' m' hle hng hLctx' hFr' hNd' hInv' h0f hne hm' =>
       ⟨lh', ln', ng', H', lctxN', hle, hng, hLctx', hFr', hNd', hInv', h0f, hne, hm'⟩⟩)
    fun fv m' ⟨lh', ln', ng', H', lctxN', hle, hng, hLctx', hFr', hNd', hInv', h0f, hne, hm'⟩ => ?_
  have hleAll : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rmk, rcSupp, bagAdd] at hx ⊢; omega) hq
  have hngLe : ng.toNat ≤ ng'.toNat := by
    rcases hng with rfl | rfl
    · exact Nat.le_refl _
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hInv1 : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rmk, bagAdd]; omega
    exact hEq ▸ hInv'
  have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h)) hInv1.1.1
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) (fun _ _ _ h => h))
  have hAr1 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hInv1.1.1
    (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd, bagEmpty] at hx ⊢; omega) hq)
  have hSpl1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F)) :=
    v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) ln' ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx) fun mA hmA =>
      v2Obs_cell64_dom_eq (st + 176#64) ln ln'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) mA
        (by fperm hmA) fun mB hmB =>
      v2Obs_cell64_dom_eq (st + 200#64) ng ng'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆ F) mB
        (by unfold v2IndPosExtraMem sfNameGenMem at hmB
            unfold sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]
            rw [BitVec.add_assoc st 192#64 8#64,
              show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB; fperm hmB)
        fun mC hmC => h0 mC (by
          unfold v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem
          rw [BitVec.add_assoc st 192#64 8#64,
            show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
          fperm hmC)
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F) m' :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx', hInv1,
     hSpl1, fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
       hSpl1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by have h0 : (td.mem (H, ext) stRaw rt pool envRaw ⋆
          (ed.mem (H, ext) envRaw ⋆
           (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F))))
                m' := by
          dsimp only [Frest] at hm'; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm'
        have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HA := H) (HB := H')
          (fun _ _ _ _ hp => hp)) h0
        have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H')
          (fun _ _ hp => hp)) (by fperm h1 : (ed.mem (H, ext) envRaw ⋆
            (td.mem (H', ext) stRaw rt pool envRaw ⋆
             LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
               (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta F))) m')
        unfold v2IndTcSliceMem; fperm h2⟩
  have hSlot' := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr ngPfx) rest))) hPre.2.2.2.1 hInv1.1.1
    (hleAll.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
  have ⟨hAllCd', hRdy'⟩ : v2ObsLctxAllCdecl H' lctxN' ∧
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td := by
    by_cases hfv0 : fv = 0#64
    · obtain ⟨_, hlctxEq⟩ := h0f hfv0
      exact ⟨hlctxEq ▸ v2Obs_lctxAllCdecl_mono hleAll hPre.2.2.2.2.2.2.2.1
        (fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)) hAllCd,
        hlctxEq ▸ v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hPre.2.2.2.2.1
          hPre.2.2.2.2.2.2.2.1 hInv1.1.1 hleAll hngLe hRdy⟩
    · obtain ⟨_, _, hPush, _, hTy1, _⟩ := hne hfv0
      exact v2Obs_lctx_push_allCdecl_ready hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1 hLctx' hInv1.1.1
        hleAll hngLe hPush hFr hAllCd hRdy hTy1
  exact hK fv lh' ln' ng' H' lctxN' m' hleAll hng hSlot' hAllCd' hFr' hNd' hRdy' h0f hne hPre'

/-! ## 2. Stage D — Cache-Ready Finish & Tail Walkers -/

/-- Stage-D Finish walker preserving `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and
`v2ObsTcCachesReadyAt` across `lctx` restore and `mfv` creation! -/
theorem v2Obs_bm_finish_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {parFids minFids : List LkName}
    {mCFid pfxNm cnmV : LkName} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv cnm cur nbu capp nv mty : BitVec 64}
    {te rc1 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {mtyE : LkExpr} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hst192 : st + 192#64 ≠ 0#64)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32)
    (hnbuLe : nbu.toNat ≤ 64) (hnvLe : nv.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSub0 : ∀ p ∈ lctx0, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4)
    (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm cnmV)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hMtyOk :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      rc1 = 0#32 → mty ≠ 0#64 ∧ LiveExprIn H mty mtyE ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δcur mtyE (vd.minorTele[j]'hjm))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    v2IndBuildMinorFinish Γc st rt cnm lh0 ln0 cur nbu capp nv Q mty rc1 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  unfold v2IndBuildMinorFinish
  refine v2Obs_bm_decOpt_step hDec hPre fun H1 m1 hLe1 hPre1 => ?_
  refine v2Obs_bm_decOpt_step hDec hPre1 fun H2 m2 hLe2 hPre2 => ?_
  let Fvv := cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
    array64 (st + 3120#64) uv ⋆ array64 (st + 4144#64) xs ⋆ F
  have hPre2Vv : v2IndTcPre st rt pool envRaw stRaw lh ln te H2 ext ed0 td lctxN
      (bagAdd (v2BagOfArrPrefix nv.toNat vv)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr mty) Rkeep0)))
      (array64 (st + 3632#64) vv ⋆ Fvv) m2 := by
    have hEqF : v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F) =
        (array64 (st + 3632#64) vv ⋆ Fvv) := by
      funext mx; apply propext; dsimp only [Fvv]; unfold v2IndPosExtraMem v2RecBuildExtraMem
      constructor <;> intro hm <;> fperm hm
    exact hEqF ▸ hPre2
  refine v2Obs_bm_decArr_step hDecArr (by omega) (by omega) hPre2Vv fun vv' H3 m3 hvv'L hLe3
    hPre3Vv => ?_
  let Fbu := cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 3120#64) uv ⋆
    array64 (st + 3632#64) vv' ⋆ array64 (st + 4144#64) xs ⋆ F
  have hPre3Bu : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext ed0 td lctxN
      (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr mty) Rkeep0))
      (array64 (st + 2608#64) bu ⋆ Fbu) m3 := by
    have hEqF : (array64 (st + 3632#64) vv' ⋆ Fvv) = (array64 (st + 2608#64) bu ⋆ Fbu) := by
      funext mx; apply propext; dsimp only [Fvv, Fbu]; constructor <;> intro hm <;> fperm hm
    exact hEqF ▸ hPre3Vv
  refine v2Obs_bm_decArr_step hDecArr (by omega) (by omega) hPre3Bu fun bu' H4 m4 hbu'L hLe4
    hPre4Bu => ?_
  let Rm := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr mty) Rkeep0))
  have hLeH4 : LkHeapLeOn (HeapReach H (rcSupp Rm)) H H4 := by
    have s1 : LkHeapLeOn (HeapReach H (rcSupp Rm)) H H1 := hLe1.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rm, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp
    have s2 : LkHeapLeOn (HeapReach H (rcSupp Rm)) H H2 :=
      LkHeapLeOn.trans s1 (hLe2.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rm, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) s1 (fun _ hx => TwoZoneReach.root hx) p hp))
    have s3 : LkHeapLeOn (HeapReach H (rcSupp Rm)) H H3 :=
      LkHeapLeOn.trans s2 (hLe3.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rm, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) s2 (fun _ hx => TwoZoneReach.root hx) p hp))
    exact LkHeapLeOn.trans s3 (hLe4.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rm, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) s3 (fun _ hx => TwoZoneReach.root hx) p hp))
  have hLe04 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H4 :=
    LkHeapLeOn.trans hLe0 (hLeH4.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rm, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLh0R0 : lh0 ≠ 1#64 → HeapReach H0 (rcSupp RkeepE0) lh0 := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hLctx0 hne)
  have hLctx0_H : LiveLctxChainMemSafe H lctx0 lh0 := by
    cases hLctx0 with
    | nil => exact .nil
    | cons h1 hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe0 (heapClosed_reach H0 _)
        (hLh0R0 (fun h => by subst h; exact absurd hc.2.1 (by decide))) (.cons h1 hc hent htl)
  have hLctx0_4 : LiveLctxChainMemSafe H4 lctx0 lh0 := by
    cases hLctx0 with
    | nil => exact .nil
    | cons h1 hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLe04 (heapClosed_reach H0 _)
        (hLh0R0 (fun h => by subst h; exact absurd hc.2.1 (by decide))) (.cons h1 hc hent htl)
  have hPre4 : v2IndTcPre st rt pool envRaw stRaw lh ln te H4 ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr mty)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu' uv vv' xs F)) m4 := by
    have hEqF : (array64 (st + 2608#64) bu' ⋆ Fbu) =
        v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu' uv vv' xs F) := by
      funext mx; apply propext; dsimp only [Fbu]; unfold v2IndPosExtraMem v2RecBuildExtraMem
      constructor <;> intro hm <;> fperm hm
    exact v2_pos_tcPre_rebag (fun q => by simp only [Rkeep0, bagAdd]; omega) (hEqF ▸ hPre4Bu)
  refine v2Obs_bm_restore_lctx_step hDec hLctx0_4 hPre4 fun H5 m5 hLe45 hPre5 => ?_
  have hLeH5 : LkHeapLeOn (HeapReach H (rcSupp Rm)) H H5 :=
    LkHeapLeOn.trans hLeH4 (hLe45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rm, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH4 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLe05 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H5 :=
    LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe04 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hSlot5 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr mty) Rkeep0))
    hPre.2.2.2.1 hPre5.2.2.2.2.2.2.2.2.1.1.1
    (hLeH5.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rm, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
  have hAllCd5 := v2Obs_lctxAllCdecl_mono hLe05 hLctx0 hLh0R0 hAllCd0
  have hFr5 := v2ObsLctxFreshAt_mono hLe05 hPre5.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hngGe hFr0
  have hNd5 := v2ObsLctxNoDup_mono hLe05 hPre5.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0
  have hRdy5 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr mty)
    (bagAdd (v2BagOfOptPtr ngPfx) rest)) hPre.2.2.2.2.1 hLctx0_H hPre5.2.2.2.2.2.2.2.2.1.1.1
    (hLeH5.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rm, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (Nat.le_refl _)
    (v2Obs_tcCachesReadyAt_sub hSub0 (Nat.le_refl _) hRdy)
  by_cases hrc1 : rc1 ≠ 0#32
  · rw [ite_eq_left hrc1]
    refine v2Obs_bm_decOpt_step hDec hPre5 fun H6 m6 hLe56 hPre6 => ?_
    refine v2Obs_bm_wr_te_tcPre (te' := rc1) hPre6 fun m7 hPre7 => ?_
    have hLe06 := LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hLh0R5 : lh0 ≠ 1#64 → HeapReach H5 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre5.2.2.2.2.2.2.2.1 hne)
    exact hQ 0#64 lh0 ln0 ng rc1 ta ti ui bu' uv vv' xs lctx0 H6 ext td m7 htaL htiL huiL
      (hbu'L.trans hbuL) huvL (hvv'L.trans hvvL) hxsL (by omega) hLe06
      (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag Rkeep0) hPre5.2.2.2.1
        hPre7.2.2.2.2.2.2.2.2.1.1.1 (hLe56.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot5)
      (v2Obs_lctxAllCdecl_mono hLe56 hPre5.2.2.2.2.2.2.2.1 hLh0R5 hAllCd5)
      (v2ObsLctxFreshAt_mono hLe56 hPre7.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1 hLh0R5
        (Nat.le_refl _) hFr5)
      (v2ObsLctxNoDup_mono hLe56 hPre7.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1 hLh0R5 hNd5)
      (v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hPre5.2.2.2.2.1
        hPre5.2.2.2.2.2.2.2.1 hPre7.2.2.2.2.2.2.2.2.1.1.1 hLe56 (Nat.le_refl _) hRdy5)
      (fun _ => ⟨hrc1, rfl, rfl⟩) (fun h => absurd rfl h)
      (v2_pos_tcPre_rebag (fun q => by
        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
        hPre7)
  · rw [ite_eq_right hrc1]
    have hrc0 : rc1 = 0#32 := Classical.not_not.mp hrc1
    obtain ⟨hmtyNe, hMtyL, hMtyTr⟩ := hMtyOk hrc0
    have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5; fperm hm5,
      ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5; fperm hm5,
        ?_⟩⟩
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun a mx => a = 1#64 ∧ mx = m5) hAnon
      (by dsimp only [lkNameAnonSpec]; exact ⟨rfl, rfl⟩)) fun a mx ⟨ha, hmx⟩ => ?_
    cases ha; cases hmx
    have hLift05 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
        HeapReach H5 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) p := fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe05.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [RkeepE0, rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) p hp)
    have hCnm5 := liveNameIn_mono_on hLe05 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by
        simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        hCnmR0) hCnm0
    have hInd5 := liveNameIn_mono_on hLe05 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by
        simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR0) hIndNm0
    refine ⟨_, bmi_rep_anon_step hRepPfx hPre5 hCnm5 (hLift05 _ hCnmR0) hInd5 (hLift05 _ hIndNmR0)
      fun mnm H6 m6 hLe56 hMnmL hPre6 => ?_, fun _ _ h => h⟩
    have hLe06 := LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hLh0R5 : lh0 ≠ 1#64 → HeapReach H5 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr mty)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lh0 := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre5.2.2.2.2.2.2.2.1 hne)
    have hSlot6 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) hPre5.2.2.2.1
      hPre6.2.2.2.2.2.2.2.2.1.1.1 (hLe56.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot5
    have hAllCd6 := v2Obs_lctxAllCdecl_mono hLe56 hPre5.2.2.2.2.2.2.2.1 hLh0R5 hAllCd5
    have hFr6 := v2ObsLctxFreshAt_mono hLe56 hPre6.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1
      hLh0R5 (Nat.le_refl _) hFr5
    have hNd6 := v2ObsLctxNoDup_mono hLe56 hPre6.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1
      hLh0R5 hNd5
    have hRdy6 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr mty)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)) hPre5.2.2.2.2.1 hPre5.2.2.2.2.2.2.2.1
      hPre6.2.2.2.2.2.2.2.2.1.1.1 hLe56 (Nat.le_refl _) hRdy5
    have hMtyL6 : LiveExprIn H6 mty mtyE :=
      liveExprIn_mono_on hLe56 (heapClosed_reach H5 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmtyNe, ↓reduceIte, bagSingle]; omega))
        (liveExprIn_mono_on hLeH5 (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rm, rcSupp, bagAdd, v2BagOfOptPtr, hmtyNe, ↓reduceIte,
              bagSingle]; omega)) hMtyL)
    dsimp only
    by_cases hmnm0 : mnm = 0#64
    · rw [ite_eq_left hmnm0]
      have hPre6' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mty)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)) (fun q => by
          subst hmnm0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre6
      refine ⟨_, v2_pos_dec_extra_step hDec hmtyNe hPre6' fun _ H7 m7 hLe67 hPre7 => ?_,
        fun _ _ h => h⟩
      refine v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre7 fun m8 hPre8 => ?_
      have hLe07 := LkHeapLeOn.trans hLe06 (hLe67.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06 (fun _ hx => TwoZoneReach.root hx) p
          hp))
      have hLh0R6 : lh0 ≠ 1#64 → HeapReach H6 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hPre6'.2.2.2.2.2.2.2.1 hne)
      exact hQ 0#64 lh0 ln0 ng 15#32 ta ti ui bu' uv vv' xs lctx0 H7 ext td m8 htaL htiL huiL
        (hbu'L.trans hbuL) huvL (hvv'L.trans hvvL) hxsL (by omega) hLe07
        (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag Rkeep0) hPre6'.2.2.2.1
          hPre8.2.2.2.2.2.2.2.2.1.1.1 (hLe67.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot6)
        (v2Obs_lctxAllCdecl_mono hLe67 hPre6'.2.2.2.2.2.2.2.1 hLh0R6 hAllCd6)
        (v2ObsLctxFreshAt_mono hLe67 hPre8.2.2.2.2.2.2.2.2.1.1.1 hPre6'.2.2.2.2.2.2.2.1 hLh0R6
          (Nat.le_refl _) hFr6)
        (v2ObsLctxNoDup_mono hLe67 hPre8.2.2.2.2.2.2.2.2.1.1.1 hPre6'.2.2.2.2.2.2.2.1 hLh0R6 hNd6)
        (v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) rest) hPre6'.2.2.2.2.1
          hPre6'.2.2.2.2.2.2.2.1 hPre8.2.2.2.2.2.2.2.2.1.1.1 hLe67 (Nat.le_refl _) hRdy6)
        (fun _ => ⟨by decide, rfl, rfl⟩) (fun h => absurd rfl h)
        (v2_pos_tcPre_rebag (fun q => by
          simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
          hPre8)
    · rw [ite_eq_right hmnm0]
      obtain ⟨mnmV, hMnmL6⟩ := hMnmL hmnm0
      have hPfx6 := liveNameIn_mono_on hLe06 (heapClosed_reach H0 _)
        (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx0
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
          omega)) hPfx0
      have hPre6' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr mnm) (bagAdd (v2BagOfOptPtr mty) rest)))
        (fun q => by simp only [bagAdd]; omega) hPre6
      refine v2Obs_bm_mkCdeclExact_step hMkCd hst192 (by omega) hPfx6 hSlot6 hAllCd6 hFr6 hNd6
        hRdy6 hMnmL6 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmnm0, ↓reduceIte, bagSingle]; omega))
        hMtyL6 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmtyNe, ↓reduceIte, bagSingle]; omega))
        hPre6' fun mfv lh7 ln7 ng7 H7 lctxN7 m7 hLe67 hng7 hSlot7 hAllCd7 hFr7 hNd7 hRdy7
          h0f hne7 hPre7 => ?_
      have hPre7Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mnm)
        (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr mfv)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (fun q => by simp only [bagAdd]; omega) hPre7
      refine ⟨_, v2_pos_dec_extra_step hDec hmnm0 hPre7Sw fun _ H8 m8 hLe78 hPre8 => ?_,
        fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hmtyNe hPre8 fun _ H9 m9 hLe89 hPre9 => ?_,
        fun _ _ h => h⟩
      let R7 := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      have hLe78' : LkHeapLeOn (HeapReach H7 (rcSupp R7)) H7 H8 := hLe78.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [R7, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hLe79 : LkHeapLeOn (HeapReach H7 (rcSupp R7)) H7 H9 :=
        LkHeapLeOn.trans hLe78' (hLe89.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [R7, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H7 _) hLe78' (fun _ hx => TwoZoneReach.root hx)
            p hp))
      have hLe09 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H9 := by
        have h07 := LkHeapLeOn.trans hLe06 (hLe67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06 (fun _ hx => TwoZoneReach.root hx)
            p hp))
        have hLh0R7 : ∀ p, HeapReach H0 (rcSupp RkeepE0) p →
            HeapReach H7 (rcSupp R7) p := fun p hp => by
          by_cases hm0 : mfv = 0#64
          · obtain ⟨hlh7E, _⟩ := h0f hm0
            exact heapReach_mono_roots (fun q hq => by
                simp only [R7, RkeepE0, Rkeep0, rcSupp, bagAdd, hlh7E] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) h07 (fun _ hx =>
                TwoZoneReach.root hx)
                p hp)
          · obtain ⟨_, _, hPush7, _, _, _⟩ := hne7 hm0
            have h1 := heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06
              (fun _ hx => TwoZoneReach.root hx) p hp
            exact heapReach_mono_roots (fun q hq => by
              simp only [R7, rcSupp, bagAdd] at hq ⊢; omega)
              (v2Obs_p5_lift_lctx_push (R1 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
                (R2 := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr mfv)
                  (bagAdd (v2BagOfOptPtr ngPfx) rest))))
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hPre6'.2.2.2.2.2.2.2.1 hPush7 hPre7.2.2.2.2.2.2.2.1
                (hLe67.anti fun q hq => heapReach_mono_roots
                  (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) p
                (heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) h1))
        exact LkHeapLeOn.trans h07 (hLe79.anti hLh0R7)
      have hLh7R : lh7 ≠ 1#64 → HeapReach H7 (rcSupp R7) lh7 := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [R7, rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hPre7.2.2.2.2.2.2.2.1 hne)
      have hSlot9 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) hPre7.2.2.2.1
        hPre9.2.2.2.2.2.2.2.2.1.1.1 (hLe79.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [R7, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot7
      have hAllCd9 := v2Obs_lctxAllCdecl_mono hLe79 hPre7.2.2.2.2.2.2.2.1 hLh7R hAllCd7
      have hFr9 := v2ObsLctxFreshAt_mono hLe79 hPre9.2.2.2.2.2.2.2.2.1.1.1 hPre7.2.2.2.2.2.2.2.1
        hLh7R (Nat.le_refl _) hFr7
      have hNd9 := v2ObsLctxNoDup_mono hLe79 hPre9.2.2.2.2.2.2.2.2.1.1.1 hPre7.2.2.2.2.2.2.2.1
        hLh7R hNd7
      have hRdy9 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr mfv)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)) hPre7.2.2.2.2.1 hPre7.2.2.2.2.2.2.2.1
        hPre9.2.2.2.2.2.2.2.2.1.1.1 hLe79 (Nat.le_refl _) hRdy7
      have hng7Bd : ng7.toNat ≤ ng0.toNat + 20000 := by
        rcases hng7 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hmfv0 : mfv = 0#64
      · rw [ite_eq_left hmfv0]
        obtain ⟨hlh7Eq, hlctx7Eq⟩ := h0f hmfv0
        exact v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre9 fun m10 hPre10 =>
          hQ 0#64 lh7 ln7 ng7 15#32 ta ti ui bu' uv vv' xs lctxN7 H9 ext td m10 htaL htiL huiL
            (hbu'L.trans hbuL) huvL (hvv'L.trans hvvL) hxsL hng7Bd hLe09 hSlot9 hAllCd9 hFr9 hNd9
            hRdy9 (fun _ => ⟨by decide, hlh7Eq, hlctx7Eq⟩) (fun h => absurd rfl h) (hmfv0 ▸ hPre10)
      · rw [ite_eq_right hmfv0]
        obtain ⟨_, hMfvL7, hPush7, hIn7, hTy7, hNotOld7⟩ := hne7 hmfv0
        have hMfvL9 : LiveExprIn H9 mfv (.fvar (.num pfxNm ng.toNat)) :=
          liveExprIn_mono_on hLe79 (heapClosed_reach H7 _)
            (TwoZoneReach.root (by
              simp only [R7, rcSupp, bagAdd, v2BagOfOptPtr, hmfv0, ↓reduceIte, bagSingle]; omega))
            hMfvL7
        have hIn9 : v2FvarInLctx H9 lctxN7 (.num pfxNm ng.toNat) :=
          v2FvarInLctx_mono hLe79 hPre7.2.2.2.2.2.2.2.1 hLh7R hIn7
        have hTy9 : v2ObsLctxFvarTy H9 lctxN7 (.num pfxNm ng.toNat) mtyE :=
          v2ObsLctxFvarTy_mono hLe79 hPre7.2.2.2.2.2.2.2.1 hLh7R hTy7
        exact hQ mfv lh7 ln7 ng7 te ta ti ui bu' uv vv' xs lctxN7 H9 ext td m9 htaL htiL huiL
          (hbu'L.trans hbuL) huvL (hvv'L.trans hvvL) hxsL hng7Bd hLe09 hSlot9 hAllCd9 hFr9 hNd9
          hRdy9 (fun h => absurd h hmfv0)
          (fun _ => ⟨.num pfxNm ng.toNat, mtyE, hMfvL9, hPush7, hIn9, hTy9,
            fun fid' ty' h0 => hNotOld7 fid' ty' (v2ObsLctxFvarTy_mono hLe06 hLctx0 hLh0R0 h0),
            hMtyTr⟩)
          hPre9

/-- Stage-D Tail walker (`v2IndBuildMinorTail`) preserving `v2ObsEnvSlotsMatch`,
`v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt`! -/
theorem v2Obs_bm_tail_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids vFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs vDomEs idxEs : List LkExpr} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv cnm cur nbu capp nv : BitVec 64}
    {te rc0 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hst192 : st + 192#64 ≠ 0#64)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32)
    (hnbuLe : nbu.toNat ≤ 64) (hnvLe : nv.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSub0 : ∀ p ∈ lctx0, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4) (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hNdL : rc0 = 0#32 → v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hOk : rc0 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).mapIdx (fun t entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).liftN
          j (vC.fields.length + t))
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      let Δall := v2ObsPushLams Δbu vFids ihsL
      let R := (vd.recFieldsOf vC).length
      let cAppE := LkExpr.app (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
        (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar))
      vCtors[j]? = some vC ∧ lkNameToVName c0.name = vC.name ∧ lps.Nodup ∧
      ((hasLEB = false ∧ lpsRec = lps) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
      parFids.length = params.length ∧ minFids.length = j ∧
      nbu.toNat = vC.fields.length ∧ bFids.length = vC.fields.length ∧
      bDomEs.length = vC.fields.length ∧
      nv.toNat = R ∧ vFids.length = R ∧ vDomEs.length = R ∧
      idxEs.length = vC.indices.length ∧
      (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids).Nodup ∧
      capp ≠ 0#64 ∧ LiveExprIn H capp cAppE ∧
      (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
          (hkd : k < bDomEs.length),
        LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
      (∀ k (_hk : k < nv.toNat) (hkl : k < vv.length) (hkf : k < vFids.length)
          (hkd : k < vDomEs.length),
        LiveExprIn H (vv[k]'hkl) (.fvar (vFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxN (vFids[k]'hkf) (vDomEs[k]'hkd)) ∧
      (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) ∧
      (∀ t (_h1 : t < vFids.length) (h2 : t < vDomEs.length) (h3 : t < ihsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δbu (vFids.take t) (ihsL.take t)) (vDomEs[t]'h2) (ihsL[t]'h3)) ∧
      (∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δall (idxEs[q]'h1)
          ((((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN R 0).liftN j
            (vC.fields.length + R))))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q nv rc0 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rtail := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))
  unfold v2IndBuildMinorTail
  by_cases hrc : rc0 = 0#32
  · rw [ite_eq_left hrc]
    obtain ⟨hVCGet, hCnmV, hLpsNd, hElim, hParFL, hMinFL, hnbuEq, hBFidsL, hBDomL, hnvEq,
      hVFidsL, hVDomL, hIdxLen, hAllNd, hcappNe, hcappL, hBuLive, hVvLive, hBDomTr, hVDomTr,
      hIdxTr⟩ := hOk hrc
    let cAppE := LkExpr.app (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
      (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar))
    refine ⟨_, v2Obs_p5_mkPi_val_step (fvsPtr := st + 3632#64) (fvPtrs := vv)
      (fids := vFids) (domEs := vDomEs) (bodyE := cAppE) hMkPi (by omega) (by omega) (by omega)
      (by omega) hPre (hNdL hrc) hcappL
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcappNe, ↓reduceIte, bagSingle]; omega))
      (fun k hk hkl hkf hkd =>
        let ⟨hL, hTy⟩ := hVvLive k hk hkl hkf hkd
        ⟨hL, hTy, TwoZoneReach.root (by
          have hne := (v2Obs_liveExpr_ctor_s1 hL).1
          have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
          simp only [rcSupp, bagAdd]; omega)⟩)
      (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
        array64 (st + 3120#64) uv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw)
      (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    constructor <;> intro hm <;> fperm hm)
      (fun mt1 H1 m1 hLe1 hMt1L hPre1 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H1 :=
      LkHeapLeOn.trans hLe0 (hLe1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    have hSlot1 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rtail))
      hPre.2.2.2.1 hPre1.2.2.2.2.2.2.2.2.1.1.1 (hLe1.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Rtail, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
    have hRdy1 := v2Obs_tcCachesReadyAt_mono (R := Rtail) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
      hPre1.2.2.2.2.2.2.2.2.1.1.1 hLe1 (Nat.le_refl _) hRdy
    by_cases hmt1 : mt1 = 0#64
    · rw [ite_eq_left hmt1]
      have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr capp)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
          (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr 0#64) Rkeep0)))))
        (fun q => by
          subst hmt1; simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
        hPre1
      exact v2Obs_bm_finish_inert_walk (mtyE := .bvar 0) hDec hDecArr hAnon hRepPfx hMkCd hst192
        htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe hngLe hngB hngGe hLe01 hLctx0 hSub0
        hSlot1 hAllCd0 hFr0 hNd0 hRdy1 hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
        (fun h => absurd h (by decide)) hPre1' hQ
    · rw [ite_eq_right hmt1]
      obtain ⟨dVv, hdVvL, hdVvDom, hMt1L1⟩ := hMt1L hmt1
      have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh) Rtail)))) lh := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
      have hNdL1 := v2ObsLctxNoDup_mono hLe1 hPre1.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
        hLhR (hNdL hrc)
      refine ⟨_, v2Obs_p5_mkPi_val_step (fvsPtr := st + 2608#64) (fvPtrs := bu)
        (fids := bFids) (domEs := bDomEs) (bodyE := v2ObsMkPiReal vFids dVv cAppE)
        hMkPi (by omega) (by omega) (by omega) (by omega) hPre1 hNdL1 hMt1L1
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmt1, ↓reduceIte, bagSingle]; omega))
        (fun k hk hkl hkf hkd =>
          let ⟨hL, hTy⟩ := hBuLive k hk hkl hkf hkd
          have hne := (v2Obs_liveExpr_ctor_s1 hL).1
          have hR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
              (bagAdd (v2BagOfOptPtr lh) Rtail)))) (bu[k]'hkl) :=
            TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
              simp only [Rtail, rcSupp, bagAdd]; omega)
          ⟨liveExprIn_mono_on hLe1 (heapClosed_reach H _) hR hL,
           v2ObsLctxFvarTy_mono hLe1 hPre.2.2.2.2.2.2.2.1 hLhR hTy,
           TwoZoneReach.root (by
             have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
             simp only [rcSupp, bagAdd]; omega)⟩)
        (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
          cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
          cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
          array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 3120#64) uv ⋆
          array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
          td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext) envRaw)
        (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      constructor <;> intro hm <;> fperm hm)
        (fun mty H2 m2 hLe2 hMtyL hPre2 => ?_), fun _ _ h => h⟩
      dsimp only
      have hLe02 := LkHeapLeOn.trans hLe01 (hLe2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hq => TwoZoneReach.root hq) p
          hp))
      have hSlot2 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr mt1) Rtail))) hPre1.2.2.2.1 hPre2.2.2.2.2.2.2.2.2.1.1.1
        (hLe2.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rtail, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot1
      have hRdy2 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr mt1) Rtail)
        hPre1.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 hPre2.2.2.2.2.2.2.2.2.1.1.1 hLe2 (Nat.le_refl _) hRdy1
      have hPre2Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mt1)
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr mty) Rkeep0)))))) (fun q => by simp only [Rkeep0, bagAdd]; omega)
        hPre2
      refine ⟨_, v2_pos_dec_extra_step hDec hmt1 hPre2Sw fun _ H3 m3 hLe3 hPre3 => ?_,
        fun _ _ h => h⟩
      have hLe03 := LkHeapLeOn.trans hLe02 (hLe3.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hq => TwoZoneReach.root hq) p
          hp))
      have hSlot3 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr mty) Rtail))) hPre2Sw.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1
        (hLe3.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rtail, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot2
      have hRdy3 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr mty) Rtail)
        hPre2Sw.2.2.2.2.1 hPre2Sw.2.2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1
        (hLe3.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rtail, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (Nat.le_refl _) hRdy2
      by_cases hmty0 : mty = 0#64
      · rw [ite_eq_left hmty0]
        exact v2Obs_bm_finish_inert_walk (mtyE := .bvar 0) hDec hDecArr hAnon hRepPfx hMkCd hst192
          htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe hngLe hngB hngGe hLe03 hLctx0 hSub0
          hSlot3 hAllCd0 hFr0 hNd0 hRdy3 hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
          (fun h => absurd h (by decide)) hPre3 hQ
      · rw [ite_eq_right hmty0]
        obtain ⟨dBu, hdBuL, hdBuDom, hMtyL2⟩ := hMtyL hmty0
        have hMtyL3 := liveExprIn_mono_on hLe3 (heapClosed_reach H2 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmty0, ↓reduceIte, bagSingle]; omega)) hMtyL2
        have hMinTr := v2Obs_minorTele_tr_real (c0 := c0) (vC := vC) (dBu := dBu) (dVv := dVv)
          hjm hVCGet hCnmV hLpsNd hElim hParFL hMinFL hBFidsL hBDomL hVFidsL hVDomL hIdxLen hAllNd
          ⟨by omega, hdBuDom⟩ ⟨by omega, hdVvDom⟩ hBDomTr hVDomTr hIdxTr
        exact v2Obs_bm_finish_inert_walk
          (mtyE := v2ObsMkPiReal bFids dBu (v2ObsMkPiReal vFids dVv cAppE))
          hDec hDecArr hAnon hRepPfx hMkCd hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe
          hngLe hngB hngGe hLe03 hLctx0 hSub0 hSlot3 hAllCd0 hFr0 hNd0 hRdy3 hPfx0 hIndNm0 hIndNmR0
          hCnm0 hCnmR0 (fun _ => ⟨hmty0, hMtyL3, hMinTr⟩) hPre3 hQ
  · rw [ite_eq_right hrc]
    have hPre0 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr capp)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr 0#64) Rkeep0)))))
      (fun q => by simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre
    exact v2Obs_bm_finish_inert_walk (mtyE := .bvar 0) hDec hDecArr hAnon hRepPfx hMkCd hst192
      htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe hngLe hngB hngGe hLe0 hLctx0 hSub0
      hSlot hAllCd0 hFr0 hNd0 hRdy hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun h => absurd h hrc)
      hPre0 hQ

end

/-! ## 3. Stage C — `v2IndBuildXsLoop` Walker (`v2Obs_bm_xsLoop_inert_walk`) -/

private theorem bmi_xsLoop_isPi {env : Spec.VEnv} {lkenv4 : LkEnv} {lpsRec : List LkName}
    {Δ : VLCtx} {e : LkExpr} {dV bV : VExpr}
    (hAllLam : ∀ entry ∈ Δ.entries, ∃ f? ty, entry = (f?, .vlam ty))
    (hLc : e.structLooseBVarRange = 0) (hCl : v2ObsExprClean e = true)
    (hTr : TrExprS env lkenv4 lpsRec Δ e (.forallE dV bV)) :
    ∃ un d b bi, e = .forallE un d b bi := by
  cases e with
  | forallE un d b bi => exact ⟨un, d, b, bi, rfl⟩
  | bvar _ => simp [LkExpr.structLooseBVarRange] at hLc
  | fvar fid =>
    exfalso
    have go : ∀ (es : List (Option LkName × VLocalDecl)) (v : VExpr),
        (∀ entry ∈ es, ∃ f? ty, entry = (f?, .vlam ty)) →
        vLCtxLookupFVar es fid = some v → ∃ k, v = .bvar k := by
      intro es; induction es with
      | nil => intro _ _ h; cases h
      | cons e es ihe =>
        intro v hA h; obtain ⟨f?, ty, rfl⟩ := hA e List.mem_cons_self
        cases f? with
        | none =>
          simp only [vLCtxLookupFVar] at h
          cases hR : vLCtxLookupFVar es fid with
          | none => rw [hR] at h; cases h
          | some ev =>
            rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
            obtain ⟨k, rfl⟩ := ihe ev (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
            exact ⟨k + 1, by simpa [VExpr.liftN] using h.symm⟩
        | some f =>
          simp only [vLCtxLookupFVar] at h
          by_cases hEq : (f == fid) = true
          · rw [ite_eq_left hEq] at h; cases h; exact ⟨0, rfl⟩
          · rw [ite_eq_right hEq] at h
            cases hR : vLCtxLookupFVar es fid with
            | none => rw [hR] at h; cases h
            | some ev =>
              rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
              obtain ⟨k, rfl⟩ := ihe ev (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
              exact ⟨k + 1, by simpa [VExpr.liftN] using h.symm⟩
    cases hTr with
    | fvar hLu => obtain ⟨k, hk⟩ := go _ _ hAllLam hLu; cases hk
  | lit l =>
    exfalso
    have hEqL : trLit l = .forallE dV bV :=
      ((show ∀ {v}, TrExprS env lkenv4 lpsRec Δ (.lit l) v → v = trLit l from fun h => by
        cases h; rfl) hTr).symm
    cases l with
    | natVal n => cases n <;> simp [trLit, trNatLit, vNatZero, vNatSucc] at hEqL
    | strVal s => simp [trLit, trStrLit] at hEqL
  | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ => cases hTr
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hCl

private theorem bmi_xsLoop_fresh_nodup {parFids minFids bFids vFids xsFids : List LkName}
    {mCFid fidNew : LkName} {paramsRec minT shiftedF ihsL xsVsTake : List VExpr}
    {motiveB : VExpr}
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids).Nodup)
    (hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids) :
    (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ (xsFids ++ [fidNew])).Nodup ∧
    vLCtxFreshFVar (v2ObsPushLams (v2ObsPushLams (v2ObsPushLams
      (v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) motiveB)
        minFids minT) bFids shiftedF) vFids ihsL) xsFids xsVsTake) fidNew := by
  refine ⟨?_, ?_⟩
  · have hP : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ (xsFids ++ [fidNew])).Perm
        (fidNew :: (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids)) := by
      have h1 : parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ (xsFids ++ [fidNew]) =
          (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids) ++ [fidNew] := by
        simp [List.append_assoc]
      rw [h1]; exact List.perm_append_singleton fidNew _
    exact hP.nodup_iff.mpr (List.nodup_cons.mpr ⟨hFidNotOld, hAllNd⟩)
  · have hNotP : fidNew ∉ parFids := fun h => hFidNotOld (by simp [h])
    have hNeMc : mCFid ≠ fidNew := fun h => hFidNotOld (by simp [h])
    have hNotM : fidNew ∉ minFids := fun h => hFidNotOld (by simp [h])
    have hNotB : fidNew ∉ bFids := fun h => hFidNotOld (by simp [h])
    have hNotV : fidNew ∉ vFids := fun h => hFidNotOld (by simp [h])
    have hNotX : fidNew ∉ xsFids := fun h => hFidNotOld (by simp [h])
    refine v2Obs_bm_pushLams_fresh_of_notin (v2Obs_bm_pushLams_fresh_of_notin
      (v2Obs_bm_pushLams_fresh_of_notin (v2Obs_bm_pushLams_fresh_of_notin ?_ hNotM)
        hNotB) hNotV) hNotX
    intro entry hent
    rcases List.mem_cons.mp hent with rfl | hrest
    · intro h; exact hNeMc (Option.some.inj h)
    · exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h) hNotP entry hrest

private theorem bmi_xsLoop_xsLive_upd {H H1 H5 H7 : LkHeapMap} {td : LkDecodeTcStateData}
    {ed0 : LkDecodeEnvData} {lh1 nXs xfv : BitVec 64}
    {xs lctxN lctxN1 : List (BitVec 64)} {R1 RbaseS : Bag}
    {xsFids : List LkName} {fidNew : LkName} {xsDomEs : List LkExpr} {domE : LkExpr}
    (hLctx1 : LiveLctxChainMemSafe H1 lctxN1 lh1) (hLctx5 : LiveLctxChainMemSafe H5 lctxN1 lh1)
    (hxsL : xs.length = 32) (hnXs32 : nXs.toNat < 32)
    (hxfL : xsFids.length = nXs.toNat) (hxdL : xsDomEs.length = nXs.toNat)
    (hnXs1 : (nXs + 1#64).toNat = nXs.toNat + 1) (hxfv0 : xfv ≠ 0#64)
    (hR1 : ∀ q, v2BagOfArrPrefix nXs.toNat xs q ≤ R1 q)
    (hle1 : LkHeapLeOn (HeapReach H (rcSupp R1)) H H1)
    (hle15 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat
        (xs.set nXs.toNat xfv)) RbaseS)))))) H1 H5)
    (hle57 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat (xs.set nXs.toNat xfv)) RbaseS))))) H5 H7)
    (hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat
        (xs.set nXs.toNat xfv)) RbaseS))))) lh1)
    (hLh1R5 : lh1 ≠ 1#64 → HeapReach H5 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat (xs.set nXs.toNat xfv)) RbaseS)))) lh1)
    (hLiftTy07 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE → v2ObsLctxFvarTy H7 lctxN1 f tyE)
    (hXfvL1 : LiveExprIn H1 xfv (.fvar fidNew))
    (hXfvTy1 : v2ObsLctxFvarTy H1 lctxN1 fidNew domE)
    (hXsLive : ∀ a (_ha : a < nXs.toNat) (hal : a < xs.length) (haf : a < xsFids.length)
        (had : a < xsDomEs.length),
      LiveExprIn H (xs[a]'hal) (.fvar (xsFids[a]'haf)) ∧
      v2ObsLctxFvarTy H lctxN (xsFids[a]'haf) (xsDomEs[a]'had)) :
    ∀ a (_ha : a < (nXs + 1#64).toNat) (hal : a < (xs.set nXs.toNat xfv).length)
      (haf : a < (xsFids ++ [fidNew]).length) (had : a < (xsDomEs ++ [domE]).length),
      LiveExprIn H7 ((xs.set nXs.toNat xfv)[a]'hal) (.fvar ((xsFids ++ [fidNew])[a]'haf)) ∧
      v2ObsLctxFvarTy H7 lctxN1 ((xsFids ++ [fidNew])[a]'haf) ((xsDomEs ++ [domE])[a]'had) := by
  intro a ha hal haf had
  let xs1 := xs.set nXs.toNat xfv
  by_cases halt : a < nXs.toNat
  · have hget : xs1[a]'hal = xs[a]'(by omega) := List.getElem_set_ne (by omega) hal
    obtain ⟨hL, hTy⟩ := hXsLive a halt (by omega) (by omega) (by omega)
    have hne := (v2Obs_liveExpr_ctor_s1 hL).1
    have hL1 := liveExprIn_mono_on hle1 (heapClosed_reach H _) (TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos halt (by omega) hne
      have hle := hR1 (xs[a]'(by omega)); unfold rcSupp; omega)) hL
    have hL5 := liveExprIn_mono_on hle15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nXs + 1#64).toNat)
        (by omega) hal (by rw [hget]; exact hne)
      rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)) hL1
    have hL7 := liveExprIn_mono_on hle57 (heapClosed_reach H5 _) (TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nXs + 1#64).toNat)
        (by omega) hal (by rw [hget]; exact hne)
      rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)) hL5
    rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact ⟨hL7, hLiftTy07 _ _ hTy⟩
  · have hae : a = nXs.toNat := by omega
    subst hae
    have hget : xs1[nXs.toNat]'hal = xfv := List.getElem_set_self hal
    rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [hxfL, hxdL, Nat.sub_self, List.getElem_cons_zero]
    have hL5 := liveExprIn_mono_on hle15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nXs + 1#64).toNat)
        (by omega) hal (by rw [hget]; exact hxfv0)
      rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)) hXfvL1
    have hL7 := liveExprIn_mono_on hle57 (heapClosed_reach H5 _) (TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nXs + 1#64).toNat)
        (by omega) hal (by rw [hget]; exact hxfv0)
      rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)) hL5
    exact ⟨hL7, v2ObsLctxFvarTy_mono hle57 hLctx5 hLh1R5
      (v2ObsLctxFvarTy_mono hle15 hLctx1 hLh1R hXfvTy1)⟩

private theorem bmi_xsLoop_allIn_upd {H H1 H5 H7 : LkHeapMap}
    {lh1 : BitVec 64} {lctxN lctxN1 : List (BitVec 64)}
    {R15 R57 : Bag} {parFids minFids bFids vFids xsFids : List LkName} {mCFid fidNew : LkName}
    {domE : LkExpr}
    (hLctx1 : LiveLctxChainMemSafe H1 lctxN1 lh1) (hLctx5 : LiveLctxChainMemSafe H5 lctxN1 lh1)
    (hle15 : LkHeapLeOn (HeapReach H1 (rcSupp R15)) H1 H5)
    (hle57 : LkHeapLeOn (HeapReach H5 (rcSupp R57)) H5 H7)
    (hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp R15) lh1)
    (hLh1R5 : lh1 ≠ 1#64 → HeapReach H5 (rcSupp R57) lh1)
    (hAllIn : ∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids,
      ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE)
    (hLiftTy07 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE → v2ObsLctxFvarTy H7 lctxN1 f tyE)
    (hXfvTy1 : v2ObsLctxFvarTy H1 lctxN1 fidNew domE) :
    ∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ (xsFids ++ [fidNew]),
      ∃ tyE, v2ObsLctxFvarTy H7 lctxN1 f tyE := by
  intro f hf
  by_cases hfn : f = fidNew
  · subst hfn
    exact ⟨domE, v2ObsLctxFvarTy_mono hle57 hLctx5 hLh1R5
      (v2ObsLctxFvarTy_mono hle15 hLctx1 hLh1R hXfvTy1)⟩
  · have hfOld : f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids := by
      simp only [List.mem_append, List.mem_singleton] at hf ⊢
      rcases hf with (((((h1 | h2) | h3) | h4) | h5) | (h6 | h7))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr h4))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h6
      · exact absurd h7 hfn
    obtain ⟨ty0, hty0⟩ := hAllIn f hfOld
    exact ⟨ty0, hLiftTy07 f ty0 hty0⟩

private theorem bmi_xsLoop_afterPush {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {vC : VInductCtor}
    {parFids minFids bFids vFids xsFids : List LkName} {mCFid pfxNm un : LkName}
    {xsDomEs : List LkExpr} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {recArgs recIdxs : List VExpr} {r t j rem : Nat}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ngStart nindices
      levels recNm mC nMin tmpFv cur nbu capp nv xsH : BitVec 64}
    {uTy nXs lh ng lh1 ln1 ng1 xfv unP domP bdP : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxXs0 lctxN lctxN1 : List (BitVec 64)}
    {H0 HXs0 H H1 : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {sc : List UInt8} {F : Mem 64 → Prop}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop} {m3 : Mem 64}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hrem : rem + 1 = recArgs.length - nXs.toNat) (hnLe : nXs.toNat ≤ recArgs.length)
    (hnLt32 : nXs.toNat < 32) (htaL : ta.length = 32) (hxsL : xs.length = 32)
    (hxfL : xsFids.length = nXs.toNat) (hxdL : xsDomEs.length = nXs.toNat)
    (hng1Ge : ngStart.toNat ≤ ng1.toNat) (hng1Bd : ng1.toNat ≤ ngStart.toNat + (nXs.toNat + 1))
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids).Nodup)
    (hAllIn : ∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids,
      ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE)
    (hLctxH : LiveLctxChainMemSafe H lctxN lh) (hPush1 : lctxN1 = lh1 :: lctxN)
    (hSubXs1 : ∀ p ∈ lctxXs0, p ∈ lctxN1) (hle1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag
      (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
          (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) rest)))))))))))))) H H1)
    (hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H1) (hLeXs01 : LkHeapLeOn (HeapReach HXs0 (rcSupp
        (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
            (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs0 H1)
    (hSlot1 : v2ObsEnvSlotsMatch H1 ed0 lkenv4) (hAllCd1 : v2ObsLctxAllCdecl H1 lctxN1)
    (hFr1 : v2ObsLctxFreshAt pfxNm ng1 H1 lctxN1) (hNd1 : v2ObsLctxNoDup H1 lctxN1)
    (hRdy1 : v2ObsTcCachesReadyAt pfxNm ng1 H1 envRaw ed0 lctxN1 td)
    (huNe : uTy ≠ 0#64) (hxfv0 : xfv ≠ 0#64)
    (hcPi : LkTwoZoneCtor H LkPersistMap.empty uTy 7 [unP, domP, bdP] sc)
    (hBdL : LiveExprIn H bdP bdE) (hBdLc : bdE.structLooseBVarRange - 1 = 0)
    (huIn : v2ObsPiSpineInert lkenv4 bdE = true) (hBdCl : v2ObsExprClean bdE = true)
    (hXfvL1 : LiveExprIn H1 xfv (.fvar (.num pfxNm ng.toNat)))
    (hXfvTy1 : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ng.toNat) domE)
    (hNotOld1 : ∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ .num pfxNm ng.toNat)
    (hXsLive : ∀ a (_ha : a < nXs.toNat) (hal : a < xs.length) (haf : a < xsFids.length)
        (had : a < xsDomEs.length), LiveExprIn H (xs[a]'hal) (.fvar (xsFids[a]'haf)) ∧
      v2ObsLctxFvarTy H lctxN (xsFids[a]'haf) (xsDomEs[a]'had))
    (hXsTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      ∀ a (_h1 : a < xsFids.length) (h2 : a < xsDomEs.length) (h3 : a < xsVs.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δvt (xsFids.take a) (xsVs.take a)) (xsDomEs[a]'h2) (xsVs[a]'h3))
    (huTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let idxVs := recIdxs.map (fun idx =>
        ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
          recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids (xsVs.take nXs.toNat))
        (.forallE un domE bdE bi)
        (.forallE (xsVs[nXs.toNat]'(by simp [xsVs]; omega))
          (VExpr.foralls (xsVs.drop (nXs.toNat + 1)) (VExpr.apps (.const vIt.name vd.indLvlsInRec)
            (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++
              idxVs)))))
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed0 td lctxN1
      (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat (xs.set nXs.toNat
        xfv))
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv
          (xs.set nXs.toNat xfv) F)) m3)
    (hDone :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let idxVs := recIdxs.map (fun idx =>
        ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
          recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
      ∀ (uTy' nXs' lh' ln' ng' : BitVec 64) (te' rc : BitVec 32)
        (ta' xs' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (xsFids' : List LkName) (xsDomEs' : List LkExpr)
        (uTyE' : LkExpr) (m' : Mem 64),
        ta'.length = 32 → xs'.length = 32 → nXs'.toNat ≤ 32 →
        ngStart.toNat ≤ ng'.toNat → ng'.toNat + (if rc = 0#32 then 1 else 0) ≤ ngStart.toNat + 33 →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
        LkHeapLeOn (HeapReach HXs0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs0 H' →
        (∀ p ∈ lctxXs0, p ∈ lctxN') →
        v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxN' td' →
        (rc = 0#32 → uTy' ≠ 0#64 ∧ nXs'.toNat = recArgs.length ∧
          xsFids'.length = recArgs.length ∧ xsDomEs'.length = recArgs.length ∧
          (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids').Nodup ∧
          LiveExprIn H' uTy' uTyE' ∧ uTyE'.structLooseBVarRange = 0 ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids' xsVs) uTyE'
            (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++
                idxVs)) ∧
          (∀ a (_ha : a < nXs'.toNat) (hal : a < xs'.length) (haf : a < xsFids'.length)
              (had : a < xsDomEs'.length),
            LiveExprIn H' (xs'[a]'hal) (.fvar (xsFids'[a]'haf)) ∧
            v2ObsLctxFvarTy H' lctxN' (xsFids'[a]'haf) (xsDomEs'[a]'had)) ∧
          (∀ a (_h1 : a < xsFids'.length) (h2 : a < xsDomEs'.length) (h3 : a < xsVs.length),
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec
              (v2ObsPushLams Δvt (xsFids'.take a) (xsVs.take a)) (xsDomEs'[a]'h2) (xsVs[a]'h3))) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
          (bagAdd (v2BagOfOptPtr uTy') (bagAdd (v2BagOfArrPrefix nXs'.toNat xs')
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m' →
        onDone uTy' nXs' rc m')
    (ih :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let idxVs := recIdxs.map (fun idx =>
        ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
          recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
      ∀ (uTy' nXs' lh' ln' ng' : BitVec 64) (te' : BitVec 32)
        (ta' xs' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (uTyE' : LkExpr) (xsFids' : List LkName)
        (xsDomEs' : List LkExpr) (m' : Mem 64),
        rem = recArgs.length - nXs'.toNat → nXs'.toNat ≤ recArgs.length → nXs'.toNat ≤ 32 →
        ta'.length = 32 → xs'.length = 32 →
        xsFids'.length = nXs'.toNat → xsDomEs'.length = nXs'.toNat →
        ngStart.toNat ≤ ng'.toNat → ng'.toNat ≤ ngStart.toNat + nXs'.toNat →
        (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids').Nodup →
        (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids',
          ∃ tyE, v2ObsLctxFvarTy H' lctxN' f tyE) →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
        LkHeapLeOn (HeapReach HXs0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs0 H' →
        (∀ p ∈ lctxXs0, p ∈ lctxN') →
        v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxN' td' →
        uTy' ≠ 0#64 → LiveExprIn H' uTy' uTyE' → uTyE'.structLooseBVarRange = 0 →
        v2ObsPiSpineInert lkenv4 uTyE' = true → v2ObsExprClean uTyE' = true →
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids' (xsVs.take
          nXs'.toNat))
          uTyE' (VExpr.foralls (xsVs.drop nXs'.toNat) (VExpr.apps (.const vIt.name vd.indLvlsInRec)
            (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++ idxVs))) →
        (∀ a (_ha : a < nXs'.toNat) (hal : a < xs'.length) (haf : a < xsFids'.length)
            (had : a < xsDomEs'.length),
          LiveExprIn H' (xs'[a]'hal) (.fvar (xsFids'[a]'haf)) ∧
          v2ObsLctxFvarTy H' lctxN' (xsFids'[a]'haf) (xsDomEs'[a]'had)) →
        (∀ a (_h1 : a < xsFids'.length) (h2 : a < xsDomEs'.length) (h3 : a < xsVs.length),
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δvt (xsFids'.take a) (xsVs.take a)) (xsDomEs'[a]'h2) (xsVs[a]'h3)) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
          (bagAdd (v2BagOfOptPtr uTy') (bagAdd (v2BagOfArrPrefix nXs'.toNat xs')
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m' →
        v2IndBuildXsLoop Γc st rt onDone rem uTy' nXs' m') :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (uTy, 2#32, ()) (fun bd m4 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, xfv, ()) (fun inst m5 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, uTy, ()) (fun _ m6 =>
          if inst = 0#64 then onDone 0#64 (nXs + 1#64) 15#32 m6
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun u2 m7 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m8 =>
              if u2 = 0#64 then v2Rd32 (st + 164#64) (fun te' => onDone 0#64 (nXs + 1#64) te') m8
              else v2IndBuildXsLoop Γc st rt onDone rem u2 (nXs + 1#64) m8) m7) m6) m5) m4) m3 := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
    ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
      (vC.fields.length + u))
  let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
  let xsVs := recArgs.mapIdx (fun a dom =>
    ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
      (vC.fields.length + t + a))
  let idxVs := recIdxs.map (fun idx =>
    ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
      recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let RbaseS := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))
  let RxsE := bagAdd ed0.bag RbaseS
  let xs1 := xs.set nXs.toNat xfv; let fidNew : LkName := .num pfxNm ng.toNat
  have hxs1L : xs1.length = 32 := by simp [xs1, hxsL]
  have hnXs1 : (nXs + 1#64).toNat = nXs.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hltR : nXs.toNat < xsVs.length := by simp [xsVs]; omega
  have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre3.2.2.2.2.2.2.2.2.2.2.2)
    hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hcPi1 := lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, huNe, ↓reduceIte, bagSingle]; omega)) hcPi
  have ⟨eBd1, _, _, hGetBd1⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m3) hGet
    (hGetBd1 (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hb, hmx⟩ => ?_
  cases hb; cases hmx
  have hBdL1 : LiveExprIn H1 bdP bdE := liveExprIn_mono_on hle1 (heapClosed_reach H _)
    (TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, huNe, ↓reduceIte, bagSingle]; omega))
      (v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)).1) hBdL
  have hXfvR3 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1)
        RbaseS)))))) xfv := TwoZoneReach.root (by
    have hlt1 : nXs.toNat < xs1.length := by omega
    have hget : xs1[nXs.toNat]'hlt1 = xfv := List.getElem_set_self hlt1
    have hpos := v2Obs_bagOfArrPrefix_pos (n := (nXs + 1#64).toNat) (by omega) hlt1
      (by rw [hget]; exact hxfv0)
    rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)
  refine ⟨_, v2Obs_p5_inst1_step hInst hPre3 hBdL1 (TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, huNe, ↓reduceIte, bagSingle]; omega)) eBd1)
    hXfvL1 hXfvR3 (fun inst H4 m4 hle34 hInstL hPre4 => ?_), fun _ _ h => h⟩
  dsimp only
  have hPre4Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
    (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS)))
    (fun q => by simp only [xs1, RbaseS, Rkeep0, bagAdd]; omega) hPre4
  refine ⟨_, v2_pos_dec_extra_step hDec huNe hPre4Sw fun _ H5 m5 hle45 hPre5 => ?_,
    fun _ _ h => h⟩
  let Rxs1 := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS)))
  have hle14 : LkHeapLeOn (HeapReach H1 (rcSupp Rxs1)) H1 H4 := hle34.anti fun p hp =>
    heapReach_mono_roots
      (fun q hq => by simp only [Rxs1, xs1, RbaseS, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hle15 : LkHeapLeOn (HeapReach H1 (rcSupp Rxs1)) H1 H5 := LkHeapLeOn.trans hle14
    (hle45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rxs1, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _) hle14 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLe05 := LkHeapLeOn.trans hLe01 (hle15.anti fun p hp => heapReach_mono_roots
    (fun q hq => by simp only [Rxs1, RbaseS, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
    (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root hx) p hp))
  have hLeXs05 := LkHeapLeOn.trans hLeXs01 (hle15.anti fun p hp => heapReach_mono_roots
    (fun q hq => by simp only [Rxs1, RbaseS, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
    (heapReach_mono_leOn_sub (heapClosed_reach HXs0 _) hLeXs01 (fun _ hx => TwoZoneReach.root hx) p
      hp))
  have hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp Rxs1) lh1 := fun hne => heapReach_mono_roots
    (fun q hq => by simp only [Rxs1, rcSupp, bagAdd] at hq ⊢; omega)
    (v2Obs_bm_lctx_lh_reach hPre3.2.2.2.2.2.2.2.1 hne)
  have hSlot5 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh1)
    (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS))) hPre3.2.2.2.1
    hPre5.2.2.2.2.2.2.2.2.1.1.1 (hle15.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Rxs1, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot1
  have hAllCd5 := v2Obs_lctxAllCdecl_mono hle15 hPre3.2.2.2.2.2.2.2.1 hLh1R hAllCd1
  have hFr5 := v2ObsLctxFreshAt_mono hle15 hPre5.2.2.2.2.2.2.2.2.1.1.1 hPre3.2.2.2.2.2.2.2.1
    hLh1R (Nat.le_refl _) hFr1
  have hNd5 := v2ObsLctxNoDup_mono hle15 hPre5.2.2.2.2.2.2.2.2.1.1.1 hPre3.2.2.2.2.2.2.2.1
    hLh1R hNd1
  have hRdy5 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat
    xs1) RbaseS) hPre3.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hPre5.2.2.2.2.2.2.2.2.1.1.1 hle15
    (Nat.le_refl _) hRdy1
  by_cases hinst0 : inst = 0#64
  · subst hinst0; rw [ite_eq_left rfl]
    exact hDone 0#64 (nXs + 1#64) lh1 ln1 ng1 te 15#32 ta xs1 lctxN1 H5 ext td xsFids xsDomEs
      (.bvar 0) m5 htaL hxs1L (by omega) hng1Ge (by simp; omega) hLe05 hLeXs05 hSubXs1 hSlot5
      hAllCd5 hFr5 hNd5 hRdy5 (fun h => absurd h (by decide)) hPre5
  · rw [ite_eq_right hinst0]
    let instE := bdE.instantiatePure 0 [.fvar fidNew] false
    have hInstL5 : LiveExprIn H5 inst instE := liveExprIn_mono_on hle45 (heapClosed_reach H4 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hinst0, ↓reduceIte, bagSingle]; omega))
      (hInstL hinst0)
    have hInstLc : instE.structLooseBVarRange = 0 :=
      Nat.le_zero.mp (v2Obs_bm_inst1_fvar_bvarRange fidNew bdE 0 (by omega))
    have hInstInOn := v2Obs_piSpineInert_inst1_fvar fidNew 0 huIn
    have hInstCl := v2Obs_exprClean_inst1_fvar fidNew bdE 0 hBdCl
    have hInstIn := v2Obs_piSpineInert_to_whnfInert hSlot5 hInstInOn hInstLc
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun u2 m6 => ∃ te6 H6 ext6 td6,
        v2IndTcPost st rt pool envRaw stRaw lh1 ln1 u2 te6 H5 H6 ext ext6 ed0 td6 lctxN1
          (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs1 F)) m6 ∧
        v2ObsTcCachesReadyAt pfxNm ng1 H6 envRaw ed0 lctxN1 td6 ∧
        (u2 = 0#64 → te6 ≠ 0#32) ∧
        (u2 ≠ 0#64 → te6 = 0#32 ∧ ∃ rE, LiveExprIn H6 u2 rE ∧ instE.eqv rE = true)) (hWhnf ng1)
      ⟨envRaw, stRaw, lh1, ln1, te, H5, ext, ed0, td, lctxN1,
       bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS),
       instE,
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
         (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs1 F),
       hPre5, hInstL5, hInstIn, hAllCd5, hRdy5,
       TwoZoneReach.root (by
         simp only [rcSupp, bagAdd, v2BagOfOptPtr, hinst0, ↓reduceIte, bagSingle]; omega),
       fun u2 te6 H6 ext6 td6 m6 hPost6 hRdy6 h0w hnew =>
         ⟨te6, H6, ext6, td6, hPost6, hRdy6, h0w, hnew⟩⟩)
      fun u2 m6 ⟨te6, H6, ext6, td6, hPost6, hRdy6, h0w, hnew⟩ => ?_
    have hPre6 := v2Obs_tcPost_to_tcPre hPre5.1 hPre5.2.1 hPre5.2.2.1 hPost6
    have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
      (bagAdd (v2BagOfOptPtr u2) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS)))
      (fun q => by simp only [bagAdd]; omega) hPre6
    refine ⟨_, v2_pos_dec_extra_step hDec hinst0 hPre6Sw fun _ H7 m7 hle67 hPre7 => ?_,
      fun _ _ h => h⟩
    have hle57 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS))))) H5 H7 :=
      LkHeapLeOn.trans (hPost6.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hle67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H5 _)
            (hPost6.1.2.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hx => TwoZoneReach.root hx) p hp))
    have hLe07 := LkHeapLeOn.trans hLe05 (hle57.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RbaseS, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05
        (fun _ hx => TwoZoneReach.root hx) p hp))
    have hLeXs07 := LkHeapLeOn.trans hLeXs05 (hle57.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RbaseS, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HXs0 _) hLeXs05
        (fun _ hx => TwoZoneReach.root hx) p hp))
    have hLh1R5 : lh1 ≠ 1#64 → HeapReach H5 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS)))) lh1 := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre5.2.2.2.2.2.2.2.1 hne)
    have hSlot7 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS)) hPre5.2.2.2.1
      hPre7.2.2.2.2.2.2.2.2.1.1.1 hle57 hSlot5
    have hAllCd7 := v2Obs_lctxAllCdecl_mono hle57 hPre5.2.2.2.2.2.2.2.1 hLh1R5 hAllCd5
    have hFr7 := v2ObsLctxFreshAt_mono hle57 hPre7.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1
      hLh1R5 (Nat.le_refl _) hFr5
    have hNd7 := v2ObsLctxNoDup_mono hle57 hPre7.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1
      hLh1R5 hNd5
    have hRdy7 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr u2)
      (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS)) hPost6.2.2.1
      hPost6.2.2.2.2.2.1 hPre7.2.2.2.2.2.2.2.2.1.1.1 hle67 (Nat.le_refl _) hRdy6
    by_cases hu20 : u2 = 0#64
    · subst hu20; rw [ite_eq_left rfl]
      have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨te6, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm7; fperm hm7,
        hDone 0#64 (nXs + 1#64) lh1 ln1 ng1 te6 te6 ta xs1 lctxN1 H7 ext6 td6 xsFids xsDomEs
          (.bvar 0) m7 htaL hxs1L (by omega) hng1Ge (by rw [ite_eq_right (h0w rfl)]; omega)
          hLe07 hLeXs07 hSubXs1 hSlot7 hAllCd7 hFr7 hNd7 hRdy7 (fun h => absurd h (h0w rfl)) hPre7⟩
    · rw [ite_eq_right hu20]
      obtain ⟨rfl, u2E, hu2L6, hEqvU2⟩ := hnew hu20
      have hu2L7 : LiveExprIn H7 u2 u2E := liveExprIn_mono_on hle67 (heapClosed_reach H6 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hu20, ↓reduceIte, bagSingle]; omega)) hu2L6
      have hLiftTy07 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE → v2ObsLctxFvarTy H7 lctxN1 f tyE :=
        fun f tyE hty => v2ObsLctxFvarTy_mono hle57 hPre5.2.2.2.2.2.2.2.1 hLh1R5
          (v2ObsLctxFvarTy_mono hle15 hPre3.2.2.2.2.2.2.2.1 hLh1R
            (v2Obs_p5_lctxFvarTy_push hle1 hLctxH (fun hne => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (v2Obs_bm_lctx_lh_reach hLctxH hne)) hPush1 hty))
      have hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids :=
        fun hmem => let ⟨ty0, hty0⟩ := hAllIn fidNew hmem; hNotOld1 fidNew ty0 hty0 rfl
      have hFN := bmi_xsLoop_fresh_nodup (paramsRec := paramsRec) (minT := vd.minorTele.take j)
        (shiftedF := shiftedFieldsL) (ihsL := ihsL) (xsVsTake := xsVs.take nXs.toNat)
        (motiveB := vd.motiveBase vIt) hAllNd hFidNotOld
      have hAllNd' := hFN.1
      have hFreshΔ : vLCtxFreshFVar (v2ObsPushLams Δvt xsFids (xsVs.take nXs.toNat)) fidNew :=
        hFN.2
      cases huTr with
      | forallE hDomTr hBdTr =>
        have hInstTr := trExprS_open_fvar hFreshΔ (by omega) hBdTr
        have hPushEq : (v2ObsPushLams Δvt xsFids (xsVs.take nXs.toNat)).pushLam (some fidNew)
            (xsVs[nXs.toNat]'hltR) =
            v2ObsPushLams Δvt (xsFids ++ [fidNew]) (xsVs.take (nXs + 1#64).toNat) := by
          rw [hnXs1, List.take_succ_eq_append_getElem hltR,
            v2ObsPushLams_append Δvt (by rw [hxfL, List.length_take_of_le (by omega)])]; rfl
        rw [hPushEq] at hInstTr
        have hU2Tr : TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δvt (xsFids ++ [fidNew]) (xsVs.take (nXs + 1#64).toNat)) u2E
            (VExpr.foralls (xsVs.drop (nXs + 1#64).toNat)
              (VExpr.apps (.const vIt.name vd.indLvlsInRec)
                (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++
                  idxVs))) := by rw [hnXs1] at hInstTr ⊢; exact v2Obs_eqv_trExprS hEqvU2 hInstTr
        refine ih u2 (nXs + 1#64) lh1 ln1 ng1 0#32 ta xs1 lctxN1 H7 ext6 td6 u2E
          (xsFids ++ [fidNew]) (xsDomEs ++ [domE]) m7 (by omega) (by omega) (by omega)
          htaL hxs1L (by simp [hxfL, hnXs1]) (by simp [hxdL, hnXs1]) hng1Ge (by omega) hAllNd'
          (bmi_xsLoop_allIn_upd hPre3.2.2.2.2.2.2.2.1 hPre5.2.2.2.2.2.2.2.1 hle15 hle57 hLh1R
            hLh1R5 hAllIn hLiftTy07 hXfvTy1)
          hLe07 hLeXs07 hSubXs1 hSlot7 hAllCd7 hFr7 hNd7 hRdy7 hu20 hu2L7
          (by rw [← v2Obs_eqv_bvarRange hEqvU2]; exact hInstLc)
          (v2Obs_eqv_piSpineInert hEqvU2 hInstInOn) (v2Obs_eqv_exprClean hEqvU2 hInstCl) hU2Tr
          (bmi_xsLoop_xsLive_upd (td := td) (ed0 := ed0) (lh1 := lh1) (nXs := nXs) (xfv := xfv)
            (xs := xs) (RbaseS := RbaseS) (xsFids := xsFids) (fidNew := fidNew) (xsDomEs := xsDomEs)
            (domE := domE) hPre3.2.2.2.2.2.2.2.1 hPre5.2.2.2.2.2.2.2.1 hxsL (by omega) hxfL hxdL
            hnXs1 hxfv0 (fun q => by simp only [bagAdd]; omega) hle1 hle15 hle57 hLh1R hLh1R5
            hLiftTy07 hXfvL1 hXfvTy1 hXsLive)
          (fun a h1 h2 h3 => by
            by_cases halt : a < nXs.toNat
            · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
              exact hXsTr a (by omega) (by omega) h3
            · have hae : a = nXs.toNat := by
                simp only [List.length_append, List.length_singleton, hxfL] at h1; omega
              subst hae
              have hTk : (xsFids ++ [fidNew]).take nXs.toNat = xsFids := by
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              rw [hTk, List.getElem_append_right (by omega)]
              simp only [hxdL, Nat.sub_self, List.getElem_cons_zero]; exact hDomTr) hPre7

public section

theorem v2Obs_bm_xsLoop_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {vC : VInductCtor}
    {parFids minFids bFids vFids : List LkName} {mCFid pfxNm : LkName}
    {recArgs recIdxs : List VExpr} {r t j : Nat}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng0 ngStart nindices
      levels recNm mC nMin tmpFv cur nbu capp nv xsH : BitVec 64}
    {par minors ti ui bu uv vv lctxXs0 : List (BitVec 64)}
    {H0 HXs0 : LkHeapMap} {ed0 : LkDecodeEnvData} {rest : Bag} {F : Mem 64 → Prop}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hngB : ngStart.toNat + 33 ≤ ng0.toNat + 20000)
    (hng0B : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hDone :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let idxVs := recIdxs.map (fun idx =>
        ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
          recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
      ∀ (uTy nXs lh ln ng : BitVec 64) (te rc : BitVec 32)
        (ta xs lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
        (td : LkDecodeTcStateData) (xsFids : List LkName) (xsDomEs : List LkExpr)
        (uTyE : LkExpr) (m : Mem 64),
        ta.length = 32 → xs.length = 32 → nXs.toNat ≤ 32 →
        ngStart.toNat ≤ ng.toNat → ng.toNat + (if rc = 0#32 then 1 else 0) ≤ ngStart.toNat + 33 →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
        LkHeapLeOn (HeapReach HXs0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs0 H →
        (∀ p ∈ lctxXs0, p ∈ lctxN) →
        v2ObsEnvSlotsMatch H ed0 lkenv4 → v2ObsLctxAllCdecl H lctxN →
        v2ObsLctxFreshAt pfxNm ng H lctxN → v2ObsLctxNoDup H lctxN →
        v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td →
        (rc = 0#32 → uTy ≠ 0#64 ∧ nXs.toNat = recArgs.length ∧
          xsFids.length = recArgs.length ∧ xsDomEs.length = recArgs.length ∧
          (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids).Nodup ∧
          LiveExprIn H uTy uTyE ∧ uTyE.structLooseBVarRange = 0 ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids xsVs) uTyE
            (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++
                idxVs)) ∧
          (∀ a (_ha : a < nXs.toNat) (hal : a < xs.length) (haf : a < xsFids.length)
              (had : a < xsDomEs.length),
            LiveExprIn H (xs[a]'hal) (.fvar (xsFids[a]'haf)) ∧
            v2ObsLctxFvarTy H lctxN (xsFids[a]'haf) (xsDomEs[a]'had)) ∧
          (∀ a (_h1 : a < xsFids.length) (h2 : a < xsDomEs.length) (h3 : a < xsVs.length),
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec
              (v2ObsPushLams Δvt (xsFids.take a) (xsVs.take a)) (xsDomEs[a]'h2) (xsVs[a]'h3))) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
          (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m →
        onDone uTy nXs rc m) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
      (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
    let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
    let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
      ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
        (vC.fields.length + u))
    let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
    let xsVs := recArgs.mapIdx (fun a dom =>
      ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
        (vC.fields.length + t + a))
    let idxVs := recIdxs.map (fun idx =>
      ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
        recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
    ∀ (rem : Nat) (uTy nXs lh ln ng : BitVec 64) (te : BitVec 32)
      (ta xs lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (uTyE : LkExpr) (xsFids : List LkName)
      (xsDomEs : List LkExpr) (m : Mem 64),
      rem = recArgs.length - nXs.toNat → nXs.toNat ≤ recArgs.length → nXs.toNat ≤ 32 →
      ta.length = 32 → xs.length = 32 →
      xsFids.length = nXs.toNat → xsDomEs.length = nXs.toNat →
      ngStart.toNat ≤ ng.toNat → ng.toNat ≤ ngStart.toNat + nXs.toNat →
      (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids).Nodup →
      (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids,
        ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
      LkHeapLeOn (HeapReach HXs0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs0 H →
      (∀ p ∈ lctxXs0, p ∈ lctxN) →
      v2ObsEnvSlotsMatch H ed0 lkenv4 → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ng H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td →
      uTy ≠ 0#64 → LiveExprIn H uTy uTyE → uTyE.structLooseBVarRange = 0 →
      v2ObsPiSpineInert lkenv4 uTyE = true → v2ObsExprClean uTyE = true →
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids (xsVs.take nXs.toNat))
        uTyE (VExpr.foralls (xsVs.drop nXs.toNat) (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++ idxVs))) →
      (∀ a (_ha : a < nXs.toNat) (hal : a < xs.length) (haf : a < xsFids.length)
          (had : a < xsDomEs.length),
        LiveExprIn H (xs[a]'hal) (.fvar (xsFids[a]'haf)) ∧
        v2ObsLctxFvarTy H lctxN (xsFids[a]'haf) (xsDomEs[a]'had)) →
      (∀ a (_h1 : a < xsFids.length) (h2 : a < xsDomEs.length) (h3 : a < xsVs.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δvt (xsFids.take a) (xsVs.take a)) (xsDomEs[a]'h2) (xsVs[a]'h3)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
          (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m →
      v2IndBuildXsLoop Γc st rt onDone rem uTy nXs m := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
    ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
      (vC.fields.length + u))
  let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
  let xsVs := recArgs.mapIdx (fun a dom =>
    ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
      (vC.fields.length + t + a))
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let RbaseS := bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))
  intro rem; induction rem with
  | zero =>
    intro uTy nXs lh ln ng te ta xs lctxN H ext td uTyE xsFids xsDomEs m
      hrem hnLe hn32 htaL hxsL hxfL hxdL hngS hngU hAllNd _ hLe0 hLeXs0 hSubXs
      hSlot hAllCd hFr hNd hRdy huNe huL huLc _ _ huTr hXsLive hXsTr hPre
    have hEqL : nXs.toNat = recArgs.length := by omega
    have hDrop : xsVs.drop nXs.toNat = [] := List.drop_eq_nil_of_le (by simp [xsVs, hEqL])
    have hTake : xsVs.take nXs.toNat = xsVs := List.take_of_length_le (by simp [xsVs, hEqL])
    rw [hDrop, hTake] at huTr
    have hNotPi : ∀ un d b bi, uTyE ≠ .forallE un d b bi := by
      intro un d b bi hEq; rw [hEq] at huTr
      generalize hTgt :
        VExpr.apps (.const (lkNameToVName lkIt.name) vd.indLvlsInRec) _ = tgt at huTr
      cases huTr
      have hNe : ∀ ys d b,
        VExpr.apps (.const (lkNameToVName lkIt.name) vd.indLvlsInRec) ys ≠ .forallE d b := by
        intro ys d b; cases hR : ys.reverse with
        | nil => have hN := List.reverse_eq_nil_iff.mp hR; subst hN; simp [VExpr.apps]
        | cons y yt =>
          have hS : ys = yt.reverse ++ [y] := by
            rw [← List.reverse_reverse ys, hR, List.reverse_cons]
          rw [hS, VExpr.apps_append]; simp [VExpr.apps]
      exact hNe _ _ _ hTgt
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tg, htgNe7, hTagS⟩ := v2Obs_bm_liveExpr_ne_forallE_tag hLh huL hNotPi
    dsimp only [v2IndBuildXsLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m1 => r = tg ∧ m1 = m) hTag hTagS)
      fun r m1 ⟨hr, hm1⟩ => ?_
    cases hr; cases hm1
    exact ⟨htgNe7, hDone uTy nXs lh ln ng te 0#32 ta xs lctxN H ext td xsFids xsDomEs uTyE m
      htaL hxsL hn32 hngS (by simp; omega) hLe0 hLeXs0 hSubXs hSlot hAllCd hFr hNd hRdy
      (fun _ => ⟨huNe, hEqL, by omega, by omega, hAllNd, huL, huLc, huTr, hXsLive, hXsTr⟩) hPre⟩
  | succ rem ih =>
    intro uTy nXs lh ln ng te ta xs lctxN H ext td uTyE xsFids xsDomEs m
      hrem hnLe hn32 htaL hxsL hxfL hxdL hngS hngU hAllNd hAllIn hLe0 hLeXs0 hSubXs
      hSlot hAllCd hFr hNd hRdy huNe huL huLc huIn huCl huTr hXsLive hXsTr hPre
    have hltR : nXs.toNat < xsVs.length := by simp [xsVs]; omega
    rw [List.drop_eq_getElem_cons hltR] at huTr
    change TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids (xsVs.take
      nXs.toNat))
      uTyE (.forallE (xsVs[nXs.toNat]'hltR) _) at huTr
    have hAllLam : ∀ entry ∈ (v2ObsPushLams Δvt xsFids (xsVs.take nXs.toNat)).entries,
        ∃ f? ty, entry = (f?, .vlam ty) := by
      intro entry hent
      simp only [v2ObsPushLams_entries, Δvt, Δcur, VLCtx.pushLam, VLCtx.empty,
        List.append_nil, List.mem_append, List.mem_cons, List.mem_map] at hent
      rcases hent with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ |
        rfl | ⟨p, _, rfl⟩ <;> exact ⟨_, _, rfl⟩
    obtain ⟨un, domE, bdE, bi, rfl⟩ := bmi_xsLoop_isPi hAllLam huLc huCl huTr
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at huLc
    simp only [v2ObsExprClean, Bool.and_eq_true] at huCl
    rcases huL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcPi
    dsimp only [v2IndBuildXsLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tg m1 => tg = 7#32 ∧ m1 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcPi.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tg m1 ⟨htg, hm1⟩ => ?_
    cases htg; cases hm1; rw [ite_eq_right (by decide)]
    by_cases hlt32 : nXs.ult 32#64 = false
    · rw [ite_eq_left hlt32]
      exact hDone uTy nXs lh ln ng te 13#32 ta xs lctxN H ext td xsFids xsDomEs
        (.forallE un domE bdE bi) m htaL hxsL hn32 hngS (by simp; omega) hLe0 hLeXs0 hSubXs hSlot
        hAllCd hFr hNd hRdy (fun h => absurd h (by decide)) hPre
    · rw [ite_eq_right hlt32]
      have hnLt32 : nXs.toNat < 32 := by
        have h1 : nXs.ult 32#64 = true := by
          cases hb : nXs.ult 32#64
          · exact absurd hb hlt32
          · rfl
        simpa [BitVec.ult] using h1
      have hPfxH := liveNameIn_mono_on hLe0 (heapClosed_reach H0 _)
        (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx0
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
          omega)) hPfx0
      have hPreMk := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
          (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) rest)))))))))
        (fun q => by simp only [bagAdd]; omega) hPre
      refine v2Obs_bm_mkLocalForExact_step hMkLoc hst192 (by omega) hPfxH hSlot hAllCd hFr hNd hRdy
        ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, huNe, ↓reduceIte, bagSingle]; omega))
        hPreMk fun xfv lh1 ln1 ng1 H1 lctxN1 m2 hle1 hng1 hSlot1 hAllCd1 hFr1 hNd1 hRdy1
          h0f hne1 hPre1 => ?_
      have hLe01 := LkHeapLeOn.trans hLe0 (hle1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
          hp))
      have hLeXs01 := LkHeapLeOn.trans hLeXs0 (hle1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach HXs0 _) hLeXs0 (fun _ hx => TwoZoneReach.root hx)
          p hp))
      have hng1Ge : ngStart.toNat ≤ ng1.toNat := by
        rcases hng1 with rfl | rfl
        · exact hngS
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hng1Bd : ng1.toNat ≤ ngStart.toNat + (nXs.toNat + 1) := by
        rcases hng1 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hxfv0 : xfv = 0#64
      · subst hxfv0; rw [ite_eq_left rfl]
        obtain ⟨hlhEq, hlctxEq⟩ := h0f rfl
        have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
          (bagAdd (v2BagOfArrPrefix nXs.toNat xs) RbaseS))
          (fun q => by
            simp only [RbaseS, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre1
        exact hDone uTy nXs lh1 ln1 ng1 te 15#32 ta xs lctxN1 H1 ext td xsFids xsDomEs
          (.forallE un domE bdE bi) m2 htaL hxsL hn32 hng1Ge (by simp; omega)
          hLe01 hLeXs01 (hlctxEq ▸ hSubXs) hSlot1 hAllCd1 hFr1 hNd1 hRdy1
          (fun h => absurd h (by decide)) hPre1'
      · rw [ite_eq_right hxfv0]
        obtain ⟨_, hXfvL1, hPush1, _, hXfvTy1, hNotOld1⟩ := hne1 hxfv0
        have hSubXs1 : ∀ p ∈ lctxXs0, p ∈ lctxN1 := fun p hp => by
          rw [hPush1]; exact List.mem_cons_of_mem _ (hSubXs p hp)
        have hAddrXs : st + 4144#64 + nXs * 8#64 =
            st + 4144#64 + BitVec.ofNat 64 (nXs.toNat * 8) :=
          congrArg (st + 4144#64 + ·) (bmi_bv64_mul8 nXs)
        have hxsLt : nXs.toNat < xs.length := by omega
        obtain ⟨Rxs, hXs1, hXs2⟩ := v2Obs_array64_split_idx xs (st + 4144#64) nXs.toNat hxsLt xfv
        have hm2 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        let Rwr : Mem 64 → Prop :=
          Rxs ⋆ LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext) envRaw ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
          cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
          cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
          array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
          array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ F
        refine ⟨xs[nXs.toNat]'hxsLt, Rwr, ?_, fun m3 hm3 => ?_⟩
        · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm2
          rw [hXs1] at hm2; rw [hAddrXs]; dsimp only [Rwr]; fperm hm2
        rw [hAddrXs] at hm3
        let xs1 := xs.set nXs.toNat xfv
        have hnXs1 : (nXs + 1#64).toNat = nXs.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hBagXs1 : bagAdd (v2BagOfOptPtr xfv) (bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
              (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                  (bagAdd (v2BagOfOptPtr lh0) rest))))))))) =
            bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1)
              RbaseS) := by
          funext q; rw [hnXs1]
          have hSet := v2_bagOfArrPrefix_set_append (arr := xs) (n := nXs.toNat) (x := xfv) hxsLt q
          simp only [xs1, RbaseS, Rkeep0, bagAdd] at hSet ⊢; omega
        have hDomXs : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs1 F)) mx →
            (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
                (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m0 →
              q ∈ m0) → q ∈ mx := fun q mx hmx h0 =>
          v2Obs_cell64_dom_eq (st + 4144#64 + BitVec.ofNat 64 (nXs.toNat * 8)) (xs[nXs.toNat]'hxsLt)
            xfv (F := Rxs ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng1 ⋆
              cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
              array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
              cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
              array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
              array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆
              F) mx
            (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hmx
                dsimp only [xs1] at hmx; rw [hXs2] at hmx; fperm hmx)
            fun mA hmA => h0 mA (by
              unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              rw [hXs1]; fperm hmA)
        have hSpl3 := v2Obs_extSplit_dom_eq hPre1.2.2.2.2.2.2.2.2.2.1 hDomXs
        have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed0 td lctxN1
            (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix (nXs + 1#64).toNat xs1) RbaseS))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs1 F)) m3 :=
          ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hPre1.2.2.2.1, hPre1.2.2.2.2.1, hPre1.2.2.2.2.2.1,
           hPre1.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.1, hBagXs1 ▸ hPre1.2.2.2.2.2.2.2.2.1, hSpl3,
           fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
             hSpl3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
           by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              dsimp only [xs1]; rw [hXs2]; dsimp only [Rwr] at hm3; fperm hm3⟩
        exact bmi_xsLoop_afterPush hGet hDec hInst hWhnf hrem hnLe hnLt32 htaL hxsL hxfL hxdL
          hng1Ge hng1Bd hAllNd hAllIn hPre.2.2.2.2.2.2.2.1 hPush1 hSubXs1 hle1 hLe01 hLeXs01
          hSlot1 hAllCd1 hFr1 hNd1 hRdy1 huNe hxfv0 hcPi hBdL huLc.2 huIn huCl.2 hXfvL1 hXfvTy1
          hNotOld1 hXsLive hXsTr huTr hPre3 hDone ih

/-- Transport `v2ExtFramedSplit` across an in-place `st + 2096#64` (`ta`) array update of equal
length (`32` slots). -/
theorem v2Obs_pos_pre_ta_upd {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng
    nindices : BitVec 64} {te : BitVec 32} {par ta ta' lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hta' : ta'.length = ta.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta F) m) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta' F)) :=
  v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 fun q mx hmx h1 =>
    v2_extFramed_array64_len (ext := AllocMap.insert AllocMap.empty q 1)
      (arr := st + 2096#64) (xs := ta) (ys := ta')
      (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ F) hta'.symm
      (fun q' _ hq' m1 hm1 => by
        simp only [AllocMap.insert] at hq'; split at hq'
        · subst ‹q' = q›; exact h1 m1 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm1)
        · simp [AllocMap.empty] at hq')
      q 1 (by simp [AllocMap.insert]) mx
      (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)

end

#assert_std3 v2Obs_trExprS_weakTop
#assert_std3 v2Obs_liftN_recField_to_vt
#assert_std3 v2Obs_recFieldsOf_mem_spec
#assert_std3 v2Obs_bmMinorInertQ
#assert_std3 v2Obs_bm_mkCdeclExact_step
#assert_std3 v2Obs_bm_mkLocalForExact_step
#assert_std3 v2Obs_bm_finish_inert_walk
#assert_std3 v2Obs_bm_tail_inert_walk
#assert_std3 v2Obs_bm_xsLoop_inert_walk
#assert_std3 v2Obs_pos_pre_ta_upd

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh
