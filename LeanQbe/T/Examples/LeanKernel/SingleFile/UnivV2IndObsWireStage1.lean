/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Walk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Stage-1 Type Check (`SingleFile/UnivV2IndObsWireStage1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2ObsWire_stage1_check_type`:**
   lifts `V2IndObsWireSt0` → `v2Stage1CheckOkCastB ∧ V2IndObsWireSt1` on real compiled
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` by conjoining
   `v2Obs_stage1_check_type_castB` with a pure-data walk of `v2IndCheckTypeSpec` threading:
   - `v2ObsEnvSlotsMatch H1 ed1 lkenv` (read-only env),
   - `v2ObsLctxAllCdecl H1 lctxN1` (empty init + `v2Obs_mkLocalForExact_of_canon` + prefix restore),
   - `td1.envVer = lkTcEnvVerTag envRaw ed1.ver` (via `v2ObsWire_tcEnsureSort_ver_of_canon`)!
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
    throwError "SingleFile.UnivV2IndObsWireStage1 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgLevel (lkLevelIsNeverZeroSpec)
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcDefEqStructWpBase (lc_of_open_fvar)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC_of_live_data_zero)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage1Walk UnivV2IndObsDischargePass5Base
open UnivV2IndObsCalleesCloseSafe UnivV2IndObsFullyClosedTcEasy
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeC1
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_envRecArityOk_mono)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure-Data Stage-1 Postcondition & Helper Lemmas -/

private def ws1Post (rt pool st : BitVec 64) (lkenv : LkEnv) (itTy : LkExpr) : Post [i32] :=
  fun r m1 => r.1 = 0#32 →
    (∀ envRaw stRaw lh H1 ext1 ed1 (td1 : LkDecodeTcStateData) lctxN1 R_c R_e R_t,
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
       cell64 (st + 4912#64) stRaw ⋆ R_c) m1 →
      LkLiveHeapInv rt H1 m1 → sfSafeEnvInv (H1, ext1) envRaw ed1 →
      LiveLctxChainMemSafe H1 lctxN1 lh →
      (ed1.mem (H1, ext1) envRaw ⋆ R_e) m1 →
      (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R_t) m1 →
      v2ObsEnvSlotsMatch H1 ed1 lkenv ∧ v2ObsLctxAllCdeclNoLet H1 lctxN1 ∧
      td1.envVer = lkTcEnvVerTag envRaw ed1.ver ∧ v2ObsEnvMetaMatch ed1 lkenv ∧
      v2ObsLctxAllForallDom itTy H1 lctxN1) ∧
    (∀ envRaw stRaw lh ngPfx H1 ext1 td1 lctxN1 R_c R_t,
      (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
       cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 4912#64) stRaw ⋆ R_c) m1 →
      LkLiveHeapInv rt H1 m1 → sfSafeTcInv (H1, ext1) stRaw envRaw td1 →
      LiveLctxChainMemSafe H1 lctxN1 lh →
      (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R_t) m1 →
      (∀ pfxNm, LiveNameIn H1 ngPfx pfxNm → pfxNm = lkKernelFreshName) ∧
      v2ObsTdNgenFresh lkKernelFreshName H1 lctxN1 td1)

private abbrev ws1CurInv (itTy curE : LkExpr) : Prop :=
  v2ObsIsPiSort curE = true ∧ v2ObsExprNoLet curE = true ∧
  curE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit curE = true ∧
  (∀ e, (∃ fids, v2ObsIsForallDomAt fids curE e) → ∃ fids, v2ObsIsForallDomAt fids itTy e)

private abbrev ws1LctxInv (itTy : LkExpr) (H : LkHeapMap) (lctxN : List (BitVec 64)) : Prop :=
  v2ObsLctxAllCdeclNoLet H lctxN ∧ v2ObsLctxAllForallDom itTy H lctxN

private theorem ws1_lctxInv_mono {itTy : LkExpr} {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hR : lh ≠ 1#64 → HeapReach H S lh) (h : ws1LctxInv itTy H lctxN) :
    ws1LctxInv itTy H' lctxN :=
  ⟨v2Obs_lctxAllCdeclNoLet_mono hle hLc hR h.1, v2Obs_lctxAllForallDom_mono hle hLc hR h.2⟩

private def ws1WhnfEasyNgPfxSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (te : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsIsPiSort eE = true ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        td'.ngPfx = td.ngPfx →
        LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE) →
        Q (r, ()) m'

private theorem ws1_curInv_step {itTy : LkExpr} {unE : LkName} {domE bdE : LkExpr}
    {biE : LkBinderInfo} {fid : LkName} (h : ws1CurInv itTy (.forallE unE domE bdE biE)) :
    v2ObsExprNoLet domE = true ∧ domE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit domE = true ∧
    (∃ fids, v2ObsIsForallDomAt fids itTy domE) ∧
    ws1CurInv itTy (bdE.instantiatePure 0 [.fvar fid] false) := by
  have hLc := h.2.2.1; simp [LkExpr.structLooseBVarRange] at hLc
  exact ⟨(Bool.and_eq_true _ _ ▸ h.2.1).1, hLc.1, (Bool.and_eq_true _ _ ▸ h.2.2.2.1).1,
    h.2.2.2.2 domE ⟨[], rfl⟩, v2Obs_isPiSort_instPure h.1,
    v2Obs_exprNoLet_inst1_fvar _ bdE 0 (Bool.and_eq_true _ _ ▸ h.2.1).2,
    Nat.le_zero.mp (lc_of_open_fvar (off := 0) (by omega)),
    v2ObsWire_exprNoLit_instFvar bdE 0 (Bool.and_eq_true _ _ ▸ h.2.2.2.1).2,
    fun e ⟨fids, hf⟩ => h.2.2.2.2 e ⟨fid :: fids, hf⟩⟩

private theorem ws1_lctxAllCdeclNoLet_of_mkLocalFor {itTy : LkExpr} {H H1 : LkHeapMap}
    {pfxNm : LkName} {ngIdx lh lh1 : BitVec 64} {lctxN lctxN1 : List (BitVec 64)}
    {domE : LkExpr} {S : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H S) H H1) (hWf1 : LkHeapWf H1)
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLhR0 : lh ≠ 1#64 → HeapReach H S lh)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hCd : ws1LctxInv itTy H lctxN)
    (hDomNl : v2ObsExprNoLet domE = true) (hDomLc : domE.structLooseBVarRange = 0)
    (hDomNlit : v2ObsExprNoLit domE = true)
    (hDomFd : ∃ fids, v2ObsIsForallDomAt fids itTy domE)
    (hPush : lctxN1 = lh1 :: lctxN)
    (hTy : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ngIdx.toNat) domE) :
    ws1LctxInv itTy H1 lctxN1 := by
  subst hPush
  have hCdTail := ws1_lctxInv_mono hLe hLctx0 hLhR0 hCd
  have hFrTail := v2ObsLctxFreshAt_mono hLe hWf1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcD, hi, hf, hu, ht⟩ := hTy
  rcases List.mem_cons.mp hq with rfl | htl
  · exact ⟨v2Obs_lctxAllCdeclNoLet_push
      ⟨dp, np, _, hc, ip, fp, up, tp, _, domE, hcD, ht, hDomNl, hDomLc, hDomNlit⟩ hCdTail.1,
     v2Obs_lctxAllForallDom_push ⟨dp, np, _, hc, ip, fp, up, tp, _, domE, hcD, ht, hDomFd⟩
      hCdTail.2⟩
  · have hlt := hFrTail q htl dp np _ (.num pfxNm ngIdx.toNat) hc
      (Or.inl ⟨ip, fp, up, tp, idx, un, domE, bi, hcD, hi, hf, hu, ht⟩) ngIdx.toNat rfl
    omega

private theorem ws1_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hne : lh ≠ 1#64) :
    HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

private theorem ws1_leOn_incAtN {S : BitVec 64 → Prop} {H : LkHeapMap} {px : BitVec 64} :
    LkHeapLeOn S H (H.incAtN px 1) := fun q o _ hq => by
  unfold LkHeapMap.incAtN
  cases hpx : H px with
  | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  | some op =>
    by_cases hqp : q = px
    · subst hqp; rw [hq] at hpx; cases hpx
      have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
          (lkIncRcN o.hdr 1).other = o.hdr.other ∧
          (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
        by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
    · exact ⟨o, by unfold LkHeapMap.insert; simp [hqp, hq], rfl, rfl, rfl, rfl⟩

private theorem ws1_leOn_trans {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem ws1_array64_dom_eq :
    ∀ {a : BitVec 64} {xs1 ys1 : List (BitVec 64)}, xs1.length = ys1.length →
      ∀ {q : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}, (array64 a xs1 ⋆ F) m →
        (∀ m', (array64 a ys1 ⋆ F) m' → q ∈ m') → q ∈ m
  | _, [], [], _, _, _, _, hm, hq => hq _ hm
  | a, x :: xs, y :: ys, hlen, q, F, m, hm, hq => by
    simp only [array64] at hm
    exact v2Obs_cell64_dom_eq a y x (F := array64 (a + 8#64) xs ⋆ F) m (by fperm hm) fun m1 hm1 =>
      ws1_array64_dom_eq (a := a + 8#64) (xs1 := xs) (ys1 := ys) (Nat.succ.inj hlen)
        (F := cell64 a y ⋆ F) (by fperm hm1) fun m2 hm2 => hq m2 (by simp only [array64]; fperm hm2)

private theorem ws1_dom_sep {A1 A2 B1 B2 : Mem 64 → Prop} {q : BitVec 64}
    (hA : ∀ {F m}, (A1 ⋆ F) m → (∀ m0, (A2 ⋆ F) m0 → q ∈ m0) → q ∈ m)
    (hB : ∀ {F m}, (B1 ⋆ F) m → (∀ m0, (B2 ⋆ F) m0 → q ∈ m0) → q ∈ m) :
    ∀ {F m}, ((A1 ⋆ B1) ⋆ F) m → (∀ m0, ((A2 ⋆ B2) ⋆ F) m0 → q ∈ m0) → q ∈ m :=
  fun {F m} hm hk => hA (F := B1 ⋆ F) (by fperm hm) fun m1 hm1 =>
    hB (F := A2 ⋆ F) (by fperm hm1) fun m2 hm2 => hk m2 (by fperm hm2)

private theorem ws1_ct_extSplit_upd {ext : AllocMap} {st rt pool envRaw stRaw : BitVec 64}
    {nparams indName ngPfx lparams origTy : BitVec 64}
    {lh1 ln1 ng1 nidx1 lvls1 rl1 rnm1 i1 : BitVec 64}
    {te1 isNz1 : BitVec 32} {par1 ta : List (BitVec 64)}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 nidx1 par1 ta
          (v2CtExtraMem st lparams origTy lvls1 rl1 rnm1 isNz1 i1 F))))
    (lh2 : BitVec 64 := lh1) (ln2 : BitVec 64 := ln1) (ng2 : BitVec 64 := ng1)
    (nidx2 : BitVec 64 := nidx1) (lvls2 : BitVec 64 := lvls1) (rl2 : BitVec 64 := rl1)
    (rnm2 : BitVec 64 := rnm1) (i2 : BitVec 64 := i1) (te2 : BitVec 32 := te1)
    (isNz2 : BitVec 32 := isNz1) (par2 : List (BitVec 64) := par1)
    (hParLen : par1.length = par2.length) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 te2
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng2 nidx2 par2 ta
          (v2CtExtraMem st lparams origTy lvls2 rl2 rnm2 isNz2 i2 F))) :=
  v2Obs_extSplit_dom_eq hSp fun q mx hmx hq => by
    let F0 := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
      cell64 (st + 192#64) ngPfx ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
      cell64 (st + 72#64) origTy ⋆ F
    have hEq : ∀ a b c d e f g h j k l m,
        v2IndTcOuterMem st rt pool envRaw stRaw a b c
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx d e f ta
            (v2CtExtraMem st lparams origTy g h j k l F)) m ↔
        ((((((cell64 (st + 168#64) a ⋆ cell64 (st + 168#64 + 8#64) b) ⋆
            (cell (t := i32) (st + 164#64) c ⋆ cell64 (st + 192#64 + 8#64) d)) ⋆
           ((cell64 (st + 216#64) e ⋆ array64 (st + 272#64) f) ⋆
            (cell64 (st + 96#64) g ⋆ cell64 (st + 112#64) h))) ⋆
          ((cell64 (st + 128#64) j ⋆ cell (t := i32) (st + 136#64) k) ⋆
            cell64 (st + 208#64) l)) ⋆ F0)) m := by
      intro a b c d e f g h j k l m
      unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem sfLocalCtxMem sfNameGenMem
      dsimp only [F0]; constructor <;> intro hm <;> fperm hm
    have hL1 : ∀ {F m}, ((cell64 (st + 168#64) lh2 ⋆ cell64 (st + 168#64 + 8#64) ln2) ⋆ F) m →
        (∀ m0, ((cell64 (st + 168#64) lh1 ⋆ cell64 (st + 168#64 + 8#64) ln1) ⋆ F) m0 → q ∈ m0) →
        q ∈ m :=
      ws1_dom_sep (fun hm hk => v2Obs_cell64_dom_eq (st + 168#64) lh1 lh2 _ hm hk)
        (fun hm hk => v2Obs_cell64_dom_eq (st + 168#64 + 8#64) ln1 ln2 _ hm hk)
    have hL2 : ∀ {F m}, ((cell (t := i32) (st + 164#64) te2 ⋆ cell64 (st + 192#64 + 8#64) ng2) ⋆
        F) m → (∀ m0, ((cell (t := i32) (st + 164#64) te1 ⋆ cell64 (st + 192#64 + 8#64) ng1) ⋆
        F) m0 → q ∈ m0) → q ∈ m :=
      ws1_dom_sep (fun hm hk => v2Obs_cell_dom_eq (t := i32) (st + 164#64) te1 te2 _ hm hk)
        (fun hm hk => v2Obs_cell64_dom_eq (st + 192#64 + 8#64) ng1 ng2 _ hm hk)
    have hL3 : ∀ {F m}, ((cell64 (st + 216#64) nidx2 ⋆ array64 (st + 272#64) par2) ⋆ F) m →
        (∀ m0, ((cell64 (st + 216#64) nidx1 ⋆ array64 (st + 272#64) par1) ⋆ F) m0 → q ∈ m0) →
        q ∈ m :=
      ws1_dom_sep (fun hm hk => v2Obs_cell64_dom_eq (st + 216#64) nidx1 nidx2 _ hm hk)
        (fun hm hk => ws1_array64_dom_eq (a := st + 272#64) hParLen.symm hm hk)
    have hL4 : ∀ {F m}, ((cell64 (st + 96#64) lvls2 ⋆ cell64 (st + 112#64) rl2) ⋆ F) m →
        (∀ m0, ((cell64 (st + 96#64) lvls1 ⋆ cell64 (st + 112#64) rl1) ⋆ F) m0 → q ∈ m0) → q ∈ m :=
      ws1_dom_sep (fun hm hk => v2Obs_cell64_dom_eq (st + 96#64) lvls1 lvls2 _ hm hk)
        (fun hm hk => v2Obs_cell64_dom_eq (st + 112#64) rl1 rl2 _ hm hk)
    have hL5 : ∀ {F m}, (((cell64 (st + 128#64) rnm2 ⋆ cell (t := i32) (st + 136#64) isNz2) ⋆
        cell64 (st + 208#64) i2) ⋆ F) m →
        (∀ m0, (((cell64 (st + 128#64) rnm1 ⋆ cell (t := i32) (st + 136#64) isNz1) ⋆
        cell64 (st + 208#64) i1) ⋆ F) m0 → q ∈ m0) → q ∈ m :=
      ws1_dom_sep
        (ws1_dom_sep (fun hm hk => v2Obs_cell64_dom_eq (st + 128#64) rnm1 rnm2 _ hm hk)
          (fun hm hk => v2Obs_cell_dom_eq (t := i32) (st + 136#64) isNz1 isNz2 _ hm hk))
        (fun hm hk => v2Obs_cell64_dom_eq (st + 208#64) i1 i2 _ hm hk)
    exact ws1_dom_sep (ws1_dom_sep (ws1_dom_sep hL1 hL2) (ws1_dom_sep hL3 hL4)) hL5
      ((hEq _ _ _ _ _ _ _ _ _ _ _ mx).mp hmx) fun m1 hm1 =>
      hq m1 ((hEq _ _ _ _ _ _ _ _ _ _ _ m1).mpr hm1)

private theorem ws1_finish_ok {Γc : Env} {lkenv : LkEnv} {itTy : LkExpr}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx lh ln lvls rnm rl nidx :
      BitVec 64} {nz te : BitVec 32} {par ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {indNm : LkName} {lps : List LkName} {Rown : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param))
    (hLvlsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lvls)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hCd : ws1LctxInv itTy H lctxN)
    (hVer : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hPfxKf : LiveNameIn H ngPfx lkKernelFreshName)
    (hPfxR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) ngPfx)
    (hTdNg : v2ObsTdNgenFresh lkKernelFreshName H lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls rl rnm nz nparams F)) m) :
    v2IndCheckTypeFinish Γc st rt nidx 0#32 (ws1Post rt pool st lkenv itTy) m := by
  unfold v2IndCheckTypeFinish
  rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨0#64, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
    fun m1 hm1 => ?_⟩
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN Rown
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx nidx par ta
        (v2CtExtraMem st lparams origTy lvls rl rnm nz nparams F)) m1 := by
    have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, _, _⟩ := hPre
    have hSp1 := ws1_ct_extSplit_upd hSp (nidx2 := nidx) (hParLen := rfl)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp1,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp1 q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm1⟩
  have hIndNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm
  have hLvNe : lvls ≠ 0#64 := by
    cases hL : lps with
    | nil => rw [hL] at hLvls; simp [LiveLevelsIn, LkListRealizes] at hLvls; rw [hLvls]; decide
    | cons _ _ =>
      rw [hL] at hLvls; rcases hLvls with ⟨_, _, hc, _, _⟩; exact hc.1
  refine ⟨indName, _, by fperm hm1, ?_⟩
  refine ⟨_, v2_pos_inc_step hInc hIndNe hPre1 (v2_liveName_liveObj hIndNm)
    (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      hIndNmR))) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
  let H2 := H.incAtN indName 1
  have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
  have hLv2 : LiveLevelsIn H2 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe12 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvlsR)
      hLvls
  have hLvR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr indName) Rown))))) lvls :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe12 (fun _ hq => TwoZoneReach.root hq)
        lvls (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLvlsR))
  refine ⟨lvls, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2; fperm hm2, ?_⟩
  refine ⟨_, v2_pos_inc_step hInc hLvNe hPre2 (v2_liveLevels_liveObj hLv2).2 (Or.inr (Or.inr hLvR2))
    fun m3 hLe23 hPre3 => ?_, fun _ _ h => h⟩
  let H3 := H2.incAtN lvls 1
  have hLe13 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))))
      H H3 :=
    LkHeapLeOn.trans hLe12 (hLe23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe12 (fun _ hq => TwoZoneReach.root hq)
        p hp))
  have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨indName, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3; fperm hm3,
    ⟨lvls, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3; fperm hm3, ?_⟩⟩
  have hInd3 : LiveNameIn H3 indName indNm :=
    liveNameIn_mono_on hLe13 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR)
      hIndNm
  have hLv3 : LiveLevelsIn H3 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe13 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLvlsR)
      hLvls
  let R3 := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))
  have hInv3 : v2HeapInv H3 (rcAdd1 (rcAdd1 R3 indName) lvls) := by
    have hEq : rcAdd1 (rcAdd1 R3 indName) lvls =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr indName) Rown)))) := by
      funext q; simp only [R3, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hIndNe, ite_eq_right hLvNe]; simp only [bagSingle]; split <;> split <;> omega
    exact hEq ▸ hPre3.2.2.2.2.2.2.2.2.1
  refine v2Obs_call1_of_has hMkConst ⟨H3, ext, R3, indNm, lps.map LkLevel.param,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H3 ext ed td
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx nidx par ta
        (v2CtExtraMem st lparams origTy lvls rl rnm nz nparams F)),
    hInv3, hPre3.2.2.2.2.2.2.2.2.2.2.1, hInd3, hLv3,
    (fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.zero_le _),
    hm3, fun ic H4 m4 hLe34 hInv4 _ hm4 => ?_⟩
  dsimp only
  by_cases hic0 : ic = 0#64
  · rw [ite_eq_left hic0]; intro h; exact absurd h (by decide)
  · rw [ite_eq_right hic0]
    refine ⟨0#64, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm4; fperm hm4,
      fun m5 hm5 _ => ?_⟩
    have hLe14 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))))
        H H4 :=
      LkHeapLeOn.trans hLe13 (hLe34.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [R3, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe13 (fun _ hq => TwoZoneReach.root hq)
          p hp))
    have hLeE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H4 :=
      hLe14.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hWf4 : LkHeapWf H4 := by
      rw [ite_eq_right hic0] at hInv4; exact hInv4.1.1
    have hLh4 : LkLiveHeapInv rt H4 m5 := by
      rw [ite_eq_right hic0] at hInv4
      exact lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv4.1.2.2.2.2.2.1
    have hEnv4 : sfSafeEnvInv (H4, ext) envRaw ed :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
        (lkDecodePreservesOn_of_heapLeOn hLeE (fun _ _ _ h => h)) hWf4
    have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))
        lh := fun hne => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) (ws1_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    have hLc4 : LiveLctxChainMemSafe H4 lctxN lh := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on hLe14 (heapClosed_reach H _)
          (hLhR (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
          (.cons hnin hc hent htl)
    have hSlot4 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rown) hPre.2.2.2.1
      hWf4 hLe14 hSlot
    have hCd4 := ws1_lctxInv_mono hLe14 hPre.2.2.2.2.2.2.2.1 hLhR hCd
    have hLe14T : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) Rown))))) H H4 := by
      have h13 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) Rown))))) H H3 :=
        ws1_leOn_trans (R1 := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))
          (R2 := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown)))
          ws1_leOn_incAtN ws1_leOn_incAtN
          (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
      exact ws1_leOn_trans h13 hLe34 (fun _ => Nat.le_refl _)
        (fun q => by simp only [R3, bagAdd]; omega)
    have hPfx4 : LiveNameIn H4 ngPfx lkKernelFreshName :=
      liveNameIn_mono_on hLe14 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hPfxR)
        hPfxKf
    have hTdNg4 : v2ObsTdNgenFresh lkKernelFreshName H4 lctxN td :=
      v2ObsWire_tdNgenFresh_mono (R := bagAdd ed.bag Rown) hPre.2.2.2.2.2.2.2.1
        (hLe14T.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg
    have hmEd4 : (ed.mem (H4, ext) envRaw ⋆ _) m5 :=
      sep_mono (fun _ => v2_pos_env_mem_mono (HA := H3) (HB := H4)) (by fperm hm5)
    have hmTd4 : (td.mem (H4, ext) stRaw rt pool envRaw ⋆ _) m5 :=
      sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H3) (HB := H4)) (by fperm hm5)
    refine ⟨?_, ?_⟩
    · intro envRaw' stRaw' lh' H' ext' ed' td' lctxN' R_c R_e R_t hCell hLh' hEnv' hLc' hEd' hTd'
      have hEqEnv : envRaw' = envRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by fperm hm5)))
      have hEqLh : lh' = lh :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold sfLocalCtxMem at hm5; fperm hm5)))
      have hEqSt : stRaw' = stRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold sfCtxMem at hm5; fperm hm5)))
      subst envRaw'; subst lh'; subst stRaw'
      have hEdEq := v2ObsWire_mem_envData_eq hEnv4 hEnv' hmEd4 hEd'
      have ⟨hQi, hTl⟩ := v2ObsWire_mem_envMeta_eq hEnv4 hEnv' hmEd4 hEd'
      have hTdEq := v2ObsWire_mem_tdEnvVer_eq hmTd4 hTd'
      exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh4 hLh' hEnv4 hEnv' hmEd4 hEd' hSlot4,
        (v2ObsWire_mem_lctxAllCdeclNoLet_transfer hLh4 hLh' hLc4 hLc' hCd4.1).2,
        by rw [← hTdEq, ← hEdEq.2.2.1]; exact hVer,
        by unfold v2ObsEnvMetaMatch; rw [← hQi, ← hTl]; exact hMeta,
        (v2ObsWire_mem_lctxAllForallDom_transfer hLh4 hLh' hLc4 hLc' hCd4.2).2⟩
    · intro envRaw' stRaw' lh' ngPfx' H' ext' td' lctxN' R_c R_t hCell hLh' hTc' hLc' hTd'
      have hEqEnv : envRaw' = envRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by fperm hm5)))
      have hEqLh : lh' = lh :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold sfLocalCtxMem at hm5; fperm hm5)))
      have hEqNg : ngPfx' = ngPfx :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold sfNameGenMem at hm5; fperm hm5)))
      have hEqSt : stRaw' = stRaw :=
        Option.some.inj ((loadVal_cell64 (by fperm hCell)).symm.trans
          (loadVal_cell64 (by unfold sfCtxMem at hm5; fperm hm5)))
      subst envRaw'; subst lh'; subst ngPfx'; subst stRaw'
      exact ⟨fun pfxNm' hNm' => v2ObsWire_liveHeapInv_name_det hLh' hLh4 hNm' hPfx4,
        v2ObsWire_mem_tdNgenFresh_transfer hLh4 hLh' hTc' hLc4 hLc' hmTd4 hTd' hTdNg4⟩

private theorem ws1_tail_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv} {itTy : LkExpr}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx lh ln lvls rnm
      cur i nidx sh sn : BitVec 64} {isNz0 te hs rc0 : BitVec 32}
    {par ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {indNm : LkName} {lps : List LkName} {Rown : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hIsNz : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_level_is_never_zero"
      lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_expr_mk_const"
      v2ExprMkConstSpec)
    (hCurNe : rc0 = 0#32 → cur ≠ 0#64)
    (hCurL : cur ≠ 0#64 → ∃ uE, LiveExprIn H cur (.sort uE))
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
      indName)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param))
    (hLvlsR : HeapReach H (rcSupp (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
      lvls)
    (hPfxKf : LiveNameIn H ngPfx lkKernelFreshName)
    (hPfxR : HeapReach H (rcSupp (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
      ngPfx)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hCd : ws1LctxInv itTy H lctxN)
    (hTdNg : v2ObsTdNgenFresh lkKernelFreshName H lctxN td)
    (hSav : hs ≠ 0#32 → LiveLctxChainMemSafe H lctxNSav sh ∧ ws1LctxInv itTy H lctxNSav ∧
      (∀ p ∈ lctxNSav, p ∈ lctxN))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m) :
    v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (ws1Post rt pool st lkenv itTy) cur i nidx sh sn hs rc0 m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  by_cases hrc0 : rc0 ≠ 0#32
  · exact v2Obs_checkTypeTail_err hDec hrc0 (fun _ h => absurd h hrc0) hPre
  · have hrc0Eq : rc0 = 0#32 := Classical.not_not.mp hrc0
    subst hrc0Eq
    have hCurN := hCurNe rfl
    unfold v2IndCheckTypeTail; dsimp only; rw [ite_eq_left rfl]
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨nparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
    dsimp only
    by_cases hiNe : i ≠ nparams
    · rw [ite_eq_left hiNe]
      have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
      have hE := v2Obs_checkTypeTail_err (Q := ws1Post rt pool st lkenv itTy) (i := i)
        (nidx := nidx) (sn := sn) hDec h13 (fun _ h => absurd h h13) hPre
      unfold v2IndCheckTypeTail at hE; dsimp only at hE; rw [ite_eq_right h13] at hE; exact hE
    · rw [ite_eq_right hiNe]; have hiEq : i = nparams := Classical.not_not.mp hiNe; subst i
      rw [ite_eq_left rfl]
      let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      have hCurR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rrest)))) cur :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurN]
          simp only [bagSingle, ↓reduceIte]; omega)
      obtain ⟨uCur, hCurSort⟩ := hCurL hCurN
      have hConj : v2ObsEnvConj Γc :=
        sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
      have hEsVer := v2ObsWire_tcEnsureSort_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
        hSemA hPre hCurSort hCurR0
      have hEsNg : v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ())
          (fun r m1 => ∀ te1 H1 ext1 td1,
            v2IndTcPost st rt pool envRaw stRaw lh ln r te1 H H1 ext ext1 ed td1 lctxN
              (bagAdd (v2BagOfOptPtr cur) Rrest)
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F)) m1 →
            td1.ngPfx = td.ngPfx ∧
            ∃ tdPfxNm, LiveNameIn H1 td1.ngPfx tdPfxNm ∧ tdPfxNm ≠ lkKernelFreshName) m :=
        ⟨_, v2ObsWire_ensureSortEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre
          hCurSort hCurR0 (fun r _ H1a ext1a td1a m1 hPost1a hNgEq hLeNg _ _ => by
            intro _ H1 ext1 td1 hPost1
            have hLh1a := lkTwoZoneExt_to_liveHeapInv (by fperm hPost1a.2.2.2.2.2.2.2.2.2)
              hPost1a.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hPost1.2.2.2.2.2.2.2.2.2)
              hPost1.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hNgMemEq := v2ObsWire_mem_tdNgPfx_eq
              (by have hm := hPost1a.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
              (by have hm := hPost1.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
            obtain ⟨nm0, hNm0, hNe0⟩ := hTdNg.2.2
            have hNm1a : LiveNameIn H1a td1a.ngPfx nm0 :=
              hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
                (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm0
            obtain ⟨nm1, _, hNm1⟩ := hPost1.2.2.1.2.2.1
            have hEq := v2ObsWire_liveHeapInv_name_det hLh1 hLh1a hNm1 (hNgMemEq ▸ hNm1a)
            exact ⟨hNgMemEq.symm.trans hNgEq, nm1, hNm1, hEq ▸ hNe0⟩),
         fun _ _ h => h⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj hEsVer hEsNg)
        fun se m1 ⟨⟨te1, H1, ext1, td1, hPost1, hSe0, hSeNe⟩, hNg1Of⟩ => ?_
      have hTdNg1Nm := (hNg1Of te1 H1 ext1 td1 hPost1).2
      have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
      by_cases hse0 : se = 0#64
      · rw [ite_eq_left hse0]
        have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, ?_⟩
        have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rrest)
          (fun q => by
            rw [hse0]; dsimp only [Rrest]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
            omega)
          hPre1
        have hE := v2Obs_checkTypeTail_err (Q := ws1Post rt pool st lkenv itTy) (i := nparams)
          (nidx := nidx) (sn := sn) hDec (hSe0 hse0) (fun _ h => absurd h (hSe0 hse0)) hPre1'
        unfold v2IndCheckTypeTail at hE; dsimp only at hE
        rw [ite_eq_right (hSe0 hse0), ite_eq_right (hSe0 hse0)] at hE
        exact hE
      · rw [ite_eq_right hse0]
        obtain ⟨_, hVer1, uE, hSeL1⟩ := hSeNe hse0
        have hLh1 : LkLiveHeapInv rt H1 m1 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hPre1.2.2.2.2.2.2.2.2.2.2.2)
            hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        obtain ⟨rlP, hcSe, hRlL1⟩ := hSeL1
        have ⟨eRl, _, _, hGetRl⟩ := v2_ctor_obj_cell64 (rt := rt) hcSe (k := 0) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun r mx => r = rlP ∧ mx = m1) hGet
          (hGetRl (by decide) m1 hLh1 _ _ ⟨rfl, rfl⟩)) fun r mx ⟨hrEq, hmx⟩ => ?_
        cases hrEq; cases hmx
        have hRlNe : rlP ≠ 0#64 := (v2_liveLevel_liveObj hRlL1.1).1
        have hSeR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur) Rrest)))))) se :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hse0]
            simp only [bagSingle, ↓reduceIte]; omega)
        refine ⟨_, v2_pos_inc_step hInc hRlNe hPre1 (v2_liveLevel_liveObj hRlL1.1).2
          (Or.inr (Or.inr (TwoZoneReach.step hSeR1 eRl))) fun m2 hLe12 hPre2 => ?_,
          fun _ _ h => h⟩
        let H2 := H1.incAtN rlP 1
        have hPre2Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr se)
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rrest)))
          (fun q => by dsimp only [Rrest]; simp only [bagAdd]; omega) hPre2
        refine ⟨_, v2_pos_dec_extra_step hDec hse0 hPre2Sw fun _ H3 m3 hLe23 hPre3 => ?_,
          fun _ _ h => h⟩
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨0#64, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3; fperm hm3,
          fun m4 hm4 => ?_⟩
        have hPre4 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1 lctxN
            (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rrest))
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls rlP rnm isNz0 nparams F)) m4 := by
          have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, _, _⟩ := hPre3
          have hSp4 := ws1_ct_extSplit_upd hSp (rl2 := rlP) (hParLen := rfl)
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp4,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp4 q c
              hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
            by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm4⟩
        have hRlL3 : LiveLevelIn H3 rlP uE :=
          liveLevelIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRlNe]
            simp only [bagSingle, ↓reduceIte]; omega))
            (liveLevelIn_mono_on hLe12 (heapClosed_reach H1 _)
              (TwoZoneReach.step (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hse0]
                simp only [bagSingle, ↓reduceIte]; omega)) eRl) hRlL1.1)
        refine v2Obs_call1_of_has hIsNz (v2Obs_twoZoneExt_level_is_never_zero
          hPre4.2.2.2.2.2.2.2.2.2.2.2 hRlL3 fun nz m5 hm5 _ => ?_)
        dsimp only
        have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1 lctxN
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr rlP) Rrest))
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls rlP rnm isNz0 nparams F)) m5 :=
          v2_pos_tcPre_rebag (fun q => by simp only [bagAdd]; omega)
            ⟨hPre4.1, hPre4.2.1, hPre4.2.2.1, hPre4.2.2.2.1, hPre4.2.2.2.2.1, hPre4.2.2.2.2.2.1,
             hPre4.2.2.2.2.2.2.1, hPre4.2.2.2.2.2.2.2.1, hPre4.2.2.2.2.2.2.2.2.1,
             hPre4.2.2.2.2.2.2.2.2.2.1, hPre4.2.2.2.2.2.2.2.2.2.2.1, hm5⟩
        by_cases hnz2 : nz = 2#32
        · rw [ite_eq_left hnz2]
          have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
          have hPre5' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)
             else bagAdd (v2BagOfOptPtr rlP) Rown))
            (fun q => by dsimp only [Rrest]; split <;> simp only [bagAdd] <;> omega) hPre5
          have hE := v2Obs_checkTypeTail_err (Q := ws1Post rt pool st lkenv itTy) (i := nparams)
            (nidx := nidx) (sn := sn) hDec h15 (fun _ h => absurd h h15) hPre5'
          unfold v2IndCheckTypeTail at hE; dsimp only at hE; rw [ite_eq_right h15] at hE; exact hE
        · rw [ite_eq_right hnz2]
          refine ⟨isNz0, _, by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
              fperm hm5,
            fun m6 hm6 => ?_⟩
          have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H3 ext1 ed td1 lctxN
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr rlP) Rrest))
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams F)) m6 := by
            have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, _, _⟩ := hPre5
            have hSp6 := ws1_ct_extSplit_upd hSp (isNz2 := nz) (hParLen := rfl)
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp6,
              fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool) hSp6 q c
                hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
              by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm6⟩
          dsimp only; rw [ite_eq_left hCurN]
          refine ⟨_, v2_pos_dec_extra_step hDec hCurN hPre6 fun _ H4 m7 hLe34 hPre7 => ?_,
            fun _ _ h => h⟩
          have hLe02 := ws1_leOn_trans hPost1.1.2 hLe12
            (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
            (fun q => by dsimp only [Rrest]; simp only [bagAdd]; omega)
            (fun q => by dsimp only [Rrest]; simp only [bagAdd]; omega)
          have hLe03 := ws1_leOn_trans hLe02 hLe23
            (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
            (fun _ => Nat.le_refl _) (fun q => by dsimp only [Rrest]; simp only [bagAdd]; omega)
          have hLe04 := ws1_leOn_trans hLe03 hLe34
            (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
            (fun _ => Nat.le_refl _) (fun q => by dsimp only [Rrest]; simp only [bagAdd]; omega)
          have hSubR : ∀ p, HeapReach H (rcSupp Rrest) p →
              HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rrest))) p :=
            fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
          have hInd4 : LiveNameIn H4 indName indNm :=
            liveNameIn_mono_on hLe04 (heapClosed_reach H _) (hSubR _ hIndNmR) hIndNm
          have hLv4 : LiveLevelsIn H4 lvls (lps.map LkLevel.param) :=
            liveLevelsIn_mono_on hLe04 (heapClosed_reach H _) (hSubR _ hLvlsR) hLvls
          have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rrest))) lh := fun hne => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) (ws1_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
          have hSlot4 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rrest)
            hPre.2.2.2.1 hPre7.2.2.2.2.2.2.2.2.1.1.1 hLe04 hSlot
          have hCd4 := ws1_lctxInv_mono hLe04 hPre.2.2.2.2.2.2.2.1 hLhR0 hCd
          have hPfx4 : LiveNameIn H4 ngPfx lkKernelFreshName :=
            liveNameIn_mono_on hLe04 (heapClosed_reach H _) (hSubR _ hPfxR) hPfxKf
          have hTdNg1_4 : ∃ tdPfxNm, LiveNameIn H4 td1.ngPfx tdPfxNm ∧
              tdPfxNm ≠ lkKernelFreshName := by
            obtain ⟨nm1, hNm1, hNe1⟩ := hTdNg1Nm
            have hLe14T : LkHeapLeOn (HeapReach H1 (rcSupp (bagSingle td1.ngPfx))) H1 H4 := by
              have h12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagSingle td1.ngPfx))) H1 H2 :=
                ws1_leOn_incAtN
              have h13 := lkHeapLeOn_reach_trans h12 (hLe23.anti fun _ =>
                heapReach_mono_roots fun q hq => by
                  simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
              exact lkHeapLeOn_reach_trans h13 (hLe34.anti fun _ =>
                heapReach_mono_roots fun q hq => by
                  simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
            exact ⟨nm1, liveNameIn_mono_on hLe14T (heapClosed_reach H1 _)
              (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm1, hNe1⟩
          have hTdNg4 : v2ObsTdNgenFresh lkKernelFreshName H4 lctxN td1 :=
            ⟨v2ObsWire_lkKernelFreshName_ne_num,
             v2ObsWire_lctxAllFvarPfx_mono hLe04 hPre.2.2.2.2.2.2.2.1 hLhR0 hTdNg.2.1, hTdNg1_4⟩
          by_cases hhs : hs ≠ 0#32
          · rw [ite_eq_left hhs]
            have hRrestEq : Rrest = bagAdd (v2BagOfOptPtr sh) Rown := ite_eq_left hhs
            have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
            have hm7Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
                (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext1 ⋆
                 td1.mem (H4, ext1) stRaw rt pool envRaw ⋆ ed.mem (H4, ext1) envRaw ⋆
                 cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                 cell64 (st + 184#64) pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                   (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams F))) m7 := by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm7
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm7
              fperm hm7
            refine ⟨lh, _, by fperm hm7Sp,
              ⟨lh, cell64 (st + 176#64) ln ⋆
                (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext1 ⋆
                 td1.mem (H4, ext1) stRaw rt pool envRaw ⋆ ed.mem (H4, ext1) envRaw ⋆
                 cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                 cell64 (st + 184#64) pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                   (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams F)),
                by fperm hm7Sp, fun m8 hm8 =>
              ⟨ln, cell64 (st + 168#64) sh ⋆
                (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext1 ⋆
                 td1.mem (H4, ext1) stRaw rt pool envRaw ⋆ ed.mem (H4, ext1) envRaw ⋆
                 cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
                 cell64 (st + 184#64) pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                   (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams F)),
                by fperm hm8, fun m9 hm9 => ?_⟩⟩⟩
            obtain ⟨hSavLc0, hSavCd0, hSavSub0⟩ := hSav hhs
            have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                Rrest))) sh := fun hne => by
              rw [hRrestEq]; exact heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) (ws1_lctx_lh_reach hSavLc0 hne)
            have hSavLc4 : LiveLctxChainMemSafe H4 lctxNSav sh := by
              cases hSavLc0 with
              | nil => exact .nil
              | cons hnin hc hent htl =>
                exact liveLctxChainMemSafe_mono_on hLe04 (heapClosed_reach H _)
                  (hShR0 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
                  (.cons hnin hc hent htl)
            have hSavCd4 := ws1_lctxInv_mono hLe04 hSavLc0 hShR0 hSavCd0
            have hPre9 : v2IndTcPre st rt pool envRaw stRaw sh sn te1 H4 ext1 ed td1 lctxNSav
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rown))
                (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
                  (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams F)) m9 := by
              have ⟨h1, h2, h3, h4, h5, h6, h7, _, hInv7, hSp7, hFr7, _⟩ := hPre7
              have hInv9 : v2HeapInv H4 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rown))))) := by
                have hEq : bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                    (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rown)))) =
                    bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                      (bagAdd (v2BagOfOptPtr rlP) Rrest))) := by
                  rw [hRrestEq]; funext q; simp only [bagAdd]; omega
                exact hEq ▸ hInv7
              have hSp9 := ws1_ct_extSplit_upd hSp7 (lh2 := sh) (ln2 := sn) (hParLen := rfl)
              exact ⟨h1, h2, h3, h4, h5, h6, h7, hSavLc4, hInv9, hSp9,
                fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp9
                  q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
                by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
                   rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                     show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                     show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm9⟩
            have hLhNe0 : lh ≠ 0#64 := by
              cases hPre.2.2.2.2.2.2.2.1 with
              | nil => decide
              | cons _ hc _ _ => exact hc.1
            refine ⟨_, v2_pos_dec_extra_step hDec hLhNe0 hPre9 fun _ H5 m10 hLe45 hPre10 => ?_,
              fun _ _ h => h⟩
            have hLe45E : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr rlP) Rown))))) H4 H5 :=
              hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega
            have hShR4 : sh ≠ 1#64 → HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr rlP) Rown)))) sh := fun hne =>
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (ws1_lctx_lh_reach hSavLc4 hne)
            have hLift45 : ∀ p, HeapReach H (rcSupp Rrest) p →
                HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)))
                  p := fun p hp => by
              have h4a : HeapReach H4 (rcSupp Rrest) p :=
                heapReach_mono_leOn_sub (heapClosed_reach H (rcSupp Rrest))
                  (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp
              have h4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr sh)
                  (bagAdd (v2BagOfOptPtr rlP) Rown))) p :=
                heapReach_mono_roots (fun q hq => by
                  rw [hRrestEq] at hq; simp only [rcSupp, bagAdd] at hq ⊢; omega) h4a
              exact heapReach_mono_leOn_sub (heapClosed_reach H4 _)
                (hLe45E.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) p h4
            have hLift4E : ∀ p, HeapReach H (rcSupp Rrest) p →
                HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
                  (bagAdd (v2BagOfOptPtr rlP) Rown)))) p := fun p hp =>
              heapReach_mono_roots (fun q hq => by
                rw [hRrestEq] at hq; simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H (rcSupp Rrest))
                  (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp)
            exact ws1_finish_ok hInc hMkConst
              (liveNameIn_mono_on hLe45E (heapClosed_reach H4 _) (hLift4E indName hIndNmR) hInd4)
              (hLift45 indName hIndNmR)
              (liveLevelsIn_mono_on hLe45E (heapClosed_reach H4 _) (hLift4E lvls hLvlsR) hLv4)
              (hLift45 lvls hLvlsR)
              (v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr rlP) Rown)) hPre9.2.2.2.1 hPre10.2.2.2.2.2.2.2.2.1.1.1 hLe45E
                hSlot4) hMeta
              (ws1_lctxInv_mono hLe45E hSavLc4 hShR4 hSavCd4) hVer1
              (liveNameIn_mono_on hLe45E (heapClosed_reach H4 _) (hLift4E ngPfx hPfxR) hPfx4)
              (hLift45 ngPfx hPfxR)
              (v2ObsWire_tdNgenFresh_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr rlP) Rown))
                hSavLc4 (hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                ⟨v2ObsWire_lkKernelFreshName_ne_num,
                 fun p hp => hTdNg4.2.1 p (hSavSub0 p hp), hTdNg1_4⟩) hPre10
          · rw [ite_eq_right hhs]
            have hRrestEq : Rrest = Rown := ite_eq_right hhs
            have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rlP) Rown)
              (fun q => by rw [hRrestEq]) hPre7
            have hLift04 : ∀ p, HeapReach H (rcSupp Rrest) p →
                HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rown)))
                  p := fun p hp =>
              heapReach_mono_roots (fun q hq => by
                rw [hRrestEq] at hq; simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H (rcSupp Rrest))
                  (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (fun _ hq => TwoZoneReach.root hq) p hp)
            exact ws1_finish_ok hInc hMkConst hInd4 (hLift04 indName hIndNmR)
              hLv4 (hLift04 lvls hLvlsR) hSlot4 hMeta hCd4 hVer1
              hPfx4 (hLift04 ngPfx hPfxR) hTdNg4 hPre7'

private theorem ws1_loop_param_branch {Γc : Env} {lkenv : LkEnv} {itTy : LkExpr}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx lvls rnm
      cur i nidx sh sn lh ln ngIdx : BitVec 64}
    {isNz0 te hs : BitVec 32} {par ta lctxN lctxNSav : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {indNm pfxNm unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo}
    {lps : List LkName} {Rbase : Bag} {F : Mem 64 → Prop} {k : Nat} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnfE : Γc.Has "lk_v2_ind_tc_whnf" (ws1WhnfEasyNgPfxSpec rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hlt : (nparams.toNat - i.toNat) + (16 - nidx.toNat) < k + 1)
    (hiLt : i.toNat < nparams.toNat) (hniLe : nidx.toNat ≤ 16) (hparL : par.length = 16)
    (hngB : ngIdx.toNat + (k + 1) ≤ 0xFFFFFFFF) (hcurNe : cur ≠ 0#64)
    (hcurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hcurInv : ws1CurInv itTy (.forallE unE domE bdE biE))
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) indName)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param))
    (hLvlsR : HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) lvls)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hCd : ws1LctxInv itTy H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hTdNg : v2ObsTdNgenFresh pfxNm H lctxN td)
    (hSav : hs ≠ 0#32 → LiveLctxChainMemSafe H lctxNSav sh ∧ ws1LctxInv itTy H lctxNSav ∧
      (∀ p ∈ lctxNSav, p ∈ lctxN))
    (hPre :
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rrest)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m)
    (ih : ∀ (cur i nidx sh sn lh ln ngIdx : BitVec 64) (te hs : BitVec 32)
      (par : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (lctxN lctxNSav : List (BitVec 64)) (curE : LkExpr) (m : Mem 64),
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      (nparams.toNat - i.toNat) + (16 - nidx.toNat) < k →
      i.toNat ≤ nparams.toNat → nidx.toNat ≤ 16 → par.length = 16 →
      ngIdx.toNat + k ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → ws1CurInv itTy curE →
      LiveNameIn H indName indNm → HeapReach H (rcSupp Rown) indName →
      LiveLevelsIn H lvls (lps.map LkLevel.param) → HeapReach H (rcSupp Rown) lvls →
      LiveNameIn H ngPfx pfxNm →
      v2ObsEnvSlotsMatch H ed lkenv → v2ObsEnvMetaMatch ed lkenv → ws1LctxInv itTy H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTdNgenFresh pfxNm H lctxN td →
      (hs ≠ 0#32 → LiveLctxChainMemSafe H lctxNSav sh ∧ ws1LctxInv itTy H lctxNSav ∧
        (∀ p ∈ lctxNSav, p ∈ lctxN)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rrest)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m →
      v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy))
        k cur i nidx sh sn hs m) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3 =>
      if pfv = 0#64 then
        v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) cur i nidx sh sn hs 15#32 m3
      else v2Wr64 (st + 272#64 + i * 8#64) pfv (fun m4 =>
        v2Wr64 (st + 208#64) (i + 1#64) (fun m5 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5' =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pfv, ())
              (fun inst m6 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m7 =>
                  if inst = 0#64 then
                    v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) 0#64 i nidx
                      sh sn hs 15#32 m7
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m8 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m9 =>
                      if cur' = 0#64 then
                        v2Rd32 (st + 164#64) (fun te =>
                          v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) 0#64 i
                            nidx sh sn hs te) m9
                      else v2IndCheckTypeLoop Γc st rt
                        (v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy)) k cur'
                        (i + 1#64) nidx sh sn hs m9) m8) m7) m6) m5') m5) m4) m3) m := by
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
  let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hInvLoc : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) Rbase)))
         else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) Rbase)))))))) := by
    have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
            (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr lvls) Rbase)))
           else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr lvls) Rbase))))))) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rrest))) := by
      funext q; dsimp only [Rrest, Rown]; split <;> simp only [bagAdd] <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hCurRLoc : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) Rbase)))
       else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) Rbase))))))) cur := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]; omega)
  let FLoc := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  refine v2Obs_call1_of_has hMkLoc ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext,
    bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) Rbase)))
       else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) Rbase))))),
    lctxN, pfxNm, unE, domE, bdE, biE, FLoc, hPre.2.2.1, hst192, by omega,
    hPre.2.2.2.2.2.2.2.1, hPfx, hFrL, hNdL, hcurL, hCurRLoc, hInvLoc,
    (fun q c hqc mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hqc mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      dsimp only [FLoc] at hmx; fperm hmx)),
    (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0
        dsimp only [FLoc]; fperm hm0),
    fun pfv lh1 ln1 ng1 H1 lctxN1 m3 hLe01 hng1 hLctx1 hFr1 hNd1 hInv1 hPfv0 hPfvNe hm3 => ?_⟩
  dsimp only
  have hLe01T : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rrest)))))) H H1 :=
    hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rrest, Rown] at hq ⊢
      split at hq <;> split <;> simp only [rcSupp, bagAdd] at hq ⊢ <;> omega
  have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1
      (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr cur) Rrest))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m3 := by
    have hInv3 : v2HeapInv H1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr cur) Rrest))))) := by
      have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr cur) Rrest)))) =
          bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
                  (bagAdd (v2BagOfOptPtr lvls) Rbase)))
               else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
                  (bagAdd (v2BagOfOptPtr lvls) Rbase)))))))) := by
        funext q; dsimp only [Rrest, Rown]; split <;> simp only [bagAdd] <;> omega
      exact hEq ▸ hInv1
    have hLeE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 :=
      hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hLeT : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 :=
      hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hEnv1 : sfSafeEnvInv (H1, ext) envRaw ed :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
        (lkDecodePreservesOn_of_heapLeOn hLeE (fun _ _ _ h => h)) hInv3.1.1
    have hTc1 : sfSafeTcInv (H1, ext) stRaw envRaw td :=
      sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
        (lkDecodePreservesOn_of_heapLeOn hLeT (fun _ _ _ h => h))
    have hAr1 : v2EnvRecArityOk (H1, ext) ed :=
      v2Obs_fb2_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hInv3.1.1
        (hLeE.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
    have hSp3 := ws1_ct_extSplit_upd hPre.2.2.2.2.2.2.2.2.2.1 (lh2 := lh1) (ln2 := ln1)
      (ng2 := ng1) (hParLen := rfl)
    have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F))) m3 := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H1))
        (by dsimp only [FLoc] at hm3; fperm hm3 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m3)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H1))
        (by fperm h1 : (ed.mem (H, ext) envRaw ⋆ _) m3)
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
    exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx1,
      hInv3, hSp3, fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
        hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm3'⟩
  by_cases hpfv0 : pfv = 0#64
  · rw [ite_eq_left hpfv0]
    have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rrest)
      (fun q => by rw [hpfv0]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre3
    exact v2Obs_checkTypeTail_err hDec (by decide) (fun _ h => absurd h (by decide)) hPre3'
  · rw [ite_eq_right hpfv0]
    obtain ⟨hng1Eq, hPfvL1, hPush1, _, hPfvTy1, _⟩ := hPfvNe hpfv0
    have hParLt : i.toNat < par.length := by omega
    have hOffI : BitVec.ofNat 64 (i.toNat * 8) = i * 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : i.toNat * 8 < 2 ^ 64)]
    obtain ⟨RsP, hSP1, hSP2⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hParLt pfv
    have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3'
    rw [hSP1, hOffI] at hm3'
    refine ⟨par[i.toNat]'hParLt, _, by fperm hm3', fun m4 hm4 => ?_⟩
    refine ⟨i, _, by fperm hm4, fun m5 hm5 => ?_⟩
    let par' := par.set i.toNat pfv
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    let Rown' := bagAdd (v2BagOfArrPrefix (i + 1#64).toNat par')
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
    let Rrest' := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown' else Rown'
    have hBagEq5 : bagAdd (v2BagOfOptPtr cur) Rrest' =
        bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr cur) Rrest) := by
      funext q; dsimp only [Rrest', Rrest, Rown', Rown, par']
      rw [hi1, v2Obs_p5_bagArr_set_append hParLt]; split <;> simp only [bagAdd] <;> omega
    have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1
        (bagAdd (v2BagOfOptPtr cur) Rrest')
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par' ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 (i + 1#64) F)) m5 := by
      have hPre3b := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rrest')
        (fun q => (congrFun hBagEq5 q).symm) hPre3
      have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, _, _⟩ := hPre3b
      have hSp5 := ws1_ct_extSplit_upd hSp (par2 := par') (i2 := i + 1#64)
        (hParLen := by simp [par'])
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp5,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSp5 q c
          hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
           rw [hSP2, hOffI]; fperm hm5⟩
    have hCurL1 : LiveExprIn H1 cur (.forallE unE domE bdE biE) :=
      liveExprIn_mono_on hLe01T (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
        omega)) hcurL
    obtain ⟨unP, domP, bdP, hcCur1, _, _, hBdL1⟩ := hCurL1
    have ⟨eBd1, _, _, hGetBd1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur1 (k := 2) (by simp) (by simp)
    have hLh5 : LkLiveHeapInv rt H1 m5 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre5.2.2.2.2.2.2.2.2.2.2.2)
        hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m5) hGet
      (hGetBd1 (by decide) m5 hLh5 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
    cases hbEq; cases hmx
    have hCurR5 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur) Rrest'))))) cur :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
        omega)
    have hPfvR5 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur) Rrest'))))) pfv :=
      TwoZoneReach.root (by
        rw [hBagEq5]; simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hpfv0, bagSingle,
          ↓reduceIte]; omega)
    refine ⟨_, v2Obs_p5_inst1_step hInst hPre5 hBdL1 (TwoZoneReach.step hCurR5 eBd1) hPfvL1
      hPfvR5 fun inst H2 m6 hLe12 hInstL2 hPre6 => ?_, fun _ _ h => h⟩
    have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr inst) Rrest')) (fun q => by simp only [bagAdd]; omega) hPre6
    refine ⟨_, v2_pos_dec_extra_step hDec hcurNe hPre6Sw fun _ H3 m7 hLe23 hPre7 => ?_,
      fun _ _ h => h⟩
    by_cases hinst0 : inst = 0#64
    · rw [ite_eq_left hinst0]
      have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64) Rrest')
        (fun q => by rw [hinst0]) hPre7
      exact v2Obs_checkTypeTail_err hDec (by decide) (fun _ h => absurd h (by decide)) hPre7'
    · rw [ite_eq_right hinst0]
      have hInstL3 : LiveExprIn H3 inst
          (bdE.instantiatePure 0 [.fvar (.num pfxNm ngIdx.toNat)] false) :=
        liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hinst0, bagSingle, ↓reduceIte]
          omega)) (hInstL2 hinst0)
      have hInstR3 : HeapReach H3 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr inst) Rrest')))) inst := TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hinst0, bagSingle, ↓reduceIte]
        omega)
      obtain ⟨hDomNl, hDomLc, hDomNlit, hDomFd, hInstInv⟩ :=
        ws1_curInv_step (fid := .num pfxNm ngIdx.toNat) hcurInv
      refine v2Obs_call1_of_has hWhnfE ⟨envRaw, stRaw, lh1, ln1, te, H3, ext, ed, td, lctxN1,
        bagAdd (v2BagOfOptPtr inst) Rrest',
        bdE.instantiatePure 0 [.fvar (.num pfxNm ngIdx.toNat)] false,
        v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par' ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 (i + 1#64) F),
        hPre7, hInstL3, hInstInv.1, hInstR3, fun cur' te4 H4 ext4 td4 m8 hPost4 hNgEq4 hLeNg4 hc0
          hcNe => ?_⟩
      dsimp only
      have hPre8 := v2Obs_tcPost_to_tcPre hPre7.1 hPre7.2.1 hPre7.2.2.1 hPost4
      have hPre8Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
        (bagAdd (v2BagOfOptPtr cur') Rrest')) (fun q => by simp only [bagAdd]; omega) hPre8
      refine ⟨_, v2_pos_dec_extra_step hDec hinst0 hPre8Sw fun _ H5 m9 hLe45 hPre9 => ?_,
        fun _ _ h => h⟩
      by_cases hcur'0 : cur' = 0#64
      · rw [ite_eq_left hcur'0]
        have hm9 := hPre9.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨te4, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm9; fperm hm9, ?_⟩
        have hPre9' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64) Rrest')
          (fun q => by rw [hcur'0]) hPre9
        exact v2Obs_checkTypeTail_err hDec (hc0 hcur'0) (fun _ h => absurd h (hc0 hcur'0)) hPre9'
      · rw [ite_eq_right hcur'0]
        obtain ⟨_, _, hCur'L4⟩ := hcNe hcur'0
        have hLe13 := ws1_leOn_trans hLe12 hLe23
          (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) Rrest'))
          (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)
        have hLe14 := ws1_leOn_trans hLe13 hPost4.1.2
          (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) Rrest'))
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
        have hLe15 := ws1_leOn_trans hLe14 hLe45
          (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) Rrest'))
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
        have hLe01E : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) Rrest)))) H H1 :=
          hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega
        have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            Rrest))) lh := fun hne => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) (ws1_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
        have hLhR1 : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh1) Rrest'))) lh1 := fun hne =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (ws1_lctx_lh_reach hLctx1 hne)
        have hCd1 : ws1LctxInv itTy H1 lctxN1 :=
          ws1_lctxAllCdeclNoLet_of_mkLocalFor hLe01E hPre3.2.2.2.2.2.2.2.2.1.1.1
            hPre.2.2.2.2.2.2.2.1 hLhR0 hFrL hCd hDomNl hDomLc hDomNlit hDomFd hPush1 hPfvTy1
        have hSlot1 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rrest)
          hPre.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1 hLe01E hSlot
        have hWf5 : LkHeapWf H5 := hPre9.2.2.2.2.2.2.2.2.1.1.1
        have hLift01 : ∀ p, HeapReach H (rcSupp Rown) p → HeapReach H1 (rcSupp Rown') p :=
          fun p hp => heapReach_mono_roots (fun q hq => by
            dsimp only [Rown', Rown, par'] at hq ⊢
            rw [hi1, v2Obs_p5_bagArr_set_append hParLt]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H (rcSupp Rown))
              (hLe01E.anti fun _ => heapReach_mono_roots fun q hq => by
                dsimp only [Rrest] at hq ⊢; split <;> simp only [rcSupp, bagAdd] at hq ⊢ <;> omega)
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hLift05 : ∀ p, HeapReach H (rcSupp Rown) p → HeapReach H5 (rcSupp Rown') p :=
          fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H1 (rcSupp Rown'))
            (hLe15.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [Rrest'] at hq ⊢; split <;> simp only [rcSupp, bagAdd] at hq ⊢ <;> omega)
            (fun _ hq => TwoZoneReach.root hq) p (hLift01 p hp)
        have hLe05R : LkHeapLeOn (HeapReach H (rcSupp Rown)) H H5 :=
          LkHeapLeOn.trans (hLe01E.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [Rrest] at hq ⊢; split <;> simp only [rcSupp, bagAdd] at hq ⊢ <;> omega)
            (hLe15.anti fun p hp => heapReach_mono_roots (fun q hq => by
              dsimp only [Rrest'] at hq ⊢; split <;> simp only [rcSupp, bagAdd] at hq ⊢ <;> omega)
              (hLift01 p hp))
        have hng1B : ng1.toNat + k ≤ 0xFFFFFFFF := by
          rw [hng1Eq, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        exact ih cur' (i + 1#64) nidx sh sn lh1 ln1 ng1 te4 hs par' H5 ext4 td4 lctxN1
          lctxNSav (bdE.instantiatePure 0 [.fvar (.num pfxNm ngIdx.toNat)] false) m9 (by omega)
          (by omega) hniLe (by simp [par', hparL]) hng1B hcur'0
          (liveExprIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcur'0, bagSingle, ↓reduceIte]
            omega)) hCur'L4)
          hInstInv
          (liveNameIn_mono_on hLe05R (heapClosed_reach H _) hIndNmR hIndNm)
          (hLift05 indName hIndNmR)
          (liveLevelsIn_mono_on hLe05R (heapClosed_reach H _) hLvlsR hLvls) (hLift05 lvls hLvlsR)
          (liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
            omega)) hPfx)
          (v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh1) Rrest')
            hPre3.2.2.2.1 hWf5 hLe15 hSlot1) hMeta
          (ws1_lctxInv_mono hLe15 hLctx1 hLhR1 hCd1)
          (v2ObsLctxFreshAt_mono hLe15 hWf5 hLctx1 hLhR1 (Nat.le_refl _) hFr1)
          (v2ObsLctxNoDup_mono hLe15 hWf5 hLctx1 hLhR1 hNd1)
          (by
            have hTdNg1 : v2ObsTdNgenFresh pfxNm H1 lctxN1 td :=
              v2ObsWire_tdNgenFresh_push (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur) Rrest))
                hPre.2.2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1 hFrL hPush1 hPfvTy1
                (hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg
            have hTdNg3 : v2ObsTdNgenFresh pfxNm H3 lctxN1 td :=
              v2ObsWire_tdNgenFresh_mono (R := bagAdd ed.bag Rrest') hLctx1
                (ws1_leOn_trans hLe12 hLe23
                  (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega))
                hTdNg1
            obtain ⟨nm3, hNm3, hNe3⟩ := hTdNg3.2.2
            have hNm4 : LiveNameIn H4 td4.ngPfx nm3 :=
              hNgEq4 ▸ liveNameIn_mono_on hLeNg4 (heapClosed_reach H3 _)
                (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm3
            have hNm5 : LiveNameIn H5 td4.ngPfx nm3 :=
              liveNameIn_mono_on hLe45 (heapClosed_reach H4 _)
                (TwoZoneReach.root (by
                  simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]
                  omega)) hNm4
            exact ⟨hTdNg.1, v2ObsWire_lctxAllFvarPfx_mono hLe15 hLctx1 hLhR1 hTdNg1.2.1,
              nm3, hNm5, hNe3⟩)
          (fun hhs => by
            obtain ⟨hSL, hSC, hSS⟩ := hSav hhs
            have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) Rrest))) sh := fun hne => by
              dsimp only [Rrest]; rw [ite_eq_left hhs]
              exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (ws1_lctx_lh_reach hSL hne)
            have hSL1 : LiveLctxChainMemSafe H1 lctxNSav sh := by
              cases hSL with
              | nil => exact .nil
              | cons hnin hc hent hrest =>
                exact liveLctxChainMemSafe_mono_on hLe01E (heapClosed_reach H _)
                  (hShR0 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
                  (.cons hnin hc hent hrest)
            have hShR1 : sh ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh1) Rrest'))) sh := fun hne => by
              dsimp only [Rrest']; rw [ite_eq_left hhs]
              exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (ws1_lctx_lh_reach hSL1 hne)
            refine ⟨?_, ws1_lctxInv_mono hLe15 hSL1 hShR1 (ws1_lctxInv_mono hLe01E hSL hShR0 hSC),
              fun p hp => hPush1 ▸ List.mem_cons_of_mem lh1 (hSS p hp)⟩
            cases hSL1 with
            | nil => exact .nil
            | cons hnin hc hent hrest =>
              exact liveLctxChainMemSafe_mono_on hLe15 (heapClosed_reach H1 _)
                (hShR1 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
                (.cons hnin hc hent hrest)) hPre9

private theorem ws1_loop_idx_afterSave {Γc : Env} {lkenv : LkEnv} {itTy : LkExpr}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx lvls rnm
      cur i nidx lh ln ngIdx sh1 sn1 : BitVec 64}
    {isNz0 te hs1 : BitVec 32} {par ta lctxN lctxNSav1 : List (BitVec 64)}
    {H0' : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {indNm pfxNm unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo}
    {lps : List LkName} {Rbase : Bag} {F : Mem 64 → Prop} {k : Nat} {m3 : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnfE : Γc.Has "lk_v2_ind_tc_whnf" (ws1WhnfEasyNgPfxSpec rt pool))
    (hst192 : st + 192#64 ≠ 0#64)
    (hlt : (nparams.toNat - i.toNat) + (16 - nidx.toNat) < k + 1)
    (hiLe : i.toNat ≤ nparams.toNat)
    (hparL : par.length = 16) (hngB : ngIdx.toNat + (k + 1) ≤ 0xFFFFFFFF)
    (hcurNe : cur ≠ 0#64) (hhs1 : hs1 ≠ 0#32)
    (hcurL' : LiveExprIn H0' cur (.forallE unE domE bdE biE))
    (hcurInv' : ws1CurInv itTy (.forallE unE domE bdE biE))
    (hIndNm' : LiveNameIn H0' indName indNm)
    (hIndNmR' : HeapReach H0' (rcSupp (bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) indName)
    (hLvls' : LiveLevelsIn H0' lvls (lps.map LkLevel.param))
    (hLvlsR' : HeapReach H0' (rcSupp (bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) lvls)
    (hPfx' : LiveNameIn H0' ngPfx pfxNm)
    (hSlot' : v2ObsEnvSlotsMatch H0' ed lkenv) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hCd' : ws1LctxInv itTy H0' lctxN)
    (hFrL' : v2ObsLctxFreshAt pfxNm ngIdx H0' lctxN) (hNdL' : v2ObsLctxNoDup H0' lctxN)
    (hTdNg' : v2ObsTdNgenFresh pfxNm H0' lctxN td)
    (hSavLc' : LiveLctxChainMemSafe H0' lctxNSav1 sh1)
    (hSavCd' : ws1LctxInv itTy H0' lctxNSav1)
    (hSavSub' : ∀ p ∈ lctxNSav1, p ∈ lctxN)
    (hPre' :
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      v2IndTcPre st rt pool envRaw stRaw lh ln te H0' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m3)
    (ih : ∀ (cur i nidx sh sn lh ln ngIdx : BitVec 64) (te hs : BitVec 32)
      (par : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (lctxN lctxNSav : List (BitVec 64)) (curE : LkExpr) (m : Mem 64),
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      (nparams.toNat - i.toNat) + (16 - nidx.toNat) < k →
      i.toNat ≤ nparams.toNat → nidx.toNat ≤ 16 → par.length = 16 →
      ngIdx.toNat + k ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → ws1CurInv itTy curE →
      LiveNameIn H indName indNm → HeapReach H (rcSupp Rown) indName →
      LiveLevelsIn H lvls (lps.map LkLevel.param) → HeapReach H (rcSupp Rown) lvls →
      LiveNameIn H ngPfx pfxNm →
      v2ObsEnvSlotsMatch H ed lkenv → v2ObsEnvMetaMatch ed lkenv → ws1LctxInv itTy H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTdNgenFresh pfxNm H lctxN td →
      (hs ≠ 0#32 → LiveLctxChainMemSafe H lctxNSav sh ∧ ws1LctxInv itTy H lctxNSav ∧
        (∀ p ∈ lctxNSav, p ∈ lctxN)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rrest)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m →
      v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy))
        k cur i nidx sh sn hs m) :
    (if ¬ (nidx.ult 16#64 = true) then
      v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) cur i nidx sh1 sn1 hs1 13#32 m3
    else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun lfv m4 =>
      if lfv = 0#64 then
        v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) cur i nidx sh1 sn1 hs1 15#32 m4
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ()) (fun inst m6 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
              if inst = 0#64 then
                v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) 0#64 i nidx sh1 sn1 hs1
                  15#32 m8
              else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                  if cur' = 0#64 then
                    v2Rd32 (st + 164#64) (fun te =>
                      v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy) 0#64 i nidx sh1
                        sn1 hs1 te) m10
                  else v2IndCheckTypeLoop Γc st rt
                    (v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv itTy)) k cur' i
                    (nidx + 1#64) sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) m3) := by
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
  by_cases hni : ¬ (nidx.ult 16#64 = true)
  · rw [ite_eq_left hni]
    have hPre'' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (if hs1 ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
      (fun q => by rw [ite_eq_left hhs1]) hPre'
    exact v2Obs_checkTypeTail_err hDec (by decide) (fun _ h => absurd h (by decide)) hPre''
  · rw [ite_eq_right hni]
    have hniLt : nidx.toNat < 16 := by
      have h1 := Classical.not_not.mp hni; simp [BitVec.ult] at h1; exact h1
    have hm3 := hPre'.2.2.2.2.2.2.2.2.2.2.2
    let Rloc2 := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr sh1) (bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) Rbase))))))
    have hInvLoc2 : v2HeapInv H0' (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        Rloc2)) := by
      have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rloc2) =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown)))) := by
        funext q; dsimp only [Rloc2, Rown]; simp only [bagAdd]; omega
      exact hEq ▸ hPre'.2.2.2.2.2.2.2.2.1
    have hCurRLoc2 : HeapReach H0' (rcSupp Rloc2) cur := TwoZoneReach.root (by
      simp only [Rloc2, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
      omega)
    let FLoc2 := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
      cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
      v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F ⋆
      td.mem (H0', ext) stRaw rt pool envRaw ⋆ ed.mem (H0', ext) envRaw
    refine v2Obs_call1_of_has hMkLoc ⟨rt, lh, ln, pool, ngPfx, ngIdx, H0', ext, Rloc2,
      lctxN, pfxNm, unE, domE, bdE, biE, FLoc2, hPre'.2.2.1, hst192, by omega,
      hPre'.2.2.2.2.2.2.2.1, hPfx', hFrL', hNdL', hcurL', hCurRLoc2, hInvLoc2,
      (fun q c hqc mx hmx => hPre'.2.2.2.2.2.2.2.2.2.2.1 q c hqc mx (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [FLoc2] at hmx
        fperm hmx)),
      (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; dsimp only [FLoc2]
          fperm hm3),
      fun lfv lh1 ln1 ng1 H1 lctxN1 m4 hLe01 hng1 hLctx1 hFr1 hNd1 hInv1 hLfv0 hLfvNe hm4 => ?_⟩
    dsimp only
    have hLe01T : LkHeapLeOn (HeapReach H0' (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh1) Rown))))))) H0' H1 :=
      hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [Rloc2, Rown] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hPre4 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1
        (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh1) Rown)))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m4 := by
      have hInv4 : v2HeapInv H1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr sh1) Rown)))))) := by
        have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfOptPtr sh1) Rown))))) =
            bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr ngPfx) Rloc2)) := by
          funext q; dsimp only [Rloc2, Rown]; simp only [bagAdd]; omega
        exact hEq ▸ hInv1
      have hLeE : LkHeapLeOn (HeapReach H0' (rcSupp ed.bag)) H0' H1 :=
        hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hLeT : LkHeapLeOn (HeapReach H0' (rcSupp td.bag)) H0' H1 :=
        hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hEnv1 : sfSafeEnvInv (H1, ext) envRaw ed :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre'.2.2.2.1
          (lkDecodePreservesOn_of_heapLeOn hLeE (fun _ _ _ h => h)) hInv4.1.1
      have hTc1 : sfSafeTcInv (H1, ext) stRaw envRaw td :=
        sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre'.2.2.2.2.1
          (lkDecodePreservesOn_of_heapLeOn hLeT (fun _ _ _ h => h))
      have hAr1 : v2EnvRecArityOk (H1, ext) ed :=
        v2Obs_fb2_envRecArityOk_mono (R := bagEmpty) hPre'.2.2.2.1 hPre'.2.2.2.2.2.1 hInv4.1.1
          (hLeE.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
      have hSp4 := ws1_ct_extSplit_upd hPre'.2.2.2.2.2.2.2.2.2.1 (lh2 := lh1) (ln2 := ln1)
        (ng2 := ng1) (hParLen := rfl)
      have hm4' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
              (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F))) m4 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H0') (HB := H1))
          (by dsimp only [FLoc2] at hm4
              fperm hm4 : (td.mem (H0', ext) stRaw rt pool envRaw ⋆ _) m4)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H0') (HB := H1))
          (by fperm h1 : (ed.mem (H0', ext) envRaw ⋆ _) m4)
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
      exact ⟨hPre'.1, hPre'.2.1, hPre'.2.2.1, hEnv1, hTc1, hAr1, hPre'.2.2.2.2.2.2.1, hLctx1,
        hInv4, hSp4, fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
          hSp4 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm4'⟩
    by_cases hlfv0 : lfv = 0#64
    · rw [ite_eq_left hlfv0]
      have hPre4' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (if hs1 ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
        (fun q => by rw [hlfv0, ite_eq_left hhs1]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
          bagEmpty]; omega) hPre4
      exact v2Obs_checkTypeTail_err hDec (by decide) (fun _ h => absurd h (by decide)) hPre4'
    · rw [ite_eq_right hlfv0]
      obtain ⟨hng1Eq, hLfvL1, hPush1, _, hLfvTy1, _⟩ := hLfvNe hlfv0
      have hCurL1 : LiveExprIn H1 cur (.forallE unE domE bdE biE) :=
        liveExprIn_mono_on hLe01T (heapClosed_reach H0' _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
          omega)) hcurL'
      obtain ⟨_, _, bdP, hcCur1, _, _, hBdL1⟩ := hCurL1
      have ⟨eBd1, _, _, hGetBd1⟩ :=
        v2_ctor_obj_cell64 (rt := rt) hcCur1 (k := 2) (by simp) (by simp)
      have hLh4 : LkLiveHeapInv rt H1 m4 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hPre4.2.2.2.2.2.2.2.2.2.2.2)
          hPre4.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m4) hGet
        (hGetBd1 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
      cases hbEq; cases hmx
      have hCurR4 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr sh1) Rown))))))) cur := TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
        omega)
      have hLfvR4 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr sh1) Rown))))))) lfv := TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hlfv0, bagSingle, ↓reduceIte]; omega)
      refine ⟨_, v2Obs_p5_inst1_step hInst hPre4 hBdL1 (TwoZoneReach.step hCurR4 eBd1) hLfvL1 hLfvR4
        fun inst H2 m6 hLe12 hInstL2 hPre6 => ?_, fun _ _ h => h⟩
      have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr lfv)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
          (bagAdd (v2BagOfOptPtr sh1) Rown)))) (fun q => by simp only [bagAdd]; omega) hPre6
      refine ⟨_, v2_pos_dec_extra_step hDec hlfv0 hPre6Sw fun _ H3 m7 hLe23 hPre7 => ?_,
        fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hcurNe hPre7 fun _ H4 m8 hLe34 hPre8 => ?_,
        fun _ _ h => h⟩
      by_cases hinst0 : inst = 0#64
      · rw [ite_eq_left hinst0]
        have hPre8' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64)
          (if hs1 ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
          (fun q => by rw [hinst0, ite_eq_left hhs1]) hPre8
        exact v2Obs_checkTypeTail_err hDec (by decide) (fun _ h => absurd h (by decide)) hPre8'
      · rw [ite_eq_right hinst0]
        have hLe24 := ws1_leOn_trans hLe23 hLe34
          (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr sh1) Rown))))
          (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)
        have hInstL4 : LiveExprIn H4 inst
            (bdE.instantiatePure 0 [.fvar (.num pfxNm ngIdx.toNat)] false) :=
          liveExprIn_mono_on hLe24 (heapClosed_reach H2 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hinst0, bagSingle, ↓reduceIte]
            omega)) (hInstL2 hinst0)
        have hInstR4 : HeapReach H4 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr sh1) Rown))))) inst :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hinst0, bagSingle, ↓reduceIte]
            omega)
        obtain ⟨hDomNl, hDomLc, hDomNlit, hDomFd, hInstInv⟩ :=
          ws1_curInv_step (fid := .num pfxNm ngIdx.toNat) hcurInv'
        refine v2Obs_call1_of_has hWhnfE ⟨envRaw, stRaw, lh1, ln1, te, H4, ext, ed, td, lctxN1,
          bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr sh1) Rown),
          bdE.instantiatePure 0 [.fvar (.num pfxNm ngIdx.toNat)] false,
          v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ng1 0#64 par ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F),
          hPre8, hInstL4, hInstInv.1, hInstR4, fun cur' te5 H5 ext5 td5 m9 hPost5 hNgEq5 hLeNg5 hc0
            hcNe => ?_⟩
        dsimp only
        have hPre9 := v2Obs_tcPost_to_tcPre hPre8.1 hPre8.2.1 hPre8.2.2.1 hPost5
        have hPre9Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
          (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh1) Rown)))
          (fun q => by simp only [bagAdd]; omega) hPre9
        refine ⟨_, v2_pos_dec_extra_step hDec hinst0 hPre9Sw fun _ H6 m10 hLe56 hPre10 => ?_,
          fun _ _ h => h⟩
        by_cases hcur'0 : cur' = 0#64
        · rw [ite_eq_left hcur'0]
          have hm10 := hPre10.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨te5, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm10; fperm hm10, ?_⟩
          have hPre10' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64)
            (if hs1 ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
            (fun q => by rw [hcur'0, ite_eq_left hhs1]) hPre10
          exact v2Obs_checkTypeTail_err hDec (hc0 hcur'0) (fun _ h => absurd h (hc0 hcur'0)) hPre10'
        · rw [ite_eq_right hcur'0]
          obtain ⟨_, _, hCur'L5⟩ := hcNe hcur'0
          have hLe14 := ws1_leOn_trans hLe12 hLe24
            (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))
            (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)
          have hLe15 := ws1_leOn_trans hLe14 hPost5.1.2
            (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))
            (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
          have hLe16 := ws1_leOn_trans hLe15 hLe56
            (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))
            (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
          have hLe01E : LkHeapLeOn (HeapReach H0' (rcSupp (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr sh1) Rown))))) H0' H1 :=
            hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega
          have hLhR0' : lh ≠ 1#64 → HeapReach H0' (rcSupp (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr sh1) Rown)))) lh := fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (ws1_lctx_lh_reach hPre'.2.2.2.2.2.2.2.1 hne)
          have hLhR1 : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))) lh1 := fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (ws1_lctx_lh_reach hLctx1 hne)
          have hCd1 : ws1LctxInv itTy H1 lctxN1 :=
            ws1_lctxAllCdeclNoLet_of_mkLocalFor hLe01E hPre4.2.2.2.2.2.2.2.2.1.1.1
              hPre'.2.2.2.2.2.2.2.1 hLhR0' hFrL' hCd' hDomNl hDomLc hDomNlit hDomFd hPush1
              hLfvTy1
          have hSlot1 := v2Obs_envSlotsMatch_mono
            (R := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr sh1) Rown))
            hPre'.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1.1.1 hLe01E hSlot'
          have hWf6 : LkHeapWf H6 := hPre10.2.2.2.2.2.2.2.2.1.1.1
          have hLe06R := ws1_leOn_trans hLe01E hLe16 (R3 := Rown)
            (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)
          have hLift06 : ∀ p, HeapReach H0' (rcSupp Rown) p → HeapReach H6 (rcSupp Rown) p :=
            fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H0' _) hLe06R
              (fun _ hq => TwoZoneReach.root hq) p hp
          have hni1 : (nidx + 1#64).toNat = nidx.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hng1B : ng1.toNat + k ≤ 0xFFFFFFFF := by
            rw [hng1Eq, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hShR0' : sh1 ≠ 1#64 → HeapReach H0' (rcSupp (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr sh1) Rown)))) sh1 := fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (ws1_lctx_lh_reach hSavLc' hne)
          have hSL1 : LiveLctxChainMemSafe H1 lctxNSav1 sh1 := by
            cases hSavLc' with
            | nil => exact .nil
            | cons hnin hc hent hrest =>
              exact liveLctxChainMemSafe_mono_on hLe01E (heapClosed_reach H0' _)
                (hShR0' (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
                (.cons hnin hc hent hrest)
          have hShR1 : sh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))) sh1 := fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (ws1_lctx_lh_reach hSL1 hne)
          have hPre10' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur')
            (if hs1 ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
            (fun q => by rw [ite_eq_left hhs1]) hPre10
          exact ih cur' i (nidx + 1#64) sh1 sn1 lh1 ln1 ng1 te5 hs1 par H6 ext5 td5 lctxN1
            lctxNSav1 (bdE.instantiatePure 0 [.fvar (.num pfxNm ngIdx.toNat)] false) m10
            (by omega) hiLe (by omega) hparL hng1B hcur'0
            (liveExprIn_mono_on hLe56 (heapClosed_reach H5 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcur'0, bagSingle, ↓reduceIte]
              omega)) hCur'L5)
            hInstInv
            (liveNameIn_mono_on hLe06R (heapClosed_reach H0' _) hIndNmR' hIndNm')
            (hLift06 indName hIndNmR')
            (liveLevelsIn_mono_on hLe06R (heapClosed_reach H0' _) hLvlsR' hLvls')
            (hLift06 lvls hLvlsR')
            (liveNameIn_mono_on hLe06R (heapClosed_reach H0' _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx'
              simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                ↓reduceIte]; omega)) hPfx')
            (v2Obs_envSlotsMatch_mono
              (R := bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown))
              hPre4.2.2.2.1 hWf6 hLe16 hSlot1) hMeta
            (ws1_lctxInv_mono hLe16 hLctx1 hLhR1 hCd1)
            (v2ObsLctxFreshAt_mono hLe16 hWf6 hLctx1 hLhR1 (Nat.le_refl _) hFr1)
            (v2ObsLctxNoDup_mono hLe16 hWf6 hLctx1 hLhR1 hNd1)
            (by
              have hTdNg1 : v2ObsTdNgenFresh pfxNm H1 lctxN1 td :=
                v2ObsWire_tdNgenFresh_push (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfOptPtr sh1) Rown)))
                  hPre'.2.2.2.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1.1.1 hFrL' hPush1 hLfvTy1
                  (hLe01T.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg'
              have hLe14T : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag
                  (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown))))) H1 H4 :=
                ws1_leOn_trans (ws1_leOn_trans hLe12 hLe23
                  (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega))
                  hLe34 (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
              have hTdNg4 : v2ObsTdNgenFresh pfxNm H4 lctxN1 td :=
                v2ObsWire_tdNgenFresh_mono hLctx1 hLe14T hTdNg1
              obtain ⟨nm4, hNm4, hNe4⟩ := hTdNg4.2.2
              have hNm5 : LiveNameIn H5 td5.ngPfx nm4 :=
                hNgEq5 ▸ liveNameIn_mono_on hLeNg5 (heapClosed_reach H4 _)
                  (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm4
              have hNm6 : LiveNameIn H6 td5.ngPfx nm4 :=
                liveNameIn_mono_on hLe56 (heapClosed_reach H5 _)
                  (TwoZoneReach.root (by
                    simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]
                    omega)) hNm5
              exact ⟨hTdNg'.1, v2ObsWire_lctxAllFvarPfx_mono hLe16 hLctx1 hLhR1 hTdNg1.2.1,
                nm4, hNm6, hNe4⟩)
            (fun _ => ⟨by
                cases hSL1 with
                | nil => exact .nil
                | cons hnin hc hent hrest =>
                  exact liveLctxChainMemSafe_mono_on hLe16 (heapClosed_reach H1 _)
                    (hShR1 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
                    (.cons hnin hc hent hrest),
              ws1_lctxInv_mono hLe16 hSL1 hShR1 (ws1_lctxInv_mono hLe01E hSavLc' hShR0' hSavCd'),
              fun p hp => hPush1 ▸ List.mem_cons_of_mem lh1 (hSavSub' p hp)⟩) hPre10'

private theorem ws1_loop_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv} {itTy : LkExpr}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx lvls rnm : BitVec 64}
    {isNz0 : BitVec 32} {ta : List (BitVec 64)} {ed : LkDecodeEnvData}
    {indNm pfxNm : LkName} {lps : List LkName} {Rbase : Bag} {F : Mem 64 → Prop}
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hTag : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_obj_tag" lkObjTagSpec)
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_expr_instantiate1"
      v2ExprInst1Spec)
    (hIsNz : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_level_is_never_zero"
      lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_expr_mk_const"
      v2ExprMkConstSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hPfxEq : pfxNm = lkKernelFreshName) :
    ∀ (k : Nat) (cur i nidx sh sn lh ln ngIdx : BitVec 64) (te hs : BitVec 32)
      (par : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (lctxN lctxNSav : List (BitVec 64)) (curE : LkExpr) (m : Mem 64),
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      (nparams.toNat - i.toNat) + (16 - nidx.toNat) < k →
      i.toNat ≤ nparams.toNat → nidx.toNat ≤ 16 → par.length = 16 →
      ngIdx.toNat + k ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → ws1CurInv itTy curE →
      LiveNameIn H indName indNm → HeapReach H (rcSupp Rown) indName →
      LiveLevelsIn H lvls (lps.map LkLevel.param) → HeapReach H (rcSupp Rown) lvls →
      LiveNameIn H ngPfx pfxNm →
      v2ObsEnvSlotsMatch H ed lkenv → v2ObsEnvMetaMatch ed lkenv → ws1LctxInv itTy H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTdNgenFresh pfxNm H lctxN td →
      (hs ≠ 0#32 → LiveLctxChainMemSafe H lctxNSav sh ∧ ws1LctxInv itTy H lctxNSav ∧
        (∀ p ∈ lctxNSav, p ∈ lctxN)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rrest)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) m →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (ws1Post rt pool st lkenv itTy))
        k cur i nidx sh sn hs m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hWhnfE : Γc.Has "lk_v2_ind_tc_whnf" (ws1WhnfEasyNgPfxSpec rt pool) := by
    rintro ⟨st', e', ⟨⟩⟩ m' Q' X'
      ⟨envRaw', stRaw', lh', ln', te', H', ext', ed', td', lctxN', rest', eE', F',
       hPre', he', hpi', heR', hQ'⟩
    exact v2ObsWire_whnfEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128
      hPre' he' hpi' heR' hQ'
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; omega
  | succ k ih =>
    intro cur i nidx sh sn lh ln ngIdx te hs par H ext td lctxN lctxNSav curE m Rown Rrest
      hlt hiLe hniLe hparL hngB hcurNe hcurL hcurInv hIndNm hIndNmR hLvls hLvlsR hPfx hSlot
      hMeta hCd hFrL hNdL hTdNg hSav hPre
    have hLh0 : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hIndR' : HeapReach H (rcSupp Rrest) indName := by
      dsimp only [Rrest]; split
      · exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR
      · exact hIndNmR
    have hLvR' : HeapReach H (rcSupp Rrest) lvls := by
      dsimp only [Rrest]; split
      · exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLvlsR
      · exact hLvlsR
    unfold v2IndCheckTypeLoop
    refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh0 hcurL) fun tag m1 ⟨hm1, htag⟩ => ?_
    subst hm1
    by_cases htg7 : tag = 7#32
    · rw [ite_eq_left htg7]
      obtain ⟨unE, domE, bdE, biE, rfl⟩ := htag.mp htg7
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
      dsimp only
      by_cases hUlt : i.ult nparams = true
      · rw [ite_eq_left hUlt]
        have hiLt : i.toNat < nparams.toNat := by simp [BitVec.ult] at hUlt; exact hUlt
        exact ws1_loop_param_branch hDec hGet hInst hMkLoc hWhnfE hst192 hnpLe hlt hiLt hniLe
          hparL hngB hcurNe hcurL hcurInv hIndNm hIndNmR hLvls hLvlsR hPfx hSlot hMeta hCd
          hFrL hNdL hTdNg hSav hPre ih
      · rw [ite_eq_right hUlt]
        by_cases hhs0 : hs = 0#32
        · rw [ite_eq_left hhs0]
          have hRrestEq : Rrest = Rown := by
            dsimp only [Rrest]; rw [ite_eq_right (Classical.not_not.mpr hhs0)]
          have hPre0' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rown)
            (fun q => by rw [hRrestEq]) hPre
          have hm0' := hPre0'.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0'
          rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
            show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
            show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0'
          refine ⟨lh, _, by fperm hm0', ⟨ln, _, by fperm hm0', ?_⟩⟩
          have hLhNe0 : lh ≠ 0#64 := by
            cases hPre0'.2.2.2.2.2.2.2.1 with
            | nil => decide
            | cons _ hc _ _ => exact hc.1
          have hLhLive : UnivTcWhnfDeepWpBase.LkLiveObjAtH H lh := by
            cases hPre0'.2.2.2.2.2.2.2.1 with
            | nil => exact Or.inr (Or.inl (by decide))
            | cons _ hc _ _ =>
              rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
              · exact Or.inr (Or.inr ⟨o, ho⟩)
              · cases hp
          have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
              HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rown))))) lh := by
            cases hPre0'.2.2.2.2.2.2.2.1 with
            | nil => exact Or.inr (Or.inl (by decide))
            | cons _ hc _ _ =>
              right; right; exact TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)
          refine ⟨_, v2_pos_inc_step hInc hLhNe0 hPre0' hLhLive hLhReach
            fun m2 hLe01 hPre2 => ?_, fun _ _ h => h⟩
          let H1 := H.incAtN lh 1
          have hLe01E : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown)))) H H1 :=
            hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega
          have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
              Rown))) lh := fun hne => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (ws1_lctx_lh_reach hPre0'.2.2.2.2.2.2.2.1 hne)
          have hPre2' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lh) Rown)) (fun q => by simp only [bagAdd]; omega) hPre2
          have hWf1 : LkHeapWf H1 := hPre2'.2.2.2.2.2.2.2.2.1.1.1
          have hSubR : ∀ p, HeapReach H (rcSupp Rown) p →
              HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rown))) p := fun _ =>
            heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
          exact ws1_loop_idx_afterSave hDec hGet hInst hMkLoc hWhnfE hst192 hlt hiLe hparL
            hngB hcurNe (by decide)
            (liveExprIn_mono_on hLe01 (heapClosed_reach H _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
              simp only [bagSingle, ↓reduceIte]; omega)) hcurL)
            hcurInv
            (liveNameIn_mono_on hLe01E (heapClosed_reach H _) (hSubR _ hIndNmR) hIndNm)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe01E.anti fun _ => hSubR _) (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
            (liveLevelsIn_mono_on hLe01E (heapClosed_reach H _) (hSubR _ hLvlsR) hLvls)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe01E.anti fun _ => hSubR _) (fun _ hq => TwoZoneReach.root hq) lvls hLvlsR)
            (liveNameIn_mono_on hLe01E (heapClosed_reach H _) (hSubR _ (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega))) hPfx)
            (v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rown) hPre0'.2.2.2.1 hWf1
              hLe01E hSlot) hMeta
            (ws1_lctxInv_mono hLe01E hPre0'.2.2.2.2.2.2.2.1 hLhR0 hCd)
            (v2ObsLctxFreshAt_mono hLe01E hWf1 hPre0'.2.2.2.2.2.2.2.1 hLhR0 (Nat.le_refl _) hFrL)
            (v2ObsLctxNoDup_mono hLe01E hWf1 hPre0'.2.2.2.2.2.2.2.1 hLhR0 hNdL)
            (v2ObsWire_tdNgenFresh_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur) Rown))
              hPre0'.2.2.2.2.2.2.2.1 ws1_leOn_incAtN hTdNg)
            hPre2'.2.2.2.2.2.2.2.1
            (ws1_lctxInv_mono hLe01E hPre0'.2.2.2.2.2.2.2.1 hLhR0 hCd)
            (fun _ hp => hp) hPre2' ih
        · rw [ite_eq_right hhs0]
          obtain ⟨hSL, hSC, hSS⟩ := hSav hhs0
          have hPre' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr sh) Rown))
            (fun q => by dsimp only [Rrest]; rw [ite_eq_left hhs0]) hPre
          exact ws1_loop_idx_afterSave hDec hGet hInst hMkLoc hWhnfE hst192 hlt hiLe hparL
            hngB hcurNe hhs0 hcurL hcurInv hIndNm hIndNmR hLvls hLvlsR hPfx hSlot hMeta
            hCd hFrL hNdL hTdNg hSL hSC hSS hPre' ih
    · rw [ite_eq_right htg7]
      have hCurSort : ∃ uE, LiveExprIn H cur (.sort uE) := by
        cases curE with
        | sort uE => exact ⟨uE, hcurL⟩
        | forallE _ _ _ _ => exact absurd (htag.mpr ⟨_, _, _, _, rfl⟩) htg7
        | _ => cases hcurInv.1
      have hPfxR' : HeapReach H (rcSupp Rrest) ngPfx := by
        have hPfxR0 : HeapReach H (rcSupp Rown) ngPfx := TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
          omega)
        dsimp only [Rrest]; split
        · exact heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hPfxR0
        · exact hPfxR0
      exact ws1_tail_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hInc hDec hGet hIsNz
        hMkConst (fun _ => hcurNe) (fun _ => hCurSort) hIndNm hIndR' hLvls hLvR'
        (hPfxEq ▸ hPfx) hPfxR' hSlot hMeta hCd (hPfxEq ▸ hTdNg) hSav hPre

private theorem ws1_wire_after_tcCheck
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm : BitVec 64}
    {isNz0 te3 : BitVec 32} {params0 ta : List (BitVec 64)}
    {H0 H2 H3 H4 : LkHeapMap} {ext0 ext3 : AllocMap}
    {ed0 : LkDecodeEnvData} {td3 : LkDecodeTcStateData}
    {pfxNm : LkName} {lps : List LkName} {lkIt : LkInductiveType}
    {rest : Bag} {Fct : Mem 64 → Prop} {m9 : Mem 64}
    (hLpsToL : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hTag : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_obj_tag" lkObjTagSpec)
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hIsNz : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_mk_const" v2ExprMkConstSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hparL : params0.length = 16) (hngLe : ngIdx0.toNat + 5000032 ≤ 4294967295)
    (hPiSort0 : v2ObsIsPiSort lkIt.type = true) (hItNoLet : v2ObsExprNoLet lkIt.type = true)
    (hItLc : lkIt.type.structLooseBVarRange = 0) (hItNoLit : v2ObsExprNoLit lkIt.type = true)
    (hPfxEqKf : pfxNm = lkKernelFreshName)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc3 : sfSafeTcInv (H3, ext3) stRaw envRaw td3)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp rest) indName)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hSlot0 : v2ObsEnvSlotsMatch H0 ed0 lkenv) (hMeta0 : v2ObsEnvMetaMatch ed0 lkenv)
    (hOrig2 : LiveExprIn H2 origTy lkIt.type)
    (hOrigR2 : HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) origTy)
    (hLps2 : LiveLpsIn H2 lparams lps)
    (hLpsR2 : HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lparams)
    (hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H2)
    (hLe24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H2 H4)
    (hLe34 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td3.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H3 H4)
    (hTdNg3 : ∀ tdPfxNm, LiveNameIn H3 td3.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hPre9 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te3 H4 ext3 ed0 td3 []
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)) m9) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2Rd64 (st + 40#64) (fun lp0 m =>
      v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64 (rt, lp0, ()) (fun lvls m =>
        if lvls = 0#64 then ws1Post rt pool st lkenv lkIt.type (15#32, ()) m
        else v2Wr64 (st + 96#64) lvls (v2Rd64 (st + 72#64) (fun cur m =>
          v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, cur, ()) (fun cur0 m =>
            if cur0 = 0#64 then
              v2Rd32 (st + 164#64) (fun te m => ws1Post rt pool st lkenv lkIt.type (te, ()) m) m
            else ∃ k, v2IndCheckTypeLoop Γc st rt
              (v2IndCheckTypeTail Γc st rt (ws1Post rt pool st lkenv lkIt.type))
              k cur0 0#64 0#64 0#64 0#64 0#32 m) m)) m) m) m9 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rkeep0 := bagAdd (v2BagOfOptPtr ngPfx) rest
  have hm9 := hPre9.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm9; fperm hm9, ?_⟩
  have hLps4 : LiveLpsIn H4 lparams lps :=
    liveLpsIn_mono_on hLe24 (heapClosed_reach H2 _) hLpsR2 hLps2
  have hLpsR4 : HeapReach H4 (rcSupp (bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) Rkeep0))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe24 (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR2)
  refine v2Obs_call1_of_has hLpsToL ⟨H4, ext3, bagAdd td3.bag (bagAdd ed0.bag
    (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))), lps,
    v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 te3 H4 ext3 ed0 td3
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)),
    hPre9.2.2.2.2.2.2.2.2.1, hPre9.2.2.2.2.2.2.2.2.2.2.1, hLps4, hLpsR4, hm9,
    fun lvls H5 m10 hLe45 hInv5 hLvlsL5 hm10 => ?_⟩
  dsimp only
  by_cases hlvls0 : lvls = 0#64
  · rw [ite_eq_left hlvls0]; intro h; exact absurd h (by decide)
  · rw [ite_eq_right hlvls0]
    rw [ite_eq_right hlvls0] at hInv5
    have hInv5' : v2HeapInv H5 (bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))))) := by
      have hEq : rcAdd1 (bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))) lvls =
          bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hlvls0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv5
    have hPre10 := v2_ct_tcPre_of_heapStep hPre9 hLe45 hInv5' hm10
    refine ⟨0#64, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm10; fperm hm10,
      fun m11 hm11 => ?_⟩
    have hm11M : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext3 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 te3 H5 ext3 ed0 td3
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 0#64 Fct))) m11 := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H4) (HB := H5))
        (by fperm hm11 : (td3.mem (H4, ext3) stRaw rt pool envRaw ⋆ _) m11)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H4) (HB := H5))
        (by fperm h1 : (ed0.mem (H4, ext3) envRaw ⋆ _) m11)
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm h2
    have hPre11 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te3 H5 ext3 ed0 td3 []
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 0#64 Fct)) m11 := by
      have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, _, _⟩ := hPre10
      have hSp11 := ws1_ct_extSplit_upd hSp (lvls2 := lvls) (hParLen := rfl)
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp11,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool) hSp11 q c hq
          mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm11M⟩
    have hm11' := hPre11.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨origTy, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm11'; fperm hm11',
      ?_⟩
    have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) Rkeep0))))) H2 H5 :=
      LkHeapLeOn.trans hLe24 (hLe45.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe24 (fun _ hq => TwoZoneReach.root hq)
          p hp))
    have hOrig5 : LiveExprIn H5 origTy lkIt.type :=
      liveExprIn_mono_on hLe25 (heapClosed_reach H2 _) hOrigR2 hOrig2
    have hOrigR5 : HeapReach H5 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))))) origTy :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe25 (fun _ hq => TwoZoneReach.root hq)
          origTy hOrigR2)
    refine ⟨_, v2ObsWire_whnfEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre11
      hOrig5 hPiSort0 hOrigR5
      (fun cur0 te6 H6 ext6 td6 m12 hPost6 hNgEq6 hLeNg6 hCur0 hCurNe => ?_),
      fun _ _ h => h⟩
    dsimp only
    have hPre12 := v2Obs_tcPost_to_tcPre hPre11.1 hPre11.2.1 hPre11.2.2.1 hPost6
    by_cases hcur0 : cur0 = 0#64
    · rw [ite_eq_left hcur0]
      have hm12 := hPre12.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨te6, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm12; fperm hm12,
        fun h => absurd h (hCur0 hcur0)⟩
    · rw [ite_eq_right hcur0]
      obtain ⟨_, _, hCur0L6⟩ := hCurNe hcur0
      have hTdNg6 : v2ObsTdNgenFresh pfxNm H6 [] td6 := by
        obtain ⟨nm3, _, hNm3⟩ := hTc3.2.2.1
        have hNm4 : LiveNameIn H4 td3.ngPfx nm3 :=
          liveNameIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hNm3
        have hNm5 : LiveNameIn H5 td3.ngPfx nm3 :=
          liveNameIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hNm4
        have hNm6 : LiveNameIn H6 td6.ngPfx nm3 :=
          hNgEq6 ▸ liveNameIn_mono_on hLeNg6 (heapClosed_reach H5 _)
            (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm5
        exact ⟨hPfxEqKf ▸ v2ObsWire_lkKernelFreshName_ne_num, v2ObsWire_lctxAllFvarPfx_nil, nm3,
          hNm6, hPfxEqKf ▸ hTdNg3 nm3 hNm3⟩
      have hLe05 := ws1_leOn_trans hLe02 hLe25
        (R3 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64) Rkeep0))
        (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
      have hLe06 := ws1_leOn_trans hLe05 hPost6.1.2
        (R3 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64) Rkeep0))
        (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
      let Rown0 := bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      have hPre12' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur0)
        (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr 0#64) Rown0 else Rown0))
        (fun q => by
          rw [ite_eq_right (by decide)]; dsimp only [Rown0, Rkeep0]
          simp only [show (0#64 : BitVec 64).toNat = 0 from rfl,
            v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre12
      have hLift06 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach H6 (rcSupp Rown0) p :=
        fun p hp => heapReach_mono_roots (fun q hq => by
            dsimp only [Rown0, Rkeep0] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
            (hLe06.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp)
      have hSub06 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
          HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64) Rkeep0))) p :=
        fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
      refine ⟨33, ws1_loop_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hInc hDec hTag hGet
        hInst hIsNz hMkConst hst192 hnpLe hPfxEqKf 33 cur0 0#64 0#64 0#64 0#64 1#64 0#64 ngIdx0 te6
        0#32 params0 H6 ext6 td6 [] [] lkIt.type m12 (by simp; omega) (by simp) (by simp) hparL
        (by omega) hcur0 hCur0L6 ⟨hPiSort0, hItNoLet, hItLc, hItNoLit, fun _ h => h⟩
        (liveNameIn_mono_on hLe06 (heapClosed_reach H0 _) (hSub06 _
          (heapReach_mono_roots (fun q hq => by
            simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0)) hIndNm0)
        (hLift06 indName (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0))
        (liveLevelsIn_mono_on hPost6.1.2 (heapClosed_reach H5 _)
          (TwoZoneReach.root (by
            simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hlvls0]
            simp only [bagSingle, ↓reduceIte]; omega)) (hLvlsL5 hlvls0))
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hlvls0]
          simp only [bagSingle, ↓reduceIte]; omega))
        (liveNameIn_mono_on hLe06 (heapClosed_reach H0 _) (hSub06 _
          (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx0
            simp only [Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
            simp only [bagSingle, ↓reduceIte]; omega))) hPfx0)
        (v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr 1#64) Rkeep0) hEnv0
          hPre12'.2.2.2.2.2.2.2.2.1.1.1 hLe06 hSlot0) hMeta0
        ⟨(fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) hTdNg6
        (fun h => absurd rfl h) hPre12'⟩

public section

/-- **Strengthened Stage-1 Walk (`v2ObsWire_stage1_check_type`):**
lifts `V2IndObsWireSt0` → `v2Stage1CheckOkCastB ∧ V2IndObsWireSt1` on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2ObsWire_stage1_check_type
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hLvlsB : ∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hChkNg : ∀ {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {origTyE : LkExpr} {lps : List LkName}
        {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      LiveExprIn H origTy origTyE →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy →
      LiveLpsIn H lparams lps →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams →
      (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_check" [i64, i64, i64] [i64]
        (st, origTy, lparams, ()) m
        (fun r m' => r.1 ≠ 0#64 → ∀ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' ed td'
            lctxN rest F m' →
          ∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName)
        (fun _ _ _ _ => False))
    (hSt0 : V2IndObsWireSt0 env lkenv rt pool st lps lkIt m0)
    (hQ0 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl,
          v2Stage1CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl okInd ∧
          V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1))
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMain := v2Obs_stage1_check_type_castB hCal hLvlsB hSt0.1 hQ0
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hCal.1 hCal.2.1
  have hWire : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (ws1Post rt pool st lkenv lkIt.type) (fun _ _ _ _ => False) := by
    apply hCal.2.2.2.1
    obtain ⟨_, hPiSort0, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
      ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0, params0,
      ta, seen0, added0, idx0, min0, H0, ext0, ed0, td0, pfxNm, rest, F, h0⟩ := hSt0.1
    rcases h0 with ⟨hst192, _, _, hnpLe, _, _, hparL, _, _, _, _, _, hngLe,
      hLps0, hLpsR0, _, _, hIndNm0, hIndNmR0, _, hOrig0, hOrigR0, _, _, hPfx0, hPre0, hAl0, _⟩
    have hm0 := hPre0.2.2.2.2.2.2.2.2.2.2.2
    have hLh0 : LkLiveHeapInv rt H0 m0 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hPre0.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have ⟨hSlot0, hMeta0⟩ := hSt0.2.2.1 envRaw H0 ext0 ed0 _ _
        (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0)
        hLh0 hPre0.2.2.2.1 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    have ⟨hPfxKf0, hTdNg0⟩ := hSt0.2.2.2 envRaw stRaw ngPfx H0 ext0 td0 _ _
        (by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem v2IndPosExtraMem sfNameGenMem at hm0
            fperm hm0)
        hLh0 hPre0.2.2.2.2.1 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    have hPfxEqKf : pfxNm = lkKernelFreshName := hPfxKf0 pfxNm hPfx0
    obtain ⟨_, _, _, _, _, hEnvC, hMkRec, _, hChkS, hHasLB, hNoMf, _, hTcChkS, _, _,
      _, _, hLpsToL, hTag, hGet, _, hInst, hInc, hDec, hIsNz, hMkConst, _⟩ := hCal
    let Fct := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
      cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
      cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
      cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
      cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
      v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    let Rkeep0 := bagAdd (v2BagOfOptPtr ngPfx) rest
    unfold v2IndCheckTypeSpec; dsimp only
    refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
      ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
      ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
      ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0,
        ?_⟩⟩⟩⟩
    -- Step 1: `lk_env_contains(pool, envRaw, indName)` (read-only!)
    have hUpInd0 : Env.ProofsUpstreamBase.UpNameAt m0 indName lkIt.name :=
      v2Obs_upNameAt_of_twoZone hPre0.2.2.2.2.2.2.2.2.1 (by fperm hm0) hIndNm0
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR0)
    have hEc0 : v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool, envRaw, indName, ())
        (fun _ m1 => m1 = m0) m0 :=
      v2Call1_mono (v2Obs_call1_of_has
        (k := fun c0 m1 => m1 = m0 ∧ (c0 = 0#32 → lkenv.find? lkIt.name = none)) hEnvC
        (v2Obs_env_contains_aligned hPre0.2.2.2.1 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
          hUpInd0 hAl0)) fun _ _ h => h.1
    refine v2Call1_mono hEc0 fun c0 m1 hm1 => ?_; subst hm1
    by_cases hc0 : c0 ≠ 0#32
    · rw [ite_eq_left hc0]; intro h; exact absurd h (by decide)
    · rw [ite_eq_right hc0]
      refine ⟨indName, _, by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
      -- Step 2: `lk_mk_rec_name(rt, indName)`
      refine v2Obs_call1_of_has hMkRec ⟨H0, ext0, bagAdd td0.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr 1#64) Rkeep0)), lkIt.name,
        v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 ed0 td0
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64 Fct)),
        hPre0.2.2.2.2.2.2.2.2.1, hPre0.2.2.2.2.2.2.2.2.2.2.1, hIndNm0,
        heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR0, hm0, fun rnm H1 m2 hLe01 hInv1 hrnmL hm2 => ?_⟩
      dsimp only
      by_cases hrnm0 : rnm = 0#64
      · rw [ite_eq_left hrnm0]; intro h; exact absurd h (by decide)
      · rw [ite_eq_right hrnm0]
        rw [ite_eq_right hrnm0] at hInv1
        obtain ⟨rnmV, hRnmL1⟩ := hrnmL hrnm0
        have hInv1' : v2HeapInv H1 (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))) := by
          have hEq : rcAdd1 (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64) Rkeep0)))
              rnm = bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                (bagAdd (v2BagOfOptPtr rnm) Rkeep0))) := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0]
            simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv1
        have hPre2 := v2_ct_tcPre_of_heapStep hPre0 hLe01 hInv1' hm2
        refine ⟨0#64, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2; fperm hm2,
          fun m3 hm3 => ?_⟩
        have hm3M : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H1 ext0 ed0 td0
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct))) m3 := by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H0) (HB := H1))
            (by fperm hm3 : (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m3)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H0) (HB := H1))
            (by fperm h1 : (ed0.mem (H0, ext0) envRaw ⋆ _) m3)
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm h2
        have hPre3 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H1 ext0 ed0 td0 []
            (bagAdd (v2BagOfOptPtr rnm) Rkeep0)
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
              (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)) m3 := by
          have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp, _, _⟩ := hPre2
          have hSp3 := ws1_ct_extSplit_upd hSp (rnm2 := rnm) (hParLen := rfl)
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hSp3,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSp3 q c
              hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm3M⟩
        have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨pool, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3'; fperm hm3',
          ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3'; fperm hm3', ?_⟩⟩
        -- Step 3: `lk_env_contains(pool, envRaw, rnm)` (read-only!)
        have hInv0S : v2HeapInv H0 (bagAdd ed0.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
            Rkeep0))) := by
          have hEq : bagAdd ed0.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64) Rkeep0)) =
              bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64) Rkeep0)) := by
            funext q; simp only [bagAdd]; omega
          exact hEq ▸ hPre0.2.2.2.2.2.2.2.2.1
        have hInv3S : v2HeapInv H1 (bagAdd ed0.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))) := by
          have hEq : bagAdd ed0.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr rnm) Rkeep0))) =
              bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                (bagAdd (v2BagOfOptPtr rnm) Rkeep0))) := by
            funext q; simp only [bagAdd]; omega
          exact hEq ▸ hPre3.2.2.2.2.2.2.2.2.1
        have hAl3 : V2IndObsEnvTableAligned m3 ed0 lkenv :=
          v2Obs_envTableAligned_of_leOn hPre0.2.2.2.1
            (hLe01.anti fun _ hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            hInv0S hInv3S (by unfold v2IndTcSliceMem at hm0; fperm hm0)
            (by unfold v2IndTcSliceMem at hm3'; fperm hm3') hAl0
        have hUpRnm3 : Env.ProofsUpstreamBase.UpNameAt m3 rnm rnmV :=
          v2Obs_upNameAt_of_twoZone hPre3.2.2.2.2.2.2.2.2.1 (by fperm hm3') hRnmL1
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0]
              simp only [bagSingle, ↓reduceIte]; omega))
        have hEc1 : v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool, envRaw, rnm, ())
            (fun _ m4 => m4 = m3) m3 :=
          v2Call1_mono (v2Obs_call1_of_has
            (k := fun c1 m4 => m4 = m3 ∧ (c1 = 0#32 → lkenv.find? rnmV = none)) hEnvC
            (v2Obs_env_contains_aligned hPre3.2.2.2.1
              (by unfold v2IndTcSliceMem at hm3'; fperm hm3') hUpRnm3 hAl3)) fun _ _ h => h.1
        refine v2Call1_mono hEc1 fun c1 m4 hm4 => ?_; subst hm4
        by_cases hc1 : c1 ≠ 0#32
        · rw [ite_eq_left hc1]; intro h; exact absurd h (by decide)
        · rw [ite_eq_right hc1]
          have hSubK0 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
              HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                Rkeep0)))) p := fun _ =>
            heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
          have hOrig1 : LiveExprIn H1 origTy lkIt.type :=
            liveExprIn_mono_on hLe01 (heapClosed_reach H0 _) (hSubK0 _ hOrigR0) hOrig0
          have hOrigR1 : HeapReach H1 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
              (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))))) origTy :=
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01
                (fun _ hq => TwoZoneReach.root hq) origTy (hSubK0 _ hOrigR0))
          refine ⟨origTy, _, by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm3'
              fperm hm3', ?_⟩
          -- Step 4: `lk_expr_check_structural`, `has_loose_bvars`, `check_no_mvar_fvar`
          refine v2Obs_call1_of_has hChkS ⟨H1, ext0, bagAdd td0.bag (bagAdd ed0.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))), lkIt.type,
            v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H1 ext0 ed0 td0
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)),
            hPre3.2.2.2.2.2.2.2.2.1, hOrig1, hOrigR1, hPre3.2.2.2.2.2.2.2.2.2.2.1, hm3',
            fun sr m5 hm5 => ?_⟩
          dsimp only
          by_cases hsr : sr ≠ 0#32
          · rw [ite_eq_left hsr]; intro h; split at h <;> exact absurd h (by decide)
          · rw [ite_eq_right hsr]
            let H2 := H1
            have hLe12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))))) H1 H2 :=
              LkHeapLeOn.refl _ H1
            have hInv2 := hPre3.2.2.2.2.2.2.2.2.1
            have hPre5 := v2_ct_tcPre_of_heapStep hPre3 hLe12 hInv2 hm5
            have hLh5 : LkLiveHeapInv rt H2 m5 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv2.1.2.2.2.2.2.1
            have hOrig2 : LiveExprIn H2 origTy lkIt.type :=
              liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) hOrigR1 hOrig1
            refine ⟨origTy, _, by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                fperm hm5, ?_⟩
            obtain ⟨hdrO, RO, hmO⟩ := v2_liveExpr_objDataAt hLh5 hOrig2
            have hLbRo : v2Call1 Γc "lk_expr_has_loose_bvars" [i64] i32 (origTy, ())
                (fun lb m6 => m6 = m5 ∧ (lb = 0#32 → lkDataLooseBVarRange lkIt.type.data = 0)) m5 :=
              v2Obs_call1_of_has hHasLB ⟨hdrO, lkIt.type.data, RO, hmO, rfl, fun h0 => by
                by_cases hz : lkDataLooseBVarRange lkIt.type.data = 0
                · exact hz
                · rw [ite_eq_left hz] at h0; exact absurd h0 (by decide)⟩
            refine v2Call1_mono hLbRo fun lb m6 ⟨hm6, hLb0⟩ => ?_; cases hm6
            by_cases hlb : lb ≠ 0#32
            · rw [ite_eq_left hlb]; intro h; exact absurd h (by decide)
            · rw [ite_eq_right hlb]
              have hItLc : lkIt.type.structLooseBVarRange = 0 :=
                lkExprLC_of_live_data_zero hOrig2 (hLb0 (Classical.not_not.mp hlb))
              refine ⟨origTy, _, by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                  fperm hm5, ?_⟩
              have hNoMfRo : v2Call1 Γc "lk_v2_ind_check_no_mvar_fvar" [i64] i32 (origTy, ())
                  (fun _ m7 => m7 = m5) m5 :=
                v2Call1_mono (v2Obs_call1_of_has hNoMf ⟨rt, H2, lkIt.type, hLh5, hOrig2,
                  fun _ _ => rfl⟩) fun _ _ h => h
              refine v2Call1_mono hNoMfRo fun nf m7 hm7 => ?_; cases hm7
              by_cases hnf : nf ≠ 0#32
              · rw [ite_eq_left hnf]; intro h; exact absurd h hnf
              · rw [ite_eq_right hnf]
                refine ⟨origTy, _, by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                    fperm hm5,
                  ⟨lparams, _, by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                    fperm hm5, ?_⟩⟩
                -- Step 5: `lk_v2_ind_tc_check(st, origTy, lparams)`
                have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag
                    (bagAdd (v2BagOfOptPtr 1#64) Rkeep0)))) H0 H2 :=
                  LkHeapLeOn.trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (hLe12.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                        (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (fun _ hq => TwoZoneReach.root hq) p hp))
                have hLift02 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p →
                    HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr rnm) Rkeep0)) p := fun p hp =>
                  heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                      (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (fun _ hq => TwoZoneReach.root hq) p hp)
                have hLps2 : LiveLpsIn H2 lparams lps :=
                  liveLpsIn_mono_on hLe02 (heapClosed_reach H0 _)
                    (heapReach_mono_roots (fun q hq => by
                      dsimp only [Rkeep0] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      hLpsR0) hLps0
                have hOrigR2 : HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                    (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))) origTy :=
                  heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (hLift02 origTy hOrigR0)
                have hLpsR2 : HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                    (bagAdd (v2BagOfOptPtr rnm) Rkeep0)))) lparams :=
                  heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (hLift02 lparams hLpsR0)
                have hTdNg2 : ∀ tdPfxNm, LiveNameIn H2 td0.ngPfx tdPfxNm →
                    tdPfxNm ≠ lkKernelFreshName := by
                  intro tdPfxNm hNm2
                  obtain ⟨nm0, _, hNm0⟩ := hPre0.2.2.2.2.1.2.2.1
                  have hNm0_2 : LiveNameIn H2 td0.ngPfx nm0 :=
                    liveNameIn_mono_on (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
                      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
                      (heapClosed_reach H0 _)
                      (TwoZoneReach.root (by simp only [bagSingle, ↓reduceIte]; omega)) hNm0
                  exact (liveNameIn_func hInv2.1.1 hNm2 hNm0_2) ▸ hTdNg0 nm0 hNm0
                have hChk1 : v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64
                    (st, origTy, lparams, ())
                    (fun chk m8 => ∃ te3 H3 ext3 td3,
                      v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk te3 H2 H3 ext0 ext3 ed0 td3
                        [] (bagAdd (v2BagOfOptPtr rnm) Rkeep0)
                        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                          (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)) m8 ∧
                      (chk = 0#64 → te3 ≠ 0#32)) m5 :=
                  v2Obs_call1_of_has hTcChkS ⟨envRaw, stRaw, 1#64, 0#64, tmpErr0, H2,
                    ext0, ed0, td0, [], bagAdd (v2BagOfOptPtr rnm) Rkeep0, lkIt.type, lps,
                    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                      (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct),
                    hPre5, hOrig2, hOrigR2, hLps2, hLpsR2,
                    fun chk te3 H3 ext3 td3 m8 hPost3 hChk0 _ =>
                      ⟨te3, H3, ext3, td3, hPost3, hChk0⟩⟩
                have hChk2 : v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64
                    (st, origTy, lparams, ())
                    (fun chk m8 => chk ≠ 0#64 → ∀ te3 H3 ext3 td3,
                      v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk te3 H2 H3 ext0 ext3 ed0 td3
                        [] (bagAdd (v2BagOfOptPtr rnm) Rkeep0)
                        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                          (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)) m8 →
                      ∀ tdPfxNm, LiveNameIn H3 td3.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
                    m5 :=
                  ⟨_, @hChkNg st envRaw stRaw 1#64 0#64 origTy lparams tmpErr0 H2 ext0 ed0 td0 []
                    (bagAdd (v2BagOfOptPtr rnm) Rkeep0) lkIt.type lps
                    (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                      (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 Fct)) m5
                    hPre5 hOrig2 hOrigR2 hLps2 hLpsR2 hTdNg2, fun _ _ h => h⟩
                refine v2Call1_mono (v2Obs_call1_conj hConj hChk1 hChk2)
                  fun chk m8 ⟨⟨te3, H3, ext3, td3, hPost3, hChk0⟩, hNg3Of⟩ => ?_
                have hPre8 := v2Obs_tcPost_to_tcPre hPre5.1 hPre5.2.1 hPre5.2.2.1 hPost3
                by_cases hchk0 : chk = 0#64
                · rw [ite_eq_left hchk0]
                  have hm8 := hPre8.2.2.2.2.2.2.2.2.2.2.2
                  exact ⟨te3, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm8; fperm hm8,
                    fun h => absurd h (hChk0 hchk0)⟩
                · rw [ite_eq_right hchk0]
                  have hTdNg3 : ∀ tdPfxNm, LiveNameIn H3 td3.ngPfx tdPfxNm →
                      tdPfxNm ≠ lkKernelFreshName := hNg3Of hchk0 te3 H3 ext3 td3 hPost3
                  refine ⟨_, v2_pos_dec_extra_step hDec hchk0 hPre8 fun _ H4 m9 hLe34 hPre9 => ?_,
                    fun _ _ h => h⟩
                  have hLe24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag
                      (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm) Rkeep0))))) H2 H4 :=
                    LkHeapLeOn.trans hPost3.1.2 (hLe34.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hPost3.1.2
                        (fun _ hq => TwoZoneReach.root hq) p hp))
                  exact ws1_wire_after_tcCheck deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
                    hLpsToL hTag hGet hInst hInc hDec hIsNz hMkConst hst192 hnpLe hparL hngLe
                    hPiSort0 hSt0.2.1.2.2.1 hItLc hSt0.2.1.2.2.2.1 hPfxEqKf hPre0.2.2.2.1
                    hPost3.2.2.1 hIndNm0 hIndNmR0 hPfx0 hSlot0 hMeta0 hOrig2 hOrigR2 hLps2 hLpsR2
                    hLe02 hLe24 hLe34 hTdNg3 hPre9
  exact hCal.1 _ _ _ _ _ _ _ _
    (fun r m1 ⟨⟨hq, hS1⟩, hW⟩ => ⟨hq, fun h0 => by
      obtain ⟨ps, idxs, rl, h1Ok, hSt1⟩ := hS1 h0
      exact ⟨ps, idxs, rl, h1Ok, hSt1, hSt0.2.1, (hW h0).1, (hW h0).2⟩⟩)
    (hConj hMain hWire)

end

#assert_std3 v2ObsWire_stage1_check_type

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage1
