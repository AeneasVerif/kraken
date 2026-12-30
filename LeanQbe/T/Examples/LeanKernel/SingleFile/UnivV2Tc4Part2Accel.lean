/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 14: Live Kissat Mode-V `lk_tc_accel_dispatch` on
`v2TcSemInvB` (`SingleFile/UnivV2Tc4Part2Accel`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2SemB_accelDispatch_live_miss_ok`**: fires the real live Kissat Mode-V callback
   `lk_sf_v2_accel_cb` (`hooks = blk + 400#64 ≠ 0#64`) through `lk_tc_accel_dispatch` directly on
   `v2TcSemInvB` (`0` cache loss, `H' = H`, `cs' = cs`, `v2TcSemCachesValidB` &
   `v2LiveVLCtxMatchesStore` preserved verbatim!).
2. **`v2SemB_accelDispatch_semAt_ok`**: lifts `v2SemB_accelDispatch_live_miss_ok` directly into
   `semAt Γ1b k` (for `v2Sem_unfoldDef_semAt_ok`'s `hAcc` hook!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Accel

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.LocalCtxProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkCps)
open TypeChecker.EngineWpFullRec (lkTcFullRecExterns)
open Accel.Hook.Spec
open Spec Spec.Model
open Kernel Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain NativeBinMulti NativeBinWpCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData)
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (lkHeapStrictSub_le msTcFixedMem)
open UnivMpzBoundLeReach (liveExprIn_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeBridge
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓ2Plain sfCanonΓ1bPlain sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Accel leaked arch imports: {arch.toList}"

private theorem ac_disj_not_in {a b : Mem 64} (hd : a.inter b = ∅) {q : BitVec 64}
    (ha : q ∈ a) (hb : q ∈ b) : False := by
  have h := congrArg (·[q]?) hd
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty,
    hb, ↓reduceIte] at h
  rw [ExtHashMap.getElem?_eq_some_getElem ha] at h; cases h

private theorem ac_union_assoc (a b c : Mem 64) : (a.union b).union c = a.union (b.union c) := by
  apply ExtHashMap.ext_getElem?; intro q
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases a[q]? <;> cases b[q]? <;> cases c[q]? <;> rfl

private theorem ac_union_disj {a b c : Mem 64} (hab : a.inter b = ∅) (hac : a.inter c = ∅) :
    a.inter (b.union c) = ∅ := by
  apply ExtHashMap.ext_getElem?; intro q
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
  by_cases hbc : q ∈ b.union c
  · rw [ite_eq_left hbc]; refine ExtHashMap.getElem?_eq_none fun ha => ?_
    rcases ExtHashMap.mem_union_iff.mp hbc with hb | hc
    · exact ac_disj_not_in hab ha hb
    · exact ac_disj_not_in hac ha hc
  · rw [ite_eq_right hbc]

private theorem ac_mExt_repack {m' mHk' mRest mHkTail mU mRS mRestCore : Mem 64}
    (hu' : mHk'.union mRest = m') (hd' : mHk'.inter mRest = ∅)
    (huT : mHkTail.union mU = mRest) (hdT : mHkTail.inter mU = ∅)
    (huU : mRS.union mRestCore = mU) (hdU : mRS.inter mRestCore = ∅) :
    mHk'.inter mHkTail = ∅ ∧
    (mHk'.union mHkTail).inter mRS = ∅ ∧
    ((mHk'.union mHkTail).union mRS).inter mRestCore = ∅ ∧
    ((mHk'.union mHkTail).union mRS).union mRestCore = m' := by
  have hd1' : mHk'.inter mHkTail = ∅ := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hq : q ∈ mHkTail
    · rw [ite_eq_left hq]; refine ExtHashMap.getElem?_eq_none fun h1 =>
        ac_disj_not_in hd' h1 (by rw [← huT]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
    · rw [ite_eq_right hq]
  have hd2' : (mHk'.union mHkTail).inter mRS = ∅ := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hq : q ∈ mRS
    · rw [ite_eq_left hq]; refine ExtHashMap.getElem?_eq_none fun h1 => by
        rcases ExtHashMap.mem_union_iff.mp h1 with ha | hb
        · exact ac_disj_not_in hd' ha (by
            rw [← huT, ← huU]
            exact ExtHashMap.mem_union_iff.mpr (Or.inr (ExtHashMap.mem_union_iff.mpr (Or.inl hq))))
        · exact ac_disj_not_in hdT hb
            (by rw [← huU]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
    · rw [ite_eq_right hq]
  have hdEM : ((mHk'.union mHkTail).union mRS).inter mRestCore = ∅ := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hq : q ∈ mRestCore
    · rw [ite_eq_left hq]; refine ExtHashMap.getElem?_eq_none fun h1 => by
        rcases ExtHashMap.mem_union_iff.mp h1 with h1a | h1b
        · rcases ExtHashMap.mem_union_iff.mp h1a with ha | hb
          · exact ac_disj_not_in hd' ha (by
              rw [← huT, ← huU]
              exact ExtHashMap.mem_union_iff.mpr
                (Or.inr (ExtHashMap.mem_union_iff.mpr (Or.inr hq))))
          · exact ac_disj_not_in hdT hb
              (by rw [← huU]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hq))
        · exact ac_disj_not_in hdU h1b hq
    · rw [ite_eq_right hq]
  exact ⟨hd1', hd2', hdEM, by rw [ac_union_assoc, ac_union_assoc, huU, huT, hu']⟩

private theorem ac_hk_dom {blk pCb0 : BitVec 64} {inH1 inH2 : BitVec 32}
    {hi1 mi1 rj1 hi2 mi2 rj2 : BitVec 64} {mHk1 mHk2 : Mem 64}
    (h1 : lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) inH1 1#32 hi1 mi1 rj1 mHk1)
    (h2 : lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) inH2 1#32 hi2 mi2 rj2 mHk2) :
    ∀ k, k ∈ mHk1 ↔ k ∈ mHk2 := by
  intro k
  have hc64 : ∀ {a v1 v2 : BitVec 64} {ma mb : Mem 64},
      cell64 a v1 ma → cell64 a v2 mb → ∀ q, q ∈ ma ↔ q ∈ mb := by
    intro a v1 v2 ma mb ha hb q
    have ha' : ma = (Int.toBytes 8 v1.toInt).At a := ha.symm
    have hb' : mb = (Int.toBytes 8 v2.toInt).At a := hb.symm
    rw [ha', hb', mem_At_iff, mem_At_iff, Int.toBytes_length, Int.toBytes_length]
  have hc32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {ma mb : Mem 64},
      cell (t := i32) a v1 ma → cell (t := i32) a v2 mb → ∀ q, q ∈ ma ↔ q ∈ mb := by
    intro a v1 v2 ma mb ha hb q
    have ha' : ma = (Int.toBytes 4 v1.toInt).At a := ha.symm
    have hb' : mb = (Int.toBytes 4 v2.toInt).At a := hb.symm
    rw [ha', hb', mem_At_iff, mem_At_iff, Int.toBytes_length, Int.toBytes_length]
  unfold lkAccelHooksMem at h1 h2
  obtain ⟨a1, b7, rfl, _, ha1, hb7⟩ := sep_iff.mp h1
  obtain ⟨a2, b6, rfl, _, ha2, hb6⟩ := sep_iff.mp ha1
  obtain ⟨a3, b5, rfl, _, ha3, hb5⟩ := sep_iff.mp ha2
  obtain ⟨a4, b4, rfl, _, ha4, hb4⟩ := sep_iff.mp ha3
  obtain ⟨a5, b3, rfl, _, ha5, hb3⟩ := sep_iff.mp ha4
  obtain ⟨b1, b2, rfl, _, hb1, hb2⟩ := sep_iff.mp ha5
  obtain ⟨c1, d7, rfl, _, hc1, hd7⟩ := sep_iff.mp h2
  obtain ⟨c2, d6, rfl, _, hc2, hd6⟩ := sep_iff.mp hc1
  obtain ⟨c3, d5, rfl, _, hc3, hd5⟩ := sep_iff.mp hc2
  obtain ⟨c4, d4, rfl, _, hc4, hd4⟩ := sep_iff.mp hc3
  obtain ⟨c5, d3, rfl, _, hc5, hd3⟩ := sep_iff.mp hc4
  obtain ⟨d1, d2, rfl, _, hd1, hd2⟩ := sep_iff.mp hc5
  simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
    hc64 hb1 hd1 k, hc64 hb2 hd2 k, hc32 hb3 hd3 k, hc32 hb4 hd4 k,
    hc64 hb5 hd5 k, hc64 hb6 hd6 k, hc64 hb7 hd7 k]

private theorem ac_eqExt_split {mExt mHk0 mHkTail mRS : Mem 64}
    (hmExtEq : mExt = (mHk0.union mHkTail).union mRS)
    (hdHk : mHk0.inter mHkTail = ∅)
    (hdHR : (mHk0.union mHkTail).inter mRS = ∅) :
    Eq mExt = (Eq mHk0 ⋆ (Eq mHkTail ⋆ Eq mRS)) := by
  funext mx; apply propext; constructor
  · intro h; cases h; rw [hmExtEq]
    exact sep_iff.mpr ⟨mHk0, mHkTail.union mRS, (ac_union_assoc _ _ _).symm,
      ac_union_disj hdHk (by
        apply ExtHashMap.ext_getElem?; intro k
        simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
        by_cases hk : k ∈ mRS
        · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 =>
            ac_disj_not_in hdHR (ExtHashMap.mem_union_iff.mpr (Or.inl h1)) hk
        · rw [ite_eq_right hk]), rfl,
      sep_iff.mpr ⟨mHkTail, mRS, rfl, by
        apply ExtHashMap.ext_getElem?; intro k
        simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
        by_cases hk : k ∈ mRS
        · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 =>
            ac_disj_not_in hdHR (ExtHashMap.mem_union_iff.mpr (Or.inr h1)) hk
        · rw [ite_eq_right hk], rfl, rfl⟩⟩
  · intro h; obtain ⟨a, bc, hu1, _, ha, hbc⟩ := sep_iff.mp h
    obtain ⟨b, c, hu2, _, hb, hc⟩ := sep_iff.mp hbc
    cases ha; cases hb; cases hc
    rw [hmExtEq, ac_union_assoc, hu2]; exact hu1

private theorem ac_disj_ro_upd {roMem m m' mHk0' mHk' mNoHk : Mem 64}
    (hDisj : m.inter roMem = ∅) (hu0 : mHk0'.union mNoHk = m) (hu' : mHk'.union mNoHk = m')
    (hDom : ∀ q, q ∈ mHk' ↔ q ∈ mHk0') : m'.inter roMem = ∅ := by
  apply ExtHashMap.ext_getElem?; intro q
  have h0 := congrArg (·[q]?) hDisj
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at h0 ⊢
  by_cases hqr : q ∈ roMem
  · rw [ite_eq_left hqr] at h0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hqm' => ?_
    have hqm : q ∈ m := by
      rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqm'
      rw [← hu0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact hqm'.imp (hDom q).mp id
    rw [ExtHashMap.getElem?_eq_some_getElem hqm] at h0; cases h0
  · rw [ite_eq_right hqr]

private theorem ac_expr_ns {H_real : LkHeapMap} {p : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H_real p eE) : isTaggedScalar p = false := by
  cases eE with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.2.1
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.2.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.2.1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.2.1

private theorem ac_app_of_tag5 {rt e : BitVec 64} {H_real : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} {eHdr : LeanObjHdr} {Re : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H_real m) (he : LiveExprIn H_real e eE)
    (hmED : (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m) (htag5 : eHdr.tag = 5#8) :
    ∃ fp ap f a, LkTwoZoneCtor H_real LkPersistMap.empty e 5 [fp, ap]
      (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H_real ap a := by
  have hmED' : (cell64 e eHdr.toWord ⋆ Re) m := hmED
  have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≠ 5 → LkTwoZoneCtor H_real LkPersistMap.empty e t objs sc → False := by
    intro t objs sc ht hc
    obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
    have hmH'' : (cell64 e hdr'.toWord ⋆ array64 (e + 8#64) objs ⋆
        bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ _) m := hmH'
    have hW : hdr'.toWord = eHdr.toWord :=
      Option.some.inj ((loadVal_cell64 (by fperm hmH'')).symm.trans (loadVal_cell64 hmED'))
    have hF : ∀ h : LeanObjHdr, (h.toWord >>> (56 : Nat)).setWidth 8 = h.tag := fun h => by
      unfold LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, show 56 + i < 64 by omega,
        show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 48) by omega,
        show ¬ (56 + i < 56) by omega, BitVec.getLsbD_of_ge h.rc (56 + i) (by omega),
        BitVec.getLsbD_of_ge h.csSz (56 + i - 32) (by omega),
        BitVec.getLsbD_of_ge h.other (56 + i - 48) (by omega),
        show 56 + i - 56 = i by omega, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.false_or]
    have hT : hdr'.tag = eHdr.tag := by
      have h1 := congrArg (fun w : BitVec 64 => (w >>> (56 : Nat)).setWidth 8) hW
      rw [hF, hF] at h1; exact h1
    rw [hT, htag5] at htg'; exact ht htg'.symm
  cases eE with
  | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | const _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)

private theorem ac_mvC_transfer {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {envRaw blk rt mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {H_real : LkHeapMap} {A_ext : AllocMap}
    {mvTc : LkDecodeTcStateData} {m mExt mH0 mRS mH0' : Mem 64}
    {Rext Rmv0 Rmv' : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H_real m) (hmExtEq : mExt = mH0.union mRS)
    (hdHR : mH0.inter mRS = ∅) (hm : (Eq mExt ⋆ Rext) m)
    (hMvTc : sfSafeTcInv (H_real, A_ext) blk mvEnv mvTc)
    (hmH0 : (mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆ Rmv0) mH0)
    (hmH0' : (mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆ Rmv') mH0')
    (hMvC : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H_real A_ext mH0) :
    v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H_real A_ext mH0' := by
  obtain ⟨mvE, mvT, Rmv, hTcM, hmM, hSM⟩ := hMvC
  obtain ⟨hE, hVer, hEmpTr, hValTr⟩ := UnivV2TcTriadCloseInv.tc_sameMem_tcState_transfer hInv hInv
    hTcM hMvTc
    (by have h1 := sep_mono (P := Eq mExt) (P' := (mvT.mem (H_real, A_ext) blk rt 0#64 mvE ⋆ Rmv) ⋆
          Eq mRS) (fun _ hx => by rw [← hx, hmExtEq]; exact sep_iff.mpr ⟨mH0, mRS, rfl, hdHR, hmM,
          rfl⟩) hm; fperm h1)
    (by have h1 := sep_mono (P := Eq mExt) (P' := (mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆
          Rmv0) ⋆ Eq mRS) (fun _ hx => by rw [← hx, hmExtEq]; exact sep_iff.mpr ⟨mH0, mRS, rfl,
          hdHR, hmH0, rfl⟩) hm; fperm h1)
  refine ⟨mvEnv, mvTc, Rmv', hMvTc, hmH0', ?_⟩
  rcases hSM with hNe | hSt | ⟨hVe, pfx, hpfx, hval⟩
  · exact Or.inl (hE ▸ hNe)
  · exact Or.inr (Or.inl (hSt.imp hEmpTr fun ⟨v0, hv0, heq⟩ => ⟨v0, hv0, hVer ▸ heq⟩))
  · obtain ⟨hpfx2, hval2⟩ := hValTr bud env (fun _ _ _ _ _ _ => False) lkenv lps v pfx hpfx hval
    exact Or.inr (Or.inr ⟨hVer ▸ hVe, pfx, hpfx2, hval2⟩)

private theorem ac_cb_miss_step
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ_inner : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {rt blk envP envVer raw e pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 : BitVec 64}
    {nbMrd nbFl nbRsv : BitVec 64} {t0 t1 : BitVec 32}
    {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 fl : BitVec 64}
    {H_real : LkHeapMap} {R_alg : Bag} {A_tot : AllocMap} {eE : LkExpr}
    {F_rest : Mem 64 → Prop} {Qcb : Post [i64]} {m2b : Mem 64}
    (hrtNe : rt ≠ 0#64) (hraw0 : raw ≠ 0#64) (heNe : e ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hBlkNe : blk ≠ 0#64) (h216 : blk + 216#64 ≠ 0#64) (h296 : blk + 296#64 ≠ 0#64)
    (h448 : blk + 448#64 ≠ 0#64) (h504 : blk + 504#64 ≠ 0#64) (h608 : blk + 608#64 ≠ 0#64)
    (h624 : blk + 624#64 ≠ 0#64) (hPinsNe : pins0 ≠ 0#64) (hTblNe : nbTbl0 ≠ 0#64)
    (hNp1 : 1 ≤ np0.toNat) (hDisj2b : m2b.inter ro.mem = ∅)
    (hAlgR : LkAlgHeapInvLe 0 H_real R_alg)
    (heR : LiveExprIn H_real e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hEvLive : ev0 ≠ 0#64 → ∃ evNm, LiveNameIn H_real ev0 evNm)
    (hm2bZ : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fl
        0#32 0#32 1#32 1#32 envP envVer ⋆ F_rest) m2b)
    (hmCells : (Wp2.lkSfHookCfgMem (blk + 216#64) rsl0 ev0 pins0 np0 ⋆
      Wp2.lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH0 pExec0 u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins0 np0 nbTbl0 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      UnivV2DriverWpLoop.lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      (fun _ => True)) m2b)
    (hmRup0 : ∃ Rup0, (cell64 raw envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ Rup0) m2b)
    (hQcb : Qcb (0#64, ()) m2b) :
    sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] (rt, raw, e, blk + 608#64, ()) m2b
      Qcb (fun _ _ _ _ => False) := by
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    UnivV2LoopAlignDriverCbL1.sfCanonΓ2Plain_has_kissatCb_all25 api ro h2step
  apply UnivV2LoopAlignDriverCbL1.sfV2AccelCbEnv_has_accel_cb_kissat_safe ro Ψ_inner _ hxb hΨM
    hPresPlain hMonoPlain hPresΨ hCkM hDqM hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr
    hMal hFree hInit hTd hChk hDeq hInc hDec hNat hNil hApp hMc hMkLit
  obtain ⟨Rup0, hmR0⟩ := hmRup0
  have hAfterTier2 :
      (∃ werr2 Rw2, (cell (t := i32) (raw + 64#64) werr2 ⋆ Rw2) m2b ∧
        if (0#64 : BitVec 64) ≠ 0#64 ∨ werr2 ≠ 0#32 then Qcb (0#64, ()) m2b
        else ∃ mctxK RmK, (cell64 (blk + 608#64) mctxK ⋆ RmK) m2b ∧
          if mctxK = 0#64 then Qcb (0#64, ()) m2b
          else Wp2.lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
            (rt, raw, e, mctxK, ()) m2b Qcb (fun _ _ _ _ => False)) := by
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2bZ; fperm hm2bZ, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨blk + 296#64, _,
      by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
    rw [ite_eq_right h296]
    dsimp only [Wp2.lkSfModeVCbSpec]
    rw [ite_eq_right (by
      rintro (h | h | h | h); exact hrtNe h; exact hraw0 h; exact h296 h; exact heNe h)]
    refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henvNe]; exact hmR0, ?_⟩
    rw [ite_eq_right (by rintro (h | h); exact henvNe h; exact h rfl)]
    refine ⟨blk, blk + 216#64, blk + 248#64, 0#64, 0#64, 0#64, csH0, pExec0,
      u8, u9, u10, u11, u12, _, by fperm hmCells, ?_⟩
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    exact hQcb
  dsimp only [UnivV2AccelTcSafeModeVWp.lkSfV2AccelCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrtNe h; exact hraw0 h; exact h608 h; exact heNe h)]
  refine ⟨blk + 504#64, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h504]
  dsimp only [lkCps, UnivV2AccelTcSafeNb5Wp.lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrtNe h; exact hraw0 h; exact h504 h; exact heNe h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henvNe]; exact hmR0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henvNe h; exact h rfl)]
  refine ⟨blk, pins0, np0, nbTbl0, 1#64, blk + 448#64, blk + 624#64, 0#64, 0#64, 0#64,
    nbMrd, nbFl, nbRsv, _, by fperm hmCells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2bZ; fperm hm2bZ, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨blk + 296#64, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h296]
  refine ⟨blk + 216#64, _, by unfold lkSfModeVCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h216]
  refine ⟨blk + 504#64, ev0, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem Wp2.lkSfHookCfgMem at hmCells; fperm hmCells, ?_⟩
  dsimp only [lkCps, UnivV2AccelTcSafeNb5Wp2.lkSfV2NativeBin5CbSpec]
  by_cases hev0 : ev0 = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]; exact hAfterTier2
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrtNe h; exact hraw0 h; exact h504 h;
                        exact heNe h; exact hev0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henvNe]; exact hmR0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henvNe h; exact h rfl)]
  refine ⟨blk, pins0, np0, nbTbl0, 1#64, blk + 448#64, blk + 624#64, _,
    by unfold lkSfNativeBinCtxMem at hmCells; fperm hmCells, ?_⟩
  have hnp0 : np0 ≠ 0#64 := fun h => by rw [h] at hNp1; exact absurd hNp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    exact hBlkNe h; exact hPinsNe h; exact hnp0 h; exact hTblNe h
    exact absurd h (by decide); exact absurd h (by decide); exact h448 h; exact h624 h)]
  obtain ⟨evNm, hEvNm⟩ := hEvLive hev0
  refine ⟨hDisj2b, v2Tc4_nb5Recog_miss_of_noLit ro (A_tot := A_tot)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fl
      0#32 0#32 1#32 1#32 envP envVer ⋆ F_rest)
    hAlgR (by fperm hm2bZ) heR hNoLit (fun _ => hEvNm) fun _ => ?_⟩
  dsimp only; rw [ite_eq_left rfl]; exact hAfterTier2

private theorem ac_oom_setErr {ro : RoState} {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg}
    {rawBase : AllocMap} {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {H : LkHeapMap} {R : Bag}
    {A : AllocMap} {F : Mem 64 → Prop} {Δ : VLCtx} {k : Nat} {m1 : Mem 64} {Q : Post [i64]}
    {mF mExt mEnv : Mem 64} {H_real : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : Bag}
    {A_ext : AllocMap} {ngPfx ngIdx : BitVec 64}
    (hBody : ∀ m' dyn',
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
      dyn'.fl = dyn.fl → dyn'.pad = dyn.pad →
      (dyn'.err = 0#32 → dyn'.d1 = 0#64 ∧ dyn'.d2 = 0#64 ∧ dyn'.dn = 0#64) →
      LkLiveObjAtH H_real dyn'.d1 → LkLiveObjAtH H_real dyn'.d2 → LkLiveObjAtH H_real dyn'.dn →
      msLocRc dyn' cs R_pin ngPfx = msLocRc dyn cs R_pin ngPfx →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
       (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' →
      m'.inter ro.mem = ∅ →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ k m')
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn)
    (hm1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1)
    (hQ : ∀ m',
      (m'.inter ro.mem = ∅ →
        ∃ dyn', dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
          dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
          dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ k m') →
      Q (0#64, ()) m') :
    lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () m2 => Q (0#64, ()) m2)
      m1 := by
  dsimp only [lkCps, lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm1; fperm hm1, ?_⟩
  by_cases herrNe : dyn.err ≠ 0#32
  · rw [ite_eq_left herrNe]
    exact hQ m1 fun hD1 => ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hBody m1 dyn rfl rfl rfl rfl rfl rfl rfl rfl herr0 hd1 hd2 hd3 rfl hm1 hD1⟩
  · rw [ite_eq_right herrNe]
    have herrZ : dyn.err = 0#32 := Classical.not_not.mp herrNe
    obtain ⟨hd1Z, hd2Z, hdnZ⟩ := herr0 herrZ
    intro m2 hm2
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    let dynErr : SfTcDyn := { dyn with err := 15#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hLocEq : msLocRc dynErr cs R_pin ngPfx = msLocRc dyn cs R_pin ngPfx := by
      funext p; dsimp only [msLocRc, UnivTcTotalTermBase.diagRc, dynErr]
      rw [hd1Z, hd2Z, hdnZ]
    exact hQ m2 fun hD2 => ⟨dynErr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hBody m2 dynErr rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by dsimp only [dynErr] at h; cases h) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        hLocEq (by rw [hd1Z, hd2Z, hdnZ] at hm2
                   unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dynErr]; fperm hm2) hD2⟩

public section

/-- 100% closed live Kissat Mode-V `lk_tc_accel_dispatch` zero-mutation miss directly on
`v2TcSemInvB` (`0` cache loss, `H' = H`, `cs' = cs`)! -/
theorem v2SemB_accelDispatch_live_miss_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {tcCap : Nat} {le0 err0 : BitVec 32}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {ed : LkDecodeEnvData} {hBag0 R_keep : Bag} {mEnv0 mSlack0 : Mem 64} {F_out0 : Mem 64 → Prop}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {e : BitVec 64} {eE : LkExpr} {H1 : LkHeapMap} {m : Mem 64}
    {Q : Post [i64]}
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hHkNe : blk + 400#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0))
    (hInv :
      v2TcSemInvB ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hQ : ∀ m',
      (m'.inter ro.mem = ∅ →
        ∃ dyn', dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
          dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
          dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
          v2TcSemInvB ro
            (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe
              hNonInd)
            rawBase
            (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
              tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
            bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ k m') →
      Q (0#64, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let extInv := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
  dsimp only [TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec]
  rcases hInv with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, hDisjRo, hmF, hAF, hFrA, hExt, hEnvPin, hRawFr, hSub,
    hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm, hsem1, hsem2, hsem3, hsem4,
    hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let A_tot := allocMapUnion A_base A
  have hExt0 := hExt
  rcases hExt with ⟨hRextEq, hFrAext, hLeHb, mH0, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0,
    ev0, csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hdRS, hdHR, hmExtEq, hAextFr,
    hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk, hMvC, hmRest0⟩
  subst R_ext
  rcases hBlk with ⟨hBlkNe, h216, h248, h296, h448, h504, h608, h624, h632, hBlkFit, hBlkExt,
    hPinsNe, hNp1, hNpLe, hPesL, hPinSz, hPinFit, hPinExt, hTblNe, hOutExt, hClMv, hDenMv, hCsD,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvTc, hmH0⟩
  have hEvLive : ev0 ≠ 0#64 → ∃ evNm, LiveNameIn H_real ev0 evNm := fun hevNe => by
    have h1 := hDenMv.2.1
    cases heq : mvM0.evalWpName with
    | none => rw [heq] at h1; exact absurd h1 hevNe
    | some a => rw [heq] at h1; exact ⟨a, h1.2.2⟩
  let HkTail : Mem 64 → Prop :=
    mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆
    Wp2.lkSfHookCfgMem (blk + 216#64) rsl0 ev0 pins0 np0 ⋆
    Wp2.lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64) 0#64 0#64 0#64 csH0 pExec0
      u8 u9 u10 u11 u12 ⋆ lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins0 np0 nbTbl0 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    UnivV2DriverWpLoop.lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    array64 (blk + 624#64) [csH0] ⋆ region (blk + 632#64) (blkCap0 - 632) ⋆
    univPinArrayMem pins0 pes0 ⋆
    region (pins0 + BitVec.ofNat 64 (np0.toNat * 32)) (pinCap0 - np0.toNat * 32) ⋆ Eq mOut0
  obtain ⟨mHk0, mHkTail, huHk, hdHk, hmHk0, hmHkTail⟩ := sep_iff.mp
    (by dsimp only [HkTail]; fperm hmH0 :
      (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hits misses rej ⋆ HkTail) mH0)
  have hExtBuild : ∀ (hi mi rj : BitVec 64) (mHk' : Mem 64),
      lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj mHk' →
      mHk'.inter mHkTail = ∅ →
      (mHk'.union mHkTail).inter (mRest0.union mSlack0) = ∅ →
      extInv H_real hBag0 A_ext ((mHk'.union mHkTail).union (mRest0.union mSlack0)) := by
    intro hi mi rj mHk' hmHk' hd1' hd2'
    have hDom := ac_hk_dom hmHk' hmHk0
    have hH0Dom : ∀ q, q ∈ mHk'.union mHkTail ↔ q ∈ mH0 := fun q => by
      rw [← huHk]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDom q]
    have hExtDom : ∀ q, q ∈ (mHk'.union mHkTail).union (mRest0.union mSlack0) ↔ q ∈ mExt :=
      fun q => by
        rw [hmExtEq]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ← hH0Dom q]
    have hmH0' : (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj ⋆ HkTail)
        (mHk'.union mHkTail) := sep_iff.mpr ⟨mHk', mHkTail, rfl, hd1', hmHk', hmHkTail⟩
    have hMvC' : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
        ed H_real A_ext (mHk'.union mHkTail) :=
      ac_mvC_transfer
        (lkTwoZoneExt_to_liveHeapInv (by dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm) hcsSz)
        hmExtEq hdHR (by fperm hm) hMvTc.1 (by fperm hmH0)
        (by dsimp only [HkTail] at hmH0'; fperm hmH0') hMvC
    refine ⟨rfl, fun q c hq mx hmx => by cases hmx; exact (hExtDom q).mpr (hFrAext q c hq mExt rfl),
      hLeHb, mHk'.union mHkTail, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0,
      pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hdRS, hd2', rfl,
      (fun q c hq mx hmx => by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp
          (by fperm hmx : (Eq (mHk'.union mHkTail) ⋆
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) err0 ⋆
             cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
             cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
             cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) mx)
        cases hA
        have hInOld : q ∈ mH0.union mB := hAextFr q c hq (mH0.union mB)
          (by have h0 := sep_iff.mpr ⟨mH0, mB, rfl,
                by apply ExtHashMap.ext_getElem?; intro k
                   simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
                     ExtHashMap.getElem?_empty]
                   by_cases hk : k ∈ mB
                   · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 =>
                       ac_disj_not_in hd ((hH0Dom k).mpr h1) hk
                   · rw [ite_eq_right hk], rfl, hB⟩
              fperm h0)
        rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hInOld
        exact hInOld.imp (hH0Dom q).mpr id),
      hKiss, hCbA, hExA, hTblA, hTblM, hRoT,
      ⟨hBlkNe, h216, h248, h296, h448, h504, h608, h624, h632, hBlkFit, hBlkExt,
       hPinsNe, hNp1, hNpLe, hPesL, hPinSz, hPinFit, hPinExt, hTblNe, hOutExt, hClMv, hDenMv, hCsD,
       mvEnv, mvTc, hi, mi, rj, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvTc,
       by dsimp only [HkTail] at hmH0'; fperm hmH0'⟩,
      hMvC', hmRest0⟩
  have hEqExt : Eq mExt = (Eq mHk0 ⋆ (Eq mHkTail ⋆ Eq (mRest0.union mSlack0))) :=
    ac_eqExt_split (huHk ▸ hmExtEq) hdHk (huHk ▸ hdHR)
  have hmSplit0 : (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      (Eq mHkTail ⋆ (Eq (mRest0.union mSlack0) ⋆
       (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty A_tot ⋆
        msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mF)))) m := by
    have h1 := hm; rw [hEqExt] at h1
    have h2 := sep_mono (P := Eq mHk0) (fun _ hx => hx ▸ hmHk0) (by fperm h1 : (Eq mHk0 ⋆ _) m)
    dsimp only [A_tot, A_base]; fperm h2
  obtain ⟨mHk0', mNoHk, huNoHk, hdNoHk, hmHk0', hmNoHk⟩ := sep_iff.mp hmSplit0
  have hRepackNoHk : ∀ (hi mi rj : BitVec 64) (m' : Mem 64),
      (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj ⋆ Eq mNoHk) m' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k m' := by
    intro hi mi rj m' hm'
    obtain ⟨mHk', mNo', hu', hd', hmHk', hEqNo'⟩ := sep_iff.mp hm'
    cases hEqNo'
    have hDisjRo' := ac_disj_ro_upd hDisjRo huNoHk hu' (ac_hk_dom hmHk' hmHk0')
    obtain ⟨mT', mU', huT', hdT', hTeq, hmU'⟩ := sep_iff.mp hmNoHk; cases hTeq
    obtain ⟨mRS', mRestCore, huU', hdU', hRSeq, hmRestCore⟩ := sep_iff.mp hmU'; cases hRSeq
    obtain ⟨hd1', hd2', hDisjEM, hUeq⟩ := ac_mExt_repack hu' hd' huT' hdT' huU' hdU'
    let mExt' := (mHk'.union mHkTail).union (mRest0.union mSlack0)
    have hExt' := hExtBuild hi mi rj mHk' hmHk' hd1' hd2'
    have hmBack' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt' ⋆ Eq mF)) m' := by
      have hSep : (Eq mExt' ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty A_tot ⋆
          msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mF)) m' :=
        sep_iff.mpr ⟨mExt', mRestCore, hUeq, hDisjEM, rfl, hmRestCore⟩
      fperm hSep
    exact ⟨H_sub, mF, mExt', mEnv, H_real, cs, R_pin, hBag0, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hH, hDisjRo', hmF, hAF, hFrA, hExt', hEnvPin, hRawFr, hSub, hDisjRE, hDisjRC,
      hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
      hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmBack', hsem1, hsem2, hsem3, hsem4, hsem5,
      hsem6, hsem7, hsem8, hsem9⟩
  refine ⟨blk + 400#64, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm; dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm, ?_⟩
  rw [ite_eq_right hHkNe]
  refine ⟨pCb0, blk + 608#64, 0#32, 1#32, hits, misses, rej, Eq mNoHk,
    sep_iff.mpr ⟨mHk0', mNoHk, huNoHk, hdNoHk, hmHk0', rfl⟩, ?_⟩
  have hCbNe : pCb0 ≠ 0#64 :=
    (hCb pCb0 (0#64, 0#64, 0#64, 0#64, ()) m (fun _ _ => True) (fun _ _ _ _ => False) hCbA).1
  rw [ite_eq_right (by rintro (h | h | h); exact hCbNe h; cases h; exact h rfl)]
  have hinv : LkLiveHeapInv rt H_real m :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm) hcsSz
  have heR : LiveExprIn H_real e eE :=
    liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp (hH ▸ he))
  have heNe : e ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero heR
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv heR
  have hnsE : isTaggedScalar e = false := ac_expr_ns heR
  rw [ite_eq_right (by rintro (h | h); exact heNe h; rw [hnsE] at h; cases h)]
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]
    exact fun m' hm' => hQ m' fun _ => ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hRepackNoHk hits misses (rej + 1#64) m' hm'⟩
  rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgnd : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgnd]
    exact fun m' hm' => hQ m' fun _ => ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hRepackNoHk hits misses (rej + 1#64) m' hm'⟩
  rw [ite_eq_right hgnd]
  refine ⟨stRaw, rt, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm; dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm, ?_⟩
  refine UnivTcCicEnvWpZoneEx.lkTwoZoneExt_malloc_buf hm fun raw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
      ⟨capRaw, hraw0, _, h96le, _, _, _, hfitRaw, hrawExtNone, _, hm1⟩
  · rw [ite_eq_left rfl]
    refine ac_oom_setErr (fun m' dyn' h1 _ _ h4 _ _ h7 _ herr'
        hd1' hd2' hd3' hloc hm' hD' =>
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, hBag0, A_ext, ngPfx, ngIdx, pfxNm,
         lctxNodes, hH, hD', hmF, hAF, hFrA, hExt0, hEnvPin, hRawFr, hloc.symm ▸ hSub,
         hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hloc.symm ▸ hrc,
         hloc.symm ▸ hLive, hcsWf, h7 ▸ hfl, herr', hd1', hd2', hd3', hlen, h1 ▸ hch, h4 ▸ hlp,
         hng, hngIdx, hm', hsem1, hsem2, hsem3, hsem4, h1 ▸ hsem5, hsem6, h4 ▸ hsem7, hsem8,
         h1 ▸ hsem9⟩)
      herr0 hd1 hd2 hd3 hm1 hQ
  · rw [ite_eq_right hraw0]
    have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
    have hspRaw := TypeChecker.EngineWpState.region_split_r (p := raw) (n1 := 96)
      (n2 := capRaw - 96) (n := capRaw) (by omega) (by omega)
      (by fperm hm1 : (region raw capRaw ⋆
        (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1)
    obtain ⟨⟨henvNe', _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ :=
      UnivTcCicUnifiedWpBase.lkEnvLiveMemVerCov_to_ver hEnvPin.1
    have hveq : ver = cfg.envVer :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmE⟩ hUpVer
    subst hveq
    obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
      (by fperm hmE : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆ _) mEnv)
    have hComb := sep_mono (P := Eq mEnv)
      (fun _ hx => hx ▸ sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩)
      (by fperm hspRaw : (Eq mEnv ⋆ _) m1)
    let R1 : Mem 64 → Prop :=
      lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
      cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
      cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
      cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
      lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆ Eq mEnvRest ⋆
      region (raw + 96#64) (capRaw - 96) ⋆
      LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆ Eq mExt ⋆ Eq mF
    refine ⟨cfg.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe']
    refine ⟨cfg.envVer, by
      dsimp only [R1]; unfold msTcFixedMem lkTypeCheckerMem at hComb; fperm hComb,
      fun m2 hm2 => ?_⟩
    have hm2Acc : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
          0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
        Eq mEnv ⋆ Eq mExt ⋆ region (raw + 96#64) (capRaw - 96) ⋆
        msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF) m2 := by
      have h0 := sep_mono (P := cell64 (cfg.envP + 40#64) cfg.envVer ⋆ Eq mEnvRest)
        (P' := Eq mEnv) (fun mx hx => by
          obtain ⟨mv', mr', huv', _, hmv', hmr'⟩ := sep_iff.mp hx
          subst hmr'; exact (by rw [← huv', hmv'.symm.trans hmVer, huVer] : mx = mEnv).symm)
        (by dsimp only [R1] at hm2; fperm hm2)
      unfold msTcFixedMem lkTypeCheckerMem; fperm h0
    let F2Tail : Mem 64 → Prop :=
      Eq mHkTail ⋆ (Eq (mRest0.union mSlack0) ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
         0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
       Eq mEnv ⋆ region (raw + 96#64) (capRaw - 96) ⋆
       msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF))
    have hm2Hk : (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        F2Tail) m2 := by
      have h1 := hm2Acc; rw [hEqExt] at h1
      have h2 := sep_mono (P := Eq mHk0) (fun _ hx => hx ▸ hmHk0) (by fperm h1 : (Eq mHk0 ⋆ _) m2)
      dsimp only [F2Tail]; fperm h2
    have hFinish0 : ∀ (hi mi rj : BitVec 64) (m3 : Mem 64),
        (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj ⋆ F2Tail) m3 →
        ∃ (flOld flNew : BitVec 64) (werr : BitVec 32) (e' wcE wcC wcL dcE dcC dcL cenv' cver' :
            BitVec 64) (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
          (cell64 (tc + 64#64) flOld ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL flNew werr
             uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
          ∀ m4, (cell64 (tc + 64#64) flNew ⋆ region raw 96 ⋆ R3) m4 →
            c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
              if werr ≠ 0#32 then
                if (0#64 : BitVec 64) ≠ 0#64 then
                  lkDecCoreSpec (rt, 0#64, ()) m5 (fun _ m6 => lkTcSetErrSpec
                    (tc, TypeChecker.LiveAccelWp.lkWhnfErrToTcErr werr, 0#64, 0#64, 0#64, ()) m6
                    (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                else lkTcSetErrSpec (tc, TypeChecker.LiveAccelWp.lkWhnfErrToTcErr werr,
                    0#64, 0#64, 0#64, ()) m5 (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
              else Q (0#64, ()) m5) (fun _ _ _ _ => False) := by
      intro hi mi rj m3 hm3
      obtain ⟨mHk', mRest3, hu3, hd3', hmHk', hmRest3⟩ := sep_iff.mp hm3
      obtain ⟨mT3, mU3, huT3, hdT3, hTeq3, hmU3⟩ := sep_iff.mp hmRest3; cases hTeq3
      obtain ⟨mRS3, mCore3, huU3, hdU3, hRSeq3, hmCore3⟩ := sep_iff.mp hmU3; cases hRSeq3
      obtain ⟨hd1', hd2', hDisjEM, hUeq⟩ := ac_mExt_repack hu3 hd3' huT3 hdT3 huU3 hdU3
      let mExt' := (mHk'.union mHkTail).union (mRest0.union mSlack0)
      have hExt' := hExtBuild hi mi rj mHk' hmHk' hd1' hd2'
      have hm3Pack : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
            0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
          Eq mEnv ⋆ Eq mExt' ⋆ region (raw + 96#64) (capRaw - 96) ⋆
          msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF) m3 := by
        have hSep : (Eq mExt' ⋆ _) m3 := sep_iff.mpr ⟨mExt', mCore3, hUeq, hDisjEM, rfl, hmCore3⟩
        fperm hSep
      let R3 : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆ Eq mExt' ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ cell64 cfg.tc cfg.st ⋆
        lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
        cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
        cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
        lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆ Eq mEnv ⋆ Eq mF
      refine ⟨dyn.fl, dyn.fl, 0#32, cfg.envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, cfg.envP,
        cfg.envVer, 0#32, 1#32, 1#32, R3,
        by dsimp only [R3]; unfold msTcFixedMem lkTypeCheckerMem at hm3Pack; fperm hm3Pack,
        fun m4 hm4 => ?_⟩
      have hEraseEq : (A_tot.insert raw capRaw).erase raw = A_tot := by
        funext q; by_cases hq : q = raw
        · subst hq; simp only [AllocMap.erase, ↓reduceIte]; exact hrawExtNone.symm
        · simp [AllocMap.erase, AllocMap.insert, hq]
      have hm4Mrg : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
          region raw capRaw ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt' ⋆ Eq mF)) m4 := by
        have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
            (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
             (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt' ⋆ Eq mF)))
            m4 := by
          dsimp only [R3] at hm4; unfold msTcFixedMem lkTypeCheckerMem; fperm hm4
        rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96)
          (n := capRaw)
          (by omega) (by omega)] at hsp4
        fperm hsp4
      have hExtFrAfter := UnivMpzBoundLeBase.msReachEx_extFramed (cfg := cfg) (H_real := H_real)
        (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx) hRawFr (v2TcSemExtInv_framed hExt')
        hcsWf hFrA
      refine UnivTcCicEnvWpZoneEx.lkTwoZoneExt_free_buf hraw0 (by omega)
        (AllocMap.insert_self _ _ _) (hEraseEq.symm ▸ hExtFrAfter) hm4Mrg fun m5 hm5 => ?_
      rw [hEraseEq] at hm5
      rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
      exact hQ m5 fun hDisj5 =>
        ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         H_sub, mF, mExt', mEnv, H_real, cs, R_pin, hBag0, A_ext, ngPfx, ngIdx, pfxNm,
         lctxNodes, hH, hDisj5, hmF, hAF, hFrA, hExt', hEnvPin, hRawFr, hSub, hDisjRE, hDisjRC,
         hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
         hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm5, hsem1, hsem2, hsem3, hsem4, hsem5,
         hsem6, hsem7, hsem8, hsem9⟩
    dsimp only [lkCps, lkCpp0TryReduceAccelGatedSpec,
      lkCpp0TryReduceAccelGatedSpecGen, lkCpp0TryReduceAccelSpecGen]
    rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
      ite_eq_right hHkNe]
    refine ⟨pCb0, blk + 608#64, 0#32, 1#32, hits, misses, rej, F2Tail, hm2Hk, ?_⟩
    rw [ite_eq_right (by rintro (h | h | h); exact hCbNe h; cases h; exact h rfl)]
    rw [ite_eq_right (by rintro (h | h); exact heNe h; rw [hnsE] at h; cases h)]
    have hinv2 : LkLiveHeapInv rt H_real m2 :=
      lkTwoZoneExt_to_liveHeapInv (by dsimp only [cfg, v2Tc4MkCfg] at hm2Acc; fperm hm2Acc) hcsSz
    obtain ⟨eHdr2, Re2, hmED2⟩ := lkLiveHeapInv_extract_expr_data hinv2 heR
    refine ⟨eHdr2, _, by fperm hmED2, ?_⟩
    by_cases htag5' : eHdr2.tag ≠ 5#8
    · rw [ite_eq_left htag5']; exact hFinish0 hits misses (rej + 1#64)
    rw [ite_eq_right htag5']; refine ⟨eE.data, ⟨Re2, hmED2⟩, ?_⟩
    by_cases hgrE' : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE']; exact hFinish0 hits misses (rej + 1#64)
    rw [ite_eq_right hgrE']
    obtain ⟨fp, ap, f, a, hcApp, ha⟩ :=
      ac_app_of_tag5 hinv2 heR (by fperm hmED2) (Classical.not_not.mp htag5')
    obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv2 hcApp (i := 1) (by simp)
    refine ⟨ap, Ra, hmAp, ?_⟩
    have haNe : ap ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero ha
    have haNs : isTaggedScalar ap = false := ac_expr_ns ha
    rw [ite_eq_right (by rintro (h | h); exact haNe h; rw [haNs] at h; cases h)]
    obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv2 ha
    refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
    by_cases hgrA : lkDataIsGround a.data = false
    · rw [ite_eq_left hgrA]; exact hFinish0 hits misses (rej + 1#64)
    rw [ite_eq_right hgrA]; intro m2b hm2b
    apply (hCb pCb0 _ m2b _ _ hCbA).2
    intro hDisj2b
    obtain ⟨mHk1, mRest2b, hu2b, hd2b, hmHk1, hmRest2b⟩ := sep_iff.mp hm2b
    obtain ⟨mT2b, mU2b, huT2b, hdT2b, hTeq2b, hmU2b⟩ := sep_iff.mp hmRest2b; cases hTeq2b
    obtain ⟨mRS2b, mCore2b, huU2b, hdU2b, hRSeq2b, hmCore2b⟩ := sep_iff.mp hmU2b; cases hRSeq2b
    have hAlgR : LkAlgHeapInvLe 0 H_real
        (fun p => (msLocRc dyn cs R_pin ngPfx p + hBag0 p) + rcFull cfg.R_env R p) :=
      ⟨hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive⟩
    have hm2bSep : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
          0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ (Eq mEnv ⋆ Eq mHkTail ⋆ Eq mHk1 ⋆
         Eq (mRest0.union mSlack0) ⋆ region (raw + 96#64) (capRaw - 96) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF)) m2b := by
      have h1 : (Eq mHk1 ⋆ (Eq mHkTail ⋆ (Eq (mRest0.union mSlack0) ⋆
          (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
             0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆
           region (raw + 96#64) (capRaw - 96) ⋆ msTcFixedMem cfg dyn ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ Eq mF)))) m2b :=
        sep_iff.mpr ⟨mHk1, mRest2b, hu2b, hd2b, rfl, sep_iff.mpr ⟨mHkTail, mU2b, huT2b, hdT2b, rfl,
          sep_iff.mpr ⟨mRest0.union mSlack0, mCore2b, huU2b, hdU2b, rfl, hmCore2b⟩⟩⟩
      fperm h1
    have hmCells := sep_mono (P := Eq mHkTail) (fun _ hx => hx ▸ hmHkTail)
      (by fperm hm2bSep : (Eq mHkTail ⋆ _) m2b)
    have hmUp0 : ∃ R0, (cell64 raw cfg.envP ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆ R0) m2b := by
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hEnvPin.1
      unfold lkEnvStructMem at hmE0
      have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0)
        (by fperm hm2bSep : (Eq mEnv ⋆ _) m2b)
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
    refine ac_cb_miss_step api ro hΨM hCkM hDqM h2step hPresPlain hMonoPlain hPresΨ
      hrtNe hraw0 heNe henvNe' hBlkNe h216 h296 h448 h504 h608 h624 hPinsNe hTblNe hNp1 hDisj2b
      hAlgR heR hNoLit hEvLive (by dsimp only [cfg, v2Tc4MkCfg] at hm2bSep; exact hm2bSep)
      (sep_mono_r (fun _ _ => trivial) (by dsimp only [HkTail] at hmCells; fperm hmCells))
      hmUp0 ?_
    refine ⟨pCb0, blk + 608#64, 1#32, 1#32, hits, misses, rej, F2Tail, hm2b, ?_⟩
    rw [ite_eq_left rfl, ite_eq_right hraw0]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2bSep; fperm hm2bSep, ?_⟩
    rw [ite_eq_left rfl]; exact hFinish0 hits (misses + 1#64) rej

/-- Direct `semAt Γ1b k` lift of `v2SemB_accelDispatch_live_miss_ok`
(`minFloor + 3 * stepCost ≤ k ≤ maxB`)! -/
theorem v2SemB_accelDispatch_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ Ψ1b : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM0 : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresSemAt : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {tcCap : Nat} {le0 err0 : BitVec 32}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {ed : LkDecodeEnvData} {hBag0 R_keep : Bag} {mEnv0 mSlack0 : Mem 64} {F_out0 : Mem 64 → Prop}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {kf : Nat} {e : BitVec 64} {eE : LkExpr} {H1 : LkHeapMap} {m : Mem 64}
    {Q : Post [i64]}
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hHkNe : blk + 400#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0))
    (hInv :
      v2TcSemInvB ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ kf m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hQ : ∀ m' dyn',
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
      dyn'.fl = dyn.fl → dyn'.pad = dyn.pad →
      v2TcSemInvB ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ kf m' →
      Q (0#64, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hMem : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecExterns := by
    dsimp only [lkTcFullRecExterns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  exact v2Sem_lift_clean_roDisj api ro hΨM0 hΨLe hk3 hkb hPresSemAt hMonoSemAt hMem
    (by decide) (by decide) (v2Sem_to_roDisj hInv)
    (v2SemB_accelDispatch_live_miss_ok api ro Ψ_inner Ψ hΨM hCkM hDqM (by omega)
      hPresPlain hMonoPlain hPresΨ htc8 hrtNe henvNe hHkNe hNonInd hCb hInv he hNoLit
      fun m' hm' hD' =>
        let ⟨dyn', h1, h2, h3, h4, h5, h6, h7, h8, hm''⟩ := hm' hD'
        hQ m' dyn' h1 h2 h3 h4 h5 h6 h7 h8 hm'')

end

#assert_std3 v2SemB_accelDispatch_live_miss_ok
#assert_std3 v2SemB_accelDispatch_semAt_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Accel
