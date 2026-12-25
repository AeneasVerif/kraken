/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — `lk_v2_ind_build_minor` Stage D (Tail & Finish Walkers)
(`SingleFile/UnivV2IndObsFinalCloseBuildMinorTail`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_bm_finish_walk`:** walks `v2IndBuildMinorFinish` (`c_app`/`cur`/`vv`/`bu` cleanup,
   `lctx` restore to `saved_h, saved_n`, `lk_name_anon`, `lk_name_replace_prefix`, and
   `v2ObsLctxMkCdeclValSpec` producing `mfv` with exact `v2ObsLctxFvarTy`, `v2ObsLctxFreshAt`,
   `v2ObsLctxNoDup`, and `ed0.bag` preservation!).
2. **`v2Obs_bm_tail_walk`:** walks `v2IndBuildMinorTail` (`v2ObsLctxMkPiValSpec` × 2 +
   `v2Obs_minorTele_tr_real` → `v2Obs_bm_finish_walk`!).
3. Shared `v2Obs_bm_decOpt_step`, `v2Obs_bm_decArr_step`, `v2Obs_bm_restore_lctx_step`, and
   `v2Obs_bm_wr_te_tcPre` helpers reused by Stages A–C!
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
    throwError "SingleFile.UnivV2IndObsFinalCloseBuildMinorTail leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTail

open _root_.Std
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
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open scoped LeanQbe.T.FC

private theorem bmt_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    lh ≠ 1#64 → HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

private theorem bmt_rep_anon_step {Γc : Env} {st rt pool envRaw stRaw lh ln nmP pfxP : BitVec 64}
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

public section

/-! ## 1. Shared `v2IndTcPre` Cleanup & Array-Dec Steppers -/

/-- Step `v2IndDecOpt Γc rt x K m` over `v2IndTcPre`. -/
theorem v2Obs_bm_decOpt_step {Γc : Env} {st rt pool envRaw stRaw lh ln x : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag}
    {F : Mem 64 → Prop} {K : Mem 64 → Prop} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr x) R) F m)
    (hK : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN R F m' → K m') :
    v2IndDecOpt Γc rt x K m := by
  unfold v2IndDecOpt
  by_cases hx : x ≠ 0#64
  · rw [ite_eq_left hx]
    exact ⟨_, v2_pos_dec_extra_step hDec hx hPre fun _ H' m' hle hPre' => hK H' m' hle hPre',
      fun _ _ h => h⟩
  · rw [ite_eq_right hx]
    have hx0 : x = 0#64 := Classical.not_not.mp hx; subst hx0
    have hEq : bagAdd (v2BagOfOptPtr 0#64) R = R := by
      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
    exact hK H m (LkHeapLeOn.refl _ H) (hEq ▸ hPre)

private theorem bmt_array64_dom_eq :
    ∀ {arr : BitVec 64} {xs ys : List (BitVec 64)} {F : Mem 64 → Prop} {q : BitVec 64},
      xs.length = ys.length →
      ∀ mx, (array64 arr ys ⋆ F) mx → (∀ m0, (array64 arr xs ⋆ F) m0 → q ∈ m0) → q ∈ mx
  | _, [], [], _, _, _, mx, hmx, h0 => h0 mx hmx
  | arr, x :: xs, y :: ys, F, q, hlen, mx, hmx, h0 =>
    v2Obs_cell64_dom_eq arr x y (F := array64 (arr + 8#64) ys ⋆ F) mx
      (by simp only [array64] at hmx; fperm hmx) fun m1 hm1 =>
      bmt_array64_dom_eq (arr := arr + 8#64) (xs := xs) (ys := ys) (F := cell64 arr x ⋆ F)
        (Nat.succ.inj hlen) m1 (by fperm hm1) fun m2 hm2 =>
        h0 m2 (by simp only [array64]; fperm hm2)

/-- Step `lk_v2_ind_dec_arr` over `v2IndTcPre` with `array64 arr xs ⋆ F`. -/
theorem v2Obs_bm_decArr_step {Γc : Env} {st rt pool envRaw stRaw lh ln arr n : BitVec 64}
    {te : BitVec 32} {xs : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag}
    {F : Mem 64 → Prop} {K : Mem 64 → Prop} {m : Mem 64}
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hnLe : n.toNat ≤ xs.length) (hfit : xs.length * 8 < 2 ^ 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfArrPrefix n.toNat xs) R) (array64 arr xs ⋆ F) m)
    (hK : ∀ xs' H' m', xs'.length = xs.length →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN R (array64 arr xs' ⋆ F) m' →
      K m') :
    v2Call Γc "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, arr, n, ()) (fun _ => K) m := by
  let xs' := List.replicate n.toNat 0#64 ++ xs.drop n.toNat
  have hxs'L : xs'.length = xs.length := by simp [xs']; omega
  have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (array64 arr xs' ⋆ F) mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (array64 arr xs ⋆ F) m0 → q ∈ m0) →
      q ∈ mx := fun q mx hmx h0 =>
    bmt_array64_dom_eq (arr := arr) (xs := xs) (ys := xs')
      (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) hxs'L.symm mx
      (by unfold v2IndTcOuterMem at hmx; fperm hmx)
      fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA)
  let Frest := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F
  refine ⟨_, v2_rec_dec_arr_step (F' := array64 arr xs' ⋆ F) (Frest := Frest) hDecArr hnLe hfit
    hPre
    (fun mx => by dsimp only [Frest]; unfold v2IndTcSliceMem v2IndTcOuterMem
                  constructor <;> intro hm <;> fperm hm)
    (fun H' mx hm' => by
      dsimp only [Frest, xs'] at hm' ⊢
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H')) (by fperm hm')
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
      unfold v2IndTcSliceMem v2IndTcOuterMem at h2 ⊢; fperm h2)
    (v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 hDom)
    (fun H' m' hle hPre' => hK xs' H' m' hxs'L hle hPre'), fun _ _ h => h⟩

/-- Restore `(st + 168, st + 176)` to `(sh, sn)` and dec `oldH` over `v2IndTcPre`. -/
theorem v2Obs_bm_restore_lctx_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln sh sn : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN lctxSav : List (BitVec 64)} {R : Bag} {F K : Mem 64 → Prop} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hSav : LiveLctxChainMemSafe H lctxSav sh)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr sh) R) F m)
    (hK : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) R))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxSav R F m' → K m') :
    v2Rd64 (st + 168#64) (fun oldH =>
      v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => K)))) m := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, hLc, hInv, hSp, _, hm⟩ := hPre
  have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hLc).1
  have hmSp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       cell64 (st + 184#64) pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm
    fperm hm
  refine ⟨lh, _, by fperm hmSp, ⟨lh, _, by fperm hmSp, fun m1 hm1 => ?_⟩⟩
  refine ⟨ln, _, by fperm hm1, fun m2 hm2 => ?_⟩
  let Rrem := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) R))
  have hInvD : v2HeapInv H (rcAdd1 Rrem lh) := by
    have hEq : rcAdd1 Rrem lh = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr sh) R))) := by
      funext q; simp only [Rrem, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
      simp only [bagSingle]; split <;> omega
    exact hEq ▸ hInv
  have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw sh sn te F mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F m0 → q ∈ m0) → q ∈ mx :=
    fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh sh
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
        fun mA hmA => v2Obs_cell64_dom_eq (st + 176#64) ln sn
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mA (by fperm hmA)
          fun mB hmB => h0 mB (by
            unfold v2IndTcOuterMem sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
  have hSp2 := v2Obs_extSplit_dom_eq hSp hDom
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H ext ed td F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp2 q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm2Tz : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H ext ed td F) m2 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm2
  refine ⟨_, hDec (rt, lh, ()) m2 _ _ (v2HeapInv_dec hFr2 hInvD hm2Tz fun _ H' m' hle _ hInv' hm' =>
    ?_),
    fun _ _ h => h⟩
  have hInvSav : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) R))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hInv
  have hPre' : v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext ed td lctxSav R F m' :=
    v2_cc_tcPre_of_baseStep
      ⟨b1, b2, b3, b4, b5, b6, b7, hSav, hInvSav, hSp2, hFr2, hm2Tz⟩ hle hInv' hm'
  exact hK H' m' hle hPre'

/-- Update `st + 164#64` error field in `v2IndTcPre`. -/
theorem v2Obs_bm_wr_te_tcPre {st rt pool envRaw stRaw lh ln : BitVec 64} {te te' : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {R : Bag} {F : Mem 64 → Prop} {K : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN R F m)
    (hK : ∀ m', v2IndTcPre st rt pool envRaw stRaw lh ln te' H ext ed td lctxN R F m' → K m') :
    v2Wr32 (st + 164#64) te' K m := by
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, fun m' hm' => ?_⟩
  have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te' F mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F m0 → q ∈ m0) → q ∈ mx :=
    fun q mx hmx h0 =>
      v2Obs_cell_dom_eq (t := i32) (st + 164#64) te te'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mx
        (by unfold v2IndTcOuterMem at hmx; fperm hmx) fun mA hmA => h0 mA
          (by unfold v2IndTcOuterMem; fperm hmA)
  have hSp' := v2Obs_extSplit_dom_eq hPre.2.2.2.2.2.2.2.2.2.1 hDom
  exact hK m' ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
    hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp',
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm'⟩

/-! ## 2. Stage D — `v2IndBuildMinorFinish` & `v2IndBuildMinorTail` Walkers -/

/-- **Stage-D Finish Walker (`v2Obs_bm_finish_walk`):** walks `v2IndBuildMinorFinish`
(`c_app`/`cur`/
`vv`/`bu` cleanup, `lctx` restore to `lh0, ln0`, `lk_name_anon`, `lk_name_replace_prefix`, and
`v2ObsLctxMkCdeclValSpec` returning `mfv`), preserving `ed0.bag`, `v2ObsLctxFreshAt`, and
`v2ObsLctxNoDup`! -/
theorem v2Obs_bm_finish_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {Δcur : VLCtx} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv cnm cur nbu capp nv mty : BitVec 64}
    {te rc1 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {pfxNm cnmV : LkName} {mtyE : LkExpr}
    {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hst192 : st + 192#64 ≠ 0#64)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32)
    (hnbuLe : nbu.toNat ≤ 64) (hnvLe : nv.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm cnmV)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hMtyOk : rc1 = 0#32 → mty ≠ 0#64 ∧ LiveExprIn H mty mtyE ∧
      TrExprS ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).addIndTypes env) lkenv4 lpsRec Δcur mtyE
        ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          resLvl hasLEB isKB).minorTele[j]'hjm))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
      (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
      uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
      ng'.toNat ≤ ng0.toNat + 20000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh0 ∧ lctxN' = lctx0) →
      (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctx0 ∧
        v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H0 lctx0 fid' ty' → fid' ≠ fid) ∧
        TrExprS ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          resLvl hasLEB isKB).addIndTypes env) lkenv4 lpsRec Δcur domE
          ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
            resLvl hasLEB isKB).minorTele[j]'hjm)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
        (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
        m' → Q (mfv, ()) m') :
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
  refine v2Obs_bm_decArr_step hDecArr (by omega) (by omega) hPre2Vv fun vv' H3 m3 hvv'L hLe3 hPre3Vv
    => ?_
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
  refine v2Obs_bm_decArr_step hDecArr (by omega) (by omega) hPre3Bu fun bu' H4 m4 hbu'L hLe4 hPre4Bu
    => ?_
  have hLe04 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H4 := by
    have s1 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H1 :=
      LkHeapLeOn.trans hLe0 (hLe1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    have s2 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H2 :=
      LkHeapLeOn.trans s1 (hLe2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) s1 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    have s3 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H3 :=
      LkHeapLeOn.trans s2 (hLe3.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) s2 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    exact LkHeapLeOn.trans s3 (hLe4.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) s3 (fun _ hq => TwoZoneReach.root hq) p hp))
  have hPre4 : v2IndTcPre st rt pool envRaw stRaw lh ln te H4 ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu' uv vv' xs F)) m4 := by
    have hEqF : (array64 (st + 2608#64) bu' ⋆ Fbu) =
        v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu' uv vv' xs F) := by
      funext mx; apply propext; dsimp only [Fbu]; unfold v2IndPosExtraMem v2RecBuildExtraMem
      constructor <;> intro hm <;> fperm hm
    exact v2_pos_tcPre_rebag (fun q => by simp only [Rkeep0, bagAdd]; omega) (hEqF ▸ hPre4Bu)
  have hLctx0_4 : LiveLctxChainMemSafe H4 lctx0 lh0 := by
    cases hLctx0 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on hLe04 (heapClosed_reach H0 _)
        (TwoZoneReach.root (by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
  refine v2Obs_bm_restore_lctx_step hDec hLctx0_4 hPre4 fun H5 m5 hLe5 hPre5 => ?_
  have hLe05 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H5 :=
    LkHeapLeOn.trans hLe04 (hLe5.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe04 (fun _ hq => TwoZoneReach.root hq) p
        hp))
  have hLh0R0 : lh0 ≠ 1#64 → HeapReach H0 (rcSupp RkeepE0) lh0 := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (bmt_lctx_lh_reach hLctx0 hne)
  by_cases hrc : rc1 ≠ 0#32
  · rw [ite_eq_left hrc]
    refine v2Obs_bm_decOpt_step hDec hPre5 fun H6 m6 hLe6 hPre6 => ?_
    have hLe06 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H6 :=
      LkHeapLeOn.trans hLe05 (hLe6.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    refine v2Obs_bm_wr_te_tcPre (te' := rc1) hPre6 fun m7 hPre7 => ?_
    have hPre7' := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre7
    exact hQ 0#64 lh0 ln0 ng rc1 ta ti ui bu' uv vv' xs lctx0 H6 ext td m7 htaL htiL huiL
      (by omega) huvL (by omega) hxsL (by omega) hLe06
      (v2ObsLctxFreshAt_mono hLe06 hPre7'.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hngGe hFr0)
      (v2ObsLctxNoDup_mono hLe06 hPre7'.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0)
      (fun _ => ⟨hrc, rfl, rfl⟩) (fun h => absurd rfl h) hPre7'
  · rw [ite_eq_right hrc]
    have hrc0 : rc1 = 0#32 := Classical.not_not.mp hrc
    obtain ⟨hMtyNe, hMtyL, hMtyTr⟩ := hMtyOk hrc0
    have hLe_mty : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr mty) Rkeep0))) H H5 := by
      have s1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr mty) Rkeep0))) H H1 :=
        hLe1.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp
      have s2 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr mty) Rkeep0))) H H2 :=
        LkHeapLeOn.trans s1 (hLe2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) s1 (fun _ hq => TwoZoneReach.root hq) p
            hp))
      have s3 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr mty) Rkeep0))) H H3 :=
        LkHeapLeOn.trans s2 (hLe3.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) s2 (fun _ hq => TwoZoneReach.root hq) p
            hp))
      have s4 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr mty) Rkeep0))) H H4 :=
        LkHeapLeOn.trans s3 (hLe4.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) s3 (fun _ hq => TwoZoneReach.root hq) p
            hp))
      exact LkHeapLeOn.trans s4 (hLe5.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) s4 (fun _ hq => TwoZoneReach.root hq) p hp))
    have hMtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr mty) Rkeep0)) mty :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hMtyNe]
        simp only [bagSingle, ↓reduceIte]; omega)
    have hMtyL5 : LiveExprIn H5 mty mtyE :=
      liveExprIn_mono_on hLe_mty (heapClosed_reach H _) hMtyR hMtyL
    have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5; fperm hm5,
      ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5; fperm hm5,
        ?_⟩⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun a mx => a = 1#64 ∧ mx = m5) hAnon
      (by dsimp only [lkNameAnonSpec]; exact ⟨rfl, rfl⟩)) fun a mx ⟨haEq, hmx⟩ => ?_
    cases haEq; cases hmx
    let R5all := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
    have hCnmL5 : LiveNameIn H5 cnm cnmV :=
      liveNameIn_mono_on hLe05 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          hCnmR0) hCnm0
    have hCnmR5 : HeapReach H5 (rcSupp R5all) cnm :=
      heapReach_mono_roots (fun q hq => by
        simp only [R5all, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hq => TwoZoneReach.root hq)
          cnm
          (heapReach_mono_roots (fun q hq => by
            simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            hCnmR0))
    have hIndL5 : LiveNameIn H5 indName lkIt.name :=
      liveNameIn_mono_on hLe05 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR0) hIndNm0
    have hIndR5 : HeapReach H5 (rcSupp R5all) indName :=
      heapReach_mono_roots (fun q hq => by
        simp only [R5all, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hq => TwoZoneReach.root hq)
          indName
          (heapReach_mono_roots (fun q hq => by
            simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            hIndNmR0))
    refine ⟨_, bmt_rep_anon_step hRepPfx hPre5 hCnmL5 hCnmR5 hIndL5 hIndR5
      (fun mnm H6 m6 hLe56 hMnmL hPre6 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe06 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H6 :=
      LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    by_cases hmnm0 : mnm = 0#64
    · rw [ite_eq_left hmnm0]
      have hPre6' := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (fun q => by subst hmnm0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
        hPre6
      refine ⟨_, v2_pos_dec_extra_step hDec hMtyNe hPre6' fun _ H7 m7 hLe67 hPre7 => ?_,
        fun _ _ h => h⟩
      have hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H7 :=
        LkHeapLeOn.trans hLe06 (hLe67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06 (fun _ hq => TwoZoneReach.root hq)
            p hp))
      refine v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre7 fun m8 hPre8 => ?_
      have hPre8' := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre8
      exact hQ 0#64 lh0 ln0 ng 15#32 ta ti ui bu' uv vv' xs lctx0 H7 ext td m8 htaL htiL huiL
        (by omega) huvL (by omega) hxsL (by omega) hLe07
        (v2ObsLctxFreshAt_mono hLe07 hPre8'.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hngGe hFr0)
        (v2ObsLctxNoDup_mono hLe07 hPre8'.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0)
        (fun _ => ⟨by decide, rfl, rfl⟩) (fun h => absurd rfl h) hPre8'
    · rw [ite_eq_right hmnm0]
      obtain ⟨mnmV, hMnmL6⟩ := hMnmL hmnm0
      have hMtyL6 : LiveExprIn H6 mty mtyE :=
        liveExprIn_mono_on hLe56 (heapClosed_reach H5 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hMtyNe]
            simp only [bagSingle, ↓reduceIte]; omega)) hMtyL5
      have hPfx6 : LiveNameIn H6 ngPfx pfxNm :=
        liveNameIn_mono_on hLe06 (heapClosed_reach H0 _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx0
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
      have hPre6Sw := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr mnm)
          (bagAdd (v2BagOfOptPtr mty) rest)))
        (fun q => by simp only [bagAdd]; omega) hPre6
      refine ⟨_, v2Obs_p5_mkCdecl_val_step hMkCd hst192 (by omega) hPfx6
        (v2ObsLctxFreshAt_mono hLe06 hPre6Sw.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hngGe hFr0)
        (v2ObsLctxNoDup_mono hLe06 hPre6Sw.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0)
        hMnmL6 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmnm0]
          simp only [bagSingle, ↓reduceIte]; omega))
        hMtyL6 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hMtyNe]
          simp only [bagSingle, ↓reduceIte]; omega))
        hPre6Sw (fun mfv H7 lh7 ln7 ng7 lctxN7 m7 hLe67 hng7 hFr7 hNd7 hFv0 hFvNe hPre7 => ?_),
        fun _ _ h => h⟩
      dsimp only
      have hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H7 :=
        LkHeapLeOn.trans hLe06 (hLe67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06 (fun _ hq => TwoZoneReach.root hq)
            p hp))
      have hPre7Sw := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr mnm) (bagAdd (v2BagOfOptPtr mty)
          (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        (fun q => by simp only [bagAdd]; omega) hPre7
      refine ⟨_, v2_pos_dec_extra_step hDec hmnm0 hPre7Sw fun _ H8 m8 hLe78 hPre8 => ?_,
        fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hMtyNe hPre8 fun _ H9 m9 hLe89 hPre9 => ?_,
        fun _ _ h => h⟩
      have hLe79 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr mfv)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H7 H9 :=
        LkHeapLeOn.trans
          (hLe78.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLe89.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
              (hLe78.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hLe09 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H9 := by
        have h78 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H8 :=
          LkHeapLeOn.trans hLe07 (hLe78.anti fun p hp => by
            have hp7 := heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe07
              (fun _ hq => TwoZoneReach.root hq) p hp
            have hSw : ∀ (x : BitVec 64), bagAdd ed0.bag (bagAdd (v2BagOfOptPtr x)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)) =
                bagAdd (v2BagOfOptPtr x) (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)) :=
              fun x => by funext q; simp only [bagAdd]; omega
            by_cases hfv : mfv = 0#64
            · obtain ⟨hlhE, _⟩ := hFv0 hfv
              subst hlhE
              exact heapReach_mono_roots
                (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp7
            · obtain ⟨_, _, hPush, _, _, _⟩ := hFvNe hfv
              have hLift := v2Obs_p5_lift_lctx_push
                (R1 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
                (R2 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr mty)
                  (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hPre6Sw.2.2.2.2.2.2.2.1 hPush hPre7Sw.2.2.2.2.2.2.2.1
                (hSw lh0 ▸ hLe67.anti fun p' hp' => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
                p (hSw lh0 ▸ heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06
                  (fun _ hq => TwoZoneReach.root hq) p hp)
              exact heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLift)
        exact LkHeapLeOn.trans h78 (hLe89.anti fun p hp => by
          by_cases hfv : mfv = 0#64
          · obtain ⟨hlhE, _⟩ := hFv0 hfv; subst hlhE
            exact heapReach_mono_roots
              (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) h78
                (fun _ hq => TwoZoneReach.root hq) p hp)
          · obtain ⟨_, _, hPush, _, _, _⟩ := hFvNe hfv
            have hSw : ∀ (x : BitVec 64), bagAdd ed0.bag (bagAdd (v2BagOfOptPtr x)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)) =
                bagAdd (v2BagOfOptPtr x) (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)) :=
              fun x => by funext q; simp only [bagAdd]; omega
            have hLift := v2Obs_p5_lift_lctx_push
              (R1 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
              (R2 := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
                rest)))
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              hPre6Sw.2.2.2.2.2.2.2.1 hPush hPre7Sw.2.2.2.2.2.2.2.1
              (hSw lh0 ▸ hLe67.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              p (hSw lh0 ▸ heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06
                (fun _ hq => TwoZoneReach.root hq) p hp)
            have hLift8 := heapReach_mono_leOn_sub (heapClosed_reach H7 _)
              (hLe78.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hLift
            exact heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLift8)
      have hLh7R : lh7 ≠ 1#64 → HeapReach H7 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr mfv)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lh7 := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (bmt_lctx_lh_reach hPre7.2.2.2.2.2.2.2.1 hne)
      have hng7Le : ng7.toNat ≤ ng0.toNat + 20000 := by
        rcases hng7 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hFr9 := v2ObsLctxFreshAt_mono hLe79 hPre9.2.2.2.2.2.2.2.2.1.1.1 hPre7.2.2.2.2.2.2.2.1
        hLh7R (Nat.le_refl _) hFr7
      have hNd9 := v2ObsLctxNoDup_mono hLe79 hPre9.2.2.2.2.2.2.2.2.1.1.1 hPre7.2.2.2.2.2.2.2.1
        hLh7R hNd7
      by_cases hmfv0 : mfv = 0#64
      · rw [ite_eq_left hmfv0]
        obtain ⟨hlhE, hlctxE⟩ := hFv0 hmfv0
        refine v2Obs_bm_wr_te_tcPre (te' := 15#32) hPre9 fun m10 hPre10 => ?_
        exact hQ 0#64 lh7 ln7 ng7 15#32 ta ti ui bu' uv vv' xs lctxN7 H9 ext td m10 htaL htiL huiL
          (by omega) huvL (by omega) hxsL hng7Le hLe09 hFr9 hNd9
          (fun _ => ⟨by decide, hlhE, hlctxE⟩) (fun h => absurd rfl h) (hmfv0 ▸ hPre10)
      · rw [ite_eq_right hmfv0]
        obtain ⟨fid, hMfvL7, hPush7, hIn7, hTy7, hFresh7⟩ := hFvNe hmfv0
        have hMfvL9 : LiveExprIn H9 mfv (.fvar fid) :=
          liveExprIn_mono_on hLe79 (heapClosed_reach H7 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmfv0]
              simp only [bagSingle, ↓reduceIte]; omega)) hMfvL7
        have hTy9 : v2ObsLctxFvarTy H9 lctxN7 fid mtyE :=
          v2ObsLctxFvarTy_mono hLe79 hPre7.2.2.2.2.2.2.2.1 hLh7R hTy7
        have hIn9 : v2FvarInLctx H9 lctxN7 fid :=
          v2FvarInLctx_mono hLe79 hPre7.2.2.2.2.2.2.2.1 hLh7R hIn7
        have hFresh0 : ∀ fid' ty', v2ObsLctxFvarTy H0 lctx0 fid' ty' → fid' ≠ fid :=
          fun fid' ty' hty => hFresh7 fid' ty' (v2ObsLctxFvarTy_mono hLe06 hLctx0 hLh0R0 hty)
        exact hQ mfv lh7 ln7 ng7 te ta ti ui bu' uv vv' xs lctxN7 H9 ext td m9 htaL htiL huiL
          (by omega) huvL (by omega) hxsL hng7Le hLe09 hFr9 hNd9
          (fun h => absurd h hmfv0)
          (fun _ => ⟨fid, mtyE, hMfvL9, hPush7, hIn9, hTy9, hFresh0, hMtyTr⟩) hPre9

/-- **Stage-D Tail Walker (`v2Obs_bm_tail_walk`):** walks `v2IndBuildMinorTail`
(`v2ObsLctxMkPiValSpec` × 2 over `vv` then `bu`, assembling `v2Obs_minorTele_tr_real` and handing
off to `v2Obs_bm_finish_walk`!). -/
theorem v2Obs_bm_tail_walk {Γc : Env}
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
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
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
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hNdL : rc0 = 0#32 → v2ObsLctxNoDup H lctxN)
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
    (hQ : ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
      (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
      uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
      ng'.toNat ≤ ng0.toNat + 20000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh0 ∧ lctxN' = lctx0) →
      (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctx0 ∧
        v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H0 lctx0 fid' ty' → fid' ≠ fid) ∧
        TrExprS ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          resLvl hasLEB isKB).addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map
            (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
              resLvl hasLEB isKB).shiftRec)).pushLam (some mCFid)
            ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
              resLvl hasLEB isKB).motiveBase ⟨lkNameToVName lkIt.name, indices, vCtors⟩))
            minFids ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
              resLvl hasLEB isKB).minorTele.take j))
          domE
          ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
            resLvl hasLEB isKB).minorTele[j]'hjm)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
        (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
        m' → Q (mfv, ()) m') :
    v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q nv rc0 m := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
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
    -- 1. mt1 := lk_lctx_mk_pi(rt, st+168, nv, st+3632, capp, 0)
    refine ⟨_, v2Obs_p5_mkPi_val_step (fvsPtr := st + 3632#64) (fvPtrs := vv)
      (fids := vFids) (domEs := vDomEs) (bodyE := cAppE) hMkPi (by omega) (by omega) (by omega)
      (by omega) hPre (hNdL hrc) hcappL
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcappNe]
        simp only [bagSingle, ↓reduceIte]; omega))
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
    by_cases hmt1 : mt1 = 0#64
    · rw [ite_eq_left hmt1]
      have hPre1' := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr 0#64) Rkeep0)))))
        (fun q => by
          subst hmt1; simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
        hPre1
      exact v2Obs_bm_finish_walk (mtyE := .bvar 0) hDec hDecArr hAnon hRepPfx hMkCd hst192
        htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe hngLe hngB hngGe hLe01 hLctx0 hFr0 hNd0
        hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun h => absurd h (by decide)) hPre1' hQ
    · rw [ite_eq_right hmt1]
      obtain ⟨dVv, hdVvL, hdVvDom, hMt1L1⟩ := hMt1L hmt1
      have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh) Rtail)))) lh := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (bmt_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
      have hNdL1 : v2ObsLctxNoDup H1 lctxN :=
        v2ObsLctxNoDup_mono hLe1 hPre1.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1 hLhR (hNdL hrc)
      -- 2. mty := lk_lctx_mk_pi(rt, st+168, nbu, st+2608, mt1, 0)
      refine ⟨_, v2Obs_p5_mkPi_val_step (fvsPtr := st + 2608#64) (fvPtrs := bu)
        (fids := bFids) (domEs := bDomEs) (bodyE := v2ObsMkPiReal vFids dVv cAppE)
        hMkPi (by omega) (by omega) (by omega) (by omega) hPre1 hNdL1 hMt1L1
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmt1]
          simp only [bagSingle, ↓reduceIte]; omega))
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
      have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H2 :=
        LkHeapLeOn.trans hLe01 (hLe2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hq => TwoZoneReach.root hq)
            p hp))
      have hPre2Sw := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr mt1) (bagAdd (v2BagOfOptPtr capp)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
            (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr mty) Rkeep0))))))
        (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre2
      refine ⟨_, v2_pos_dec_extra_step hDec hmt1 hPre2Sw fun _ H3 m3 hLe3 hPre3 => ?_,
        fun _ _ h => h⟩
      have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H3 :=
        LkHeapLeOn.trans hLe02 (hLe3.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hq => TwoZoneReach.root hq)
            p hp))
      by_cases hmty0 : mty = 0#64
      · rw [ite_eq_left hmty0]
        exact v2Obs_bm_finish_walk (mtyE := .bvar 0) hDec hDecArr hAnon hRepPfx hMkCd hst192
          htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe hngLe hngB hngGe hLe03 hLctx0 hFr0 hNd0
          hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun h => absurd h (by decide)) hPre3 hQ
      · rw [ite_eq_right hmty0]
        obtain ⟨dBu, hdBuL, hdBuDom, hMtyL2⟩ := hMtyL hmty0
        have hMtyL3 : LiveExprIn H3 mty
            (v2ObsMkPiReal bFids dBu (v2ObsMkPiReal vFids dVv cAppE)) :=
          liveExprIn_mono_on hLe3 (heapClosed_reach H2 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmty0]
              simp only [bagSingle, ↓reduceIte]; omega)) hMtyL2
        have hMinTr := v2Obs_minorTele_tr_real (c0 := c0) (vC := vC) (dBu := dBu) (dVv := dVv)
          hjm hVCGet hCnmV hLpsNd hElim hParFL hMinFL hBFidsL hBDomL hVFidsL hVDomL hIdxLen hAllNd
          ⟨by omega, hdBuDom⟩ ⟨by omega, hdVvDom⟩ hBDomTr hVDomTr hIdxTr
        exact v2Obs_bm_finish_walk
          (mtyE := v2ObsMkPiReal bFids dBu (v2ObsMkPiReal vFids dVv cAppE))
          hDec hDecArr hAnon hRepPfx hMkCd hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe
          hngLe hngB hngGe hLe03 hLctx0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
          (fun _ => ⟨hmty0, hMtyL3, hMinTr⟩) hPre3 hQ
  · rw [ite_eq_right hrc]
    have hPre0 := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr 0#64) Rkeep0)))))
      (fun q => by simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre
    exact v2Obs_bm_finish_walk (mtyE := .bvar 0) hDec hDecArr hAnon hRepPfx hMkCd hst192
      htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hnvLe hngLe hngB hngGe hLe0 hLctx0 hFr0 hNd0
      hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun h => absurd h hrc) hPre0 hQ

end

#assert_std3 v2Obs_bm_decOpt_step
#assert_std3 v2Obs_bm_decArr_step
#assert_std3 v2Obs_bm_restore_lctx_step
#assert_std3 v2Obs_bm_wr_te_tcPre
#assert_std3 v2Obs_bm_finish_walk
#assert_std3 v2Obs_bm_tail_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTail
