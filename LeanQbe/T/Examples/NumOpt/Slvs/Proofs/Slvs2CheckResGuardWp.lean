/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckResGuardWp

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckResGuardWp`: FrameCalc V2.8 WPs for Residuals & GD&T Guards

Verifies `slvs2_check_residuals` (fn 24) and `slvs2_check_guards` (fn 25) with 100% FrameCalc V2.8
(`fsteps`, `fsteps_nogrp`, `floop_inv`, `fperm`, `wp_join_state_pure`, zero `bv_omega`,
zero `sep_ac`, `<= std3`, `0 sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit (brep_fb64_sgn_pos_lo bv64_align8_4x
  fb64_copy_sep ofInt32_ofBytes_toBytes4 u32_hi_eq u32_lo_eq u32_load_at_eq wp_join1_pure)
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.ResGuardWp (eps_cap_exists eps_finite_of_nonneg)
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers.Kit (fb64List_getD_set_ne
  fb64List_getD_set_self scr_focus_tmp scr_read_tmp scr_read_val slvs1_valid_word_bounds
  slvs2_validInput_extract validInput_valid)

/-! ## 1. Private Join, Pointer, Scratch-Memory & Interval Helpers -/

private theorem bv64_val_ptr_add (a : Nat) :
    (512 : BitVec 64) + BitVec.ofNat 64 a = BitVec.ofNat 64 (512 + a) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem eps_nonneg_of_header {ws : List (BitVec 64)} (h : slvs2CheckHeader ws = true) :
    slvs1F64IsNonneg (ws.getD 4 0#64) = true := by
  unfold slvs2CheckHeader at h
  by_cases h8 : ws.length < 8
  · rw [ite_eq_left h8] at h; cases h
  · rw [ite_eq_right h8] at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private theorem scr_read_res {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < resWs.length) (hwf : (resWs.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes) + BitVec.ofNat 64 (16 * j))
      (resWs.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_copy_val_to_res {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {rt r : Nat}
    (hrt : rt < valWs.length) (hr : r < resWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    let w := valWs.getD rt slvs2Fb64IndetWord
    let sp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * rt)
    let dp := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes) + BitVec.ofNat 64 (16 * r)
    let m1 := storeMem m i64 dp w.mid_m
    let m2 := storeMem m1 i32 (dp + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dp + 12#64) w.exp
    loadVal m i64 sp = some w.mid_m ∧
    storeOk m i64 dp ∧
    loadVal m1 i32 (sp + 8#64) = some w.rad_m ∧
    storeOk m1 i32 (dp + 8#64) ∧
    loadVal m2 i32 (sp + 12#64) = some w.exp ∧
    storeOk m2 i32 (dp + 12#64) ∧
    (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs (resWs.set r w) dWs jWs ⋆ R) m3 := by
  have hget : valWs.getD rt slvs2Fb64IndetWord = valWs[rt]'hrt := by simp [List.getD, hrt]
  unfold Slvs2ScrMem at hm ⊢
  let vp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  let rp := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)
  rw [slvs2Fb64ArrayAt_split valWs rt hrt, slvs2Fb64ArrayAt_split resWs r hr] at hm
  let rest : Mem 64 → Prop :=
    Slvs2Fb64ArrayAt vp (valWs.take rt) ⋆
    Slvs2Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (rt + 1))) (valWs.drop (rt + 1)) ⋆
    Slvs2Fb64ArrayAt rp (resWs.take r) ⋆
    Slvs2Fb64ArrayAt (rp + BitVec.ofNat 64 (16 * (r + 1))) (resWs.drop (r + 1)) ⋆
    array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    (if P.resOnly then emp
     else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
      Fb64WordAt (rp + BitVec.ofNat 64 (16 * r)) (resWs[r]'hr) ⋆ rest) m := by
    dsimp only [vp, rp, rest]; fperm hm
  have hm2 : (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
      Fb64Slot (rp + BitVec.ofNat 64 (16 * r)) ⋆ rest) m := by
    have h0 : (Fb64WordAt (rp + BitVec.ofNat 64 (16 * r)) (resWs[r]'hr) ⋆
        (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆ rest)) m := by fperm hm1
    have h1 := fb64WordAt_to_slot h0
    fperm h1
  obtain ⟨h0, h1, h2, h3, h4, h5, hm3⟩ := fb64_copy_sep hm2
  rw [hget]
  refine ⟨h0, h1, h2, h3, h4, h5, ?_⟩
  have hrSet : (Slvs2Fb64ArrayAt rp (resWs.set r (valWs[rt]'hrt)) ⋆
      (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
       Slvs2Fb64ArrayAt vp (valWs.take rt) ⋆
       Slvs2Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (rt + 1))) (valWs.drop (rt + 1)) ⋆
       array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) (storeMem (storeMem
         (storeMem m i64 (rp + BitVec.ofNat 64 (16 * r)) (valWs[rt]'hrt).mid_m)
         i32 (rp + BitVec.ofNat 64 (16 * r) + 8#64) (valWs[rt]'hrt).rad_m)
         i32 (rp + BitVec.ofNat 64 (16 * r) + 12#64) (valWs[rt]'hrt).exp) := by
    refine slvs2Fb64ArrayAt_set hr (valWs[rt]'hrt) ?_
    dsimp only [rest] at hm3; fperm hm3
  rw [slvs2Fb64ArrayAt_split valWs rt hrt]; dsimp only [vp, rp] at hrSet ⊢; fperm hrSet

/-! ## 2. `slvs2_check_residuals_wp` (fn 24) -/

public theorem slvs2_check_residuals_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) :
    ∀ xs m Q X, slvs2CheckResidualsSpec xs m Q X →
      Func.wp Γ slvs2_check_residuals.body xs m Q X := by
  dsimp [slvs2_check_residuals]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, houtL, hValOk, hQ⟩
  unfold Func.wp slvs2_check_residuals_body
  have hE := slvs2_validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := (validInput_valid hV).hnVars; have hme := (validInput_valid hV).hmEqs
  have hnn := (validInput_valid hV).hnNodes; have hnc := (validInput_valid hV).hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hmIn : (array64 inPtr ws ⋆ (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      array64 outPtr outWs ⋆ R)) m := by fperm hm
  have hNvEq : slvs1GetU32 ws 0 3 = P.nVars := hE.2.2.2.1.symm
  have hMeEq : slvs1GetU32 ws 0 4 = P.mEqs := hE.2.2.2.2.1.symm
  have hNnEq : slvs1GetU32 ws 0 5 = P.nNodes := hE.2.2.2.2.2.1.symm
  have hNcEq : slvs1GetU32 ws 0 6 = P.nConsts := hE.2.2.2.2.2.2.1.symm
  have hEpsEq : P.epsRes = f64BitsToRat (ws.getD 4 0#64) := hE.2.2.2.2.2.2.2.2.2.2.1
  have hEqRt : ∀ r : Fin P.mEqs,
      (P.eqRoots r).val = slvs1GetU32 ws (8 + 2 * P.nNodes + P.nConsts) r.val :=
    hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWsLenGe : 8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 ≤ ws.length := by
    dsimp only at hWB; omega
  have hEpsNN := eps_nonneg_of_header hE.1
  have hEpsFin := eps_finite_of_nonneg hEpsNN
  obtain ⟨capBits, hCapF, hCapS, hCapEq⟩ := eps_cap_exists hEpsNN
  clear hE hWB hmIn
  have hNn64 : (BitVec.ofNat 32 P.nNodes).setWidth 64 = BitVec.ofNat 64 P.nNodes :=
    bv32_setWidth64_ofNat P.nNodes (by omega)
  have hNc64 : (BitVec.ofNat 32 P.nConsts).setWidth 64 = BitVec.ofNat 64 P.nConsts :=
    bv32_setWidth64_ofNat P.nConsts (by omega)
  have hAlNv := bv64_align8_4x P.nVars (by omega)
  let valPtr := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  let resPtr := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      have hldNv : ldNv = BitVec.ofNat 32 P.nVars :=
        (u32_hi_eq (k := 8 / 8) (by omega)).trans (by rw [hNvEq])
      have hldMe : ldMe = BitVec.ofNat 32 P.mEqs :=
        (u32_lo_eq (k := 16 / 8) (by omega)).trans (by rw [hMeEq])
      have hldNn : ldNn = BitVec.ofNat 32 P.nNodes :=
        (u32_hi_eq (k := 16 / 8) (by omega)).trans (by rw [hNnEq])
      have hldNc : ldNc = BitVec.ofNat 32 P.nConsts :=
        (u32_lo_eq (k := 24 / 8) (by omega)).trans (by rw [hNcEq])
      rw [hldNv, hldMe, hldNn, hldNc]
      clear ldNv ldMe ldNn ldNc hldNv hldMe hldNn hldNc hNvEq hMeEq hNnEq hNcEq
      obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide)
        (by fperm hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
          (array64 outPtr outWs ⋆ R)) m)
      rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      have hws4 : ws[32 / 8]'(by omega) = ws.getD 4 0#64 := by
        simp [List.getD, show 4 < ws.length by omega]
      rw [hws4]
      refine hFromF64 _ m _ X ⟨F0, hS0, fun wEps m1 hwfEps hwEps _ hm1 => ?_⟩
      have hm1' : (array64 inPtr ws ⋆
          Slvs2ScrMem scrPtr P (tmps.set 0 wEps) v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs ⋆ R) m1 := by
        have h := hU0 wEps m1 hm1; fperm h
      have hwEpsEnc : wEps.Encloses (CReal.ofRat P.epsRes) := by
        rw [hEpsEq]; exact hwEps hEpsFin
      clear hS0 hU0 hm hm1 hwEps hEpsFin hEpsNN hws4
      sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (maxBits, r, ()) ml =>
          ∃ (tmps' resWs' : List Fb64Word),
            r.toNat ≤ P.mEqs ∧
            tmps'.length = slvs2TmpBalls ∧
            resWs'.length = P.mEqs ∧
            tmps'.getD 0 slvs2Fb64IndetWord = wEps ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs' dWs jWs ⋆
              array64 outPtr outWs ⋆ R) ml ∧
            f64BitsIsFinite maxBits = true ∧
            maxBits >>> 63 = 0#64 ∧
            0 ≤ f64BitsToRat maxBits ∧
            f64BitsToRat maxBits ≤ P.epsRes ∧
            ∀ k : Fin P.mEqs, k.val < r.toNat →
              resWs'.getD k.val slvs2Fb64IndetWord =
                valWs.getD (P.eqRoots k).val slvs2Fb64IndetWord ∧
              (fb64ToKrawIv (valWs.getD (P.eqRoots k).val slvs2Fb64IndetWord)).absMax ≤
                f64BitsToRat maxBits)
        (μ := fun (_, r, ()) => P.mEqs - r.toNat)
      · fjump
        have h0rat : f64BitsToRat (0 : BitVec 64) = 0 := by
          unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]
          exact dyadicVal_zero (-1074)
        refine ⟨tmps.set 0 wEps, resWs, Nat.zero_le _, by rw [List.length_set, hLens.1],
          hLens.2.2.2.1, fb64List_getD_set_self (by rw [hLens.1]; decide), hm1',
          by decide, by decide, by rw [h0rat]; decide,
          by rw [h0rat]; exact (validInput_valid hV).hepsRes,
          fun k hk => by change k.val < 0 at hk; omega⟩
      · rename_i ih tmps' resWs' hrLe htL' hrL' htmp0 hm' hMaxF hMaxS hMaxNN hMaxLe hResPre
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrLt : r.toNat < P.mEqs := by
                have hlt : r.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              let wEq := 8 + 2 * P.nNodes + P.nConsts
              have h4m : 4 * P.mEqs ≤ slvs1Align8 (4 * P.mEqs) := by unfold slvs1Align8; omega
              have ha8 := slvs1Align8_div8_mul8 (4 * P.mEqs)
              have hLdRt := inBuf_load_u32_at (w0 := wEq) (j := r.toNat) (by omega)
                (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPRt : inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                  8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 + 4#64 * r) =
                  inPtr + BitVec.ofNat 64 (8 * wEq + 4 * r.toNat) := by
                rw [hNn64, hNc64, bv64_eq_root_off]
              rw [← hPRt] at hLdRt
              refine ⟨_, by simpa using hLdRt, ?_⟩; sym => fsteps_nogrp; ftactic =>
              let rootFin : Fin P.nNodes := P.eqRoots ⟨r.toNat, hrLt⟩
              have hRtEq : slvs1GetU32 ws wEq r.toNat = rootFin.val :=
                (hEqRt ⟨r.toNat, hrLt⟩).symm
              have hRtLt : rootFin.val < P.nNodes := rootFin.isLt
              have hRt64 : (BitVec.ofNat 32 (slvs1GetU32 ws wEq r.toNat)).setWidth 64 =
                  BitVec.ofNat 64 rootFin.val := by
                rw [hRtEq]; exact bv32_setWidth64_ofNat rootFin.val (by omega)
              have hValRtOk := hValOk rootFin hRtLt
              let wRt := valWs.getD rootFin.val slvs2Fb64IndetWord
              have hPVrt : scrPtr + 512 +
                  (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 (slvs1GetU32 ws wEq r.toNat)).setWidth 64 * 16 =
                  valPtr + BitVec.ofNat 64 (16 * rootFin.val) := by
                rw [hAlNv, hRt64]
                exact bv64_add_mul16_eq scrPtr 512 (slvs1Align8 (4 * P.nVars)) rootFin.val
              have hPRr : scrPtr + 512 +
                  (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 + r * 16 =
                  resPtr + BitVec.ofNat 64 (16 * r.toNat) := by
                rw [hAlNv, hNn64]
                exact bv64_res_ptr_eq scrPtr 512 (slvs1Align8 (4 * P.nVars)) P.nNodes r
              obtain ⟨hL0, hS0c, hL1, hS1c, hL2, hS2c, hmCpy0⟩ :=
                scr_copy_val_to_res (rt := rootFin.val) (r := r.toNat)
                  (by rw [hLens.2.2.1]; exact hRtLt) (by rw [hrL']; exact hrLt)
                  (by fperm hm' : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs
                    resWs' dWs jWs ⋆ (array64 outPtr outWs ⋆ R)) _)
              let resWs1 := resWs'.set r.toNat wRt
              have hrL1 : resWs1.length = P.mEqs := by rw [List.length_set, hrL']
              rw [← hPVrt] at hL0 hL1 hL2; rw [← hPRr] at hS0c hS1c hS2c hL1 hL2
              refine ⟨_, by simpa using hL0, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS0c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, by simpa using hL1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS1c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, by simpa using hL2, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS2c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              have hRdResR := scr_read_res hmCpy0 (j := r.toNat) (by rw [hrL1]; exact hrLt)
                (by rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)]; exact hValRtOk.1)
              rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)] at hRdResR
              obtain ⟨Ft1, hSt1, hUt1⟩ := scr_focus_tmp (k := 1) (by rw [htL']; decide) hmCpy0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPRr]
              refine hAbsHi _ _ _ X ⟨wRt, Ft1, hRdResR, hSt1, fun wAbs mA hwfA _ hAbsOk hmA => ?_⟩
              have hmA0 := hUt1 wAbs mA hmA
              have hmA' : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps'.set 1 wAbs) v2fWs valWs
                  resWs1 dWs jWs ⋆ array64 outPtr outWs ⋆ R) mA := by fperm hmA0
              let tmps1 := tmps'.set 1 wAbs
              have htL1 : tmps1.length = slvs2TmpBalls := by rw [List.length_set, htL']
              have hRdResA := scr_read_res hmA0 (j := r.toNat) (by rw [hrL1]; exact hrLt)
                (by rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)]; exact hValRtOk.1)
              rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)] at hRdResA
              clear hmCpy0 hL0 hS0c hL1 hS1c hL2 hS2c hRdResR hSt1 hUt1 hmA
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPRr]
              refine hAbsBits _ mA _ X ⟨wRt, _, hRdResA, hmA', fun abits _ hAbitsOk => ?_⟩
              obtain ⟨hU0, hAbsLeU, _, hwAbsEnc⟩ := hAbsOk hValRtOk.2.1
              obtain ⟨hAbitsFin, hAbitsCap⟩ := hAbitsOk hValRtOk.2.1
              sym =>
                fsteps_nogrp
                · ftactic => -- finite abits
                    have hAbF : f64BitsIsFinite abits = true := by
                      unfold f64BitsIsFinite f64ExpBits
                      exact decide_eq_true (by
                        have hlt : (abits >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat :=
                          by assumption
                        exact hlt)
                    obtain ⟨hAbS, hAbNN, hULeAb⟩ := hAbitsFin hAbF
                    let naBV : BitVec 64 :=
                      if (maxBits &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else maxBits
                    let nbBV : BitVec 64 :=
                      if (abits &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else abits
                    let newMaxBV : BitVec 64 := if nbBV ≤ naBV then naBV else nbBV
                    have hMaxNew := slvs1_f64_max_nonneg_sound hMaxF hMaxS hAbF hAbS
                    refine wp_join1_pure naBV ?_ (fun Jn1 hJn1 => ?_)
                    · intro _
                      sym => fsteps_nogrp; ftactic =>
                      refine wp_join1_pure nbBV ?_ (fun Jn2 hJn2 => ?_)
                      · intro _
                        sym => fsteps_nogrp; ftactic =>
                        refine wp_join1_pure newMaxBV ?_ (fun Jn3 hJn3 => ?_)
                        · intro _
                          sym => fsteps_nogrp; ftactic =>
                          have hR0 := scr_read_tmp hmA0 (j := 0) (by rw [htL1]; decide)
                            (by rw [fb64List_getD_set_ne (by decide), htmp0]; exact hwfEps)
                          rw [fb64List_getD_set_ne (by decide), htmp0,
                            show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
                          have hR1 := scr_read_tmp hmA0 (j := 1) (by rw [htL1]; decide)
                            (by rw [fb64List_getD_set_self (by rw [htL']; decide)]; exact hwfA)
                          rw [fb64List_getD_set_self (by rw [htL']; decide)] at hR1
                          obtain ⟨Ft2, hSt2, hUt2⟩ := scr_focus_tmp (k := 2) (by rw [htL1]; decide)
                            hmA0
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hSub _ mA _ X ⟨wEps, wAbs, Ft2, hR0, hR1, hSt2,
                            fun wDiff mD hwfD hdiff hmD => ?_⟩
                          have hmD0 := hUt2 wDiff mD hmD
                          have hmD' : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps1.set 2 wDiff)
                              v2fWs valWs resWs1 dWs jWs ⋆ array64 outPtr outWs ⋆ R) mD :=
                            by fperm hmD0
                          let tmps2 := tmps1.set 2 wDiff
                          have htL2 : tmps2.length = slvs2TmpBalls := by rw [List.length_set, htL1]
                          have hR2 := scr_read_tmp hmD0 (j := 2) (by rw [htL2]; decide)
                            (by rw [fb64List_getD_set_self (by rw [htL1]; decide)]; exact hwfD)
                          rw [fb64List_getD_set_self (by rw [htL1]; decide)] at hR2
                          clear hmD0 hmD hSt2 hUt2 hmA0 hmA' hR0 hR1
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hNonneg _ mD _ X ⟨wDiff, _, hR2, hmD', fun nnRc hnnC hnnOk => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => -- nnRc == 0 -> residual check failed
                                clear hm' hm1'
                                sym =>
                                  fsteps
                                  tactic =>
                                    rename_i _ pk1 hpk1 _ pk2 hpk2 _ hmS
                                    rw [hpk1, hpk2] at hmS
                                    exact hQ _ tmps2 resWs1 (outWs.set 2 newMaxBV) _
                                      (by decide) (by decide)
                                      htL2 hrL1 (by rw [List.length_set, houtL])
                                      (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                                      (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                                      (by simp [List.getD, houtL]) (by fperm hmS)
                                      (fun h0 => absurd h0 (by decide))
                            · tactic => -- measure decrease
                                have hr1 : (r + 1).toNat = r.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                rw [hr1]; omega
                            · tactic => -- invariant preservation
                                have hnn1 : nnRc = 1#64 := by
                                  rcases hnnC with h0 | h1
                                  · exact absurd h0 (by assumption)
                                  · exact h1
                                have hDiffNN := (hnnOk hnn1).2.2
                                  (CReal.ofRat P.epsRes - CReal.ofRat
                                    (dyadicVal (Int.ofNat (wRt.mid_m.toInt.natAbs +
                                      wRt.rad_m.toNat)) wRt.exp.toInt))
                                  (hdiff _ _ hwEpsEnc hwAbsEnc)
                                have hULeEps : dyadicVal (Int.ofNat (wRt.mid_m.toInt.natAbs +
                                    wRt.rad_m.toNat)) wRt.exp.toInt ≤ P.epsRes := by
                                  rw [← CReal.ofRat_sub] at hDiffNN
                                  have hr0 := (CReal.ofRat_le_iff 0 _).mp hDiffNN; grind
                                have hAbLeEps : f64BitsToRat abits ≤ P.epsRes := by
                                  have h1 := (hAbitsCap capBits hCapF hCapS
                                    (by rw [hCapEq, ← hEpsEq]; exact hULeEps)).2
                                  rwa [hCapEq, ← hEpsEq] at h1
                                have hNewMaxLeEps : f64BitsToRat newMaxBV ≤ P.epsRes := by
                                  rcases hMaxNew.2.2.2.2 with heq | heq <;> rw [heq]
                                  · exact hMaxLe
                                  · exact hAbLeEps
                                have hr1 : (r + 1).toNat = r.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                exact ⟨tmps2, resWs1, by rw [hr1]; omega, htL2, hrL1,
                                  by rw [fb64List_getD_set_ne (by decide),
                                     fb64List_getD_set_ne (by decide), htmp0],
                                  hmD', hMaxNew.1, hMaxNew.2.1,
                                  Rat.le_trans hMaxNN hMaxNew.2.2.1, hNewMaxLeEps,
                                  fun k hk => by
                                    rw [hr1] at hk
                                    by_cases hke : k.val = r.toNat
                                    · have hkf : k = ⟨r.toNat, hrLt⟩ := Fin.ext hke
                                      rw [hkf]
                                      refine ⟨fb64List_getD_set_self (by rw [hrL']; exact hrLt),
                                        Rat.le_trans (Rat.le_trans hAbsLeU hULeAb)
                                          hMaxNew.2.2.2.1⟩
                                    · have hprev := hResPre k (by omega)
                                      exact ⟨by rw [fb64List_getD_set_ne hke]; exact hprev.1,
                                        Rat.le_trans hprev.2 hMaxNew.2.2.1⟩⟩
                        · sym =>
                            fsteps
                            · tactic =>
                                have hle : nbBV ≤ naBV := BitVec.le_def.mpr (by assumption)
                                have heq : naBV = newMaxBV := (ite_eq_left hle).symm
                                rw [heq]; exact hJn3
                            · tactic =>
                                have hgt : ¬(nbBV ≤ naBV) := by
                                  rw [BitVec.le_def]; exact by assumption
                                have heq : nbBV = newMaxBV := (ite_eq_right hgt).symm
                                rw [heq]; exact hJn3
                      · sym =>
                          fsteps
                          · tactic =>
                              have heq : (0 : BitVec 64) = nbBV :=
                                (ite_eq_left (by assumption)).symm
                              rw [heq]; exact hJn2
                          · tactic =>
                              have heq : abits = nbBV := (ite_eq_right (by assumption)).symm
                              rw [heq]; exact hJn2
                    · sym =>
                        fsteps
                        · tactic =>
                            have heq : (0 : BitVec 64) = naBV := (ite_eq_left (by assumption)).symm
                            rw [heq]; exact hJn1
                        · tactic =>
                            have heq : maxBits = naBV := (ite_eq_right (by assumption)).symm
                            rw [heq]; exact hJn1
                · ftactic => -- !slvs1_f64_is_finite(abits)
                    clear hmA0 hm' hm1'
                    sym =>
                      fsteps
                      tactic =>
                        rename_i _ pk1 hpk1 _ pk2 hpk2 _ hmS
                        rw [hpk1, hpk2] at hmS
                        exact hQ _ tmps1 resWs1 (outWs.set 2 0x7FF0000000000000#64) _
                          (by decide) (by decide)
                          htL1 hrL1 (by rw [List.length_set, houtL])
                          (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                          (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                          (by simp [List.getD, houtL]) (by fperm hmS)
                          (fun h0 => absurd h0 (by decide))
          · ftactic =>
              have hrEq : r.toNat = P.mEqs := by
                have hnot : ¬(r.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              clear hm1'
              sym =>
                fsteps
                tactic =>
                  rename_i _ pk hpk _ hmS
                  rw [hpk] at hmS
                  refine hQ 0#64 tmps' resWs' (outWs.set 2 maxBits) _
                    (by decide) (by decide) htL' hrL'
                    (by rw [List.length_set, houtL])
                    (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                    (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                    (by simp [List.getD, houtL]) (by fperm hmS)
                    (fun _ => ?_)
                  have hg2 : (outWs.set 2 maxBits).getD 2 0#64 = maxBits := by
                    simp [List.getD, houtL]
                  rw [hg2]
                  exact ⟨hMaxF, hMaxS, hMaxNN, hMaxLe, fun k => hResPre k (by omega)⟩

/-! ## 3. `slvs2_check_guards_wp` (fn 25) -/

public theorem slvs2_check_guards_wp (Γ : Env)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, slvs2CheckGuardsSpec xs m Q X → Func.wp Γ slvs2_check_guards.body xs m Q X := by
  dsimp [slvs2_check_guards]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, useBoxRad, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, hbgT, hValOk, hQ⟩
  unfold Func.wp slvs2_check_guards_body
  have hE := slvs2_validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hfl := (validInput_valid hV).hflags; have hnv := (validInput_valid hV).hnVars
  have hme := (validInput_valid hV).hmEqs; have hnn := (validInput_valid hV).hnNodes
  have hnc := (validInput_valid hV).hnConsts; have hng := (validInput_valid hV).hnGuards
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts slvs2MaxGuards at *
  have hmIn : (array64 inPtr ws ⋆ (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
    by fperm hm
  have hLdFl := inBuf_load_u32 (j := 2) (by omega) hmIn
  have hLdNv := inBuf_load_u32 (j := 3) (by omega) hmIn
  have hLdMe := inBuf_load_u32 (j := 4) (by omega) hmIn
  have hLdNn := inBuf_load_u32 (j := 5) (by omega) hmIn
  have hLdNc := inBuf_load_u32 (j := 6) (by omega) hmIn
  have hLdNg := inBuf_load_u32 (j := 7) (by omega) hmIn
  rw [← hE.2.2.1] at hLdFl; rw [← hE.2.2.2.1] at hLdNv
  rw [← hE.2.2.2.2.1] at hLdMe; rw [← hE.2.2.2.2.2.1] at hLdNn
  rw [← hE.2.2.2.2.2.2.1] at hLdNc; rw [← hE.2.2.2.2.2.2.2.1] at hLdNg
  have hFl64 : (BitVec.ofNat 32 P.flags).setWidth 64 = BitVec.ofNat 64 P.flags :=
    bv32_setWidth64_ofNat P.flags (by omega)
  have hNv64 : (BitVec.ofNat 32 P.nVars).setWidth 64 = BitVec.ofNat 64 P.nVars :=
    bv32_setWidth64_ofNat P.nVars (by omega)
  have hMe64 : (BitVec.ofNat 32 P.mEqs).setWidth 64 = BitVec.ofNat 64 P.mEqs :=
    bv32_setWidth64_ofNat P.mEqs (by omega)
  have hNn64 : (BitVec.ofNat 32 P.nNodes).setWidth 64 = BitVec.ofNat 64 P.nNodes :=
    bv32_setWidth64_ofNat P.nNodes (by omega)
  have hNc64 : (BitVec.ofNat 32 P.nConsts).setWidth 64 = BitVec.ofNat 64 P.nConsts :=
    bv32_setWidth64_ofNat P.nConsts (by omega)
  let resOnlyBV : BitVec 64 := if P.resOnly then 1#64 else 0#64
  let wGuard := 8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) +
    P.nVars + P.mEqs + (if P.resOnly then 0 else P.mEqs * P.mEqs) + P.nVars
  let offG0 : BitVec 64 := BitVec.ofNat 64 (8 * (wGuard - P.nVars))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, by simpa using hLdFl, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNv, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdMe, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNn, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNc, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNg, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine wp_join1_pure resOnlyBV ?_ (fun J1 hJ1 => ?_)
      · intro _
        sym => fsteps_nogrp; ftactic =>
        refine wp_join1_pure offG0 ?_ (fun J2 hJ2 => ?_)
        · intro _
          sym => fsteps_nogrp; ftactic =>
          have hAlNv := bv64_align8_4x P.nVars (by omega)
          let valPtr := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
          have hValPtrEq : scrPtr + 512 +
              (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) = valPtr := by
            rw [hAlNv]; dsimp only [valPtr]; unfold slvs2OffVal slvs2TmpBytes
            rw [BitVec.add_assoc, bv64_val_ptr_add]; rfl
          floop_inv
            (inv := fun (g, ()) ml =>
              ml = m ∧ g.toNat ≤ P.nGuards ∧
              ∀ k : Fin P.nGuards, k.val < g.toNat →
                (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots k)).lo)
            (μ := fun (g, ()) => P.nGuards - g.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, fun k hk => by change k.val < 0 at hk; omega⟩
          · rename_i ih hgLe hPre
            have hngB : P.nGuards ≤ 2048 := hng.1 hbgT
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgLt : g.toNat < P.nGuards := by
                    have hlt : g.toNat < P.nGuards % 2 ^ 32 % 2 ^ 64 := by assumption
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                  have hgBnd : 2 * wGuard + g.toNat < 2 * ws.length := by
                    have hngP : 0 < P.nGuards := by omega
                    have haG := slvs1Align8_div8_mul8 (4 * P.nGuards)
                    have haG2 : 4 * P.nGuards ≤ slvs1Align8 (4 * P.nGuards) := by
                      unfold slvs1Align8; omega
                    simp only [hbgT, hngP, and_self, ↓reduceIte] at hWB
                    dsimp only [wGuard]; omega
                  have hLdG := inBuf_load_u32_at (w0 := wGuard) (j := g.toNat) hgBnd hmIn
                  have hPG : inPtr + (offG0 + 8#64 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                      4#64 * g) = inPtr + BitVec.ofNat 64 (8 * wGuard + 4 * g.toNat) := by
                    rw [hNv64]; dsimp only [offG0]
                    have hw : wGuard - P.nVars + P.nVars = wGuard := by dsimp only [wGuard]; omega
                    rw [bv64_guard_idx, hw]
                  rw [← hPG] at hLdG
                  refine ⟨_, by simpa using hLdG, ?_⟩; sym => fsteps_nogrp; ftactic =>
                  let grFin : Fin P.nNodes := P.guardRoots ⟨g.toNat, hgLt⟩
                  have hGrEq : slvs1GetU32 ws wGuard g.toNat = grFin.val := by
                    have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hbgT ⟨g.toNat, hgLt⟩
                    dsimp only at h1; rw [ite_eq_left hbgT] at h1
                    have hwg : (8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 +
                        slvs1Align8 (4 * P.mEqs) / 8 + P.nVars + P.mEqs +
                        (if P.resOnly = true then 0 else P.mEqs * P.mEqs)) + P.nVars = wGuard := by
                      dsimp only [wGuard]; omega
                    rw [hwg] at h1; exact h1.symm
                  have hGrLt : grFin.val < P.nNodes := grFin.isLt
                  have hGr64 : (BitVec.ofNat 32 (slvs1GetU32 ws wGuard g.toNat)).setWidth 64 =
                      BitVec.ofNat 64 grFin.val := by
                    rw [hGrEq]; exact bv32_setWidth64_ofNat grFin.val (by omega)
                  have hValGrOk := hValOk grFin hGrLt
                  have hRdGr := scr_read_val hm (j := grFin.val) (by rw [hLens.2.2.1]; exact hGrLt)
                    hValGrOk.1
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  have hPVg : scrPtr + 512 +
                      (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                      (BitVec.ofNat 32 (slvs1GetU32 ws wGuard g.toNat)).setWidth 64 * 16 =
                      valPtr + BitVec.ofNat 64 (16 * grFin.val) := by
                    rw [hValPtrEq, hGr64, bv64_mul16_comm]
                  rw [hPVg]
                  refine hSgn _ m _ X ⟨_, _, hRdGr, hm, fun rc _ hsgnP _ => ?_⟩
                  sym =>
                    fsteps_nogrp
                    · tactic => decide
                    · tactic => decide
                    · tactic => exact fun h0 => absurd h0 (by decide)
                    · tactic =>
                        have hg1 : (g + 1).toNat = g.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hg1]; omega
                    · tactic =>
                        have hpos := (brep_fb64_sgn_pos_lo (hsgnP hc)).2
                        have hg1 : (g + 1).toNat = g.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        exact ⟨rfl, by rw [hg1]; omega, fun k hk => by
                          rw [hg1] at hk
                          by_cases hke : k.val = g.toNat
                          · have hkf : k = ⟨g.toNat, hgLt⟩ := Fin.ext hke
                            rw [hkf]; exact hpos
                          · exact hPre k (by omega)⟩
              · tactic => decide
              · tactic => decide
              · tactic =>
                  have hgEq : g.toNat = P.nGuards := by
                    have hnot : ¬(g.toNat < P.nGuards % 2 ^ 32 % 2 ^ 64) := by assumption
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
                  exact fun _ k => hPre k (by omega)
        · have hAlMe := bv64_align8_4x P.mEqs (by omega)
          have ha8 := slvs1Align8_div8_mul8 (4 * P.mEqs)
          sym =>
            fsteps
            · tactic =>
                have hroF : P.resOnly = false := by
                  by_cases hro : P.resOnly = true
                  · exfalso; dsimp only [resOnlyBV] at hc; rw [ite_eq_left hro] at hc
                    exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hc
                  · exact Bool.eq_false_iff.mpr hro
                have heq : 64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                    2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                    8 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 *
                      (BitVec.ofNat 32 P.mEqs).setWidth 64 = offG0 := by
                  rw [hNn64, hNc64, hAlMe, ← ha8, hNv64, hMe64, bv64_guard_off1]
                  dsimp only [offG0, wGuard]; rw [hroF, ite_eq_right (by decide)]
                  congr 1; omega
                rw [heq]; exact hJ2
            · tactic =>
                have hroT : P.resOnly = true := by
                  by_cases hro : P.resOnly = true
                  · exact hro
                  · exfalso; dsimp only [resOnlyBV] at hc; rw [ite_eq_right hro] at hc
                    exact hc rfl
                have heq : 64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                    2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                    8 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 = offG0 := by
                  rw [hNn64, hNc64, hAlMe, ← ha8, hNv64, hMe64, bv64_guard_off0]
                  dsimp only [offG0, wGuard]; rw [ite_eq_left hroT]
                  congr 1; omega
                rw [heq]; exact hJ2
      · sym =>
          fsteps
          · tactic =>
              have hroT : P.resOnly = true := by
                rw [hFl64] at hc; rw [hfl.2.1]; exact flags_bit1_ne_zero hfl.1 hc
              have heq : (1 : BitVec 64) = resOnlyBV := (ite_eq_left hroT).symm
              rw [heq]; exact hJ1
          · tactic =>
              have hroF : P.resOnly = false := by
                rw [hFl64] at hc
                rw [hfl.2.1]; exact (flags_bit1_eq_zero hfl.1).mp hc
              have heq : (0 : BitVec 64) = resOnlyBV :=
                (ite_eq_right (by rw [hroF]; decide)).symm
              rw [heq]; exact hJ1

#assert_std3 slvs2_check_residuals_wp
#assert_std3 slvs2_check_guards_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp
