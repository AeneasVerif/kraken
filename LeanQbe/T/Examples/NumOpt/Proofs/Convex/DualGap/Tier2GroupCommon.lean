/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupCommon`: Shared Tier-2 `bwen_group_conj_hi` Helpers & Case 1

Provides the shared framing wrappers (`t2_iv_dot_and_norm_grp_wp`, `t2_iv_norm_enclose_grp_wp`,
`t2_coord_conj_gen_grp_wp`), shared KKT perturbation & rounding lemmas (`t2_w_sub_step`,
`t2_conj_acc_step`, `t2_coord_kkt_perturb`, `t2_optConjCoord_le_softSq_div_two_rho`,
`t2_v_err_le_ident`, `t2_vmid_err`), and Case 1 (`t2_case1_bwen_comp_wp`, `<= std3`, zero
`maxHeartbeats` overrides), reused by `Tier2GroupElitComp` and `Tier2GroupSglComp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Unconditional `iv_norm_enclose_pair` Tier-2 Spec, Context & Framing Helpers -/

/-- Unconditional `return true` completeness contract for `iv_norm_enclose_pair` when
`a20 + etaN ≤ 2^800` (`<= std3`). -/
@[expose] public def ivNormEnclosePairT2CompSpec : Spec [f64, f64, f64, i64, i64] [.bool] :=
  fun (inv1mcHi, ctHi, etaN, loPtr, hiPtr, ()) m Q _ =>
    ∃ (s0 a20 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr s0 ⋆ cell64 hiPtr a20 ⋆ R) m ∧
      f64IsFinite s0 = true ∧ (f64ValRat s0).abs ≤ pow2Z 880 ∧
      f64IsFinite a20 = true ∧ 0 ≤ f64ValRat a20 ∧
      f64IsFinite inv1mcHi = true ∧ 0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ 2 ∧
      f64IsFinite ctHi = true ∧ 0 ≤ f64ValRat ctHi ∧ f64ValRat ctHi ≤ pow2Z 450 ∧
      f64IsFinite etaN = true ∧ 0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ pow2Z 450 ∧
      f64ValRat a20 + f64ValRat etaN ≤ pow2Z 800 ∧
      ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        f64IsFinite lo' = true → f64IsFinite hi' = true →
        (∃ errHi ca : BitVec 64,
          f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
          f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
          f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat errHi ∧
          f64ValRat lo' ≤ f64ValRat s0 - f64ValRat errHi ∧
          f64ValRat s0 + f64ValRat errHi ≤ f64ValRat hi') →
        (∀ Ca : Rat, 0 ≤ Ca →
          f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca →
          let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
          errBd ≤ pow2Z 880 →
          f64ValRat s0 - errBd - 4 * u64 * ((f64ValRat s0).abs + errBd) - 4 * eta64 ≤
            f64ValRat lo' ∧
          f64ValRat hi' ≤ f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) +
            4 * eta64) →
        Q (true, ()) m'

/-- `iv_norm_enclose_pair` satisfies `ivNormEnclosePairT2CompSpec` (unconditionally returns `true`,
`<= std3`, zero `maxHeartbeats` overrides). -/
public theorem iv_norm_enclose_pair_t2_comp_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiCompSpec) :
    ∀ xs m Q X, ivNormEnclosePairT2CompSpec xs m Q X →
      Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨s0, a20, R, hm, hs0F, hs0Abs, ha20F, ha20NN, hinvF, hinvNN, hinvLe2,
      hctF, hctNN, hctBd, hetaF, hetaNN, hetaBd, ha2Eta800, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body
  have ha2Eta880 : f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 :=
    Rat.le_trans ha2Eta800 (pow2Z_le_of_le (by omega))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (a20, inv1mcHi, ctHi, etaN, ())) rfl
        (hNormErr (a20, inv1mcHi, ctHi, etaN, ()) mem _ X
          ⟨ha20F, ha20NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd,
            hetaF, hetaNN, hetaBd, ha2Eta880, fun errHi herrF hErrSound hErrUb => ?_⟩)
      have herr900 : (f64ValRat errHi).abs ≤ pow2Z 900 := by
        obtain ⟨ca, _, hcaNN, _, herrGe⟩ := hErrSound
        have herrNN : 0 ≤ f64ValRat errHi := by have := Rat.mul_nonneg hctNN hcaNN; grind
        have hCaSq : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq (pow2Z 401) := by
          have hm1 := rat_mul_le_mul_nn hinvNN (by grind) hinvLe2 ha2Eta800
          have h1 : 2 * pow2Z 800 = pow2Z 801 := (pow2Z_add_one 800).symm
          have h2 : ratSq (pow2Z 401) = pow2Z 802 := by unfold ratSq; rw [← pow2Z_add]; rfl
          rw [h1] at hm1; rw [h2]; exact Rat.le_trans hm1 (pow2Z_le_of_le (by omega))
        have hUb := hErrUb (pow2Z 401) (Rat.le_of_lt (pow2Z_pos 401)) hCaSq
        have ht1 : 2 * f64ValRat ctHi * pow2Z 401 ≤ pow2Z 852 := by
          have h1 :=
            pow2Z_mul_le_z hctNN (Rat.le_of_lt (pow2Z_pos 401)) hctBd Rat.le_refl
            (by omega : (450 : Int) + 401 ≤ 851)
          have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 2)
          have h852 := pow2Z_add_one 851; grind
        have ht2 : 2 * f64ValRat etaN ≤ pow2Z 852 := by
          have := Rat.mul_le_mul_of_nonneg_left hetaBd (by decide : (0 : Rat) ≤ 2)
          have h451 := pow2Z_add_one 450; have := pow2Z_le_of_le (show (451 : Int) ≤ 852 by omega);
            grind
        have ht3 : 16 * f64ValRat ctHi * pow2Z (-537) ≤ pow2Z 852 := by
          have h1 :=
            pow2Z_mul_le_z hctNN (Rat.le_of_lt (pow2Z_pos (-537))) hctBd Rat.le_refl
            (by omega : (450 : Int) + (-537) ≤ -87)
          have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 16)
          have h83 : (16 : Rat) * pow2Z (-87) = pow2Z (-83) := by
            rw [show (-83 : Int) = ((4 : Nat) : Int) + (-87) by omega, pow2Z_add, pow2Z_nat_eq 4];
              grind
          have := pow2Z_le_of_le (show (-83 : Int) ≤ 852 by omega); grind
        have ht4 : 16 * eta64 ≤ pow2Z 852 := by
          unfold eta64; have h1 : (16 : Rat) * pow2Z (-1075) = pow2Z (-1071) := by
            rw [show (-1071 : Int) = ((4 : Nat) : Int) + (-1075) by omega, pow2Z_add,
              pow2Z_nat_eq 4]; grind
          rw [h1]; exact pow2Z_le_of_le (by omega)
        have h854 : pow2Z 854 = 4 * pow2Z 852 := by
          rw [show (854 : Int) = ((2 : Nat) : Int) + 852 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
        rw [rat_abs_of_nn herrNN]
        exact Rat.le_trans hUb (Rat.le_trans (by
          grind only : _ ≤
          pow2Z 854) (pow2Z_le_of_le (by omega)))
      have hsubAbs : (f64ValRat s0 - f64ValRat errHi).abs ≤ pow2Z 950 := by
        have h1 := rat_abs_add_le (f64ValRat s0) (-f64ValRat errHi)
        rw [rat_abs_neg,
          show f64ValRat s0 + -f64ValRat errHi = f64ValRat s0 - f64ValRat errHi by grind] at h1
        have h880 : pow2Z 880 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
        have h901 := pow2Z_add_one 900
        exact Rat.le_trans (by
          grind only : (f64ValRat s0 - f64ValRat errHi).abs ≤
          pow2Z 901) (pow2Z_le_of_le (by omega))
      have haddAbs : (f64ValRat s0 + f64ValRat errHi).abs ≤ pow2Z 950 := by
        have h1 := rat_abs_add_le (f64ValRat s0) (f64ValRat errHi)
        have h880 : pow2Z 880 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
        have h901 := pow2Z_add_one 900
        exact Rat.le_trans (by
          grind only : (f64ValRat s0 + f64ValRat errHi).abs ≤
          pow2Z 901) (pow2Z_le_of_le (by omega))
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine head_wp_call (vs := (s0, errHi, ())) rfl
              (hSubLo (s0, errHi, ()) mem _ X ⟨hs0F, herrF, hsubAbs, fun vLo hvLoF hvLoGe hvLoLe =>
                ?_⟩)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (s0, errHi, ())) rfl
                  (hAddHi (s0, errHi, ()) mem _ X ⟨hs0F, herrF, haddAbs,
                    fun vHi hvHiF hvHiGe hvHiLe => ?_⟩)
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      obtain ⟨ca, hcaF, hcaNN, hcaSq, herrGe⟩ := hErrSound
                      have herrNN : 0 ≤ f64ValRat errHi := by
                        have := Rat.mul_nonneg hctNN hcaNN;
                        grind
                      refine hQ vLo vHi _ (by framecalc) hvLoF hvHiF
                        ⟨errHi, ca, herrF, hcaF, hcaNN, hcaSq, herrGe, hvLoLe, hvHiGe⟩
                        fun Ca hCaNN hCaSq hBd => ?_
                      have hUb := hErrUb Ca hCaNN hCaSq
                      have hsubAbsLe : (f64ValRat s0 - f64ValRat errHi).abs ≤
                          (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
                            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) := by
                        have htri := rat_abs_add_le (f64ValRat s0) (-f64ValRat errHi)
                        rw [rat_abs_neg, rat_abs_of_nn herrNN,
                          show f64ValRat s0 + -f64ValRat errHi = f64ValRat s0 -
                            f64ValRat errHi by grind] at htri
                        grind
                      have haddAbsLe : (f64ValRat s0 + f64ValRat errHi).abs ≤
                          (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
                            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) := by
                        have htri := rat_abs_add_le (f64ValRat s0) (f64ValRat errHi)
                        rw [rat_abs_of_nn herrNN] at htri; grind
                      have hm1 := Rat.mul_le_mul_of_nonneg_left hsubAbsLe (by
                        have := u64_pos;
                        grind : 0 ≤ 4 * u64)
                      have hm2 := Rat.mul_le_mul_of_nonneg_left haddAbsLe (by
                        have := u64_pos;
                        grind : 0 ≤ 4 * u64)
                      exact ⟨by grind, by grind⟩
                  · tactic => exact False.elim (not_iv_is_finite_false hvHiF (by assumption))
                  · tactic => exact False.elim (not_iv_is_finite_false hvLoF (by assumption))

#assert_std3 iv_norm_enclose_pair_t2_comp_wp

public structure T2NormCtx {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (θ : RVec P.n) (tauHi etaN inv1mcHi ctHi : BitVec 64) where
  htauNN : 0 ≤ f64ValRat tauHi
  htauSqUb : ratSq (f64ValRat tauHi) ≤
    2 * (P.n : Rat) * ratSq T2.boxReg.M_rHat + 300 * (P.n : Rat) * eta64
  hinvF : f64IsFinite inv1mcHi = true
  hinvNN : 0 ≤ f64ValRat inv1mcHi
  hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2
  hetaF : f64IsFinite etaN = true
  hetaNN : 0 ≤ f64ValRat etaN
  hetaUb : f64ValRat etaN ≤ 14 * (P.n : Rat) * eta64
  heta450 : f64ValRat etaN ≤ pow2Z 450
  hctF : f64IsFinite ctHi = true
  hctNN : 0 ≤ f64ValRat ctHi
  hctUb : f64ValRat ctHi ≤ 2 * (P.n : Rat) * u64 * f64ValRat tauHi + 4 * eta64
  hct450 : f64ValRat ctHi ≤ pow2Z 450
  hNorm : NormDotCtx P.n θ inv1mcHi ctHi etaN

public theorem bwenCertOutMem_split_tmp_t2 (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        BwenCertOutRest outPtr s) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords BwenCertOutRest
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair]; sep_perm

public theorem bwenCertOutMem_join_tmp_t2 (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆ BwenCertOutRest outPtr s) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp_t2 outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

public theorem probMem_col_slice_t2 {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have haddr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hjnLt : j.toNat * P.n < 2 ^ 41 := by
      have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]
  rw [haddr]; unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by sep_perm)⟩

public theorem dot_col_eq_xtVec_t2 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} (hVal : ValidatedProb ps pb P) (j : Nat) (hj : j < P.p) :
    let aVec : RVec ps.n.toNat := fun i =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD i.val 0#64)
    let bVec : RVec ps.n.toNat := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    dot aVec bVec = P.xtVec θ ⟨j, hj⟩ ∧
    normSq aVec = normSq (fun i : Fin P.n => P.X i ⟨j, hj⟩) ∧
    finSum (fun i : Fin ps.n.toNat => (aVec i * bVec i).abs) =
      finSum (fun i : Fin P.n => (P.X i ⟨j, hj⟩ * θ i).abs) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit : j * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have hcol : ∀ (m : Nat) (hm : m < P.n),
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD m 0#64) = P.X ⟨m, hm⟩ ⟨j, hj⟩ := by
    intro m hm
    rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
      getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
    exact (hX ⟨m, hm⟩ ⟨j, hj⟩).2
  have hsumEq : ∀ (f1 : Fin ps.n.toNat → Rat) (f2 : Fin P.n → Rat),
      (∀ (m : Nat) (hm1 : m < ps.n.toNat) (hm2 : m < P.n), f1 ⟨m, hm1⟩ = f2 ⟨m, hm2⟩) →
      finSum f1 = finSum f2 := fun f1 f2 hf => by
    rw [finSum_eq_foldl_range f1 (fun k => if hk : k < ps.n.toNat then f1 ⟨k, hk⟩ else 0)
      (fun i => by simp [i.isLt]),
      finSum_eq_foldl_range f2 (fun k => if hk : k < P.n then f2 ⟨k, hk⟩ else 0)
      (fun i => by simp [i.isLt])]
    have hrange : List.range ps.n.toNat = List.range P.n := congrArg List.range hPn
    rw [hrange]
    have aux : ∀ m, m ≤ P.n →
        (List.range m).foldl (fun acc k => acc + if hk : k < ps.n.toNat then f1 ⟨k, hk⟩ else 0) 0 =
        (List.range m).foldl (fun acc k => acc + if hk : k < P.n then f2 ⟨k, hk⟩ else 0) 0 := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil, show m < P.n by omega,
          show m < ps.n.toNat by omega,
          ↓reduceDIte, hf m (by omega) (by omega)]
    exact aux P.n (Nat.le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · unfold dot UnifiedProb.xtVec UnifiedProb.col
    exact hsumEq _ _ fun m _ hm2 => by dsimp only; rw [hcol m hm2]
  · unfold normSq
    exact hsumEq _ _ fun m _ hm2 => by dsimp only; rw [hcol m hm2]
  · exact hsumEq _ _ fun m _ hm2 => by dsimp only; rw [hcol m hm2]

/-- Completeness wrapper for `iv_dot_and_norm_f64` inside `bwen_group_conj_hi`: unconditionally
returns `true`! -/
public theorem t2_iv_dot_and_norm_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    {probPtr betaPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64,
      ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hk : ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let a : RVec P.n := fun i => P.X i ⟨j.toNat, hj⟩
      f64IsFinite out'.tmp_lo = true → f64IsFinite out'.tmp_hi = true → 0 ≤ f64ValRat out'.tmp_hi →
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat out'.tmp_lo - P.xtVec θ ⟨j.toNat, hj⟩).abs ≤
          (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * θ i).abs) + c_eta * eta64) →
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat out'.tmp_hi - normSq a).abs ≤
          (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64) →
      wp Γ Q X (k (true, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_and_norm_f64" args k) m := by
  have hm := mem_of_grpFlat hf; have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hn1 := P.hn.1; have hnM := P.hn.2
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
  have hMrH422 := regime_M_rHat_le_422 T2.boxReg
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hnM
  have hMX100 : T2.R.M_X ≤ pow2Z 100 := T2.R.hNoOverflow.1
  have hMdv870 : (ps.n.toNat : Rat) * T2.R.M_X * T2.boxReg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 :=
      pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMX hn20 hMX100 (by omega : (20 : Int) + 100 ≤ 120)
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.boxReg.M_rHat_nonneg
      h1 hMrH422 (by omega : (120 : Int) + 422 ≤ 542)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hMxx870 : (ps.n.toNat : Rat) * T2.R.M_X * T2.R.M_X ≤ pow2Z 870 := by
    rw [hPn]
    have h1 :=
      pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMX hn20 hMX100 (by omega : (20 : Int) + 100 ≤ 120)
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.hMX
      h1 hMX100 (by omega : (120 : Int) + 100 ≤ 220)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hmDot : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp_t2] at hm; exact sep_cast hm (by sep_perm)
  refine head_wp_call hargs (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
    outPtr + 40#64, ()) m _ X
    ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    outL.tmp_lo, outL.tmp_hi, _, T2.R.M_X, T2.boxReg.M_rHat, hmDot, ?_,
    by simp [List.length_take, List.length_drop, hPn]; omega, by omega, by omega, by omega,
    T2.R.hMX, T2.boxReg.M_rHat_nonneg, hMdv870, hMxx870, ?_,
      fun s' a2' m' hm' hsF ha2F ha2NN hS hX => ?_⟩)
  · intro mR hmR
    exact ⟨probMem_col_slice_t2 (R := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)
        (sep_cast hmR (by sep_perm)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutRest outPtr outL ⋆ R, sep_cast hmR (by sep_perm)⟩⟩
  · intro i
    have hXval := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, by omega⟩ ⟨j.toNat, hj⟩
    have hget : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
        pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
      rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
        getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
    rw [hget, hXval.2]
    exact ⟨hXval.1, T2.R.hX ⟨i.val, by omega⟩ ⟨j.toNat, hj⟩,
      (hThetaBd ⟨i.val, by omega⟩).1, (hThetaBd ⟨i.val, by omega⟩).2⟩
  · let out' : BwenCertOutStruct := { outL with tmp_lo := s', tmp_hi := a2' }
    have hmRe : (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' := by
      rw [← bwenCertOutMem_join_tmp_t2 outPtr outL s' a2']; exact sep_cast hm' (by sep_perm)
    obtain ⟨hdotEq, hnsEq, habsEq⟩ := dot_col_eq_xtVec_t2 (thetaWs := thetaWs) hVal j.toNat hj
    rw [hdotEq, habsEq, hPn] at hS; rw [hnsEq, hPn] at hX
    exact hk out' m' hPres (grpFlat_of_mem hmRe) hsF ha2F ha2NN hS hX

/-- Completeness wrapper for `iv_norm_enclose_pair` inside `bwen_group_conj_hi`: unconditionally
returns `true` with `vLo ≤ (X^T θ)_j ≤ vHi` and `vHi - vLo ≤ 2 * T2.boxReg.δ_dual_v`! -/
public theorem t2_iv_norm_enclose_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    {probPtr betaPtr thetaPtr outPtr tauHi etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {j : Nat} (hj : j < P.p)
    {args : Tup (Arg Val) [f64, f64, f64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hThetaBd : ∀ i : Fin P.n, (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hsF : f64IsFinite outL.tmp_lo = true) (ha2F : f64IsFinite outL.tmp_hi = true)
    (ha2NN : 0 ≤ f64ValRat outL.tmp_hi)
    (hS : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_lo - P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j, hj⟩).abs ≤
        (ratPow (1 + u64) d - 1) *
          finSum (fun i =>
            (P.X i ⟨j, hj⟩ * f64ValRat (thetaWs.getD i.val 0#64)).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_hi - normSq (fun i => P.X i ⟨j, hj⟩)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i => P.X i ⟨j, hj⟩) + c_eta * eta64)
    (hk : ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      f64IsFinite out'.tmp_lo = true → f64IsFinite out'.tmp_hi = true →
      f64ValRat out'.tmp_lo ≤ P.xtVec θ ⟨j, hj⟩ →
      P.xtVec θ ⟨j, hj⟩ ≤ f64ValRat out'.tmp_hi →
      f64ValRat out'.tmp_hi - f64ValRat out'.tmp_lo ≤ 2 * T2.boxReg.δ_dual_v →
      wp Γ Q X (k (true, ())) m') :
    wp Γ Q X (Expr.call "iv_norm_enclose_pair" args k) m := by
  have hm := mem_of_grpFlat hf
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hFP0 := grpComp_fast_path_width T2.boxReg (j := ⟨j, hj⟩) (θ := θ)
    (s0 := outL.tmp_lo) (a20 := outL.tmp_hi) (inv1mcHi := inv1mcHi) (ctHi := ctHi)
    (etaN := etaN) (tauHi := tauHi) (lo' := 0#64) (hi' := 0#64) hThetaBd hCtx.htauNN hCtx.htauSqUb
    hCtx.hinvNN hCtx.hinv32 hCtx.hetaNN hCtx.hetaUb hCtx.hctNN hCtx.hctUb ha2NN hS hX
  have ha2Eta800 : f64ValRat outL.tmp_hi + f64ValRat etaN ≤ pow2Z 800 := by
    obtain ⟨d, c_eta, hd, hc, hXerr⟩ := hX
    have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
    have hpow2 : ratPow (1 + u64) d ≤ 2 := by
      have aux : ∀ k : Nat,
        (k : Rat) * u64 ≤ 1 / 4 → ratPow (1 + u64) k ≤ 1 + 2 * (k : Rat) * u64 := by
        intro k; induction k with
        | zero => intro _; unfold ratPow; simp only [show ((0 : Nat) : Rat) = 0 from rfl]; grind
        | succ k ih =>
          intro hk
          have hk' : (k : Rat) * u64 ≤ 1 / 4 := by
            have hle : (k : Rat) ≤ ((k + 1 : Nat) : Rat) :=
              Rat.natCast_le_natCast.mpr (Nat.le_succ k)
            have := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt u64_pos); grind
          have hp := ih hk'
          have hstep : ratPow (1 + u64) (k + 1) = (1 + u64) * ratPow (1 + u64) k := rfl
          have hm := Rat.mul_le_mul_of_nonneg_left hp (by have := u64_pos; grind : 0 ≤ 1 + u64)
          have hu2 : 2 * (k : Rat) * u64 * u64 ≤ u64 := by
            have := Rat.mul_le_mul_of_nonneg_right hk' (Rat.le_of_lt u64_pos); have := u64_pos;
              grind
          have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
          rw [hstep, hcast]; grind
      have hdu : (d : Rat) * u64 ≤ 1 / 4 := by
        have hd20 : (d : Rat) ≤ pow2Z 20 := Rat.le_trans (Rat.natCast_le_natCast.mpr hd) hn20
        have hm :=
          pow2Z_mul_le_z Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hd20 u64_le_pow2Z_z
          (by omega : (20 : Int) + (-53) ≤ -33)
        rw [show (1 : Rat) / 4 = pow2Z (-2) by
          rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
        exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
      have := aux d hdu; grind
    have hns : normSq (fun i : Fin P.n => P.X i ⟨j, hj⟩) ≤ pow2Z 220 := by
      have h1 : normSq (fun i : Fin P.n => P.X i ⟨j, hj⟩) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
        unfold normSq; rw [← finSum_const (n := P.n)]
        exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX];
          exact T2.R.hX i ⟨j, hj⟩)
      have hsq : ratSq T2.R.M_X ≤ pow2Z 200 := by
        unfold ratSq;
          exact pow2Z_mul_le_z T2.R.hMX T2.R.hMX T2.R.hNoOverflow.1 T2.R.hNoOverflow.1 (by omega)
      exact Rat.le_trans h1 (pow2Z_mul_le_z Rat.natCast_nonneg (ratSq_nonneg _) hn20 hsq (by omega))
    have hceta : c_eta * eta64 ≤ pow2Z 220 := by
      have hrpNN : 0 ≤ ratPow (1 + u64) d := by
        have aux : ∀ k, 0 ≤ ratPow (1 + u64) k := fun k => by
          induction k with
          | zero => unfold ratPow; decide
          | succ k ih => exact Rat.mul_nonneg (by have := u64_pos; grind) ih
        exact aux d
      have h1 : c_eta ≤ 2 * pow2Z 20 := by
        have hm := rat_mul_le_mul_nn (Rat.natCast_nonneg (a := P.n)) hrpNN hn20 hpow2; grind only
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
      have h3 : 2 * pow2Z 20 * eta64 = pow2Z (-1054) := by
        unfold eta64; rw [show (2 : Rat) * pow2Z 20 * pow2Z (-1075) = pow2Z 21 * pow2Z (-1075) by
          have h21 := pow2Z_add_one 20; rw [show (21 : Int) = 20 + 1 by omega, h21], ← pow2Z_add];
            rfl
      exact Rat.le_trans h2 (by rw [h3]; exact pow2Z_le_of_le (by omega))
    have h1 := rat_abs_le_iff.mp hXerr
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_right (by
      grind : ratPow (1 + u64) d - 1 ≤
      1) (normSq_nonneg (fun i : Fin P.n => P.X i ⟨j, hj⟩))
    have ha2Le : f64ValRat outL.tmp_hi ≤ 3 * pow2Z 220 := by grind only
    have he450 : f64ValRat etaN ≤ pow2Z 450 := hCtx.heta450
    have h222 : 3 * pow2Z 220 ≤ pow2Z 450 := by
      have hA : pow2Z 222 = 4 * pow2Z 220 := by
        rw [show (222 : Int) = ((2 : Nat) : Int) + 220 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      have := pow2Z_pos 220;
        exact Rat.le_trans (by grind only : 3 * pow2Z 220 ≤ pow2Z 222) (pow2Z_le_of_le (by omega))
    have h451 := pow2Z_add_one 450
    exact Rat.le_trans (by
      grind only : f64ValRat outL.tmp_hi + f64ValRat etaN ≤
      pow2Z 451) (pow2Z_le_of_le (by omega))
  have hmEnc : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp_t2] at hm; exact sep_cast hm (by sep_perm)
  refine head_wp_call hargs (hEncPair (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64,
    ()) m _ X
    ⟨outL.tmp_lo, outL.tmp_hi, _, hmEnc,
      hsF, hFP0.1, ha2F, ha2NN, hCtx.hinvF, hCtx.hinvNN, by have := hCtx.hinv32; grind,
      hCtx.hctF, hCtx.hctNN, hCtx.hct450, hCtx.hetaF, hCtx.hetaNN, hCtx.heta450, ha2Eta800,
      fun lo' hi' m' hm' hloF hhiF ⟨errHi, ca, _, hcaF, hcaNN, hcaSq, herrLe, hloLe0, hhiGe0⟩ hUb =>
        ?_⟩)
  let out' : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
  have hmRe : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
      BwenCertOutMem outPtr out' ⋆ R) m' := by
    rw [← bwenCertOutMem_join_tmp_t2 outPtr outL lo' hi']; exact sep_cast hm' (by sep_perm)
  have ⟨hloLe, hhiGe⟩ :=
    norm_dot_enclosure_of_ctx hCtx.hNorm hS hX ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩ hloLe0 hhiGe0
  have hFP := grpComp_fast_path_width T2.boxReg (j := ⟨j, hj⟩) (θ := θ)
    (s0 := outL.tmp_lo) (a20 := outL.tmp_hi) (inv1mcHi := inv1mcHi) (ctHi := ctHi)
    (etaN := etaN) (tauHi := tauHi) (lo' := lo') (hi' := hi') hThetaBd hCtx.htauNN hCtx.htauSqUb
    hCtx.hinvNN hCtx.hinv32 hCtx.hetaNN hCtx.hetaUb hCtx.hctNN hCtx.hctUb ha2NN hS hX
  exact hk out' m' hPres (grpFlat_of_mem hmRe) hloF hhiF hloLe hhiGe (hFP.2.2 hUb)

/-- Completeness wrapper for `bwen_coord_conj_hi_p` at generalized Tier-2 bounds
`(T2.M_w_v, T2.δ_w_v)` (`<= std3`). -/
public theorem t2_coord_conj_gen_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    {probPtr betaPtr thetaPtr outPtr j wLo wHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, j, wLo, wHi, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hwloF : f64IsFinite wLo = true) (hwhiF : f64IsFinite wHi = true)
    (w : Rat) (hwAbs : w.abs ≤ T2.M_w_v)
    (hwloLe : f64ValRat wLo ≤ w) (hwhiGe : w ≤ f64ValRat wHi)
    (hWidth : f64ValRat wHi - f64ValRat wLo ≤ 2 * T2.δ_w_v)
    (hk : ∀ (cj : BitVec 64),
      f64IsFinite cj = true →
      (∀ w' z : Rat, f64ValRat wLo ≤ w' → w' ≤ f64ValRat wHi →
        loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
        w' * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
      T2.toBwen.conjCoord ⟨j.toNat, hj⟩ w ≤ f64ValRat cj →
      f64ValRat cj ≤ T2.toBwen.conjCoord ⟨j.toNat, hj⟩ w + T2.δ_conj_t2 →
      wp Γ Q X (k (cj, ())) m) :
    wp Γ Q X (Expr.call "bwen_coord_conj_hi_p" args k) m := by
  have hm := mem_of_grpFlat hf
  have hpb := t2_pow2_bounds T2
  obtain ⟨_, _, _, _, _, _, hMwv0, hMwv347, hδwv0, hδwv317, _, _, _, _, _, _, _, _⟩ := hpb
  refine head_wp_call hargs (hCoord (probPtr, j, wLo, wHi, ()) m _ X
    ⟨ps, pb, P, T2.loVal, T2.hiVal, T2.hlo, T2.hhi, T2.hcurv, T2.boxReg, hj, w, T2.M_w_v, T2.δ_w_v,
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
      sep_cast hm (by sep_perm), hVal, T2.rhoWellSep, hMwv0,
      Rat.le_trans hMwv347 (pow2Z_le_of_le (by omega)),
      hδwv0, Rat.le_trans hδwv317 (pow2Z_le_of_le (by omega)),
      hwloF, hwhiF, hwAbs, hwloLe, hwhiGe, hWidth, hk⟩)

/-! ## 2. Shared Tier-2 Pure Rounding & KKT Perturbation Lemmas -/

public theorem t2_xtVec_abs_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {θ : RVec P.n} (hθBd : ∀ i : Fin P.n, (θ i).abs ≤ T2.boxReg.M_rHat) (j : Fin P.p) :
    (P.xtVec θ j).abs ≤ T2.boxReg.M_dual_v := by
  unfold UnifiedProb.xtVec UnifiedProb.col dot BwenBoxRegime.M_dual_v
  have h1 := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j * θ i); unfold l1Norm at h1
  have h2 : finSum (fun i : Fin P.n => (P.X i j * θ i).abs) ≤
      finSum (fun _ : Fin P.n => T2.R.M_X * T2.boxReg.M_rHat) :=
    finSum_le fun i => by
      rw [rat_abs_mul];
        exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j) (hθBd i)
  rw [finSum_const] at h2
  have hmul : (P.n : Rat) * (T2.R.M_X * T2.boxReg.M_rHat) =
    (P.n : Rat) * T2.R.M_X * T2.boxReg.M_rHat := by grind
  change (finSum fun i => P.X i j * θ i).abs ≤ (P.n : Rat) * T2.R.M_X * T2.boxReg.M_rHat; grind only

public theorem t2_δdv_le_quarter_Mdv {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.boxReg.δ_dual_v ≤ (1 / 4) * T2.boxReg.M_dual_v + 1 / 4 := by
  obtain ⟨_, hMrH222, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have h256nu : 256 * (P.n : Rat) * u64 ≤ 1 / 4 := by
    have h1 : 256 * (P.n : Rat) ≤ pow2Z 28 := by
      have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 256)
      have h28 : (256 : Rat) * pow2Z 20 = pow2Z 28 := by
        rw [show (28 : Int) = ((8 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
      grind only
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.n);
      grind) (Rat.le_of_lt u64_pos)
      h1 u64_le_pow2Z_z (by omega : (28 : Int) + (-53) ≤ -25)
    have hq : pow2Z (-25) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind only
  have ht1 : 256 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X * T2.boxReg.M_rHat) ≤
      (1 / 4) * T2.boxReg.M_dual_v := by
    have heq : 256 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X * T2.boxReg.M_rHat) =
        (256 * (P.n : Rat) * u64) * T2.boxReg.M_dual_v := by
      unfold BwenBoxRegime.M_dual_v; change _ = _ * ((P.n : Rat) * T2.R.M_X * T2.boxReg.M_rHat);
        grind
    rw [heq]; exact Rat.mul_le_mul_of_nonneg_right h256nu T2.boxReg.M_dual_v_nonneg
  have ht2 : 256 * (P.n : Rat) * (P.n : Rat) * u64 *
      ((T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537)) ≤ 1 / 8 := by
    have hn2 : (P.n : Rat) * (P.n : Rat) ≤ pow2Z 40 :=
      pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (by omega)
    have h256n2 : 256 * ((P.n : Rat) * (P.n : Rat)) ≤ pow2Z 48 := by
      have := Rat.mul_le_mul_of_nonneg_left hn2 (by decide : (0 : Rat) ≤ 256)
      have h48 : (256 : Rat) * pow2Z 40 = pow2Z 48 := by
        rw [show (48 : Int) = ((8 : Nat) : Int) + 40 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
      grind only
    have hsum : T2.R.M_X + T2.boxReg.M_rHat + 1 ≤ pow2Z 224 := by
      have h1 : (1 : Rat) ≤ pow2Z 222 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hX222 : T2.R.M_X ≤ pow2Z 222 :=
        Rat.le_trans T2.R.hNoOverflow.1 (pow2Z_le_of_le (by omega))
      have h224 : pow2Z 224 = 4 * pow2Z 222 := by
        rw [show (224 : Int) = ((2 : Nat) : Int) + 222 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      have := pow2Z_pos 222; grind only
    have hnnA : 0 ≤ 256 * ((P.n : Rat) * (P.n : Rat)) := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.n)); grind
    have hnnB : 0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1 := by
      have := T2.R.hMX; have := T2.boxReg.M_rHat_nonneg; grind
    have hm1 :=
      pow2Z_mul_le_z hnnA (Rat.le_of_lt u64_pos) h256n2 u64_le_pow2Z_z (by
      omega : (48 : Int) +
      (-53) ≤ -5)
    have hm2 :=
      pow2Z_mul_le_z hnnB (Rat.le_of_lt (pow2Z_pos (-537))) hsum Rat.le_refl
      (by omega : (224 : Int) + (-537) ≤ -313)
    have hm3 := pow2Z_mul_le_z (Rat.mul_nonneg hnnA (Rat.le_of_lt u64_pos))
      (Rat.mul_nonneg hnnB (Rat.le_of_lt (pow2Z_pos (-537)))) hm1 hm2 (by
        omega : (-5 : Int) +
        (-313) ≤ -318)
    have h8 : pow2Z (-318) ≤ 1 / 8 := by
      rw [show (1 : Rat) / 8 = pow2Z (-3) by
        rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    have heq : 256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
      1) * pow2Z (-537)) =
        (256 * ((P.n : Rat) * (P.n : Rat)) * u64) * ((T2.R.M_X + T2.boxReg.M_rHat +
          1) * pow2Z (-537)) := by grind
    rw [heq]; exact Rat.le_trans hm3 h8
  have ht3 : 64 * (P.n : Rat) * eta64 ≤ 1 / 8 := by
    have h1 : 64 * (P.n : Rat) ≤ pow2Z 26 := by
      have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 64)
      have h26 : (64 : Rat) * pow2Z 20 = pow2Z 26 := by
        rw [show (26 : Int) = ((6 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
      grind only
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.n);
      grind) (Rat.le_of_lt eta64_pos)
      h1 eta64_le_pow2Z_z (by omega : (26 : Int) + (-1075) ≤ -1049)
    have h8 : pow2Z (-1049) ≤ 1 / 8 := by
      rw [show (1 : Rat) / 8 = pow2Z (-3) by
        rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm h8
  unfold BwenBoxRegime.δ_dual_v
  change 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat +
      128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537) +
      64 * (P.n : Rat) * eta64 ≤ (1 / 4) * T2.boxReg.M_dual_v + 1 / 4
  have h1 : 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat ≤
      256 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X * T2.boxReg.M_rHat) := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
      P.n)))
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg))
    grind
  have h2 : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
    1) * pow2Z (-537) ≤
      256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
        1) * pow2Z (-537)) := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
      P.n)))
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (by
        have := T2.R.hMX;
        have := T2.boxReg.M_rHat_nonneg; grind :
        0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537)))))
    grind
  grind only

public theorem t2_δdv_le_half_Mwv {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    2 * T2.boxReg.δ_dual_v ≤ T2.M_w_v := by
  have hq := t2_δdv_le_quarter_Mdv T2
  have hMu0 := (t2_pow2_bounds T2).2.2.2.2.1
  have hMdv0 := T2.boxReg.M_dual_v_nonneg
  unfold Tier2DualGapRegime.M_w_v; grind only

public theorem t2_w_sub_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {v u : Rat} {vLo vHi uBit : BitVec 64}
    (hvAbs : v.abs ≤ T2.boxReg.M_dual_v) (hvLo : f64ValRat vLo ≤ v) (hvHi : v ≤ f64ValRat vHi)
    (hWidth : f64ValRat vHi - f64ValRat vLo ≤ 2 * T2.boxReg.δ_dual_v)
    (huV : f64ValRat uBit = u) (huAbs : u.abs ≤ T2.M_u) :
    (v - u).abs ≤ T2.M_w_v ∧
    (f64ValRat vLo - f64ValRat uBit).abs ≤ pow2Z 950 ∧
    (f64ValRat vHi - f64ValRat uBit).abs ≤ pow2Z 950 ∧
    ∀ wLo wHi : BitVec 64,
      f64ValRat vLo - f64ValRat uBit - 4 * u64 * (f64ValRat vLo - f64ValRat uBit).abs - 4 * eta64 ≤
        f64ValRat wLo →
      f64ValRat wLo ≤ f64ValRat vLo - f64ValRat uBit →
      f64ValRat vHi - f64ValRat uBit ≤ f64ValRat wHi →
      f64ValRat wHi ≤ f64ValRat vHi - f64ValRat uBit + 4 * u64 * (f64ValRat vHi -
        f64ValRat uBit).abs + 4 * eta64 →
      f64ValRat wLo ≤ v - u ∧ v - u ≤ f64ValRat wHi ∧
        f64ValRat wHi - f64ValRat wLo ≤ 2 * T2.δ_w_v := by
  obtain ⟨_, _, _, _, _, _, _, hMwv347, _, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  have hδLeMw := t2_δdv_le_half_Mwv T2
  have hvuAbs : (v - u).abs ≤ T2.M_w_v := by
    have h1 := rat_abs_add_le v (-u); rw [rat_abs_neg] at h1
    unfold Tier2DualGapRegime.M_w_v; rw [show v - u = v + -u by grind]; grind only
  have hvLoAbs : (f64ValRat vLo - f64ValRat uBit).abs ≤ 2 * T2.M_w_v := by
    rw [huV]
    have h1 := rat_abs_add_le (v - u) (f64ValRat vLo - v)
    rw [show (v - u) + (f64ValRat vLo - v) = f64ValRat vLo - u by grind] at h1
    have h2 : (f64ValRat vLo - v).abs ≤ 2 * T2.boxReg.δ_dual_v := by rw [rat_abs_le_iff]; grind only
    grind only
  have hvHiAbs : (f64ValRat vHi - f64ValRat uBit).abs ≤ 2 * T2.M_w_v := by
    rw [huV]
    have h1 := rat_abs_add_le (v - u) (f64ValRat vHi - v)
    rw [show (v - u) + (f64ValRat vHi - v) = f64ValRat vHi - u by grind] at h1
    have h2 : (f64ValRat vHi - v).abs ≤ 2 * T2.boxReg.δ_dual_v := by rw [rat_abs_le_iff]; grind only
    grind only
  have h950 : 2 * T2.M_w_v ≤ pow2Z 950 := by
    have h1 : 2 * T2.M_w_v ≤ pow2Z 348 := by
      have := Rat.mul_le_mul_of_nonneg_left hMwv347 (by decide : (0 : Rat) ≤ 2)
      rw [← pow2Z_add_one 347] at this; exact this
    exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
  refine ⟨hvuAbs, Rat.le_trans hvLoAbs h950, Rat.le_trans hvHiAbs h950,
    fun wLo wHi hLo1 hLo2 hHi1 hHi2 => ?_⟩
  rw [huV] at hLo1 hLo2 hHi1 hHi2 hvLoAbs hvHiAbs
  have h4lo := Rat.mul_le_mul_of_nonneg_left hvLoAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4hi := Rat.mul_le_mul_of_nonneg_left hvHiAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have he := eta64_pos
  unfold Tier2DualGapRegime.δ_w_v; grind only

public theorem t2_conj_coord_abs_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (j : Fin P.p) {w : Rat} (hwAbs : w.abs ≤ T2.M_w_v) :
    (T2.toBwen.conjCoord j w).abs ≤
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β := by
  have hB := T2.toBwen
  rw [T2.conjCoord_eq_optConjCoord j w]; unfold UnifiedProb.optConjCoord
  let z := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) w / P.rho j)
  have hzBox := optClamp_boxFeas (P.hbox j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) w / P.rho j)
  have hzAbs : z.abs ≤ T2.R.M_β := by
    have hlo : T2.loVal j ≤ z := by
      have h := hzBox.1; change loSat (P.lo j) z at h;
      rw [T2.hlo j] at h; exact h
    have hhi : z ≤ T2.hiVal j := by
      have h := hzBox.2; change hiSat (P.hi j) z at h;
      rw [T2.hhi j] at h; exact h
    have ⟨hlB, hhB⟩ := T2.hboxBd j
    rw [rat_abs_le_iff] at hlB hhB ⊢; exact ⟨by grind, by grind⟩
  have hpen : 0 ≤ P.penCoord j z ∧
    P.penCoord j z ≤ T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β := by
    have hpos : 0 ≤ ratPosPart z ∧ ratPosPart z ≤ T2.R.M_β := by
      unfold ratPosPart; rw [rat_abs_le_iff] at hzAbs; split <;> grind
    have hneg : 0 ≤ ratNegPart z ∧ ratNegPart z ≤ T2.R.M_β := by
      unfold ratNegPart; rw [rat_abs_le_iff] at hzAbs; split <;> grind
    have h1 := rat_mul_le_mul_nn (P.hlamPos j) hpos.1 (T2.R.hlam j).1 hpos.2
    have h2 := rat_mul_le_mul_nn (P.hlamNeg j) hneg.1 (T2.R.hlam j).2 hneg.2
    have hl1 : P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z ≤ T2.R.M_lam * T2.R.M_β := by
      unfold ratPosPart at h1 ⊢; unfold ratNegPart at h2 ⊢
      by_cases h0 : 0 ≤ z
      · by_cases h0' : z ≤ 0
        · have hz0 : z = 0 := by grind
          rw [hz0]; simp only [Rat.le_refl, ↓reduceIte]; have := Rat.mul_nonneg T2.R.hMlam T2.R.hMβ;
            grind
        · simp only [h0, h0', ↓reduceIte] at h1 ⊢; grind
      · have h0' : z ≤ 0 := by grind
        simp only [h0, h0', ↓reduceIte] at h2 ⊢; grind
    have hz2 : ratSq z ≤ ratSq T2.R.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hzAbs)
    have hr := rat_mul_le_mul_nn (P.hrho j) (ratSq_nonneg z) (T2.R.hrhoHi j) hz2
    have hnn1 := Rat.mul_nonneg (P.hlamPos j) hpos.1
    have hnn2 := Rat.mul_nonneg (P.hlamNeg j) hneg.1
    have hnn3 := Rat.mul_nonneg (by have := P.hrho j; grind : 0 ≤ P.rho j / 2) (ratSq_nonneg z)
    have hnnR := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
    unfold UnifiedProb.penCoord; exact ⟨by grind, by grind⟩
  have hwz : (w * z).abs ≤ T2.R.M_β * T2.M_w_v := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nn (rat_abs_nonneg w) (rat_abs_nonneg z) hwAbs hzAbs; grind
  have htri := rat_abs_add_le (w * z) (-P.penCoord j z)
  rw [rat_abs_neg, rat_abs_of_nn hpen.1] at htri
  change (w * z - P.penCoord j z).abs ≤ _
  rw [show w * z - P.penCoord j z = w * z + -P.penCoord j z by grind]; grind only

public theorem t2_δconj_small {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.δ_conj_t2 ≤ (1 / 2) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + 1) ∧
    (P.p : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) ≤ T2.M_conj_t2 / 2 := by
  obtain ⟨_, hMrH222, _, _, hMu0, _, hMwv0, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hMdvLe : T2.boxReg.M_dual_v + 1 ≤ T2.M_w_v := by unfold Tier2DualGapRegime.M_w_v; grind only
  have hδwvQ16 : 16 * T2.δ_w_v ≤ T2.M_w_v := by
    have h256nu : 256 * (P.n : Rat) * u64 ≤ 1 / 128 := by
      have h1' : 256 * (P.n : Rat) ≤ pow2Z 28 := by
        have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 256)
        have h28 : (256 : Rat) * pow2Z 20 = pow2Z 28 := by
          rw [show (28 : Int) = ((8 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.n);
        grind) (Rat.le_of_lt u64_pos)
        h1' u64_le_pow2Z_z (by omega : (28 : Int) + (-53) ≤ -25)
      have hq : pow2Z (-25) ≤ 1 / 128 := by
        rw [show (1 : Rat) / 128 = pow2Z (-7) by
          rw [show (-7 : Int) = -((7 : Nat) : Int) by omega, pow2Z_neg_nat_eq 7 (by omega)]; grind]
        exact pow2Z_le_of_le (by omega)
      grind only
    have h8u : 128 * u64 ≤ 1 / 128 := by
      unfold u64; rw [show (128 : Rat) * pow2Z (-53) = pow2Z (-46) by
        rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 7];
          grind]
      rw [show (1 : Rat) / 128 = pow2Z (-7) by
        rw [show (-7 : Int) = -((7 : Nat) : Int) by omega, pow2Z_neg_nat_eq 7 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    have h8e : 128 * eta64 ≤ 1 / 128 := by
      unfold eta64; rw [show (128 : Rat) * pow2Z (-1075) = pow2Z (-1068) by
        rw [show (-1068 : Int) = ((7 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 7];
          grind]
      rw [show (1 : Rat) / 128 = pow2Z (-7) by
        rw [show (-7 : Int) = -((7 : Nat) : Int) by omega, pow2Z_neg_nat_eq 7 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    have hmA := Rat.mul_le_mul_of_nonneg_right h256nu T2.boxReg.M_dual_v_nonneg
    have hmB := Rat.mul_le_mul_of_nonneg_right h8u hMwv0
    have htiny : 256 * (P.n : Rat) * (P.n : Rat) * u64 *
        ((T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537)) + 64 * (P.n : Rat) * eta64 ≤
          1 / 128 := by
      have hn2 : (P.n : Rat) * (P.n : Rat) ≤ pow2Z 40 :=
        pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (by omega)
      have h256n2 : 256 * ((P.n : Rat) * (P.n : Rat)) ≤ pow2Z 48 := by
        have := Rat.mul_le_mul_of_nonneg_left hn2 (by decide : (0 : Rat) ≤ 256)
        have h48 : (256 : Rat) * pow2Z 40 = pow2Z 48 := by
          rw [show (48 : Int) = ((8 : Nat) : Int) + 40 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
        grind only
      have hsum : T2.R.M_X + T2.boxReg.M_rHat + 1 ≤ pow2Z 224 := by
        have h0 : (1 : Rat) ≤ pow2Z 222 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have hX222 : T2.R.M_X ≤ pow2Z 222 :=
          Rat.le_trans T2.R.hNoOverflow.1 (pow2Z_le_of_le (by omega))
        have h224 : pow2Z 224 = 4 * pow2Z 222 := by
          rw [show (224 : Int) = ((2 : Nat) : Int) + 222 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
        have := pow2Z_pos 222; grind only
      have hnnA : 0 ≤ 256 * ((P.n : Rat) * (P.n : Rat)) := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.n));
          grind
      have hnnB : 0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1 := by
        have := T2.R.hMX; have := T2.boxReg.M_rHat_nonneg; grind
      have hm1 :=
        pow2Z_mul_le_z hnnA (Rat.le_of_lt u64_pos) h256n2 u64_le_pow2Z_z (by
        omega : (48 : Int) +
        (-53) ≤ -5)
      have hm2 :=
        pow2Z_mul_le_z hnnB (Rat.le_of_lt (pow2Z_pos (-537))) hsum Rat.le_refl
        (by omega : (224 : Int) + (-537) ≤ -313)
      have hm3 := pow2Z_mul_le_z (Rat.mul_nonneg hnnA (Rat.le_of_lt u64_pos))
        (Rat.mul_nonneg hnnB (Rat.le_of_lt (pow2Z_pos (-537)))) hm1 hm2 (by
          omega : (-5 : Int) +
          (-313) ≤ -318)
      have h64n : 64 * (P.n : Rat) * eta64 ≤ pow2Z (-1049) := by
        have h1' : 64 * (P.n : Rat) ≤ pow2Z 26 := by
          have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 64)
          have h26 : (64 : Rat) * pow2Z 20 = pow2Z 26 := by
            rw [show (26 : Int) = ((6 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
          grind only
        exact pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.n);
          grind) (Rat.le_of_lt eta64_pos)
          h1' eta64_le_pow2Z_z (by omega : (26 : Int) + (-1075) ≤ -1049)
      have h256 : pow2Z (-318) ≤ 1 / 256 ∧ pow2Z (-1049) ≤ 1 / 256 := by
        have h256eq : (1 : Rat) / 256 = pow2Z (-8) := by
          rw [show (-8 : Int) = -((8 : Nat) : Int) by omega, pow2Z_neg_nat_eq 8 (by omega)]; grind
        rw [h256eq]; exact ⟨pow2Z_le_of_le (by omega), pow2Z_le_of_le (by omega)⟩
      have heq : 256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
        1) * pow2Z (-537)) =
          (256 * ((P.n : Rat) * (P.n : Rat)) * u64) * ((T2.R.M_X + T2.boxReg.M_rHat +
            1) * pow2Z (-537)) := by grind
      rw [heq]; grind only
    unfold Tier2DualGapRegime.δ_w_v BwenBoxRegime.δ_dual_v
    change 16 * (64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat +
      128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537) +
      64 * (P.n : Rat) * eta64 + 8 * u64 * T2.M_w_v + 8 * eta64) ≤ T2.M_w_v
    have hA : 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat ≤
        (256 * (P.n : Rat) * u64) * T2.boxReg.M_dual_v := by
      unfold BwenBoxRegime.M_dual_v
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.n)))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg))
      change _ ≤ (256 * (P.n : Rat) * u64) * ((P.n : Rat) * T2.R.M_X * T2.boxReg.M_rHat); grind
    have hB : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
      1) * pow2Z (-537) ≤
        256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
          1) * pow2Z (-537)) := by
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.n)))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (by
          have := T2.R.hMX;
          have := T2.boxReg.M_rHat_nonneg; grind :
          0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537)))))
      grind
    have hd16 : 16 * (8 * u64 * T2.M_w_v + 8 * eta64) = (128 * u64) * T2.M_w_v +
      128 * eta64 := by grind
    have h16A : 16 * ((256 * (P.n : Rat) * u64) * T2.boxReg.M_dual_v) ≤
      (1 / 8) * T2.boxReg.M_dual_v := by grind only
    have h16B : 16 * (256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
      1) * pow2Z (-537)) + 64 * (P.n : Rat) * eta64) ≤ 1 / 8 := by grind only
    have h16C : (128 * u64) * T2.M_w_v + 128 * eta64 ≤ (1 / 128) * T2.M_w_v +
      1 / 128 := by grind only
    have hMdv0 := T2.boxReg.M_dual_v_nonneg
    grind only
  have h512u : 128 * u64 ≤ 1 / 8 := by
    unfold u64; rw [show (128 : Rat) * pow2Z (-53) = pow2Z (-46) by
      rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 7]; grind]
    rw [show (1 : Rat) / 8 = pow2Z (-3) by
      rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have h128p870 : 128 * pow2Z (-870) ≤ 1 / 8 := by
    have h1 : 128 * pow2Z (-870) = pow2Z (-863) := by
      rw [show (-863 : Int) = ((7 : Nat) : Int) + (-870) by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
    rw [h1, show (1 : Rat) / 8 = pow2Z (-3) by
      rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have h512e : 128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 ≤ 1 / 8 := by
    have h1 : T2.R.M_β + T2.R.M_ρ + 1 ≤ pow2Z 102 := by
      have h0 : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h102 : pow2Z 102 = 4 * pow2Z 100 := by
        rw [show (102 : Int) = ((2 : Nat) : Int) + 100 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      have := T2.R.hNoOverflow.2.2.1; have := T2.R.hNoOverflow.2.2.2.2.1; have := pow2Z_pos 100;
        grind only
    have h128 : 128 * (T2.R.M_β + T2.R.M_ρ + 1) ≤ pow2Z 109 := by
      have := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 128)
      have h109 : (128 : Rat) * pow2Z 102 = pow2Z 109 := by
        rw [show (109 : Int) = ((7 : Nat) : Int) + 102 by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
      grind only
    have hm := pow2Z_mul_le_z (by
      have := T2.R.hMβ; have := T2.R.hMρ;
      grind) (Rat.le_of_lt eta64_pos)
      h128 eta64_le_pow2Z_z (by omega : (109 : Int) + (-1075) ≤ -966)
    have hq : pow2Z (-966) ≤ 1 / 8 := by
      rw [show (1 : Rat) / 8 = pow2Z (-3) by
        rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have h1 : T2.δ_conj_t2 ≤ (1 / 2) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
    T2.R.M_ρ * ratSq T2.R.M_β + 1) := by
    unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
    have hm1 := Rat.mul_le_mul_of_nonneg_left hδwvQ16 T2.R.hMβ
    have hnnIn : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β :=
      Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))
    have hm2 := Rat.mul_le_mul_of_nonneg_right h512u hnnIn
    have h4eq : 4 * T2.R.M_β * T2.δ_w_v = (1 / 4) * (T2.R.M_β * (16 * T2.δ_w_v)) := by grind
    have hm1' : 4 * T2.R.M_β * T2.δ_w_v ≤ (1 / 4) * (T2.R.M_β * T2.M_w_v) := by
      rw [h4eq];
      grind only
    have hnnW := Rat.mul_nonneg T2.R.hMβ hMwv0
    have hnnR := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
    have hnnL := Rat.mul_nonneg T2.R.hMβ T2.R.hMlam
    have hdist : (1 / 2) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + 1) =
        (1 / 2) * (T2.R.M_β * T2.M_w_v) + (1 / 2) * (T2.R.M_β * T2.R.M_lam) +
          (1 / 2) * (T2.R.M_ρ * ratSq T2.R.M_β) + 1 / 2 := by grind
    have hdist2 : (1 / 8) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) =
        (1 / 8) * (T2.R.M_β * T2.M_w_v) + (1 / 8) * (T2.R.M_β * T2.R.M_lam) +
          (1 / 8) * (T2.R.M_ρ * ratSq T2.R.M_β) := by grind
    rw [hdist]; rw [hdist2] at hm2; grind only
  refine ⟨h1, ?_⟩
  have h16pu : 16 * (P.p : Rat) * u64 ≤ 1 / 16 := by
    have hA : 16 * (P.p : Rat) ≤ pow2Z 24 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 16)
      have h24 : (16 : Rat) * pow2Z 20 = pow2Z 24 := by
        rw [show (24 : Int) = ((4 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      grind only
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt u64_pos)
      hA u64_le_pow2Z_z (by omega : (24 : Int) + (-53) ≤ -29)
    have hq : pow2Z (-29) ≤ 1 / 16 := by
      rw [show (1 : Rat) / 16 = pow2Z (-4) by
        rw [show (-4 : Int) = -((4 : Nat) : Int) by omega, pow2Z_neg_nat_eq 4 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have h4pe : 4 * (P.p : Rat) * eta64 ≤ 1 / 16 := by
    have hA : 4 * (P.p : Rat) ≤ pow2Z 22 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 4)
      have h22 : (4 : Rat) * pow2Z 20 = pow2Z 22 := by
        rw [show (22 : Int) = ((2 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      grind only
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt eta64_pos)
      hA eta64_le_pow2Z_z (by omega : (22 : Int) + (-1075) ≤ -1053)
    have hq : pow2Z (-1053) ≤ 1 / 16 := by
      rw [show (1 : Rat) / 16 = pow2Z (-4) by
        rw [show (-4 : Int) = -((4 : Nat) : Int) by omega, pow2Z_neg_nat_eq 4 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by
        have := T2.R.hMlam;
        grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10)
    grind only
  have hpδ : (P.p : Rat) * T2.δ_conj_t2 ≤ (3 / 8) * T2.M_conj_t2 := by
    have htiny : 128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 + 128 * pow2Z (-870) ≤
      1 / (8 * (P.p : Rat)) := by
      have hpPos : (0 : Rat) < 8 * (P.p : Rat) := by
        have := Rat.natCast_lt_natCast.mpr P.hp.1; grind
      rw [rat_le_div_iff hpPos]
      have hA : 1024 * (P.p : Rat) * pow2Z (-870) ≤ 1 / 2 := by
        have h1' : 1024 * (P.p : Rat) ≤ pow2Z 30 := by
          have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 1024)
          have h30 : (1024 : Rat) * pow2Z 20 = pow2Z 30 := by
            rw [show (30 : Int) = ((10 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 10];
              grind
          grind only
        have hm' := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) (Rat.le_of_lt (pow2Z_pos (-870)))
          h1' Rat.le_refl (by omega : (30 : Int) + (-870) ≤ -840)
        have h2 := pow2Z_le_of_le (show (-840 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at h2;
          grind only
      have hB : 1024 * (P.p : Rat) * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 ≤ 1 / 2 := by
        have h1' : T2.R.M_β + T2.R.M_ρ + 1 ≤ pow2Z 102 := by
          have h0 : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h102 : pow2Z 102 = 4 * pow2Z 100 := by
            rw [show (102 : Int) = ((2 : Nat) : Int) + 100 by omega, pow2Z_add, pow2Z_nat_eq 2];
              grind
          have := T2.R.hNoOverflow.2.2.1; have := T2.R.hNoOverflow.2.2.2.2.1; have := pow2Z_pos 100;
            grind only
        have h2' : 1024 * (P.p : Rat) ≤ pow2Z 30 := by
          have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 1024)
          have h30 : (1024 : Rat) * pow2Z 20 = pow2Z 30 := by
            rw [show (30 : Int) = ((10 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 10];
              grind
          grind only
        have hm1 := pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.p); grind)
          (by have := T2.R.hMβ; have := T2.R.hMρ; grind) h2' h1' (by omega : (30 : Int) + 102 ≤ 132)
        have hm2 := pow2Z_mul_le_z (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind)
          (by have := T2.R.hMβ; have := T2.R.hMρ; grind)) (Rat.le_of_lt eta64_pos)
          hm1 eta64_le_pow2Z_z (by omega : (132 : Int) + (-1075) ≤ -943)
        have h2 := pow2Z_le_of_le (show (-943 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at h2;
          grind only
      grind
    have htight : T2.δ_conj_t2 ≤ (3 / 8) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
      T2.R.M_ρ * ratSq T2.R.M_β) +
        1 / (8 * (P.p : Rat)) := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      have hm1 := Rat.mul_le_mul_of_nonneg_left hδwvQ16 T2.R.hMβ
      have hnnIn : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β :=
        Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind))
          (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))
      have hm2 := Rat.mul_le_mul_of_nonneg_right h512u hnnIn
      have h4eq : 4 * T2.R.M_β * T2.δ_w_v = (1 / 4) * (T2.R.M_β * (16 * T2.δ_w_v)) := by grind
      have hm1' : 4 * T2.R.M_β * T2.δ_w_v ≤ (1 / 4) * (T2.R.M_β * T2.M_w_v) := by
        rw [h4eq];
        grind only
      have hnnW := Rat.mul_nonneg T2.R.hMβ hMwv0
      have hnnR := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
      have hnnL := Rat.mul_nonneg T2.R.hMβ T2.R.hMlam
      have hd1 : (3 / 8) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) =
          (3 / 8) * (T2.R.M_β * T2.M_w_v) + (3 / 8) * (T2.R.M_β * T2.R.M_lam) +
            (3 / 8) * (T2.R.M_ρ * ratSq T2.R.M_β) := by grind
      have hd2 : (1 / 8) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) =
          (1 / 8) * (T2.R.M_β * T2.M_w_v) + (1 / 8) * (T2.R.M_β * T2.R.M_lam) +
            (1 / 8) * (T2.R.M_ρ * ratSq T2.R.M_β) := by grind
      rw [hd1]; rw [hd2] at hm2; grind only
    have hm' := Rat.mul_le_mul_of_nonneg_left htight (Rat.natCast_nonneg (a := P.p))
    have hpNe : (P.p : Rat) ≠ 0 := by have := Rat.natCast_lt_natCast.mpr P.hp.1; grind
    have hcan : (P.p : Rat) * (1 / (8 * (P.p : Rat))) = 1 / 8 := by grind
    unfold Tier2DualGapRegime.M_conj_t2
    have hMh1p := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMh10
    grind
  have hm3 := Rat.mul_le_mul_of_nonneg_right h16pu hMconj0
  have hd : (P.p : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) =
      (P.p : Rat) * T2.δ_conj_t2 + (16 * (P.p : Rat) * u64) * T2.M_conj_t2 +
        4 * (P.p : Rat) * eta64 := by grind
  rw [hd]; grind only

public theorem t2_conj_acc_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {h2Hi cj : BitVec 64} {j : Fin P.p} {w : Rat}
    (hwAbs : w.abs ≤ T2.M_w_v)
    (hh2Abs : (f64ValRat h2Hi).abs ≤ 2 * T2.M_conj_t2)
    (hcjLo : T2.toBwen.conjCoord j w ≤ f64ValRat cj)
    (hcjUb : f64ValRat cj ≤ T2.toBwen.conjCoord j w + T2.δ_conj_t2) :
    (f64ValRat h2Hi + f64ValRat cj).abs ≤ pow2Z 950 ∧
    ∀ h2New : BitVec 64,
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2New →
      f64ValRat h2New ≤ f64ValRat h2Hi + f64ValRat cj +
        4 * u64 * (f64ValRat h2Hi + f64ValRat cj).abs + 4 * eta64 →
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2New ∧
      f64ValRat h2New ≤ f64ValRat h2Hi + T2.toBwen.conjCoord j w +
        T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
  obtain ⟨_, _, _, _, _, _, hMwv0, _, _, _, _, _, _, _, hMh10, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have h1c : (T2.toBwen.conjCoord j w).abs ≤ T2.M_conj_t2 := by
    have hc := t2_conj_coord_abs_le T2 j hwAbs
    unfold Tier2DualGapRegime.M_conj_t2
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hnn : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 :=
      Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 hnn; grind only
  have hδcLe : T2.δ_conj_t2 ≤ T2.M_conj_t2 := by
    have h1 := (t2_δconj_small T2).1
    unfold Tier2DualGapRegime.M_conj_t2
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hnn : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 :=
      Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 hnn; grind only
  have hcjAbs : (f64ValRat cj).abs ≤ 2 * T2.M_conj_t2 := by
    rw [rat_abs_le_iff] at h1c ⊢; grind only
  have hsumAbs : (f64ValRat h2Hi + f64ValRat cj).abs ≤ 4 * T2.M_conj_t2 := by
    have h1 := rat_abs_add_le (f64ValRat h2Hi) (f64ValRat cj); grind only
  have h950 : (f64ValRat h2Hi + f64ValRat cj).abs ≤ pow2Z 950 := by
    have h4 : 4 * T2.M_conj_t2 ≤ pow2Z 764 := by
      have := Rat.mul_le_mul_of_nonneg_left hMconj762 (by decide : (0 : Rat) ≤ 4)
      have h764 : (4 : Rat) * pow2Z 762 = pow2Z 764 := by
        rw [show (764 : Int) = ((2 : Nat) : Int) + 762 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      grind only
    exact Rat.le_trans hsumAbs (Rat.le_trans h4 (pow2Z_le_of_le (by omega)))
  refine ⟨h950, fun h2New hGe hLe => ?_⟩
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  exact ⟨hGe, by grind only⟩

/-- **Per-Coordinate Tier-2 KKT Perturbation Inequality (`<= std3`):**
Combines `tier2_kkt_stationarity` + `UnifiedProb.optConjCoord_quad_perturb` + Cauchy-Schwarz! -/
public theorem t2_coord_kkt_perturb {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (jF : Fin P.p) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (β : RVec P.p) (θ : RVec P.n) (u_j : Rat) :
    P.penCoord jF (T2.βstar jF) + T2.toBwen.conjCoord jF (P.xtVec θ jF - u_j) -
        T2.βstar jF * P.xtVec θ jF ≤
      -(u_j * T2.βstar jF) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      ratSq (u_j - tier2KktSplit P T2.βstar T2.sStar gF jF) / T2.R.ρMin := by
  let v := P.xtVec θ jF
  let vstar := P.xtVec (P.res T2.βstar) jF
  let ustar := tier2KktSplit P T2.βstar T2.sStar gF jF
  have hkkt := tier2_kkt_stationarity P T2.hρPos T2.hsc gF jF hj0 hj1
  have hpert := P.optConjCoord_quad_perturb jF (T2.hρPos jF) (w := v - u_j) hkkt
  rw [← T2.conjCoord_eq_optConjCoord jF (v - u_j)] at hpert
  have hρMin := T2.R.hρMinPos; have hρLo := T2.R.hrhoLo jF
  have hsplit : ratSq ((v - u_j) - (vstar - ustar)) / (2 * P.rho jF) ≤
      ratSq (v - vstar) / T2.R.ρMin + ratSq (u_j - ustar) / T2.R.ρMin := by
    have h2 : ratSq ((v - u_j) - (vstar - ustar)) ≤ 2 * ratSq (v - vstar) +
      2 * ratSq (u_j - ustar) := by
      have hsq := ratSq_nonneg ((v - vstar) + (u_j - ustar))
      unfold ratSq at hsq ⊢; grind
    have hdiv1 := rat_div_le_div_of_nonneg_right h2 (by
      have := T2.hρPos jF;
      grind : 0 < 2 * P.rho jF)
    have hdiv2 := Rat.mul_le_mul_of_nonneg_left
      (rat_one_div_le_one_div (by grind : 0 < 2 * T2.R.ρMin) (by
        grind : 2 * T2.R.ρMin ≤
        2 * P.rho jF))
      (Rat.add_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (v - vstar)))
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (u_j - ustar))))
    have heq1 : (2 * ratSq (v - vstar) + 2 * ratSq (u_j - ustar)) * (1 / (2 * P.rho jF)) =
        (2 * ratSq (v - vstar) + 2 * ratSq (u_j - ustar)) / (2 * P.rho jF) := by grind
    have heq2 : (2 * ratSq (v - vstar) + 2 * ratSq (u_j - ustar)) * (1 / (2 * T2.R.ρMin)) =
        ratSq (v - vstar) / T2.R.ρMin + ratSq (u_j - ustar) / T2.R.ρMin := by grind
    rw [heq1, heq2] at hdiv2; exact Rat.le_trans hdiv1 hdiv2
  have hvDiff : ratSq (v - vstar) ≤
      2 * (P.n : Rat) * ratSq T2.R.M_X *
        (normSq (vecSub θ (P.res β)) +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
    have hlin : v - vstar = dot (P.col jF) (vecSub θ (P.res T2.βstar)) := by
      dsimp only [v, vstar]; unfold UnifiedProb.xtVec dot vecSub
      rw [← finSum_sub]; exact finSum_congr fun i => by grind
    have hcs := cauchy_schwarz_sq (P.col jF) (vecSub θ (P.res T2.βstar))
    rw [← hlin] at hcs
    have hcol : normSq (P.col jF) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
      unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.R.hMX];
        exact T2.R.hX i jF)
    have hresTri : normSq (vecSub θ (P.res T2.βstar)) ≤
        2 * normSq (vecSub θ (P.res β)) + 2 * normSq (vecSub (P.res β) (P.res T2.βstar)) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun i => ?_
      have hsq := ratSq_nonneg ((θ i - P.res β i) - (P.res β i - P.res T2.βstar i))
      unfold ratSq at hsq ⊢; grind
    have hresLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
      have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
          (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
          finSum (fun _ : Fin P.n =>
            (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
        refine finSum_le fun i => ?_
        have heq : (P.y i - finSum (fun k => P.X i k * β k)) -
            (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
            -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
          unfold dot vecSub; rw [show (P.y i - finSum (fun k => P.X i k * β k)) -
            (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
            -(finSum (fun k => P.X i k * β k) - finSum (fun k => P.X i k * T2.βstar k)) by grind,
            ← finSum_sub]
          congr 1; exact finSum_congr fun k => by grind
        rw [heq, show ratSq (-dot (fun k => P.X i k) (vecSub β T2.βstar)) =
            ratSq (dot (fun k => P.X i k) (vecSub β T2.βstar)) by unfold ratSq; grind]
        have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
        have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
          unfold normSq; rw [← finSum_const (n := P.p)]
          exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn T2.R.hMX];
            exact T2.R.hX i k)
        exact Rat.le_trans hcsi (Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg _))
      rw [finSum_const] at h1
      have hm : (P.n : Rat) * ((P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) =
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by grind
      unfold normSq vecSub at h1 hm; rwa [hm] at h1
    have hmul := rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol (by
      grind :
      normSq (vecSub θ (P.res T2.βstar)) ≤ 2 * normSq (vecSub θ (P.res β)) +
        2 * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)))
    have hdist : (P.n : Rat) * ratSq T2.R.M_X *
        (2 * normSq (vecSub θ (P.res β)) +
          2 * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar))) =
        2 * (P.n : Rat) * ratSq T2.R.M_X *
          (normSq (vecSub θ (P.res β)) +
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by grind
    grind only
  have hvDiv : ratSq (v - vstar) / T2.R.ρMin ≤
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) := by
    have h1 := rat_div_le_div_of_nonneg_right hvDiff hρMin
    have hnnA : 0 ≤ (P.n : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
    have hnnB : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
    have hle : 2 * (P.n : Rat) * ratSq T2.R.M_X *
        (normSq (vecSub θ (P.res β)) +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) ≤
        4 * (P.n : Rat) * ratSq T2.R.M_X * (1 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) *
          (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) := by
      have hm1 := Rat.mul_nonneg hnnB (normSq_nonneg (vecSub θ (P.res β)))
      have hm2 := Rat.mul_nonneg hnnA (normSq_nonneg (vecSub β T2.βstar))
      have hm3 := Rat.mul_nonneg hnnA (normSq_nonneg (vecSub θ (P.res β)))
      have hm4 := Rat.mul_nonneg hnnA (Rat.mul_nonneg hnnB (normSq_nonneg (vecSub β T2.βstar)))
      have hm5 := Rat.mul_nonneg hnnA hm1
      grind
    have h2 := rat_div_le_div_of_nonneg_right hle hρMin
    unfold Tier2DualGapRegime.C_coord_global
    have heq : 4 * (P.n : Rat) * ratSq T2.R.M_X * (1 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) *
        (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) / T2.R.ρMin =
        4 * (P.n : Rat) * ratSq T2.R.M_X * (1 +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) / T2.R.ρMin *
          (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) := by grind
    rw [heq] at h2; exact Rat.le_trans h1 h2
  dsimp only [v, vstar, ustar] at hpert hsplit hvDiv ⊢; grind only

/-- **Universal Unconstrained Soft-Threshold Upper Bound on `conjCoord` (`<= std3`):**
For EVERY coordinate `j` and EVERY `w : Rat`, `conjCoord j w ≤ (softAsym(w))² / (2 ρ_j)`! -/
public theorem t2_optConjCoord_le_softSq_div_two_rho {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (j : Fin P.p) (w : Rat) :
    T2.toBwen.conjCoord j w ≤ ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) w) / (2 * P.rho j) := by
  rw [T2.conjCoord_eq_optConjCoord j w]; unfold UnifiedProb.optConjCoord
  let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) w
  let z := optClamp (P.lo j) (P.hi j) (s / P.rho j)
  have hρ := T2.hρPos j; have hlp := P.hlamPos j; have hln := P.hlamNeg j
  have hlin : w * z - (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) ≤ s.abs * z.abs := by
    have hs1 : w - P.lamPos j ≤ s.abs := by
      dsimp only [s]; unfold ratSoftAsym; split
      · rw [rat_abs_of_nn (by grind)]; grind
      · split
        · have := rat_abs_nonneg (w + P.lamNeg j); grind
        · have := rat_abs_nonneg (0 : Rat); grind
    have hs2 : -w - P.lamNeg j ≤ s.abs := by
      dsimp only [s]; unfold ratSoftAsym; split
      · have := rat_abs_nonneg (w - P.lamPos j); grind
      · split
        · rw [rat_abs_eq]; simp only [show ¬(0 ≤ w + P.lamNeg j) by grind, ↓reduceIte]; grind
        · have := rat_abs_nonneg (0 : Rat); grind
    unfold ratPosPart ratNegPart
    by_cases hz : 0 ≤ z
    · rw [rat_abs_of_nn hz]
      have hm := Rat.mul_le_mul_of_nonneg_right hs1 hz
      by_cases hz0 : z ≤ 0
      · have hzEq : z = 0 := by grind
        rw [hzEq]; simp only [Rat.le_refl, ↓reduceIte]; grind
      · simp only [hz, hz0, ↓reduceIte]; grind
    · have hzNeg : z ≤ 0 := by grind
      rw [rat_abs_eq z]; simp only [hz, hzNeg, ↓reduceIte]
      have hm := Rat.mul_le_mul_of_nonneg_right hs2 (by grind : 0 ≤ -z); grind
  have hquad : s.abs * z.abs - (P.rho j / 2) * ratSq z ≤ ratSq s / (2 * P.rho j) := by
    have hsq := ratSq_nonneg (s.abs - P.rho j * z.abs)
    have hdiv := rat_div_nonneg hsq (by grind : 0 < 2 * P.rho j)
    have hne : 2 * P.rho j ≠ 0 := by grind
    have hsEq : ratSq s.abs = ratSq s := rat_abs_sq s
    have hzEq : ratSq z.abs = ratSq z := rat_abs_sq z
    have hid : ratSq (s.abs - P.rho j * z.abs) / (2 * P.rho j) =
        ratSq s / (2 * P.rho j) - (s.abs * z.abs - (P.rho j / 2) * ratSq z) := by
      rw [← hsEq, ← hzEq]; unfold ratSq; grind
    grind
  change w * z - P.penCoord j z ≤ _; unfold UnifiedProb.penCoord; grind only

/-- **Exact Identification Margin Bound on `|v_j - v*_j|` (`<= std3`):** -/
public theorem t2_v_err_le_ident {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {θ : RVec P.n}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (j : Fin P.p) :
    (P.xtVec θ j - P.xtVec (P.res T2.βstar) j).abs ≤ T2.δ_sc / 8 + T2.R.δ_drift := by
  have hδPos := T2.hsc.1
  have hLPos : 0 < T2.L_ident := by
    unfold Tier2DualGapRegime.L_ident
    have h1 : 0 ≤ T2.R.L_max := Rat.le_of_lt T2.R.hLmaxPos
    have h2 : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg _)
    have h3 : 0 ≤ (P.p : Rat) * T2.R.M_w := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have h4 := Rat.mul_le_mul_of_nonneg_right hp1 (by
      grind : 0 ≤ T2.R.L_max +
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
    grind
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
        ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hβNear hmin
  have h1 : (P.xtVec θ j - P.xtVec (P.res β) j).abs ≤ T2.R.δ_drift := by
    have heq : P.xtVec θ j - P.xtVec (P.res β) j =
        finSum (fun i : Fin P.n => P.X i j * (θ i - P.res β i)) := by
      unfold UnifiedProb.xtVec UnifiedProb.col dot; rw [← finSum_sub]
      exact finSum_congr fun i => by grind
    rw [heq]
    have ha := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j * (θ i - P.res β i));
      unfold l1Norm at ha
    have hb : finSum (fun i : Fin P.n => (P.X i j * (θ i - P.res β i)).abs) ≤
        finSum (fun _ : Fin P.n => T2.R.M_X * T2.R.δ_r0) :=
      finSum_le fun i => by
        rw [rat_abs_mul];
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j) (hθNear i)
    rw [finSum_const] at hb
    have hdr : T2.R.δ_r0 ≤ T2.R.δ_rMax := by
      unfold Tier2BlockRegime.δ_r0 Tier2BlockRegime.δ_rMax
      have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_r_nonneg)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hdr (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
      P.n)) T2.R.hMX)
    unfold Tier2BlockRegime.δ_drift
    have hm : (P.n : Rat) * (T2.R.M_X * T2.R.δ_r0) = (P.n : Rat) * T2.R.M_X * T2.R.δ_r0 := by grind
    grind only
  have h2 : (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j).abs ≤ T2.δ_sc / 8 := by
    have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res β) (P.res T2.βstar))
    have hlin : P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j =
        dot (P.col j) (vecSub (P.res β) (P.res T2.βstar)) := by
      unfold UnifiedProb.xtVec dot vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => by grind
    rw [← hlin] at hcs
    have hcol : normSq (P.col j) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
      unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.R.hMX];
        exact T2.R.hX i j)
    have hresLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
      have hA : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
          (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
          finSum (fun _ : Fin P.n =>
            (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
        refine finSum_le fun i => ?_
        have heq : (P.y i - finSum (fun k => P.X i k * β k)) -
            (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
            -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
          unfold dot vecSub; rw [show (P.y i - finSum (fun k => P.X i k * β k)) -
            (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
            -(finSum (fun k => P.X i k * β k) - finSum (fun k => P.X i k * T2.βstar k)) by grind,
            ← finSum_sub]
          congr 1; exact finSum_congr fun k => by grind
        rw [heq, show ratSq (-dot (fun k => P.X i k) (vecSub β T2.βstar)) =
            ratSq (dot (fun k => P.X i k) (vecSub β T2.βstar)) by unfold ratSq; grind]
        have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
        have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
          unfold normSq; rw [← finSum_const (n := P.p)]
          exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn T2.R.hMX];
            exact T2.R.hX i k)
        exact Rat.le_trans hcsi (Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg _))
      rw [finSum_const] at hA
      have hm : (P.n : Rat) * ((P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) =
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by grind
      unfold normSq vecSub at hA hm; rwa [hm] at hA
    have hcoeff : (P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤
        ratSq (T2.L_ident / 2) := by
      have hnp : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
        unfold Tier2DualGapRegime.L_ident
        have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
        have hnn : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
          Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
        have h1 := Rat.le_of_lt T2.R.hLmaxPos;
          have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
        have hm := Rat.mul_le_mul_of_nonneg_right hp1 (by
          grind : 0 ≤ T2.R.L_max +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
        grind only
      have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hnX : (P.n : Rat) * ratSq T2.R.M_X ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
        have hm := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
          P.n)) (ratSq_nonneg T2.R.M_X)); grind
      have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
            (ratSq_nonneg _)),
            rat_abs_of_nn (by grind)]; exact hnp)
      have hm := Rat.mul_le_mul_of_nonneg_right hnX
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_X))
      change ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) *
        ratSq T2.R.M_X) ≤
        ratSq (T2.L_ident / 2) at hsq
      exact Rat.le_trans hm hsq
    have hsqUb : ratSq (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j) ≤
      ratSq (T2.δ_sc / 8) := by
      have hm1 := rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresLip
      have hdist : (P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
        normSq (vecSub β T2.βstar)) =
          ((P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)) *
            normSq (vecSub β T2.βstar) := by grind
      rw [hdist] at hm1
      have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X)
      have h2 :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm2 := rat_mul_le_mul_nn (Rat.mul_nonneg h1 h2) (normSq_nonneg _) hcoeff hNear2
      have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
        ratSq (T2.δ_sc / 8) := by
        have hne : T2.L_ident ≠ 0 := by grind
        unfold ratSq; grind
      grind only
    exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by rw [rat_abs_sq]; exact hsqUb)
  have htri :=
    rat_abs_add_le (P.xtVec θ j - P.xtVec (P.res β) j) (P.xtVec (P.res β) j -
    P.xtVec (P.res T2.βstar) j)
  rw [show (P.xtVec θ j - P.xtVec (P.res β) j) +
    (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j) =
      P.xtVec θ j - P.xtVec (P.res T2.βstar) j by grind] at htri
  grind only

/-- Rounding bound for `vm = 0.5 * (v_lo + v_hi)` inside Case 3 / Case 5b (`<= std3`). -/
public theorem t2_vmid_err {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {v : Rat} {vLo vHi : BitVec 64}
    (hvloF : f64IsFinite vLo = true) (hvhiF : f64IsFinite vHi = true)
    (hvAbs : v.abs ≤ T2.boxReg.M_dual_v) (hvLo : f64ValRat vLo ≤ v) (hvHi : v ≤ f64ValRat vHi)
    (hWidth : f64ValRat vHi - f64ValRat vLo ≤ 2 * T2.boxReg.δ_dual_v) :
    f64IsFinite (f64Add vLo vHi) = true ∧
    f64IsFinite (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) = true ∧
    (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v).abs ≤ T2.δ_w_v ∧
    (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi))).abs ≤ T2.M_w_v := by
  obtain ⟨_, _, _, _, _, _, _, hMwv347, _, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  have hδLe := t2_δdv_le_half_Mwv T2
  have hMdvLe : T2.boxReg.M_dual_v ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v; have := (t2_pow2_bounds T2).2.2.2.2.1; grind only
  have hsumAbs : (f64ValRat vLo + f64ValRat vHi).abs ≤ 3 * T2.M_w_v := by
    have h1 := rat_abs_add_le (2 * v) ((f64ValRat vLo - v) + (f64ValRat vHi - v))
    rw [show 2 * v + ((f64ValRat vLo - v) + (f64ValRat vHi - v)) = f64ValRat vLo +
      f64ValRat vHi by grind] at h1
    have h2 : ((f64ValRat vLo - v) + (f64ValRat vHi - v)).abs ≤ 2 * T2.boxReg.δ_dual_v := by
      rw [rat_abs_le_iff]; grind only
    have h3 : (2 * v).abs = 2 * v.abs := by
      rw [rat_abs_mul, rat_abs_of_nn (by decide : (0 : Rat) ≤ 2)]
    grind only
  have h3Mw950 : 3 * T2.M_w_v ≤ pow2Z 950 := by
    have h1 : 3 * T2.M_w_v ≤ pow2Z 349 := by
      have := Rat.mul_le_mul_of_nonneg_left hMwv347 (by decide : (0 : Rat) ≤ 4)
      have h349 : (4 : Rat) * pow2Z 347 = pow2Z 349 := by
        rw [show (349 : Int) = ((2 : Nat) : Int) + 347 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      have := (t2_pow2_bounds T2).2.2.2.2.2.2.1; grind only
    exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
  obtain ⟨_, haddNO⟩ := fadd_nearestOrOverflow hvloF hvhiF
  have haddF : f64IsFinite (f64Add vLo vHi) = true :=
    f64IsFinite_of_nearestOrOverflow_lt haddNO (pow2Z_le_lt_maxFinP_1000
      (Rat.le_trans hsumAbs h3Mw950) (by omega))
  have haddErr := fadd_mixedRnErr hvloF hvhiF haddF
  unfold MixedRnErr at haddErr
  have haddAbs : (f64ValRat (f64Add vLo vHi)).abs ≤ 4 * T2.M_w_v := by
    have htri :=
      rat_abs_add_le (f64ValRat vLo + f64ValRat vHi) (f64ValRat (f64Add vLo vHi) -
      (f64ValRat vLo + f64ValRat vHi))
    rw [show (f64ValRat vLo + f64ValRat vHi) + (f64ValRat (f64Add vLo vHi) -
      (f64ValRat vLo + f64ValRat vHi)) =
        f64ValRat (f64Add vLo vHi) by grind] at htri
    have hu : u64 ≤ 1 / 4 := by
      unfold u64; rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    have he : eta64 ≤ 1 / 4 := by
      unfold eta64; rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    have hMw1 : (1 : Rat) ≤ T2.M_w_v := by
      unfold Tier2DualGapRegime.M_w_v; have := T2.boxReg.M_dual_v_nonneg
      have := (t2_pow2_bounds T2).2.2.2.2.1; grind only
    have hm := Rat.mul_le_mul_of_nonneg_right hu (rat_abs_nonneg (f64ValRat vLo + f64ValRat vHi))
    have h3 : (1 / 4) * (f64ValRat vLo + f64ValRat vHi).abs ≤ (3 / 4) * T2.M_w_v := by grind only
    grind only
  have hhalfAbs : (f64ValRat 0x3FE0000000000000#64 * f64ValRat (f64Add vLo vHi)).abs ≤
    2 * T2.M_w_v := by
    rw [f64ValRat_half, rat_abs_mul, rat_abs_of_nn (by grind : (0 : Rat) ≤ 1 / 2)]; grind only
  obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow f64IsFinite_half haddF
  have hmulF : f64IsFinite (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000
      (Rat.le_trans hhalfAbs (Rat.le_trans (by
        have := (t2_pow2_bounds T2).2.2.2.2.2.2.1;
        grind only :
        2 * T2.M_w_v ≤ 3 * T2.M_w_v) h3Mw950)) (by omega))
  have hmulErr := fmul_mixedRnErr f64IsFinite_half haddF hmulF
  unfold MixedRnErr at hmulErr
  rw [f64ValRat_half] at hmulErr
  have herr : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v).abs ≤ T2.δ_w_v := by
    have hmid : ((1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi) - v).abs ≤ T2.boxReg.δ_dual_v := by
      rw [rat_abs_le_iff]; grind only
    have hstep1 : ((1 / 2 : Rat) * f64ValRat (f64Add vLo vHi) - (1 / 2 : Rat) * (f64ValRat vLo +
      f64ValRat vHi)).abs ≤
        2 * u64 * T2.M_w_v + eta64 := by
      rw [show (1 / 2 : Rat) * f64ValRat (f64Add vLo vHi) - (1 / 2 : Rat) * (f64ValRat vLo +
        f64ValRat vHi) =
          (1 / 2 : Rat) * (f64ValRat (f64Add vLo vHi) - (f64ValRat vLo + f64ValRat vHi)) by grind,
        rat_abs_mul, rat_abs_of_nn (by grind : (0 : Rat) ≤ 1 / 2)]
      have hm := Rat.mul_le_mul_of_nonneg_left hsumAbs (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (t2_pow2_bounds T2).2.2.2.2.2.2.1
      have := eta64_pos; grind only
    have hstep2 : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) -
        (1 / 2 : Rat) * f64ValRat (f64Add vLo vHi)).abs ≤ 2 * u64 * T2.M_w_v + eta64 := by
      rw [f64ValRat_half] at hhalfAbs
      have hm := Rat.mul_le_mul_of_nonneg_left hhalfAbs (Rat.le_of_lt u64_pos)
      have := eta64_pos; grind only
    have ht1 := rat_abs_add_le
      (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) -
        (1 / 2 : Rat) * f64ValRat (f64Add vLo vHi))
      ((1 / 2 : Rat) * f64ValRat (f64Add vLo vHi) - (1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi))
    have ht2 := rat_abs_add_le
      (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - (1 / 2 : Rat) * (f64ValRat vLo +
        f64ValRat vHi))
      ((1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi) - v)
    have he1 : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) -
      (1 / 2 : Rat) * f64ValRat (f64Add vLo vHi)) +
        ((1 / 2 : Rat) * f64ValRat (f64Add vLo vHi) - (1 / 2 : Rat) * (f64ValRat vLo +
          f64ValRat vHi)) =
        f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - (1 / 2 : Rat) * (f64ValRat vLo +
          f64ValRat vHi) := by grind
    have he2 : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) -
      (1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi)) +
        ((1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi) - v) =
        f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v := by grind
    rw [he1] at ht1; rw [he2] at ht2
    unfold Tier2DualGapRegime.δ_w_v
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (t2_pow2_bounds T2).2.2.2.2.2.2.1
    have := eta64_pos; grind only
  have hvmAbs : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi))).abs ≤ T2.M_w_v := by
    have htri := rat_abs_add_le v (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v)
    rw [show v + (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v) =
        f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) by grind] at htri
    have hδ1 : T2.δ_w_v ≤ 1 + T2.M_u := by
      have h1 := t2_δdv_le_quarter_Mdv T2
      have h8u : 8 * u64 ≤ 1 / 4 := by
        unfold u64; rw [show (8 : Rat) * pow2Z (-53) = pow2Z (-50) by
          rw [show (-50 : Int) = ((3 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 3];
            grind]
        rw [show (1 : Rat) / 4 = pow2Z (-2) by
          rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
        exact pow2Z_le_of_le (by omega)
      have h8e : 8 * eta64 ≤ 1 / 4 := by
        unfold eta64; rw [show (8 : Rat) * pow2Z (-1075) = pow2Z (-1072) by
          rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 3];
            grind]
        rw [show (1 : Rat) / 4 = pow2Z (-2) by
          rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
        exact pow2Z_le_of_le (by omega)
      have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
      have hMuGe : T2.boxReg.M_dual_v ≤ T2.M_u := by
        unfold Tier2DualGapRegime.M_u
        have := Rat.mul_nonneg T2.R.hMw (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMβ)
        have := T2.R.hMw; have := T2.boxReg.M_dual_v_nonneg; grind
      have h2' : 8 * u64 * T2.M_w_v ≤ (1 / 4) * T2.M_w_v := Rat.mul_le_mul_of_nonneg_right h8u hMwv0
      unfold Tier2DualGapRegime.δ_w_v Tier2DualGapRegime.M_w_v at h2' ⊢
      have := T2.boxReg.M_dual_v_nonneg; have := (t2_pow2_bounds T2).2.2.2.2.1; grind only
    unfold Tier2DualGapRegime.M_w_v at *; grind only
  exact ⟨haddF, hmulF, herr, hvmAbs⟩

/-! ## 3. Case 1 (`BWEN` or `gw = 0`) Tier-2 Completeness (`t2_case1_bwen_comp_wp`, `<= std3`) -/

public theorem rangeSum_const {p g0 g1 : Nat} (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p) (c : Rat) :
    rangeSum (p := p) g0 g1 (fun _ => c) = ((g1 - g0 : Nat) : Rat) * c := by
  induction g1 with
  | zero =>
    have h0 : g0 = 0 := by omega
    rw [h0, rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | succ m ih =>
    by_cases heq : g0 = m + 1
    · rw [heq, rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl]; grind
    · rw [rangeSum_step (by omega) (by omega), ih (by omega) (by omega),
        show m + 1 - g0 = (m - g0) + 1 by omega, Rat.natCast_add]; grind


#assert_std3 iv_norm_enclose_pair_t2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
