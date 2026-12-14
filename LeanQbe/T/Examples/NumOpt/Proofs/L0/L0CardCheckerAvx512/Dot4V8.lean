/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardCheckerAvx512.Specs
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardCheckerAvx512.Dot4V8`: EVEX-512 `v8f64` Tile Dot & Wrappers (`<= std3`)

Verifies the EVEX-512 `v8f64` 4-leaf FMA dot micro-kernel `l0c1_dot4_tile_v8`
(`bwen_l0_card_checker_avx512.h`, 4 leaves × 8 lanes = 32 doubles/iter) against
`l0c1Dot4TileSpec` using `VecF64LoopKit` (`d := 3`, `L := 8`, `vecFmaDotInv_halve`,
`vecFmaTreeInv4_hsum`, `vecFmaTreeInv_to_fmaTailInv`, `FmaTailInv`) and `Float64ModelBridge3`,
plus the 2 thin 1-line wrapper WPs (`l0c1_dot4_tile` and `bwen_l0_card_check_v8_bytes`).
Uses `fperm` and default heartbeat budget, `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardCheckerAvx512.Dot4V8

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardCheckerAvx512
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardCheckerAvx512.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure FMA Tail, `v8f64` Reduction, & Cauchy-Schwarz Helpers -/

private theorem fmaTailInv_init (as bs : List (BitVec 64)) (n : Nat) :
    FmaTailInv as bs n 0#64 0#64 := by
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  refine ⟨by rw [h0]; exact Nat.zero_le n, fun _ => ⟨fun _ hk => by rw [h0] at hk; omega, 0, 0,
    by rw [h0]; exact Nat.le_refl _, by rw [h0, ratPow_zero]; grind, ?_⟩⟩
  simp [h0, rangeFold_zero, f64ValRat_zero, ratPow_zero]; grind

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : FmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨hiLe, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  refine ⟨by rw [hi1]; omega, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le_sum fa i.toNat
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hB.1 hB.2 hbd
    (hsEq ▸ ffma_mixedRnErr haF hbF hsf (hsEq ▸ hsf'))
  have h1 : 1 ≤ ratPow (1 + u64) (d + 1) := by
    have := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by have := u64_pos; grind : 0 ≤ 1 + u64)
  rw [show (1 + u64) * ((i.toNat : Rat) * ratPow (1 + u64) d) =
      (i.toNat : Rat) * ratPow (1 + u64) (d + 1) by rw [ratPow_succ]; grind] at h2
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, by rw [hi1]; omega,
    by rw [hi1, Rat.natCast_add]; grind, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := by omega
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hstep

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) := by
  unfold rangeFold dot
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n =
      finSum (fun i : Fin n => (f64ValRat (as.getD i.val 0#64) *
        f64ValRat (bs.getD i.val 0#64)).abs) := by
  unfold rangeFold
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem fmaTailInv_cs_bound {as bs : List (BitVec 64)} {n : Nat} {s i : BitVec 64}
    (hiEq : i.toNat = n) (hinv : FmaTailInv as bs n s i) (hsF : f64IsFinite s = true) :
    (∀ k : Fin n, f64IsFinite (as.getD k.val 0#64) = true ∧
      f64IsFinite (bs.getD k.val 0#64) = true) ∧
    let aVec : RVec n := fun k => f64ValRat (as.getD k.val 0#64)
    let bVec : RVec n := fun k => f64ValRat (bs.getD k.val 0#64)
    ∀ (ca cb nu_hi denom_lo coeff_hi eta_n errHi : BitVec 64),
      0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
      normSq aVec ≤ ratSq (f64ValRat ca) → normSq bVec ≤ ratSq (f64ValRat cb) →
      (n : Rat) * u64 ≤ f64ValRat nu_hi →
      f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi → 0 < f64ValRat denom_lo →
      f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi →
      ((n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat eta_n →
      f64ValRat coeff_hi * (f64ValRat ca * f64ValRat cb) + f64ValRat eta_n ≤ f64ValRat errHi →
      (f64ValRat s - dot aVec bVec).abs ≤ f64ValRat errHi := by
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv.2 hsF
  rw [hiEq] at hd hc hbd hfinK
  rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbd
  refine ⟨fun k => hfinK k.val k.isLt, fun ca cb nu_hi denom_lo coeff_hi eta_n errHi
    hca0 hcb0 hca hcb hnu hden hdenPos hcoeff hetaN herr => ?_⟩
  have ⟨hnu_lt1, hcf, heta_bd⟩ := norm_coeff_hi_bound hnu hden hdenPos hcoeff
  have hrat := iv_dot_norm_fma_enclosure_rat (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
    hd hnu_lt1 hca0 hcb0 hca hcb hc hbd
  have hmul := Rat.mul_le_mul_of_nonneg_right hcf (Rat.mul_nonneg hca0 hcb0)
  have hde := Rat.le_trans heta_bd hetaN
  grind

private theorem lane_zeroV8 :
    (fun l : Fin 8 =>
      lane 3 ((((0, 0), (0, 0)), ((0, 0), (0, 0))) : Val (Ty.vec 3 f64))
        l.val) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => omega

private theorem vecFmaDotInv8_hsum_to_tail {as bs : List (BitVec 64)} {n n8 : Nat}
    {v : Val (Ty.vec 3 f64)} {s4 : Val (Ty.vec 2 f64)} {a01 a23 r i : BitVec 64}
    (hn8 : n8 ≤ n)
    (hInv : VecFmaDotInv 8 as bs n8 (fun l => lane 3 v l.val) i)
    (hred : vecFloatRel2 UnpackedFloat.add 2 v.1 v.2 s4)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 s4 0)) (unpackFloat .d (lane 2 s4 1))) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 s4 2)) (unpackFloat .d (lane 2 s4 3))) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    FmaTailInv as bs n r i := by
  have hiMod : i.toNat % 8 = 0 := hInv.2.2.1
  have hPair : VecFmaDotInv 8 as bs n8 (pairLane 2 v.1 v.2) i := by
    rwa [pairLane_eq_lane_succ 2 v]
  have h4 := vecFmaDotInv_halve hPair hred
  have h1 := vecFmaTreeInv4_hsum h4 h01 h23 hr
  exact vecFmaTreeInv_to_fmaTailInv hn8 h1 (fun _ => by omega)

/-! ## 2. `l0c1_dot4_tile_v8_wp` -/

public section

theorem l0c1_dot4_tile_v8_wp (Γ : Env) :
    ∀ xs m Q X, l0c1Dot4TileSpec xs m Q X →
      Func.wp Γ l0c1_dot4_tile_v8_body xs m Q X := by
  rintro ⟨xPtr, thBasePtr, nBV, strideBV, out4Ptr, ⟨⟩⟩ mem Q X
    ⟨xs, th0, th1, th2, th3, out0, R, hm, hRo, hStride, hxsL, hth0L, hth1L, hth2L, hth3L,
     houtL, hn1, hn50, hQ⟩
  subst strideBV
  rcases out0 with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try (simp at houtL)
  unfold Func.wp l0c1_dot4_tile_v8_body
  have hn58 : nBV.toNat < 2 ^ 58 := by omega
  have hRead :
      (∃ Rx, (array64 xPtr xs ⋆ Rx) mem) ∧
      (∃ R0, (array64 thBasePtr th0 ⋆ R0) mem) ∧
      (∃ R1, (array64 (thBasePtr + nBV * 8#64) th1 ⋆ R1) mem) ∧
      (∃ R2, (array64 (thBasePtr + 2#64 * nBV * 8#64) th2 ⋆ R2) mem) ∧
      (∃ R3, (array64 (thBasePtr + 3#64 * nBV * 8#64) th3 ⋆ R3) mem) := by
    rw [sep_iff] at hm
    rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Rx, hRx⟩, ⟨Rt, hRt⟩⟩ := hRo m2 h2
    have hSplit : array64 thBasePtr (th0 ++ th1 ++ th2 ++ th3) =
        (array64 thBasePtr th0 ⋆
         array64 (thBasePtr + nBV * 8#64) th1 ⋆
         array64 (thBasePtr + 2#64 * nBV * 8#64) th2 ⋆
         array64 (thBasePtr + 3#64 * nBV * 8#64) th3) := by
      have ha1 : BitVec.ofNat 64 (8 * th0.length) = nBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hth0L, BitVec.toNat_ofNat, BitVec.toNat_mul]
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      have ha2 : BitVec.ofNat 64 (8 * (th0 ++ th1).length) = 2#64 * nBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq; simp [hth0L, hth1L, BitVec.toNat_mul]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have ha3 : BitVec.ofNat 64 (8 * (th0 ++ th1 ++ th2).length) = 3#64 * nBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq; simp [hth0L, hth1L, hth2L, BitVec.toNat_mul]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [array64_append, array64_append, array64_append, ha1, ha2, ha3]
    rw [hSplit] at hRt
    refine ⟨⟨array64 out4Ptr [o0, o1, o2, o3] ⋆ Rx,
        sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩) (by fperm)⟩,
      ⟨array64 out4Ptr [o0, o1, o2, o3] ⋆ (array64 (thBasePtr + nBV * 8#64) th1 ⋆
          array64 (thBasePtr + 2#64 * nBV * 8#64) th2 ⋆
          array64 (thBasePtr + 3#64 * nBV * 8#64) th3 ⋆ Rt),
        sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by fperm)⟩,
      ⟨array64 out4Ptr [o0, o1, o2, o3] ⋆ (array64 thBasePtr th0 ⋆
          array64 (thBasePtr + 2#64 * nBV * 8#64) th2 ⋆
          array64 (thBasePtr + 3#64 * nBV * 8#64) th3 ⋆ Rt),
        sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by fperm)⟩,
      ⟨array64 out4Ptr [o0, o1, o2, o3] ⋆ (array64 thBasePtr th0 ⋆
          array64 (thBasePtr + nBV * 8#64) th1 ⋆
          array64 (thBasePtr + 3#64 * nBV * 8#64) th3 ⋆ Rt),
        sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by fperm)⟩,
      ⟨array64 out4Ptr [o0, o1, o2, o3] ⋆ (array64 thBasePtr th0 ⋆
          array64 (thBasePtr + nBV * 8#64) th1 ⋆
          array64 (thBasePtr + 2#64 * nBV * 8#64) th2 ⋆ Rt),
        sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by fperm)⟩⟩
  obtain ⟨⟨Rx, hRx⟩, ⟨R0, hR0⟩, ⟨R1, hR1⟩, ⟨R2, hR2⟩, ⟨R3, hR3⟩⟩ := hRead
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJtail : ∀ (i0 s0 s1 s2 s3 : BitVec 64),
          FmaTailInv xs th0 nBV.toNat s0 i0 →
          FmaTailInv xs th1 nBV.toNat s1 i0 →
          FmaTailInv xs th2 nBV.toNat s2 i0 →
          FmaTailInv xs th3 nBV.toNat s3 i0 →
          J (i0, s0, s1, s2, s3, ()) mem := by
        intro i0 s0 s1 s2 s3 ht0 ht1 ht2 ht3
        apply hJ (i0, s0, s1, s2, s3, ()) mem
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64])
              (fun (k, r0, r1, r2, r3, ()) =>
                FmaTailInv xs th0 nBV.toNat r0 k ∧ FmaTailInv xs th1 nBV.toNat r1 k ∧
                FmaTailInv xs th2 nBV.toNat r2 k ∧ FmaTailInv xs th3 nBV.toNat r3 k)
              (fun (k, _, _, _, _, ()) => nBV.toNat - k.toNat)
              (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact ⟨ht0, ht1, ht2, ht3⟩)
              (fun J2 (k, r0, r1, r2, r3, ()) ⟨hi0, hi1, hi2, hi3⟩ ih2 => ?_)
            have hkLe := hi0.1
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hkLt : k.toNat < nBV.toNat := by assumption
                  have hk1 := bv64_add1_toNat k (by omega)
                  rw [hk1]; omega
              · tactic =>
                  have hkLt : k.toNat < nBV.toNat := by assumption
                  exact ⟨fmaTailInv_step hkLt hn58 hi0 (by
                      rw [← getElem_eq_getD xs 0#64 (by omega) rfl,
                        ← getElem_eq_getD th0 0#64 (by omega) rfl]
                      assumption),
                    fmaTailInv_step hkLt hn58 hi1 (by
                      rw [← getElem_eq_getD xs 0#64 (by omega) rfl,
                        ← getElem_eq_getD th1 0#64 (by omega) rfl]
                      assumption),
                    fmaTailInv_step hkLt hn58 hi2 (by
                      rw [← getElem_eq_getD xs 0#64 (by omega) rfl,
                        ← getElem_eq_getD th2 0#64 (by omega) rfl]
                      assumption),
                    fmaTailInv_step hkLt hn58 hi3 (by
                      rw [← getElem_eq_getD xs 0#64 (by omega) rfl,
                        ← getElem_eq_getD th3 0#64 (by omega) rfl]
                      assumption)⟩
              · tactic =>
                  have hkEq : k.toNat = nBV.toNat := by omega
                  refine hQ [r0, r1, r2, r3] _ rfl (by framecalc) fun j => ?_
                  match j with
                  | ⟨0, _⟩ => exact fmaTailInv_cs_bound hkEq hi0
                  | ⟨1, _⟩ => exact fmaTailInv_cs_bound hkEq hi1
                  | ⟨2, _⟩ => exact fmaTailInv_cs_bound hkEq hi2
                  | ⟨3, _⟩ => exact fmaTailInv_cs_bound hkEq hi3
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `n >= 8`: EVEX-512 `v8f64` 4-leaf FMA loop + 4x `c0_v8f64_hsum`
          ftactic =>
            have h8BV : ((8 : BitVec 64)).toNat = 8 := rfl
            have hn8 : 8 ≤ nBV.toNat := by omega
            have hn8Eq : (nBV.toNat &&& 18446744073709551608) = nBV.toNat - nBV.toNat % 8 :=
              bv64_and_not_pow2_sub1_toNat 3 (by decide) nBV
            let n8 := nBV.toNat - nBV.toNat % 8
            refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64,
              Ty.vec 3 f64])
              (fun (k, v0, v1, v2, v3, ()) =>
                VecFmaDotInv 8 xs th0 n8 (fun l => lane 3 v0 l.val) k ∧
                VecFmaDotInv 8 xs th1 n8 (fun l => lane 3 v1 l.val) k ∧
                VecFmaDotInv 8 xs th2 n8 (fun l => lane 3 v2 l.val) k ∧
                VecFmaDotInv 8 xs th3 n8 (fun l => lane 3 v3 l.val) k)
              (fun (k, _, _, _, _, ()) => n8 - k.toNat)
              (fun J1 hJ1 => by
                sym => fsteps_nogrp; tactic =>
                  rw [lane_zeroV8]
                  exact ⟨vecFmaDotInv_init (by decide) xs th0 n8,
                    vecFmaDotInv_init (by decide) xs th1 n8,
                    vecFmaDotInv_init (by decide) xs th2 n8,
                    vecFmaDotInv_init (by decide) xs th3 n8⟩)
              (fun J1 (k, v0, v1, v2, v3, ()) ⟨hv0, hv1, hv2, hv3⟩ ih1 => ?_)
            have hkLe := hv0.2.1; have hkMod := hv0.2.2.1
            have hkMul : k.toNat = 8 * (k.toNat / 8) := by omega
            have hn8Mul : (nBV.toNat &&& 18446744073709551608) = 8 * (nBV.toNat / 8) := by omega
            have hn8Bound : n8 ≤ nBV.toNat := by omega
            generalize thBasePtr + nBV * 8#64 = p1 at hR1 ⊢
            generalize thBasePtr + 2#64 * nBV * 8#64 = p2 at hR2 ⊢
            generalize thBasePtr + 3#64 * nBV * 8#64 = p3 at hR3 ⊢
            sym =>
              fstep; fstep
              · tactic =>
                  clear hQ hm hRo hJtail
                  sym =>
                    fsteps_nogrp
                    fstep using hRx; fsteps_nogrp
                    fstep using hR0; fsteps_nogrp
                    fstep using hR1; fsteps_nogrp
                    fstep using hR2; fsteps_nogrp
                    fstep using hR3; fsteps_nogrp
                    · tactic =>
                        have hkLt : k.toNat < n8 := by omega
                        have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
                          bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                        rw [hk8]; omega
                    · tactic =>
                        have hkLt : k.toNat < n8 := by omega
                        exact ⟨vecFmaDotInv_step1 (d := 3) (by decide) hkLt
                            (by omega) (by omega) hv0 (by assumption)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                          vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega) hv1
                            (by assumption)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                          vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega) hv2
                            (by assumption)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                          vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega) hv3
                            (by assumption)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)⟩
              · fsteps_nogrp
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Bound hv0
                      (by assumption) (by assumption) (by assumption) (by assumption)
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Bound hv1
                      (by assumption) (by assumption) (by assumption) (by assumption)
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Bound hv2
                      (by assumption) (by assumption) (by assumption) (by assumption)
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Bound hv3
                      (by assumption) (by assumption) (by assumption) (by assumption)
        · tactic => exact fmaTailInv_init xs th0 nBV.toNat
        · tactic => exact fmaTailInv_init xs th1 nBV.toNat
        · tactic => exact fmaTailInv_init xs th2 nBV.toNat
        · tactic => exact fmaTailInv_init xs th3 nBV.toNat

/-! ## 3. Thin 1-Line Wrapper WPs (`l0c1_dot4_tile` & `bwen_l0_card_check_v8_bytes`) -/

theorem l0c1_dot4_tile_wrap_wp (Γ : Env)
    (hV8 : Γ.Has "l0c1_dot4_tile_v8" l0c1Dot4TileSpec) :
    ∀ xs m Q X, l0c1Dot4TileSpec xs m Q X →
      Func.wp Γ l0c1_dot4_tile_body xs m Q X := by
  rintro ⟨xPtr, thPtr, n, stride, out4Ptr, ⟨⟩⟩ mem Q X hSpec
  unfold Func.wp l0c1_dot4_tile_body
  exact ⟨Q, X, hV8 _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem bwen_l0_card_check_v8_bytes_wp (Γ : Env)
    (hChk : Γ.Has "bwen_l0_card_check_bytes" bwenL0CardCheckBytesSpec) :
    ∀ xs m Q X, bwenL0CardCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_check_v8_bytes_body xs m Q X := by
  rintro ⟨p, pl, c, cl, w, wl, ⟨⟩⟩ mem Q X hSpec
  unfold Func.wp bwen_l0_card_check_v8_bytes_body
  exact ⟨Q, X, hChk _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

end

#assert_std3 l0c1_dot4_tile_v8_wp
#assert_std3 l0c1_dot4_tile_wrap_wp
#assert_std3 bwen_l0_card_check_v8_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardCheckerAvx512.Dot4V8
