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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure FMA Tail, `v8f64` Reduction, & Cauchy-Schwarz Helpers -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem lt64_of_le_lt50 {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 50) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha (Nat.lt_trans hb (by decide))

private theorem bv64_add_small {i : BitVec 64} (c : Nat) {n : Nat}
    (hle : i.toNat + c ≤ n) (hn : n < 2 ^ 50) :
    (i + OfNat.ofNat c).toNat = i.toNat + c := by
  have hc : c < 2 ^ 64 := lt64_of_le_lt50 (Nat.le_trans (Nat.le_add_left c _) hle) hn
  change (i + BitVec.ofNat 64 c).toNat = i.toNat + c
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (lt64_of_le_lt50 hle hn)]

private theorem eq_mul8_div8 {m : Nat} (h : m % 8 = 0) : m = 8 * (m / 8) := by
  have h1 := Nat.div_add_mod m 8; rw [h, Nat.add_zero] at h1; exact h1.symm

private theorem sub_mod8_eq_mul (m : Nat) : m - m % 8 = 8 * (m / 8) := by
  have h := congrArg (· - m % 8) (Nat.div_add_mod m 8)
  rw [Nat.add_sub_cancel] at h
  exact h.symm

private theorem sub_mod8_mod8 (m : Nat) : (m - m % 8) % 8 = 0 := by
  rw [sub_mod8_eq_mul, Nat.mul_mod_right]

private theorem step8_le_sub_mod8 {i m : Nat} (hi : i < m - m % 8) (hmod : i % 8 = 0) :
    i + 8 ≤ m - m % 8 := by
  have hiEq := eq_mul8_div8 hmod
  have hmEq := sub_mod8_eq_mul m
  have hqLt : i / 8 < m / 8 := Nat.lt_of_not_le fun hge =>
    Nat.not_le_of_gt hi (hmEq.symm ▸ hiEq.symm ▸ Nat.mul_le_mul_left 8 hge)
  have hle := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hqLt)
  rwa [Nat.mul_succ, ← hiEq, ← hmEq] at hle

private theorem step8_le_n {i m : Nat} (hi : i < m - m % 8) (hmod : i % 8 = 0) : i + 8 ≤ m :=
  Nat.le_trans (step8_le_sub_mod8 hi hmod) (Nat.sub_le m _)

private theorem fmaTailInv_init (as bs : List (BitVec 64)) (n : Nat) :
    FmaTailInv as bs n 0#64 0#64 := by
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  refine ⟨h0 ▸ Nat.zero_le n, fun _ =>
    ⟨fun _ hk => absurd (h0 ▸ hk) (Nat.not_lt_zero _), 0, 0, h0 ▸ Nat.le_refl 0,
      by simp [h0, ratPow_zero], by
        rw [h0, rangeFold_zero, rangeFold_zero, f64ValRat_zero, ratPow_zero, Rat.sub_self,
          Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, rat_abs_eq,
          ite_eq_left (Rat.le_refl : (0 : Rat) ≤ 0)]
        exact Rat.le_refl⟩⟩

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn50 : n < 2 ^ 50)
    (hinv : FmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨_, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_small 1 (Nat.succ_le_of_lt hiLt) hn50
  refine ⟨hi1 ▸ Nat.succ_le_of_lt hiLt, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le_sum fa i.toNat
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hB.1 hB.2 hbd
    (hsEq ▸ ffma_mixedRnErr haF hbF hsf (hsEq ▸ hsf'))
  have hu : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu1 : 1 ≤ 1 + u64 := by
    have := Rat.add_le_add_left (c := (1 : Rat)).mpr hu; rwa [Rat.add_zero] at this
  have h1 : 1 ≤ ratPow (1 + u64) (d + 1) := by
    have := ratPow_mono_of_ge_one hu1 (Nat.zero_le (d + 1)); rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) hu)
  rw [show (1 + u64) * ((i.toNat : Rat) * ratPow (1 + u64) d) =
      (i.toNat : Rat) * ratPow (1 + u64) (d + 1) by rw [ratPow_succ]; ac_rfl] at h2
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, hi1 ▸ Nat.add_le_add_right hd 1, by
    rw [hi1, Rat.natCast_add, Rat.add_mul (i.toNat : Rat),
      show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr h2) (Rat.add_le_add_left.mpr h1), ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.not_lt.mp hlt)
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hstep

private theorem fmaTailInv_step_elem {as bs : List (BitVec 64)} {n : Nat} {s s' k : BitVec 64}
    (haL : as.length = n) (hbL : bs.length = n) (hkLt : k.toNat < n) (hn50 : n < 2 ^ 50)
    (hinv : FmaTailInv as bs n s k)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as[k.toNat]'(haL ▸ hkLt))) (unpackFloat .d (bs[k.toNat]'(hbL ▸ hkLt)))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (k + 1#64) := by
  rw [getElem_eq_getD as 0#64 (haL ▸ hkLt) rfl, getElem_eq_getD bs 0#64 (hbL ▸ hkLt) rfl] at hs'
  exact fmaTailInv_step hkLt hn50 hinv hs'

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) :=
  (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n =
      finSum (fun i : Fin n => (f64ValRat (as.getD i.val 0#64) *
        f64ValRat (bs.getD i.val 0#64)).abs) :=
  (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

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
  exact Rat.le_trans hrat (Rat.le_trans
    (Rat.le_trans (Rat.add_le_add_right.mpr hmul) (Rat.add_le_add_left.mpr hde)) herr)

private theorem lane_zeroV8 :
    (fun l : Fin 8 =>
      lane 3 ((((0, 0), (0, 0)), ((0, 0), (0, 0))) : Val (Ty.vec 3 f64))
        l.val) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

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
  have hiEq := eq_mul8_div8 hInv.2.2.1
  have hPair : VecFmaDotInv 8 as bs n8 (pairLane 2 v.1 v.2) i := by
    rwa [pairLane_eq_lane_succ 2 v]
  refine vecFmaTreeInv_to_fmaTailInv hn8 (vecFmaTreeInv4_hsum (vecFmaDotInv_halve hPair hred)
    h01 h23 hr) fun hpos => ?_
  have hqPos : 1 ≤ i.toNat / 8 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.mul_zero] at hiEq; exact Nat.ne_of_gt hpos hiEq
  have hd := vecFma_halve_depth_le 3 (i.toNat / 8) hqPos
  change i.toNat / 8 + 3 ≤ 8 * (i.toNat / 8) at hd
  rwa [← hiEq] at hd

private theorem vecFmaDotInv8_step_slice {as bs : List (BitVec 64)} {n : Nat}
    {acc acc' : Val (Ty.vec 3 f64)} {k : BitVec 64}
    (haL : as.length = n) (hbL : bs.length = n) (hn50 : n < 2 ^ 50)
    (hkLt : k.toNat < n - n % 8) (hkMod : k.toNat % 8 = 0)
    (hInv : VecFmaDotInv 8 as bs (n - n % 8) (fun l => lane 3 acc l.val) k)
    (hRel : vecFloatRel3 UnpackedFloat.fma 3
      (vecF64OfList 3 ((as.drop k.toNat).take 8))
      (vecF64OfList 3 ((bs.drop k.toNat).take 8)) acc acc') :
    VecFmaDotInv 8 as bs (n - n % 8) (fun l => lane 3 acc' l.val) (k + 8#64) :=
  vecFmaDotInv_step1 (d := 3) (by decide) hkLt (sub_mod8_mod8 n)
    (lt64_of_le_lt50 (Nat.sub_le n _) hn50) hInv hRel
    (fun l => lane_vecF64OfList_slice (haL.symm ▸ step8_le_n hkLt hkMod) l.isLt)
    (fun l => lane_vecF64OfList_slice (hbL.symm ▸ step8_le_n hkLt hkMod) l.isLt)

private theorem split4_ro {p0 p1 p2 p3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (p0 ⋆ p1 ⋆ p2 ⋆ p3 ⋆ R) m) :
    (∃ R0, (p0 ⋆ R0) m) ∧ (∃ R1, (p1 ⋆ R1) m) ∧ (∃ R2, (p2 ⋆ R2) m) ∧ (∃ R3, (p3 ⋆ R3) m) :=
  ⟨⟨p1 ⋆ p2 ⋆ p3 ⋆ R, sep_cast h (by fperm)⟩, ⟨p0 ⋆ p2 ⋆ p3 ⋆ R, sep_cast h (by fperm)⟩,
   ⟨p0 ⋆ p1 ⋆ p3 ⋆ R, sep_cast h (by fperm)⟩, ⟨p0 ⋆ p1 ⋆ p2 ⋆ R, sep_cast h (by fperm)⟩⟩

/-! ## 2. `l0c1_dot4_tile_v8_wp` -/

public section

theorem l0c1_dot4_tile_v8_wp (Γ : Env) :
    ∀ xs m Q X, l0c1Dot4TileSpec xs m Q X →
      Func.wp Γ l0c1_dot4_tile_v8_body xs m Q X := by
  rintro ⟨xPtr, thBasePtr, nBV, strideBV, out4Ptr, ⟨⟩⟩ mem Q X
    ⟨xs, th0, th1, th2, th3, out0, R, hm, hRo, hStride, hxsL, hth0L, hth1L, hth2L, hth3L,
     houtL, _, hn50, hQ⟩
  subst strideBV
  rcases out0 with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try (simp at houtL)
  have hRead :
      (∃ Rx, (array64 xPtr xs ⋆ Rx) mem) ∧
      (∃ R0, (array64 thBasePtr th0 ⋆ R0) mem) ∧
      (∃ R1, (array64 (thBasePtr + nBV * 8#64) th1 ⋆ R1) mem) ∧
      (∃ R2, (array64 (thBasePtr + 2#64 * nBV * 8#64) th2 ⋆ R2) mem) ∧
      (∃ R3, (array64 (thBasePtr + 3#64 * nBV * 8#64) th3 ⋆ R3) mem) := by
    rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨⟨Rx, hRx⟩, ⟨Rt, hRt⟩⟩ := hRo m2 h2
    have hmul8 : BitVec.ofNat 64 (8 * nBV.toNat) = nBV * 8#64 := by
      rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have ha1 : BitVec.ofNat 64 (8 * th0.length) = nBV * 8#64 := by rw [hth0L, hmul8]
    have ha2 : BitVec.ofNat 64 (8 * (th0 ++ th1).length) = 2#64 * nBV * 8#64 := by
      rw [List.length_append, hth0L, hth1L, Nat.mul_add, BitVec.ofNat_add, hmul8,
        ← BitVec.add_mul, ← BitVec.two_mul]
    have ha3 : BitVec.ofNat 64 (8 * (th0 ++ th1 ++ th2).length) = 3#64 * nBV * 8#64 := by
      rw [List.length_append, List.length_append, hth0L, hth1L, hth2L, Nat.mul_add, Nat.mul_add,
        BitVec.ofNat_add, BitVec.ofNat_add, hmul8, ← BitVec.add_mul, ← BitVec.two_mul,
        show (3#64 : BitVec 64) = 2#64 + 1#64 from rfl, BitVec.add_mul, BitVec.one_mul,
        BitVec.add_mul]
    rw [array64_append, array64_append, array64_append, ha1, ha2, ha3] at hRt
    exact ⟨⟨array64 out4Ptr [o0, o1, o2, o3] ⋆ Rx,
        sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩) (by fperm)⟩,
      split4_ro (R := array64 out4Ptr [o0, o1, o2, o3] ⋆ Rt)
        (sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by fperm))⟩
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
          J (i0, s0, s1, s2, s3, ()) mem := fun i0 s0 s1 s2 s3 ht0 ht1 ht2 ht3 =>
        hJ (i0, s0, s1, s2, s3, ()) mem <| by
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
                    rw [bv64_add_small 1 (Nat.succ_le_of_lt hkLt) hn50]
                    exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
                · tactic =>
                    have hkLt : k.toNat < nBV.toNat := by assumption
                    exact ⟨fmaTailInv_step_elem hxsL hth0L hkLt hn50 hi0 (by assumption),
                      fmaTailInv_step_elem hxsL hth1L hkLt hn50 hi1 (by assumption),
                      fmaTailInv_step_elem hxsL hth2L hkLt hn50 hi2 (by assumption),
                      fmaTailInv_step_elem hxsL hth3L hkLt hn50 hi3 (by assumption)⟩
                · tactic =>
                    have hkEq : k.toNat = nBV.toNat :=
                      Nat.le_antisymm hkLe (Nat.not_lt.mp ‹¬(k.toNat < nBV.toNat)›)
                    refine hQ [r0, r1, r2, r3] _ rfl (by framecalc) fun j => ?_
                    match j with
                    | ⟨0, _⟩ => exact fmaTailInv_cs_bound hkEq hi0
                    | ⟨1, _⟩ => exact fmaTailInv_cs_bound hkEq hi1
                    | ⟨2, _⟩ => exact fmaTailInv_cs_bound hkEq hi2
                    | ⟨3, _⟩ => exact fmaTailInv_cs_bound hkEq hi3
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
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
            have hkMod := hv0.2.2.1
            have hkMul : k.toNat = 8 * (k.toNat / 8) := eq_mul8_div8 hkMod
            have hn8Mul : (nBV.toNat &&& 18446744073709551608) = 8 * (nBV.toNat / 8) :=
              hn8Eq.trans (sub_mod8_eq_mul nBV.toNat)
            have hn8Le : n8 ≤ nBV.toNat := Nat.sub_le _ _
            have hn8Bound : 8 * (nBV.toNat / 8) ≤ nBV.toNat := sub_mod8_eq_mul nBV.toNat ▸ hn8Le
            generalize thBasePtr + nBV * 8#64 = p1 at hR1 ⊢
            generalize thBasePtr + 2#64 * nBV * 8#64 = p2 at hR2 ⊢
            generalize thBasePtr + 3#64 * nBV * 8#64 = p3 at hR3 ⊢
            sym =>
              fstep; fstep
              · tactic =>
                  clear hQ hm hRo hJtail
                  have hkLt : k.toNat < n8 := by
                    dsimp only [n8]; rw [← hn8Eq]; assumption
                  sym =>
                    fsteps_nogrp
                    fstep using hRx; fsteps_nogrp
                    fstep using hR0; fsteps_nogrp
                    fstep using hR1; fsteps_nogrp
                    fstep using hR2; fsteps_nogrp
                    fstep using hR3; fsteps_nogrp
                    · tactic =>
                        rw [bv64_add_small 8 (step8_le_n hkLt hkMod) hn50]
                        exact Nat.sub_lt_sub_left hkLt (Nat.lt_add_of_pos_right (by decide))
                    · tactic =>
                        exact ⟨vecFmaDotInv8_step_slice hxsL hth0L hn50 hkLt hkMod hv0
                            (by assumption),
                          vecFmaDotInv8_step_slice hxsL hth1L hn50 hkLt hkMod hv1 (by assumption),
                          vecFmaDotInv8_step_slice hxsL hth2L hn50 hkLt hkMod hv2 (by assumption),
                          vecFmaDotInv8_step_slice hxsL hth3L hn50 hkLt hkMod hv3 (by assumption)⟩
              · fsteps_nogrp
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Le hv0
                      (by assumption) (by assumption) (by assumption) (by assumption)
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Le hv1
                      (by assumption) (by assumption) (by assumption) (by assumption)
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Le hv2
                      (by assumption) (by assumption) (by assumption) (by assumption)
                · tactic =>
                    exact vecFmaDotInv8_hsum_to_tail hn8Le hv3
                      (by assumption) (by assumption) (by assumption) (by assumption)
        · tactic => exact fmaTailInv_init xs th0 nBV.toNat
        · tactic => exact fmaTailInv_init xs th1 nBV.toNat
        · tactic => exact fmaTailInv_init xs th2 nBV.toNat
        · tactic => exact fmaTailInv_init xs th3 nBV.toNat

/-! ## 3. Thin 1-Line Wrapper WPs (`l0c1_dot4_tile` & `bwen_l0_card_check_v8_bytes`) -/

theorem l0c1_dot4_tile_wrap_wp (Γ : Env)
    (hV8 : Γ.Has "l0c1_dot4_tile_v8" l0c1Dot4TileSpec) :
    ∀ xs m Q X, l0c1Dot4TileSpec xs m Q X →
      Func.wp Γ l0c1_dot4_tile_body xs m Q X :=
  fun ⟨_, _, _, _, _, ⟨⟩⟩ _ Q X hSpec =>
    ⟨Q, X, hV8 _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem bwen_l0_card_check_v8_bytes_wp (Γ : Env)
    (hChk : Γ.Has "bwen_l0_card_check_bytes" bwenL0CardCheckBytesSpec) :
    ∀ xs m Q X, bwenL0CardCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_check_v8_bytes_body xs m Q X :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ Q X hSpec =>
    ⟨Q, X, hChk _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

end

#assert_std3 l0c1_dot4_tile_v8_wp
#assert_std3 l0c1_dot4_tile_wrap_wp
#assert_std3 bwen_l0_card_check_v8_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardCheckerAvx512.Dot4V8
