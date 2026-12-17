/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShardAvx512.Specs
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShardAvx512.Dot4V8`: Verified EVEX-512 `v8f64` 4-Col Dot + Wrappers (`<= std3`)

Verifies `iv_dot4_and_norm_f64_v8` (`bwen_dual_shard_avx512.h`, 4 cols × 8 lanes = 32 doubles/iter)
against `ivDot4AndNormF64Spec` using `VecF64LoopKit` (`d := 3`, `L := 8`) and modular `c0_subexpr!`
splits (`ivDot4V8VecSub`, `ivDot4V8TailSub`), plus the 4 thin 1-line wrapper WPs
(`iv_dot4_and_norm_f64`, `bwen_dual_shard_v8_{worker,reduce,check_single}_bytes`).
Zero `maxHeartbeats` overrides, `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Dot4V8

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShardAvx512
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 1. Pure FMA Tail, `v8f64` Reduction, & 4-Column Slice Helpers -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem lt64_of_le_lt58 {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 58) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha (Nat.lt_trans hb (by decide))

private theorem bv64_add_small {i : BitVec 64} (c : Nat) {n : Nat}
    (hle : i.toNat + c ≤ n) (hn : n < 2 ^ 58) :
    (i + OfNat.ofNat c).toNat = i.toNat + c := by
  have hc : c < 2 ^ 64 := lt64_of_le_lt58 (Nat.le_trans (Nat.le_add_left c _) hle) hn
  change (i + BitVec.ofNat 64 c).toNat = i.toNat + c
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (lt64_of_le_lt58 hle hn)]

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

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have hu1 : 1 ≤ 1 + u := by
    have := Rat.add_le_add_left (c := (1 : Rat)).mpr hu; rwa [Rat.add_zero] at this
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one hu1 (Nat.zero_le (d + 1)); rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) hu)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; ac_rfl] at h2
  rw [Rat.natCast_add, Rat.add_mul (k : Rat), show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h2) (Rat.add_le_add_left.mpr h1)

private theorem f64Fma_self_nonneg_rel {a sOld sNew : BitVec 64}
    (hsOld : f64IsNonnegOrPosInfOrNaN sOld)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d a) (unpackFloat .d sOld)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := by cases hb : isFloatNaN .d sNew <;> simp_all
    have heq : sNew = f64Fma a a sOld := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [heq]; exact f64Fma_self_nonneg_closed a hsOld

private theorem f64Nonneg_of_finite {b : BitVec 64}
    (h : f64IsNonnegOrPosInfOrNaN b) (hf : f64IsFinite b = true) : 0 ≤ f64ValRat b := by
  rcases h with ⟨_, hnn⟩ | hinf | hnan
  · exact hnn
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hinf] at h1; cases h1
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hnan] at h1; cases h1

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : FmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨_, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_small 1 (Nat.succ_le_of_lt hiLt) hn58
  refine ⟨hi1 ▸ Nat.succ_le_of_lt hiLt, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le_sum fa i.toNat
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hB.1 hB.2 hbd
    (hsEq ▸ ffma_mixedRnErr haF hbF hsf (hsEq ▸ hsf'))
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, hi1 ▸ Nat.add_le_add_right hd 1,
    hi1 ▸ fma_c_eta_step (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.not_lt.mp hlt)
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hstep

private theorem fmaTailInv_step_elem {as bs : List (BitVec 64)} {n : Nat} {s s' k : BitVec 64}
    (haL : as.length = n) (hbL : bs.length = n) (hkLt : k.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : FmaTailInv as bs n s k)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as[k.toNat]'(haL ▸ hkLt))) (unpackFloat .d (bs[k.toNat]'(hbL ▸ hkLt)))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (k + 1#64) := by
  rw [getElem_eq_getD as 0#64 (haL ▸ hkLt) rfl, getElem_eq_getD bs 0#64 (hbL ▸ hkLt) rfl] at hs'
  exact fmaTailInv_step hkLt hn58 hinv hs'

private theorem lane_zeroV8 :
    (fun l : Fin 8 =>
      lane 3 ((((0#64, 0#64), (0#64, 0#64)), ((0#64, 0#64), (0#64, 0#64))) : Val (Ty.vec 3 f64))
        l.val) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

private theorem vecFmaNonneg_zeroV8 :
    VecFmaNonneg 3 ((((0#64, 0#64), (0#64, 0#64)), ((0#64, 0#64), (0#64, 0#64))) :
      Val (Ty.vec 3 f64)) :=
  fun ⟨l, hl⟩ => by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact f64IsNonnegOrPosInfOrNaN_zero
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

private theorem vecFmaNonneg_hsum8 {v : Val (Ty.vec 3 f64)} {s4 : Val (Ty.vec 2 f64)}
    {a01 a23 r : BitVec 64}
    (hv : VecFmaNonneg 3 v)
    (hred : vecFloatRel2 UnpackedFloat.add 2 v.1 v.2 s4)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 s4 0)) (unpackFloat .d (lane 2 s4 1))) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 s4 2)) (unpackFloat .d (lane 2 s4 3))) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    f64IsNonnegOrPosInfOrNaN r := by
  have hLo : VecFmaNonneg 2 v.1 := fun ⟨l, hl⟩ => by
    have h := hv ⟨l, Nat.lt_trans hl (by decide)⟩
    have hlEq : lane 3 v l = lane 2 v.1 l := by simp [lane, hl]
    rwa [hlEq] at h
  have hHi : VecFmaNonneg 2 v.2 := fun ⟨l, hl⟩ => by
    have h := hv ⟨4 + l, Nat.add_lt_add_left hl 4⟩
    have hlEq : lane 3 v (4 + l) = lane 2 v.2 l := by
      simp [lane, Nat.not_lt_of_ge (Nat.le_add_right 4 l)]
    rwa [hlEq] at h
  exact vecFmaNonneg_hsum4 (vecFmaNonneg_halve hLo hHi hred) h01 h23 hr

private theorem vecFmaDotInv8_step_slice {as bs : List (BitVec 64)} {n : Nat}
    {va vb acc acc' : Val (Ty.vec 3 f64)} {i : BitVec 64}
    (haL : as.length = n) (hbL : bs.length = n) (hn58 : n < 2 ^ 58)
    (hiLt : i.toNat < n - n % 8) (hiMod : i.toNat % 8 = 0)
    (hva : va = vecF64OfList 3 ((as.drop i.toNat).take 8))
    (hvb : vb = vecF64OfList 3 ((bs.drop i.toNat).take 8))
    (hInv : VecFmaDotInv 8 as bs (n - n % 8) (fun l => lane 3 acc l.val) i)
    (hRel : vecFloatRel3 UnpackedFloat.fma 3 va vb acc acc') :
    VecFmaDotInv 8 as bs (n - n % 8) (fun l => lane 3 acc' l.val) (i + 8#64) := by
  subst hva; subst hvb
  exact vecFmaDotInv_step1 (d := 3) (by decide) hiLt (sub_mod8_mod8 n)
    (lt64_of_le_lt58 (Nat.sub_le n _) hn58) hInv hRel
    (fun l => lane_vecF64OfList_slice (haL.symm ▸ step8_le_n hiLt hiMod) l.isLt)
    (fun l => lane_vecF64OfList_slice (hbL.symm ▸ step8_le_n hiLt hiMod) l.isLt)

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) :=
  (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n =
      finSum (fun i : Fin n =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) :=
  (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem normSq_eq_abs_prod {n : Nat} (a : RVec n) :
    finSum (fun i : Fin n => (a i * a i).abs) = normSq a :=
  finSum_congr fun i => by rw [rat_abs_eq]; exact ite_eq_left (ratSq_nonneg (a i))

private theorem colSlice_getD {x4Ws : List (BitVec 64)} {n k i : Nat} (hi : i < n) :
    ((x4Ws.drop (k * n)).take n).getD i 0#64 = x4Ws.getD (k * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

private theorem colSlice_le {len n k : Nat} (hlen : len = 4 * n) (hk : k < 4) :
    n ≤ len - k * n := by
  have h1 : (k + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hk)
  rw [Nat.add_mul, Nat.one_mul, ← hlen] at h1
  exact Nat.le_sub_of_add_le' h1

private theorem colSlice_len {xs : List (BitVec 64)} {n k : Nat}
    (hlen : xs.length = 4 * n) (hk : k < 4) :
    ((xs.drop (k * n)).take n).length = n := by
  rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (colSlice_le hlen hk)

private theorem array64_split4 (base : BitVec 64) (xs : List (BitVec 64)) (n : BitVec 64)
    (hlen : xs.length = 4 * n.toNat) :
    array64 base xs =
      (array64 base (xs.take n.toNat) ⋆
       array64 (base + n * 8#64) ((xs.drop n.toNat).take n.toNat) ⋆
       array64 (base + 2#64 * n * 8#64) ((xs.drop (2 * n.toNat)).take n.toNat) ⋆
       array64 (base + 3#64 * n * 8#64) ((xs.drop (3 * n.toNat)).take n.toNat)) := by
  have h1 := array64_split_at base xs n.toNat
    (by simpa using colSlice_le hlen (k := 0) (by decide))
  have h2 := array64_split_at (base + n * 8#64) (xs.drop n.toNat) n.toNat
    (by rw [List.length_drop]; simpa using colSlice_le hlen (k := 1) (by decide))
  have h3 := array64_split_at (base + 2#64 * n * 8#64) (xs.drop (2 * n.toNat)) n.toNat
    (by rw [List.length_drop]; exact colSlice_le hlen (k := 2) (by decide))
  have hmul8 : BitVec.ofNat 64 (8 * n.toNat) = n * 8#64 := by
    rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ha1 : base + BitVec.ofNat 64 (8 * n.toNat) = base + n * 8#64 := by rw [hmul8]
  have ha2 : base + n * 8#64 + BitVec.ofNat 64 (8 * n.toNat) = base + 2#64 * n * 8#64 := by
    rw [hmul8, BitVec.add_assoc, ← BitVec.add_mul, ← BitVec.two_mul]
  have ha3 : base + 2#64 * n * 8#64 + BitVec.ofNat 64 (8 * n.toNat) =
      base + 3#64 * n * 8#64 := by
    rw [hmul8, BitVec.add_assoc,
      show (3#64 : BitVec 64) = 2#64 + 1#64 from rfl, BitVec.add_mul, BitVec.one_mul,
      BitVec.add_mul]
  have h3n : 2 * n.toNat + n.toNat = 3 * n.toNat := by
    rw [show 3 = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have hdrop4 : (xs.drop (2 * n.toNat)).drop n.toNat = (xs.drop (3 * n.toNat)).take n.toNat := by
    rw [List.drop_drop, h3n, List.take_of_length_le]
    rw [List.length_drop, hlen, show 4 * n.toNat = 3 * n.toNat + n.toNat by
      rw [show 4 = 3 + 1 from rfl, Nat.add_mul, Nat.one_mul], Nat.add_sub_cancel_left]
    exact Nat.le_refl _
  rw [h1, ha1, h2, ha2, List.drop_drop, (Nat.two_mul n.toNat).symm, h3, ha3, hdrop4]
  fperm

private theorem col_finish_bounds {x4Ws thWs : List (BitVec 64)} {n k : Nat} {sk a2k : BitVec 64}
    (hS : FmaTailInv ((x4Ws.drop (k * n)).take n) thWs n sk (BitVec.ofNat 64 n))
    (hX : FmaTailInv ((x4Ws.drop (k * n)).take n) ((x4Ws.drop (k * n)).take n) n a2k
      (BitVec.ofNat 64 n))
    (hn58 : n < 2 ^ 58)
    (hnn : f64IsNonnegOrPosInfOrNaN a2k)
    (hsF : f64IsFinite sk = true) (ha2F : f64IsFinite a2k = true) :
    let xkVec : RVec n := fun i => f64ValRat (x4Ws.getD (k * n + i.val) 0#64)
    let tVec : RVec n := fun i => f64ValRat (thWs.getD i.val 0#64)
    (∀ i : Fin n, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
    f64IsFinite sk = true ∧ f64IsFinite a2k = true ∧ 0 ≤ f64ValRat a2k ∧
    (∀ i : Fin n, f64IsFinite (x4Ws.getD (k * n + i.val) 0#64) = true) ∧
    (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat sk - dot xkVec tVec).abs ≤
        (ratPow (1 + u64) d - 1) * finSum (fun i => (xkVec i * tVec i).abs) + c_eta * eta64) ∧
    (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2k - normSq xkVec).abs ≤
        (ratPow (1 + u64) d - 1) * normSq xkVec + c_eta * eta64) := by
  have hnEq : (BitVec.ofNat 64 n).toNat = n :=
    toNat_ofNat_lt64 (lt64_of_le_lt58 (Nat.le_refl _) hn58)
  obtain ⟨hfinS, dS, cS, hdS, hcS, hbdS⟩ := hS.2 hsF
  obtain ⟨_, dX, cX, hdX, hcX, hbdX⟩ := hX.2 ha2F
  rw [hnEq] at hfinS hdS hcS hbdS hdX hcX hbdX
  rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbdS hbdX
  rw [dot_self, normSq_eq_abs_prod] at hbdX
  have hEqCol : (fun i : Fin n => f64ValRat (((x4Ws.drop (k * n)).take n).getD i.val 0#64)) =
      (fun i : Fin n => f64ValRat (x4Ws.getD (k * n + i.val) 0#64)) :=
    funext fun i => by rw [colSlice_getD i.isLt]
  have hAbsEq : finSum (fun i : Fin n =>
      (f64ValRat (((x4Ws.drop (k * n)).take n).getD i.val 0#64) * f64ValRat
        (thWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n =>
        (f64ValRat (x4Ws.getD (k * n + i.val) 0#64) * f64ValRat (thWs.getD i.val 0#64)).abs) :=
    finSum_congr fun i => by rw [colSlice_getD i.isLt]
  rw [hEqCol, hAbsEq] at hbdS
  rw [hEqCol] at hbdX
  exact ⟨fun i => (hfinS i.val i.isLt).2, hsF, ha2F, f64Nonneg_of_finite hnn ha2F,
    fun i => by rw [← colSlice_getD i.isLt]; exact (hfinS i.val i.isLt).1,
    ⟨dS, cS, hdS, hcS, hbdS⟩, ⟨dX, cX, hdX, hcX, hbdX⟩⟩

/-! ## 2. Split `v8f64` Loop & Scalar Tail Sub-Lemmas (`0` `maxHeartbeats` overrides) -/

private def Dot4V8VecInv (c0 c1 c2 c3 thWs : List (BitVec 64)) (n8 : Nat)
    (i : BitVec 64) (vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3 : Val (Ty.vec 3 f64)) : Prop :=
  VecFmaDotInv 8 c0 thWs n8 (fun l => lane 3 vs0 l.val) i ∧
  VecFmaDotInv 8 c1 thWs n8 (fun l => lane 3 vs1 l.val) i ∧
  VecFmaDotInv 8 c2 thWs n8 (fun l => lane 3 vs2 l.val) i ∧
  VecFmaDotInv 8 c3 thWs n8 (fun l => lane 3 vs3 l.val) i ∧
  VecFmaDotInv 8 c0 c0 n8 (fun l => lane 3 vx0 l.val) i ∧
  VecFmaDotInv 8 c1 c1 n8 (fun l => lane 3 vx1 l.val) i ∧
  VecFmaDotInv 8 c2 c2 n8 (fun l => lane 3 vx2 l.val) i ∧
  VecFmaDotInv 8 c3 c3 n8 (fun l => lane 3 vx3 l.val) i ∧
  VecFmaNonneg 3 vx0 ∧ VecFmaNonneg 3 vx1 ∧ VecFmaNonneg 3 vx2 ∧ VecFmaNonneg 3 vx3

private def Dot4V8TailInv (c0 c1 c2 c3 thWs : List (BitVec 64)) (n : Nat)
    (s0 s1 s2 s3 a0 a1 a2 a3 k : BitVec 64) : Prop :=
  FmaTailInv c0 thWs n s0 k ∧ FmaTailInv c1 thWs n s1 k ∧
  FmaTailInv c2 thWs n s2 k ∧ FmaTailInv c3 thWs n s3 k ∧
  FmaTailInv c0 c0 n a0 k ∧ FmaTailInv c1 c1 n a1 k ∧
  FmaTailInv c2 c2 n a2 k ∧ FmaTailInv c3 c3 n a3 k ∧
  f64IsNonnegOrPosInfOrNaN a0 ∧ f64IsNonnegOrPosInfOrNaN a1 ∧
  f64IsNonnegOrPosInfOrNaN a2 ∧ f64IsNonnegOrPosInfOrNaN a3

private def Dot4V8Post (s4Ptr a2Ptr n : BitVec 64) (x4Ws thWs : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (s4' a2' : List (BitVec 64)) (m' : Mem 64),
    s4'.length = 4 → a2'.length = 4 →
    (array64 s4Ptr s4' ⋆ array64 a2Ptr a2' ⋆ R) m' →
    (ok = true →
      (∀ i : Fin n.toNat, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
      ∀ k : Fin 4,
        let sk := s4'.getD k.val 0#64
        let a2k := a2'.getD k.val 0#64
        let xkVec : RVec n.toNat := fun i => f64ValRat (x4Ws.getD (k.val * n.toNat + i.val) 0#64)
        let tVec : RVec n.toNat := fun i => f64ValRat (thWs.getD i.val 0#64)
        f64IsFinite sk = true ∧ f64IsFinite a2k = true ∧ 0 ≤ f64ValRat a2k ∧
        (∀ i : Fin n.toNat, f64IsFinite (x4Ws.getD (k.val * n.toNat + i.val) 0#64) = true) ∧
        (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat sk - dot xkVec tVec).abs ≤
            (ratPow (1 + u64) d - 1) * finSum (fun i => (xkVec i * tVec i).abs) + c_eta * eta64) ∧
        (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat a2k - normSq xkVec).abs ≤
            (ratPow (1 + u64) d - 1) * normSq xkVec + c_eta * eta64)) →
    Q (ok, ()) m'

private c0_subexpr! ivDot4V8VecSub from iv_dot4_and_norm_f64_v8_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! ivDot4V8Half2Sub from iv_dot4_and_norm_f64_v8_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
   to_load 3, loadSkip, letSkip, letSkip]

private c0_subexpr! ivDot4V8TailSub from iv_dot4_and_norm_f64_v8_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private theorem getD_set4 {xs : List (BitVec 64)} (hl : xs.length = 4) (v0 v1 v2 v3 : BitVec 64) :
    let ys := (((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3
    ys.length = 4 ∧ ys.getD 0 0#64 = v0 ∧ ys.getD 1 0#64 = v1 ∧
    ys.getD 2 0#64 = v2 ∧ ys.getD 3 0#64 = v3 := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases hl
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem iv_dot4_v8_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {x0Ptr thPtr n s4Ptr a2Ptr x1Ptr x2Ptr x3Ptr : BitVec 64}
    {c0 c1 c2 c3 thWs x4Ws s4_0 a2_0 : List (BitVec 64)}
    {R Rx0 Rx1 Rx2 Rx3 Rt : Mem 64 → Prop} {mem : Mem 64}
    {iVal : BitVec 64}
    {v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3 : Val (Ty.vec 3 f64)}
    (hc0Eq : c0 = (x4Ws.drop (0 * n.toNat)).take n.toNat)
    (hc1Eq : c1 = (x4Ws.drop (1 * n.toNat)).take n.toNat)
    (hc2Eq : c2 = (x4Ws.drop (2 * n.toNat)).take n.toNat)
    (hc3Eq : c3 = (x4Ws.drop (3 * n.toNat)).take n.toNat)
    (hx4L : x4Ws.length = 4 * n.toNat) (hthL : thWs.length = n.toNat)
    (hn58 : n.toNat < 2 ^ 58)
    (hm : (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) mem)
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4)
    (hRx0 : (array64 x0Ptr c0 ⋆ Rx0) mem) (hRx1 : (array64 x1Ptr c1 ⋆ Rx1) mem)
    (hRx2 : (array64 x2Ptr c2 ⋆ Rx2) mem) (hRx3 : (array64 x3Ptr c3 ⋆ Rx3) mem)
    (hRt : (array64 thPtr thWs ⋆ Rt) mem)
    (hVec : Dot4V8VecInv c0 c1 c2 c3 thWs (n.toNat - n.toNat % 8) iVal
      v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3)
    (hQ : Dot4V8Post s4Ptr a2Ptr n x4Ws thWs R Q) :
    wp Γ Q X (ivDot4V8TailSub x0Ptr thPtr n s4Ptr a2Ptr x1Ptr x2Ptr x3Ptr
      iVal v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3) mem := by
  dsimp only [ivDot4V8TailSub]
  have hc0L : c0.length = n.toNat := hc0Eq ▸ colSlice_len hx4L (by decide)
  have hc1L : c1.length = n.toNat := hc1Eq ▸ colSlice_len hx4L (by decide)
  have hc2L : c2.length = n.toNat := hc2Eq ▸ colSlice_len hx4L (by decide)
  have hc3L : c3.length = n.toNat := hc3Eq ▸ colSlice_len hx4L (by decide)
  have hn8Le : n.toNat - n.toNat % 8 ≤ n.toNat := Nat.sub_le _ _
  have hfail : ∀ {s4' a2' : List (BitVec 64)} {m' : Mem 64},
      (array64 s4Ptr s4' ⋆ (array64 a2Ptr a2' ⋆ R)) m' →
      s4'.length = 4 → a2'.length = 4 → Q (false, ()) m' :=
    fun hm' h1 h2 => hQ false _ _ _ h1 h2 (sep_cast hm' (by fperm)) (fun h => nomatch h)
  rcases hVec with ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i rS0 hrS0 s0a hs0a s0b hs0b s0I hs0I
        rS1 hrS1 s1a hs1a s1b hs1b s1I hs1I
        rS2 hrS2 s2a hs2a s2b hs2b s2I hs2I
        rS3 hrS3 s3a hs3a s3b hs3b s3I hs3I
        rX0 hrX0 x0a hx0a x0b hx0b a0I ha0I
        rX1 hrX1 x1a hx1a x1b hx1b a1I ha1I
        rX2 hrX2 x2a hx2a x2b hx2b a2I ha2I
        rX3 hrX3 x3a hx3a x3b hx3b ha3I
      have hTInit : Dot4V8TailInv c0 c1 c2 c3 thWs n.toNat s0I s1I s2I s3I a0I a1I a2I r iVal :=
        ⟨vecFmaDotInv8_hsum_to_tail hn8Le hS0 hrS0 hs0a hs0b hs0I,
         vecFmaDotInv8_hsum_to_tail hn8Le hS1 hrS1 hs1a hs1b hs1I,
         vecFmaDotInv8_hsum_to_tail hn8Le hS2 hrS2 hs2a hs2b hs2I,
         vecFmaDotInv8_hsum_to_tail hn8Le hS3 hrS3 hs3a hs3b hs3I,
         vecFmaDotInv8_hsum_to_tail hn8Le hX0 hrX0 hx0a hx0b ha0I,
         vecFmaDotInv8_hsum_to_tail hn8Le hX1 hrX1 hx1a hx1b ha1I,
         vecFmaDotInv8_hsum_to_tail hn8Le hX2 hrX2 hx2a hx2b ha2I,
         vecFmaDotInv8_hsum_to_tail hn8Le hX3 hrX3 hx3a hx3b ha3I,
         vecFmaNonneg_hsum8 hnn0 hrX0 hx0a hx0b ha0I,
         vecFmaNonneg_hsum8 hnn1 hrX1 hx1a hx1b ha1I,
         vecFmaNonneg_hsum8 hnn2 hrX2 hx2a hx2b ha2I,
         vecFmaNonneg_hsum8 hnn3 hrX3 hx3a hx3b ha3I⟩
      refine wp_loop_inv_same
        (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
        (fun (s0, s1, s2, s3, a0, a1, a2, a3, k, ()) =>
          Dot4V8TailInv c0 c1 c2 c3 thWs n.toNat s0 s1 s2 s3 a0 a1 a2 a3 k)
        (fun (_, _, _, _, _, _, _, _, k, ()) => n.toNat - k.toNat)
        (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact hTInit)
        (fun J2 (s0, s1, s2, s3, a0, a1, a2, a3, k, ()) hinv2 ih2 => ?_)
      rcases hinv2 with ⟨hFS0, hFS1, hFS2, hFS3, hFX0, hFX1, hFX2, hFX3, hFN0, hFN1, hFN2, hFN3⟩
      have hkLe := hFS0.1
      sym =>
        fsteps_nogrp
        · tactic =>
            have hkLt : k.toNat < n.toNat := by assumption
            rw [bv64_add_small 1 (Nat.succ_le_of_lt hkLt) hn58]
            exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
        · tactic =>
            rename_i s0' hs0' a0' ha0' s1' hs1' a1' ha1' s2' hs2' a2' ha2' s3' hs3' ha3'
            have hkLt : k.toNat < n.toNat := by assumption
            exact ⟨fmaTailInv_step_elem hc0L hthL hkLt hn58 hFS0 hs0',
              fmaTailInv_step_elem hc1L hthL hkLt hn58 hFS1 hs1',
              fmaTailInv_step_elem hc2L hthL hkLt hn58 hFS2 hs2',
              fmaTailInv_step_elem hc3L hthL hkLt hn58 hFS3 hs3',
              fmaTailInv_step_elem hc0L hc0L hkLt hn58 hFX0 ha0',
              fmaTailInv_step_elem hc1L hc1L hkLt hn58 hFX1 ha1',
              fmaTailInv_step_elem hc2L hc2L hkLt hn58 hFX2 ha2',
              fmaTailInv_step_elem hc3L hc3L hkLt hn58 hFX3 ha3',
              f64Fma_self_nonneg_rel hFN0 (by
                rwa [getElem_eq_getD c0 0#64 (hc0L ▸ hkLt) rfl] at ha0'),
              f64Fma_self_nonneg_rel hFN1 (by
                rwa [getElem_eq_getD c1 0#64 (hc1L ▸ hkLt) rfl] at ha1'),
              f64Fma_self_nonneg_rel hFN2 (by
                rwa [getElem_eq_getD c2 0#64 (hc2L ▸ hkLt) rfl] at ha2'),
              f64Fma_self_nonneg_rel hFN3 (by
                rwa [getElem_eq_getD c3 0#64 (hc3L ▸ hkLt) rfl] at ha3')⟩
        · fsteps_nogrp
          fstep
          ftactic =>
            have hJfail : J () mem :=
              hJ () mem <| by
                sym => fsteps_nogrp; tactic =>
                  exact hfail (by assumption) (by simp [*]) (by simp [*])
            clear hJ
            sym =>
              fsteps_nogrp
              tactic =>
                have hkEq : k.toNat = n.toNat :=
                  Nat.le_antisymm hkLe (Nat.not_lt.mp ‹¬(k.toNat < n.toNat)›)
                have hkBv : k = BitVec.ofNat 64 n.toNat := BitVec.eq_of_toNat_eq
                  (hkEq.trans (toNat_ofNat_lt64 (lt64_of_le_lt58 (Nat.le_refl _) hn58)).symm)
                subst hkBv
                rw [hc0Eq] at hFS0 hFX0; rw [hc1Eq] at hFS1 hFX1
                rw [hc2Eq] at hFS2 hFX2; rw [hc3Eq] at hFS3 hFX3
                have hb0 := col_finish_bounds hFS0 hFX0 hn58 hFN0
                  ((f64IsFinite_iff_expMask s0).mpr (by assumption))
                  ((f64IsFinite_iff_expMask a0).mpr (by assumption))
                have hb1 := col_finish_bounds hFS1 hFX1 hn58 hFN1
                  ((f64IsFinite_iff_expMask s1).mpr (by assumption))
                  ((f64IsFinite_iff_expMask a1).mpr (by assumption))
                have hb2 := col_finish_bounds hFS2 hFX2 hn58 hFN2
                  ((f64IsFinite_iff_expMask s2).mpr (by assumption))
                  ((f64IsFinite_iff_expMask a2).mpr (by assumption))
                have hb3 := col_finish_bounds hFS3 hFX3 hn58 hFN3
                  ((f64IsFinite_iff_expMask s3).mpr (by assumption))
                  ((f64IsFinite_iff_expMask a3).mpr (by assumption))
                have hgS := getD_set4 hs4L s0 s1 s2 s3
                have hgA := getD_set4 ha2L a0 a1 a2 a3
                refine hQ true _ _ _ hgS.1 hgA.1 (by framecalc) fun _ =>
                  ⟨hb0.1, fun ⟨j, hj⟩ => ?_⟩
                match j, hj with
                | 0, _ => dsimp only; rw [hgS.2.1, hgA.2.1]; exact hb0.2
                | 1, _ => dsimp only; rw [hgS.2.2.1, hgA.2.2.1]; exact hb1.2
                | 2, _ => dsimp only; rw [hgS.2.2.2.1, hgA.2.2.2.1]; exact hb2.2
                | 3, _ => dsimp only; rw [hgS.2.2.2.2, hgA.2.2.2.2]; exact hb3.2

private theorem iv_dot4_v8_half2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {p2 p3 i : BitVec 64} {n : Nat}
    {c0 c1 c2 c3 thWs : List (BitVec 64)}
    {Rx2 Rx3 : Mem 64 → Prop} {mem : Mem 64}
    {J1 : Cont [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64,
                Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64]}
    {vs2 vs3 vx2 vx3 vt vs0' vx0' vs1' vx1' : Val (Ty.vec 3 f64)}
    (hc2L : c2.length = n) (hc3L : c3.length = n) (hthL : thWs.length = n)
    (hn58 : n < 2 ^ 58)
    (hiLt : i.toNat < n - n % 8) (hiMod : i.toNat % 8 = 0)
    (hRx2 : (array64 p2 c2 ⋆ Rx2) mem) (hRx3 : (array64 p3 c3 ⋆ Rx3) mem)
    (hvt : vt = vecF64OfList 3 ((thWs.drop i.toNat).take 8))
    (hS0' : VecFmaDotInv 8 c0 thWs (n - n % 8) (fun l => lane 3 vs0' l.val) (i + 8#64))
    (hS1' : VecFmaDotInv 8 c1 thWs (n - n % 8) (fun l => lane 3 vs1' l.val) (i + 8#64))
    (hX0' : VecFmaDotInv 8 c0 c0 (n - n % 8) (fun l => lane 3 vx0' l.val) (i + 8#64))
    (hX1' : VecFmaDotInv 8 c1 c1 (n - n % 8) (fun l => lane 3 vx1' l.val) (i + 8#64))
    (hnn0' : VecFmaNonneg 3 vx0') (hnn1' : VecFmaNonneg 3 vx1')
    (hS2 : VecFmaDotInv 8 c2 thWs (n - n % 8) (fun l => lane 3 vs2 l.val) i)
    (hS3 : VecFmaDotInv 8 c3 thWs (n - n % 8) (fun l => lane 3 vs3 l.val) i)
    (hX2 : VecFmaDotInv 8 c2 c2 (n - n % 8) (fun l => lane 3 vx2 l.val) i)
    (hX3 : VecFmaDotInv 8 c3 c3 (n - n % 8) (fun l => lane 3 vx3 l.val) i)
    (hnn2 : VecFmaNonneg 3 vx2) (hnn3 : VecFmaNonneg 3 vx3)
    (hJ : ∀ (a : Tup Val [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64,
                          Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64]),
      (n - n % 8) - a.1.toNat < (n - n % 8) - i.toNat →
      Dot4V8VecInv c0 c1 c2 c3 thWs (n - n % 8) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1 →
      J1 a mem) :
    wp Γ Q X (ivDot4V8Half2Sub p2 p3 (J1, ()) i vs2 vs3 vx2 vx3 vt vs0' vx0' vs1' vx1') mem := by
  dsimp only [ivDot4V8Half2Sub]
  have hiMul : i.toNat = 8 * (i.toNat / 8) := eq_mul8_div8 hiMod
  have hi8Le : i.toNat + 8 ≤ n := step8_le_n hiLt hiMod
  sym =>
    fstep; fstep
    fstep using hRx2; fstep; fstep; fstep; fstep
    fstep using hRx3; fsteps_nogrp
    · tactic =>
        rw [bv64_add_small 8 hi8Le hn58]
        exact Nat.sub_lt_sub_left hiLt (Nat.lt_add_of_pos_right (by decide))
    · tactic =>
        rename_i vs2' hrS2 vx2' hrX2 vs3' hrS3 hrX3
        exact ⟨hS0', hS1',
          vecFmaDotInv8_step_slice hc2L hthL hn58 hiLt hiMod rfl hvt hS2 hrS2,
          vecFmaDotInv8_step_slice hc3L hthL hn58 hiLt hiMod rfl hvt hS3 hrS3,
          hX0', hX1',
          vecFmaDotInv8_step_slice hc2L hc2L hn58 hiLt hiMod rfl rfl hX2 hrX2,
          vecFmaDotInv8_step_slice hc3L hc3L hn58 hiLt hiMod rfl rfl hX3 hrX3,
          hnn0', hnn1', vecFmaNonneg_step hnn2 hrX2, vecFmaNonneg_step hnn3 hrX3⟩

private theorem iv_dot4_v8_vec_core {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {xBasePtr thPtr n s4Ptr a2Ptr : BitVec 64}
    {c0 c1 c2 c3 x4Ws thWs s4_0 a2_0 : List (BitVec 64)}
    {R Rx0 Rx1 Rx2 Rx3 Rt : Mem 64 → Prop} {mem : Mem 64}
    (hc0Eq : c0 = (x4Ws.drop (0 * n.toNat)).take n.toNat)
    (hc1Eq : c1 = (x4Ws.drop (1 * n.toNat)).take n.toNat)
    (hc2Eq : c2 = (x4Ws.drop (2 * n.toNat)).take n.toNat)
    (hc3Eq : c3 = (x4Ws.drop (3 * n.toNat)).take n.toNat)
    (hx4L : x4Ws.length = 4 * n.toNat) (hthL : thWs.length = n.toNat)
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4) (hn58 : n.toNat < 2 ^ 58)
    (hm : (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) mem)
    (hRx0 : (array64 xBasePtr c0 ⋆ Rx0) mem)
    (hRx1 : (array64 (xBasePtr + n * 8#64) c1 ⋆ Rx1) mem)
    (hRx2 : (array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆ Rx2) mem)
    (hRx3 : (array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ Rx3) mem)
    (hRt : (array64 thPtr thWs ⋆ Rt) mem)
    (hQ : Dot4V8Post s4Ptr a2Ptr n x4Ws thWs R Q) :
    wp Γ Q X (ivDot4V8VecSub xBasePtr thPtr n s4Ptr a2Ptr) mem := by
  dsimp only [ivDot4V8VecSub]
  have hc0L : c0.length = n.toNat := hc0Eq ▸ colSlice_len hx4L (by decide)
  have hc1L : c1.length = n.toNat := hc1Eq ▸ colSlice_len hx4L (by decide)
  have hc2L : c2.length = n.toNat := hc2Eq ▸ colSlice_len hx4L (by decide)
  have hc3L : c3.length = n.toNat := hc3Eq ▸ colSlice_len hx4L (by decide)
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n8 := n.toNat - n.toNat % 8
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same
        (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64,
                Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64])
        (fun (i, vs0, vs1, vs2, vs3, vx0, vx1, vx2, vx3, ()) =>
          Dot4V8VecInv c0 c1 c2 c3 thWs n8 i vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3)
        (fun (i, _, _, _, _, _, _, _, _, ()) => n8 - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            unfold Dot4V8VecInv
            rw [show (fun l : Fin 8 =>
                lane 3 ((((0, 0), 0, 0), (0, 0), 0, 0) : Val (Ty.vec 3 f64)) l.val) =
                fun _ => 0#64 from lane_zeroV8]
            exact ⟨vecFmaDotInv_init (L := 8) (by decide) c0 thWs n8,
              vecFmaDotInv_init (L := 8) (by decide) c1 thWs n8,
              vecFmaDotInv_init (L := 8) (by decide) c2 thWs n8,
              vecFmaDotInv_init (L := 8) (by decide) c3 thWs n8,
              vecFmaDotInv_init (L := 8) (by decide) c0 c0 n8,
              vecFmaDotInv_init (L := 8) (by decide) c1 c1 n8,
              vecFmaDotInv_init (L := 8) (by decide) c2 c2 n8,
              vecFmaDotInv_init (L := 8) (by decide) c3 c3 n8,
              vecFmaNonneg_zeroV8, vecFmaNonneg_zeroV8,
              vecFmaNonneg_zeroV8, vecFmaNonneg_zeroV8⟩)
        (fun J1 (i, vs0, vs1, vs2, vs3, vx0, vx1, vx2, vx3, ()) hinv1 ih1 => ?_)
      have hiMod : i.toNat % 8 = 0 := hinv1.1.2.2.1
      have hiMul : i.toNat = 8 * (i.toNat / 8) := eq_mul8_div8 hiMod
      have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) :=
        hn8Eq.trans (sub_mod8_eq_mul n.toNat)
      have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat :=
        sub_mod8_eq_mul n.toNat ▸ Nat.sub_le n.toNat _
      generalize xBasePtr + n * 8#64 = p1 at hRx1 ⊢
      generalize xBasePtr + 2#64 * n * 8#64 = p2 at hRx2 ⊢
      generalize xBasePtr + 3#64 * n * 8#64 = p3 at hRx3 ⊢
      sym =>
        fstep; fstep
        · tactic =>
            clear hQ hm hs4L ha2L hx4L hc0Eq hc1Eq hc2Eq hc3Eq
            have hiLt : i.toNat < n8 := by
              dsimp only [n8]; rw [← hn8Eq]; assumption
            have hi8Le : i.toNat + 8 ≤ n.toNat := step8_le_n hiLt hiMod
            sym =>
              fstep; fstep
              fstep using hRt; fstep; fstep
              fstep using hRx0; fstep; fstep; fstep; fstep
              fstep using hRx1; fstep; fstep
              tactic =>
                rcases hinv1 with
                  ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩
                rename_i vs0' hrS0 vx0' hrX0 vs1' hrS1 hrX1
                exact iv_dot4_v8_half2_wp hc2L hc3L hthL hn58 hiLt hiMod hRx2 hRx3 rfl
                  (vecFmaDotInv8_step_slice hc0L hthL hn58 hiLt hiMod rfl rfl hS0 hrS0)
                  (vecFmaDotInv8_step_slice hc1L hthL hn58 hiLt hiMod rfl rfl hS1 hrS1)
                  (vecFmaDotInv8_step_slice hc0L hc0L hn58 hiLt hiMod rfl rfl hX0 hrX0)
                  (vecFmaDotInv8_step_slice hc1L hc1L hn58 hiLt hiMod rfl rfl hX1 hrX1)
                  (vecFmaNonneg_step hnn0 hrX0) (vecFmaNonneg_step hnn1 hrX1)
                  hS2 hS3 hX2 hX3 hnn2 hnn3 (fun a hlt hinv => ih1 a hlt hinv)
        · ftactic =>
            fsplit_wp (iv_dot4_v8_tail_wp hc0Eq hc1Eq hc2Eq hc3Eq hx4L hthL hn58 hm hs4L ha2L
              hRx0 hRx1 hRx2 hRx3 hRt hinv1 hQ)

private theorem split4_ro {p0 p1 p2 p3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (p0 ⋆ p1 ⋆ p2 ⋆ p3 ⋆ R) m) :
    (∃ R0, (p0 ⋆ R0) m) ∧ (∃ R1, (p1 ⋆ R1) m) ∧ (∃ R2, (p2 ⋆ R2) m) ∧ (∃ R3, (p3 ⋆ R3) m) :=
  ⟨⟨p1 ⋆ p2 ⋆ p3 ⋆ R, sep_cast h (by fperm)⟩, ⟨p0 ⋆ p2 ⋆ p3 ⋆ R, sep_cast h (by fperm)⟩,
   ⟨p0 ⋆ p1 ⋆ p3 ⋆ R, sep_cast h (by fperm)⟩, ⟨p0 ⋆ p1 ⋆ p2 ⋆ R, sep_cast h (by fperm)⟩⟩

private theorem iv_dot4_v8_vec_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {xBasePtr thPtr n s4Ptr a2Ptr : BitVec 64}
    {x4Ws thWs s4_0 a2_0 : List (BitVec 64)}
    {R Rx Rt : Mem 64 → Prop} {mem : Mem 64}
    (hx4L : x4Ws.length = 4 * n.toNat) (hthL : thWs.length = n.toNat)
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4) (hn58 : n.toNat < 2 ^ 58)
    (hm : (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) mem)
    (hRx : (array64 xBasePtr x4Ws ⋆ Rx) mem) (hRt : (array64 thPtr thWs ⋆ Rt) mem)
    (hQ : Dot4V8Post s4Ptr a2Ptr n x4Ws thWs R Q) :
    wp Γ Q X (ivDot4V8VecSub xBasePtr thPtr n s4Ptr a2Ptr) mem := by
  rw [array64_split4 xBasePtr x4Ws n hx4L] at hRx
  have hRxC : (array64 xBasePtr ((x4Ws.drop (0 * n.toNat)).take n.toNat) ⋆
      array64 (xBasePtr + n * 8#64) ((x4Ws.drop (1 * n.toNat)).take n.toNat) ⋆
      array64 (xBasePtr + 2#64 * n * 8#64) ((x4Ws.drop (2 * n.toNat)).take n.toNat) ⋆
      array64 (xBasePtr + 3#64 * n * 8#64) ((x4Ws.drop (3 * n.toNat)).take n.toNat) ⋆ Rx) mem := by
    simpa only [Nat.zero_mul, Nat.one_mul, List.drop_zero] using sep_cast hRx (by fperm)
  obtain ⟨⟨_, hRx0⟩, ⟨_, hRx1⟩, ⟨_, hRx2⟩, ⟨_, hRx3⟩⟩ := split4_ro hRxC
  exact iv_dot4_v8_vec_core rfl rfl rfl rfl hx4L hthL hs4L ha2L hn58 hm
    hRx0 hRx1 hRx2 hRx3 hRt hQ

public theorem iv_dot4_and_norm_f64_v8_wp (Γ : Env) :
    ∀ xs m Q X, ivDot4AndNormF64Spec xs m Q X →
      Func.wp Γ iv_dot4_and_norm_f64_v8_body xs m Q X := by
  rintro ⟨xBasePtr, thPtr, n, s4Ptr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨x4Ws, thWs, s4_0, a2_0, R, hm, hXT, hx4L, hthL, hs4L, ha2L, hn58, hQ⟩
  dsimp only [Func.wp, iv_dot4_and_norm_f64_v8_body]
  have hfail : ∀ {s4' a2' : List (BitVec 64)} {m' : Mem 64},
      (array64 s4Ptr s4' ⋆ (array64 a2Ptr a2' ⋆ R)) m' →
      s4'.length = 4 → a2'.length = 4 → Q (false, ()) m' :=
    fun hm' h1 h2 => hQ false _ _ _ h1 h2 (sep_cast hm' (by fperm)) (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn0 : n.toNat = 0 := by rw [‹n = 0#64›]; rfl
        have hEmp : ∀ {α : Sort _}, Fin n.toNat → α :=
          fun ⟨_, hlt⟩ => absurd (hn0 ▸ hlt) (Nat.not_lt_zero _)
        have hgS := getD_set4 hs4L 0#64 0#64 0#64 0#64
        have hgA := getD_set4 ha2L 0#64 0#64 0#64 0#64
        refine hQ true _ _ _ hgS.1 hgA.1 (by framecalc) fun _ =>
          ⟨fun i => hEmp i, fun ⟨k, hk⟩ => ?_⟩
        have hd0 : dot (fun i : Fin n.toNat => f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64))
            (fun i : Fin n.toNat => f64ValRat (thWs.getD i.val 0#64)) = 0 := by
          unfold dot; rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => hEmp i), hn0]; rfl
        have hn0' : normSq (fun i : Fin n.toNat =>
            f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64)) = 0 := by
          unfold normSq; rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => hEmp i), hn0]; rfl
        have hz : f64IsFinite 0#64 = true ∧ f64IsFinite 0#64 = true ∧ 0 ≤ f64ValRat 0#64 ∧
            (∀ i : Fin n.toNat, f64IsFinite (x4Ws.getD (k * n.toNat + i.val) 0#64) = true) ∧
            (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
              (f64ValRat 0#64 -
                dot (fun i : Fin n.toNat => f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64))
                (fun i : Fin n.toNat => f64ValRat (thWs.getD i.val 0#64))).abs ≤
                (ratPow (1 + u64) d - 1) * finSum (fun i : Fin n.toNat =>
                  (f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64) *
                   f64ValRat (thWs.getD i.val 0#64)).abs) + c_eta * eta64) ∧
            (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
              (f64ValRat 0#64 - normSq (fun i : Fin n.toNat =>
                f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64))).abs ≤
                (ratPow (1 + u64) d - 1) * normSq (fun i : Fin n.toNat =>
                  f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64)) + c_eta * eta64) :=
          ⟨f64IsFinite_zero, f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl,
            fun i => hEmp i,
            ⟨0, 0, Nat.zero_le _, by simp [hn0], by
              rw [hd0, f64ValRat_zero, ratPow_zero, Rat.sub_self, Rat.sub_self, Rat.zero_mul,
                Rat.zero_mul, Rat.add_zero, rat_abs_eq, ite_eq_left (Rat.le_refl : (0 : Rat) ≤ 0)]
              exact Rat.le_refl⟩,
            ⟨0, 0, Nat.zero_le _, by simp [hn0], by
              rw [hn0', f64ValRat_zero, ratPow_zero, Rat.sub_self, Rat.sub_self, Rat.zero_mul,
                Rat.zero_mul, Rat.add_zero, rat_abs_eq, ite_eq_left (Rat.le_refl : (0 : Rat) ≤ 0)]
              exact Rat.le_refl⟩⟩
        match k, hk with
        | 0, _ => dsimp only; rw [hgS.2.1, hgA.2.1]; exact hz
        | 1, _ => dsimp only; rw [hgS.2.2.1, hgA.2.2.1]; exact hz
        | 2, _ => dsimp only; rw [hgS.2.2.2.1, hgA.2.2.2.1]; exact hz
        | 3, _ => dsimp only; rw [hgS.2.2.2.2, hgA.2.2.2.2]; exact hz
    · tactic =>
        exact hfail (by assumption) (by simp [*]) (by simp [*])
    · ftactic =>
        obtain ⟨⟨Rx, hRx⟩, ⟨Rt, hRt⟩⟩ :
            (∃ Rx, (array64 xBasePtr x4Ws ⋆ Rx) mem) ∧
            (∃ Rt, (array64 thPtr thWs ⋆ Rt) mem) := by
          have hm1 : ((array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0) ⋆ R) mem := sep_cast hm (by fperm)
          rcases sep_iff.mp hm1 with ⟨m1, m2, rfl, hdisj, h1, h2⟩
          obtain ⟨⟨Rx, hRx⟩, ⟨Rt, hRt⟩⟩ := hXT m2 h2
          exact ⟨⟨(array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0) ⋆ Rx,
              sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩) (by fperm)⟩,
            ⟨(array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0) ⋆ Rt,
              sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by fperm)⟩⟩
        fsplit_wp (iv_dot4_v8_vec_wp hx4L hthL hs4L ha2L hn58 hm hRx hRt hQ)

/-! ## 3. Thin 1-Line Wrapper WPs (`iv_dot4_and_norm_f64` & `bwen_dual_shard_v8_*`) -/

public theorem iv_dot4_and_norm_f64_wrap_wp (Γ : Env)
    (hV8 : Γ.Has "iv_dot4_and_norm_f64_v8" ivDot4AndNormF64Spec) :
    ∀ xs m Q X, ivDot4AndNormF64Spec xs m Q X →
      Func.wp Γ iv_dot4_and_norm_f64_body xs m Q X :=
  fun ⟨_, _, _, _, _, ⟨⟩⟩ _ Q X hSpec =>
    ⟨Q, X, hV8 _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem bwen_dual_shard_v8_worker_bytes_wp (Γ : Env)
    (hW : Γ.Has "bwen_dual_shard_worker_bytes" bwenDualShardWorkerBytesSpec) :
    ∀ xs m Q X, bwenDualShardWorkerBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_v8_worker_bytes_body xs m Q X :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ Q X hSpec =>
    ⟨Q, X, hW _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem bwen_dual_shard_v8_reduce_bytes_wp (Γ : Env)
    (hR : Γ.Has "bwen_dual_shard_reduce_bytes" bwenDualShardReduceBytesSpec) :
    ∀ xs m Q X, bwenDualShardReduceBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_v8_reduce_bytes_body xs m Q X :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ Q X hSpec =>
    ⟨Q, X, hR _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem bwen_dual_shard_v8_check_single_bytes_wp (Γ : Env)
    (hS : Γ.Has "bwen_dual_shard_check_single_bytes" bwenDualShardCheckSingleBytesSpec) :
    ∀ xs m Q X, bwenDualShardCheckSingleBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_v8_check_single_bytes_body xs m Q X :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ Q X hSpec =>
    ⟨Q, X, hS _ _ _ _ hSpec, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

#assert_std3 iv_dot4_and_norm_f64_v8_wp
#assert_std3 iv_dot4_and_norm_f64_wrap_wp
#assert_std3 bwen_dual_shard_v8_worker_bytes_wp
#assert_std3 bwen_dual_shard_v8_reduce_bytes_wp
#assert_std3 bwen_dual_shard_v8_check_single_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Dot4V8
