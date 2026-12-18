/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.Dot4`: Verified 4-Col AVX2 `iv_dot4_and_norm_f64` WP Proof (`<= std3`)

Verifies `iv_dot4_and_norm_f64` (`bwen_dual_shard.h`) against `ivDot4AndNormF64Spec` using
`VecF64LoopKit` and modular `c0_subexpr_slice!` / `c0_subexpr!` splits
(`ivDot4EntrySlice`, `ivDot4VecSlice`, `ivDot4TailSub`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Dot4

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

private abbrev V4 := Val (Ty.vec 2 f64)

/-! ## 1. Pure Arithmetic, FMA Tail & 4-Column Slice Helpers -/

private theorem bv64_add1_lt58 {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 58) :
    (i + 1#64).toNat = i.toNat + 1 :=
  bv64_add1_toNat i (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hi hn) 1) (by decide))

private theorem sub_lt_of_add1 {k : BitVec 64} {n : Nat} (hk : k.toNat < n) (hn : n < 2 ^ 58) :
    n - (k + 1#64).toNat < n - k.toNat :=
  bv64_add1_lt58 hk hn ▸ Nat.sub_lt_sub_left hk (Nat.lt_succ_self _)

private theorem mul4_div4_of_mod4 {a : Nat} (h : a % 4 = 0) : a = 4 * (a / 4) := by
  have := Nat.div_add_mod a 4; rw [h, Nat.add_zero] at this; exact this.symm

private theorem sub_mod4_eq_mul4_div4 (a : Nat) : a - a % 4 = 4 * (a / 4) :=
  Nat.sub_eq_of_eq_add (Nat.div_add_mod a 4).symm

private theorem sub_lt_of_add4 {i : BitVec 64} {n : Nat}
    (hi : i.toNat < n - n % 4) (hn : n < 2 ^ 58) :
    (n - n % 4) - (i + 4#64).toNat < (n - n % 4) - i.toNat :=
  bv64_add_toNat i 4#64 (Nat.lt_trans
    (Nat.add_lt_add_right (Nat.lt_trans (Nat.lt_of_lt_of_le hi (Nat.sub_le _ _)) hn) 4)
    (by decide)) ▸ Nat.sub_lt_sub_left hi (Nat.lt_add_of_pos_right (n := i.toNat) (by decide))

private theorem add4_le_of_lt_n4 {i n : Nat}
    (hiLt : i < n - n % 4) (hiMod : i % 4 = 0) : i + 4 ≤ n := by
  have hi4 : 4 * (i / 4) = i := (mul4_div4_of_mod4 hiMod).symm
  have hle : 4 * (i / 4 + 1) ≤ 4 * (n / 4) := Nat.mul_le_mul_left 4
    (Nat.lt_of_mul_lt_mul_left (hi4.symm ▸ sub_mod4_eq_mul4_div4 n ▸ hiLt))
  rw [Nat.mul_add, Nat.mul_one, hi4] at hle
  exact Nat.le_trans hle (Nat.mul_div_le n 4)

private theorem colSlice_len {xs : List (BitVec 64)} {n k : Nat}
    (hx : xs.length = 4 * n) (hk : k < 4) : ((xs.drop (k * n)).take n).length = n := by
  rw [List.length_take, List.length_drop, hx]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.succ_mul k n ▸ Nat.mul_le_mul_right n hk))

private theorem len_chain4 {xs p1 p2 p3 p4 : List (BitVec 64)}
    (h4 : p4.length = p3.length) (h3 : p3.length = p2.length)
    (h2 : p2.length = p1.length) (h1 : p1.length = xs.length) (hx : xs.length = 4) :
    p4.length = 4 := h4.trans (h3.trans (h2.trans (h1.trans hx)))

private theorem eq_set4_chain {xs p1 p2 p3 p4 : List (BitVec 64)} {v0 v1 v2 v3 : BitVec 64}
    (h4 : p4 = p3.set 3 v3) (h3 : p3 = p2.set 2 v2)
    (h2 : p2 = p1.set 1 v1) (h1 : p1 = xs.set 0 v0) :
    p4 = (((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3 := by rw [h4, h3, h2, h1]

private theorem fin_zero_false {n : Nat} (hn0 : n = 0) (i : Fin n) : False := by
  subst hn0; exact Fin.elim0 i

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have hu1 : (1 : Rat) ≤ 1 + u := by
    have := Rat.add_le_add_left (c := 1).mpr hu; rwa [Rat.add_zero] at this
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) :=
    ratPow_zero (1 + u) ▸ ratPow_mono_of_ge_one hu1 (Nat.zero_le (d + 1))
  have h2 : (1 + u) * c ≤ (k : Rat) * ratPow (1 + u) (d + 1) := by
    have := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_trans (by decide) hu1)
    rwa [← Rat.mul_assoc, Rat.mul_comm (1 + u) (k : Rat), Rat.mul_assoc, ← ratPow_succ] at this
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul (k : Rat) 1, Rat.one_mul]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h2) (Rat.add_le_add_left.mpr h1)

private theorem f64Fma_self_nonneg_rel {a sOld sNew : BitVec 64}
    (hsOld : f64IsNonnegOrPosInfOrNaN sOld)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d a) (unpackFloat .d sOld)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  cases hnan : isFloatNaN .d sNew
  · rw [(floatResultRel_eq_pack_of_not_nan hRel hnan).2]; exact f64Fma_self_nonneg_closed a hsOld
  · right; right; dsimp only [isFloatNaN] at hnan
    cases hu : unpackFloat .d sNew <;> rw [hu] at hnan <;>
      dsimp only [UnpackedFloat.isNaN] at hnan <;> first | rfl | cases hnan

private theorem f64Nonneg_of_finite {b : BitVec 64}
    (h : f64IsNonnegOrPosInfOrNaN b) (hf : f64IsFinite b = true) : 0 ≤ f64ValRat b := by
  rcases h with ⟨_, hnn⟩ | hinf | hnan
  · exact hnn
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hinf] at h1; cases h1
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hnan] at h1; cases h1

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58) (hinv : FmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨_, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt58 hiLt hn58
  refine ⟨hi1 ▸ hiLt, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  have hB := rangeFold_abs_le_sum
    (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) i.toNat
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hB.1 hB.2 hbd
    (hsEq ▸ ffma_mixedRnErr haF hbF hsf (hsEq ▸ hsf'))
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, hi1 ▸ Nat.succ_le_succ hd,
    by rw [hi1]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := eq_of_lt_succ_not_lt hk hlt; exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hstep

private theorem hsum4_to_tail {as bs : List (BitVec 64)} {n : Nat}
    {v : V4} {a01 a23 r i : BitVec 64}
    (hInv : VecFmaDotInv 4 as bs (n - n % 4) (fun l => lane 2 v l.val) i)
    (h01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 0)) (unpackFloat .d (lane 2 v 1))) a01)
    (h23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (lane 2 v 2)) (unpackFloat .d (lane 2 v 3))) a23)
    (hr : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a01) (unpackFloat .d a23)) r) :
    FmaTailInv as bs n r i := by
  refine vecFmaTreeInv_to_fmaTailInv (Nat.sub_le n (n % 4))
    (vecFmaTreeInv4_hsum hInv h01 h23 hr) fun hiPos => ?_
  have h4q : 4 * (i.toNat / 4) = i.toNat := (mul4_div4_of_mod4 hInv.2.2.1).symm
  have hq1 : 1 ≤ i.toNat / 4 := Nat.pos_of_ne_zero fun hq0 => by
    rw [hq0, Nat.mul_zero] at h4q; exact Nat.ne_of_gt hiPos h4q.symm
  exact Nat.le_trans (vecFma_halve_depth_le 2 (i.toNat / 4) hq1) (Nat.le_of_eq h4q)

private theorem vecFmaNonneg_zeroV4 : VecFmaNonneg 2 ((0#64, 0#64), (0#64, 0#64)) :=
  fun ⟨l, hl⟩ => match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ => f64IsNonnegOrPosInfOrNaN_zero
    | k + 4, hl => absurd hl (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem lane_zeroV4 :
    (fun l : Fin 4 => lane 2 (((0#64, 0#64), (0#64, 0#64)) : V4) l.val) = fun _ => 0#64 :=
  funext fun ⟨l, hl⟩ => match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | k + 4, hl => absurd hl (Nat.not_lt.mpr (Nat.le_add_left 4 k))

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

private theorem array64_split4 (base : BitVec 64) (xs : List (BitVec 64)) (n : BitVec 64)
    (hlen : xs.length = 4 * n.toNat) :
    array64 base xs =
      (array64 base ((xs.drop (0 * n.toNat)).take n.toNat) ⋆
       array64 (base + n * 8#64) ((xs.drop (1 * n.toNat)).take n.toNat) ⋆
       array64 (base + 2#64 * n * 8#64) ((xs.drop (2 * n.toNat)).take n.toNat) ⋆
       array64 (base + 3#64 * n * 8#64) ((xs.drop (3 * n.toNat)).take n.toNat)) := by
  have h2n : n.toNat + n.toNat = 2 * n.toNat := (Nat.two_mul _).symm
  have h3n : 2 * n.toNat + n.toNat = 3 * n.toNat := (Nat.succ_mul 2 _).symm
  have h4n : 3 * n.toNat + n.toNat = 4 * n.toNat := (Nat.succ_mul 3 _).symm
  have h1 := array64_split_at base xs n.toNat (hlen ▸ Nat.le_mul_of_pos_left _ (by decide))
  have h2 := array64_split_at (base + n * 8#64) (xs.drop n.toNat) n.toNat
    (by rw [List.length_drop, hlen]
        exact Nat.le_sub_of_add_le' (h2n.symm ▸ Nat.mul_le_mul_right _ (by decide)))
  have h3 := array64_split_at (base + 2#64 * n * 8#64) (xs.drop (2 * n.toNat)) n.toNat
    (by rw [List.length_drop, hlen]
        exact Nat.le_sub_of_add_le' (h3n.symm ▸ Nat.mul_le_mul_right _ (by decide)))
  have h8 : BitVec.ofNat 64 (8 * n.toNat) = n * 8#64 := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.mul_comm]; rfl
  have ha2 : base + n * 8#64 + n * 8#64 = base + 2#64 * n * 8#64 := by
    rw [BitVec.add_assoc, ← BitVec.add_mul,
      show n + n = (1#64 + 1#64) * n from by rw [BitVec.add_mul, BitVec.one_mul]]; rfl
  have ha3 : base + 2#64 * n * 8#64 + n * 8#64 = base + 3#64 * n * 8#64 := by
    rw [BitVec.add_assoc, ← BitVec.add_mul,
      show 2#64 * n + n = (2#64 + 1#64) * n from by rw [BitVec.add_mul, BitVec.one_mul]]; rfl
  have hdrop4 : (xs.drop (2 * n.toNat)).drop n.toNat = (xs.drop (3 * n.toNat)).take n.toNat := by
    rw [List.drop_drop, h3n, List.take_of_length_le
      (by rw [List.length_drop, hlen, ← h4n, Nat.add_sub_cancel_left]; exact Nat.le_refl _)]
  rw [h1, h8, h2, h8, ha2, List.drop_drop, h2n, h3, h8, ha3, hdrop4, ← sep_assoc, ← sep_assoc]
  simp only [Nat.zero_mul, Nat.one_mul, List.drop_zero]

private theorem sep_lift_r {P Q R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → ∃ F, (Q ⋆ F) mR) : ∃ F, (Q ⋆ F) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨F, hF⟩ := hR m2 h2
  exact ⟨P ⋆ F, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hF⟩)⟩

private def Dot4ColOk (x4Ws thWs : List (BitVec 64)) (n k : Nat) (sk a2k : BitVec 64) : Prop :=
  let xkVec : RVec n := fun i => f64ValRat (x4Ws.getD (k * n + i.val) 0#64)
  let tVec : RVec n := fun i => f64ValRat (thWs.getD i.val 0#64)
  f64IsFinite sk = true ∧ f64IsFinite a2k = true ∧ 0 ≤ f64ValRat a2k ∧
  (∀ i : Fin n, f64IsFinite (x4Ws.getD (k * n + i.val) 0#64) = true) ∧
  (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
    (f64ValRat sk - dot xkVec tVec).abs ≤
      (ratPow (1 + u64) d - 1) * finSum (fun i => (xkVec i * tVec i).abs) + c_eta * eta64) ∧
  (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
    (f64ValRat a2k - normSq xkVec).abs ≤
      (ratPow (1 + u64) d - 1) * normSq xkVec + c_eta * eta64)

private def Dot4Cont (Q : Post [.bool]) (s4Ptr a2Ptr : BitVec 64)
    (x4Ws thWs : List (BitVec 64)) (n : Nat) (R : Mem 64 → Prop) : Prop :=
  ∀ (ok : Bool) (s4' a2' : List (BitVec 64)) (m' : Mem 64),
    s4'.length = 4 → a2'.length = 4 → (array64 s4Ptr s4' ⋆ array64 a2Ptr a2' ⋆ R) m' →
    (ok = true → (∀ i : Fin n, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
      ∀ k : Fin 4, Dot4ColOk x4Ws thWs n k.val (s4'.getD k.val 0#64) (a2'.getD k.val 0#64)) →
    Q (ok, ()) m'

private theorem getD_set4 {xs : List (BitVec 64)} (hl : xs.length = 4) (v0 v1 v2 v3 : BitVec 64) :
    let ys := (((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3
    ys.length = 4 ∧ ys.getD 0 0#64 = v0 ∧ ys.getD 1 0#64 = v1 ∧
    ys.getD 2 0#64 = v2 ∧ ys.getD 3 0#64 = v3 := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases hl
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dot4_fail {Q : Post [.bool]} {s4Ptr a2Ptr : BitVec 64}
    {x4Ws thWs s4' a2' : List (BitVec 64)} {n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    (hQ : Dot4Cont Q s4Ptr a2Ptr x4Ws thWs n R)
    (hm' : (array64 s4Ptr s4' ⋆ (array64 a2Ptr a2' ⋆ R)) m')
    (h1 : s4'.length = 4) (h2 : a2'.length = 4) : Q (false, ()) m' :=
  hQ false _ _ _ h1 h2 (sep2_1_back hm') (fun h => nomatch h)

private theorem dot4_ok_set4 {Q : Post [.bool]} {s4Ptr a2Ptr : BitVec 64}
    {x4Ws thWs s4_0 a2_0 s4' a2' : List (BitVec 64)} {n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {s0 s1 s2 s3 a0 a1 a2 a3 : BitVec 64}
    (hQ : Dot4Cont Q s4Ptr a2Ptr x4Ws thWs n R)
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4)
    (hm' : (array64 s4Ptr s4' ⋆ (array64 a2Ptr a2' ⋆ R)) m')
    (hs4Eq : s4' = (((s4_0.set 0 s0).set 1 s1).set 2 s2).set 3 s3)
    (ha2Eq : a2' = (((a2_0.set 0 a0).set 1 a1).set 2 a2).set 3 a3)
    (hth : ∀ i : Fin n, f64IsFinite (thWs.getD i.val 0#64) = true)
    (h0 : Dot4ColOk x4Ws thWs n 0 s0 a0) (h1 : Dot4ColOk x4Ws thWs n 1 s1 a1)
    (h2 : Dot4ColOk x4Ws thWs n 2 s2 a2) (h3 : Dot4ColOk x4Ws thWs n 3 s3 a3) :
    Q (true, ()) m' := by
  subst hs4Eq; subst ha2Eq
  have hgS := getD_set4 hs4L s0 s1 s2 s3; have hgA := getD_set4 ha2L a0 a1 a2 a3
  refine hQ true _ _ _ hgS.1 hgA.1 (sep2_1_back hm') fun _ => ⟨hth, fun ⟨j, hj⟩ => ?_⟩
  match j, hj with
  | 0, _ => dsimp only; rw [hgS.2.1, hgA.2.1]; exact h0
  | 1, _ => dsimp only; rw [hgS.2.2.1, hgA.2.2.1]; exact h1
  | 2, _ => dsimp only; rw [hgS.2.2.2.1, hgA.2.2.2.1]; exact h2
  | 3, _ => dsimp only; rw [hgS.2.2.2.2, hgA.2.2.2.2]; exact h3

private theorem dot4ColOk_zero {x4Ws thWs : List (BitVec 64)} {n k : Nat} (hn0 : n = 0) :
    Dot4ColOk x4Ws thWs n k 0#64 0#64 := by
  subst hn0
  have hd0 : dot (fun i : Fin 0 => f64ValRat (x4Ws.getD (k * 0 + i.val) 0#64))
      (fun i : Fin 0 => f64ValRat (thWs.getD i.val 0#64)) = 0 := by
    dsimp only [dot]; rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => Fin.elim0 i)]; rfl
  have hn0' : normSq (fun i : Fin 0 => f64ValRat (x4Ws.getD (k * 0 + i.val) 0#64)) = 0 := by
    dsimp only [normSq]; rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => Fin.elim0 i)]; rfl
  have hc0 : (0 : Rat) ≤ ((0 : Nat) : Rat) * ratPow (1 + u64) 0 := by
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; exact Rat.le_refl
  have hbd : ∀ x : Rat, (f64ValRat 0#64 - 0).abs ≤
      (ratPow (1 + u64) 0 - 1) * x + (0 : Rat) * eta64 := fun x => by
    rw [f64ValRat_zero, ratPow_zero, Rat.sub_self, Rat.sub_self, Rat.zero_mul, Rat.zero_mul,
      Rat.add_zero]; decide
  refine ⟨f64IsFinite_zero, f64IsFinite_zero, by rw [f64ValRat_zero]; decide,
    fun i => Fin.elim0 i, ⟨0, 0, Nat.zero_le _, hc0, ?_⟩, ⟨0, 0, Nat.zero_le _, hc0, ?_⟩⟩
  · rw [hd0]; exact hbd _
  · rw [hn0']; exact hbd _

private theorem col_finish_bounds {x4Ws thWs c : List (BitVec 64)} {n k : Nat}
    {sk a2k kBv : BitVec 64}
    (hcEq : c = (x4Ws.drop (k * n)).take n) (hkEq : kBv.toNat = n)
    (hS : FmaTailInv c thWs n sk kBv) (hX : FmaTailInv c c n a2k kBv)
    (hnn : f64IsNonnegOrPosInfOrNaN a2k)
    (hsMask : (sk &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64)
    (haMask : (a2k &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64) :
    (∀ i : Fin n, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
    Dot4ColOk x4Ws thWs n k sk a2k := by
  subst hcEq
  have hsF := (f64IsFinite_iff_expMask sk).mpr hsMask
  have ha2F := (f64IsFinite_iff_expMask a2k).mpr haMask
  obtain ⟨hfinS, dS, cS, hdS, hcS, hbdS⟩ := hS.2 hsF
  obtain ⟨_, dX, cX, hdX, hcX, hbdX⟩ := hX.2 ha2F
  rw [hkEq] at hfinS hdS hcS hbdS hdX hcX hbdX
  rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbdS hbdX
  rw [dot_self, normSq_eq_abs_prod] at hbdX
  have hEqCol : (fun i : Fin n => f64ValRat (((x4Ws.drop (k * n)).take n).getD i.val 0#64)) =
      (fun i : Fin n => f64ValRat (x4Ws.getD (k * n + i.val) 0#64)) :=
    funext fun i => by rw [colSlice_getD i.isLt]
  have hAbsEq : finSum (fun i : Fin n =>
      (f64ValRat (((x4Ws.drop (k * n)).take n).getD i.val 0#64) *
        f64ValRat (thWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n =>
        (f64ValRat (x4Ws.getD (k * n + i.val) 0#64) * f64ValRat (thWs.getD i.val 0#64)).abs) :=
    finSum_congr fun i => by rw [colSlice_getD i.isLt]
  rw [hEqCol, hAbsEq] at hbdS; rw [hEqCol] at hbdX
  exact ⟨fun i => (hfinS i.val i.isLt).2, hsF, ha2F, f64Nonneg_of_finite hnn ha2F,
    fun i => by rw [← colSlice_getD i.isLt]; exact (hfinS i.val i.isLt).1,
    ⟨dS, cS, hdS, hcS, hbdS⟩, ⟨dX, cX, hdX, hcX, hbdX⟩⟩

/-! ## 2. Split `v4f64` Loop & Scalar Tail Sub-Lemmas -/

private def Dot4VecInv (c0 c1 c2 c3 thWs : List (BitVec 64)) (n4 : Nat)
    (i : BitVec 64) (vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3 : V4) : Prop :=
  VecFmaDotInv 4 c0 thWs n4 (fun l => lane 2 vs0 l.val) i ∧
  VecFmaDotInv 4 c1 thWs n4 (fun l => lane 2 vs1 l.val) i ∧
  VecFmaDotInv 4 c2 thWs n4 (fun l => lane 2 vs2 l.val) i ∧
  VecFmaDotInv 4 c3 thWs n4 (fun l => lane 2 vs3 l.val) i ∧
  VecFmaDotInv 4 c0 c0 n4 (fun l => lane 2 vx0 l.val) i ∧
  VecFmaDotInv 4 c1 c1 n4 (fun l => lane 2 vx1 l.val) i ∧
  VecFmaDotInv 4 c2 c2 n4 (fun l => lane 2 vx2 l.val) i ∧
  VecFmaDotInv 4 c3 c3 n4 (fun l => lane 2 vx3 l.val) i ∧
  VecFmaNonneg 2 vx0 ∧ VecFmaNonneg 2 vx1 ∧ VecFmaNonneg 2 vx2 ∧ VecFmaNonneg 2 vx3

private def Dot4TailInv (c0 c1 c2 c3 thWs : List (BitVec 64)) (n : Nat)
    (s0 s1 s2 s3 a0 a1 a2 a3 k : BitVec 64) : Prop :=
  FmaTailInv c0 thWs n s0 k ∧ FmaTailInv c1 thWs n s1 k ∧
  FmaTailInv c2 thWs n s2 k ∧ FmaTailInv c3 thWs n s3 k ∧
  FmaTailInv c0 c0 n a0 k ∧ FmaTailInv c1 c1 n a1 k ∧
  FmaTailInv c2 c2 n a2 k ∧ FmaTailInv c3 c3 n a3 k ∧
  f64IsNonnegOrPosInfOrNaN a0 ∧ f64IsNonnegOrPosInfOrNaN a1 ∧
  f64IsNonnegOrPosInfOrNaN a2 ∧ f64IsNonnegOrPosInfOrNaN a3

private theorem vecFma_step4 {as bs : List (BitVec 64)} {n : Nat}
    {va vb acc acc' : V4} {i : BitVec 64}
    (hiLt : i.toNat < n - n % 4) (hn58 : n < 2 ^ 58)
    (h : VecFmaDotInv 4 as bs (n - n % 4) (fun l => lane 2 acc l.val) i)
    (hr : vecFloatRel3 UnpackedFloat.fma 2 va vb acc acc')
    (hva : ∀ l : Fin 4, lane 2 va l.val = as.getD (i.toNat + l.val) 0#64)
    (hvb : ∀ l : Fin 4, lane 2 vb l.val = bs.getD (i.toNat + l.val) 0#64) :
    VecFmaDotInv 4 as bs (n - n % 4) (fun l => lane 2 acc' l.val) (i + 4#64) :=
  vecFmaDotInv_step1 (d := 2) (by decide) hiLt
    (by rw [sub_mod4_eq_mul4_div4]; exact Nat.mul_mod_right 4 _)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hn58 (by decide))) h hr hva hvb

private theorem dot4VecInv_init (c0 c1 c2 c3 thWs : List (BitVec 64)) (n4 : Nat) :
    let z : V4 := ((0#64, 0#64), 0#64, 0#64)
    Dot4VecInv c0 c1 c2 c3 thWs n4 0#64 z z z z z z z z := by
  dsimp only [Dot4VecInv]; rw [lane_zeroV4]
  exact ⟨vecFmaDotInv_init (L := 4) (by decide) c0 thWs n4,
    vecFmaDotInv_init (L := 4) (by decide) c1 thWs n4,
    vecFmaDotInv_init (L := 4) (by decide) c2 thWs n4,
    vecFmaDotInv_init (L := 4) (by decide) c3 thWs n4,
    vecFmaDotInv_init (L := 4) (by decide) c0 c0 n4,
    vecFmaDotInv_init (L := 4) (by decide) c1 c1 n4,
    vecFmaDotInv_init (L := 4) (by decide) c2 c2 n4,
    vecFmaDotInv_init (L := 4) (by decide) c3 c3 n4,
    vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4⟩

private c0_subexpr_slice! ivDot4EntrySlice from iv_dot4_and_norm_f64_body at [] cut
  [k at [to_jnz 1, jnzF, to_jnz 1, jnzF]]

private c0_subexpr_slice! ivDot4VecSlice from iv_dot4_and_norm_f64_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF] cut [k at [to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr! ivDot4TailSub from iv_dot4_and_norm_f64_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private theorem ivDot4Split_eq (xBasePtr thPtr n s4Ptr a2Ptr : Val i64) :
    iv_dot4_and_norm_f64_body Val Cont (xBasePtr, thPtr, n, s4Ptr, a2Ptr, ()) =
      ivDot4EntrySlice n s4Ptr a2Ptr
        (ivDot4VecSlice xBasePtr thPtr n fun x1 x2 x3 i vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3 =>
          ivDot4TailSub xBasePtr thPtr n s4Ptr a2Ptr x1 x2 x3 i
            vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3) := rfl

private theorem iv_dot4_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {x0Ptr thPtr n s4Ptr a2Ptr x1Ptr x2Ptr x3Ptr : BitVec 64}
    {c0 c1 c2 c3 thWs x4Ws s4_0 a2_0 : List (BitVec 64)}
    {R Rx0 Rx1 Rx2 Rx3 Rt : Mem 64 → Prop} {mem : Mem 64} {iVal : BitVec 64}
    {v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3 : V4}
    (hc0Eq : c0 = (x4Ws.drop (0 * n.toNat)).take n.toNat)
    (hc1Eq : c1 = (x4Ws.drop (1 * n.toNat)).take n.toNat)
    (hc2Eq : c2 = (x4Ws.drop (2 * n.toNat)).take n.toNat)
    (hc3Eq : c3 = (x4Ws.drop (3 * n.toNat)).take n.toNat)
    (hx4L : x4Ws.length = 4 * n.toNat) (hthL : thWs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hm : (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) mem)
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4)
    (hRx0 : (array64 x0Ptr c0 ⋆ Rx0) mem) (hRx1 : (array64 x1Ptr c1 ⋆ Rx1) mem)
    (hRx2 : (array64 x2Ptr c2 ⋆ Rx2) mem) (hRx3 : (array64 x3Ptr c3 ⋆ Rx3) mem)
    (hRt : (array64 thPtr thWs ⋆ Rt) mem)
    (hVec : Dot4VecInv c0 c1 c2 c3 thWs (n.toNat - n.toNat % 4) iVal
      v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3)
    (hQ : Dot4Cont Q s4Ptr a2Ptr x4Ws thWs n.toNat R) :
    wp Γ Q X (ivDot4TailSub x0Ptr thPtr n s4Ptr a2Ptr x1Ptr x2Ptr x3Ptr
      iVal v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3) mem := by
  dsimp only [ivDot4TailSub]
  have hc0L : c0.length = n.toNat := hc0Eq ▸ colSlice_len hx4L (by decide)
  have hc1L : c1.length = n.toNat := hc1Eq ▸ colSlice_len hx4L (by decide)
  have hc2L : c2.length = n.toNat := hc2Eq ▸ colSlice_len hx4L (by decide)
  have hc3L : c3.length = n.toNat := hc3Eq ▸ colSlice_len hx4L (by decide)
  rcases hVec with ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i s0a hs0a s0b hs0b s0I hs0I s1a hs1a s1b hs1b s1I hs1I
        s2a hs2a s2b hs2b s2I hs2I s3a hs3a s3b hs3b s3I hs3I
        x0a hx0a x0b hx0b a0I ha0I x1a hx1a x1b hx1b a1I ha1I
        x2a hx2a x2b hx2b a2I ha2I x3a hx3a x3b hx3b ha3I
      have hTInit : Dot4TailInv c0 c1 c2 c3 thWs n.toNat s0I s1I s2I s3I a0I a1I a2I r iVal :=
        ⟨hsum4_to_tail hS0 hs0a hs0b hs0I, hsum4_to_tail hS1 hs1a hs1b hs1I,
         hsum4_to_tail hS2 hs2a hs2b hs2I, hsum4_to_tail hS3 hs3a hs3b hs3I,
         hsum4_to_tail hX0 hx0a hx0b ha0I, hsum4_to_tail hX1 hx1a hx1b ha1I,
         hsum4_to_tail hX2 hx2a hx2b ha2I, hsum4_to_tail hX3 hx3a hx3b ha3I,
         vecFmaNonneg_hsum4 hnn0 hx0a hx0b ha0I, vecFmaNonneg_hsum4 hnn1 hx1a hx1b ha1I,
         vecFmaNonneg_hsum4 hnn2 hx2a hx2b ha2I, vecFmaNonneg_hsum4 hnn3 hx3a hx3b ha3I⟩
      refine wp_loop_inv_same
        (ts := [f64, f64, f64, f64, f64, f64, f64, f64, i64])
        (fun (s0, s1, s2, s3, a0, a1, a2, a3, k, ()) =>
          Dot4TailInv c0 c1 c2 c3 thWs n.toNat s0 s1 s2 s3 a0 a1 a2 a3 k)
        (fun (_, _, _, _, _, _, _, _, k, ()) => n.toNat - k.toNat)
        (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact hTInit)
        (fun J2 (s0, s1, s2, s3, a0, a1, a2, a3, k, ()) hinv2 ih2 => ?_)
      rcases hinv2 with ⟨hFS0, hFS1, hFS2, hFS3, hFX0, hFX1, hFX2, hFX3, hFN0, hFN1, hFN2, hFN3⟩
      have hkLe := hFS0.1
      sym =>
        fsteps_nogrp
        · tactic => exact sub_lt_of_add1 (by assumption) hn58
        · tactic =>
            rename_i s0' hs0' a0' ha0' s1' hs1' a1' ha1' s2' hs2' a2' ha2' s3' hs3' ha3'
            have hkLt : k.toNat < n.toNat := by assumption
            rw [getElem_eq_getD thWs 0#64 (hthL.symm ▸ hkLt) rfl] at hs0' hs1' hs2' hs3'
            rw [getElem_eq_getD c0 0#64 (hc0L.symm ▸ hkLt) rfl] at hs0' ha0'
            rw [getElem_eq_getD c1 0#64 (hc1L.symm ▸ hkLt) rfl] at hs1' ha1'
            rw [getElem_eq_getD c2 0#64 (hc2L.symm ▸ hkLt) rfl] at hs2' ha2'
            rw [getElem_eq_getD c3 0#64 (hc3L.symm ▸ hkLt) rfl] at hs3' ha3'
            exact ⟨fmaTailInv_step hkLt hn58 hFS0 hs0', fmaTailInv_step hkLt hn58 hFS1 hs1',
              fmaTailInv_step hkLt hn58 hFS2 hs2', fmaTailInv_step hkLt hn58 hFS3 hs3',
              fmaTailInv_step hkLt hn58 hFX0 ha0', fmaTailInv_step hkLt hn58 hFX1 ha1',
              fmaTailInv_step hkLt hn58 hFX2 ha2', fmaTailInv_step hkLt hn58 hFX3 ha3',
              f64Fma_self_nonneg_rel hFN0 ha0', f64Fma_self_nonneg_rel hFN1 ha1',
              f64Fma_self_nonneg_rel hFN2 ha2', f64Fma_self_nonneg_rel hFN3 ha3'⟩
        · fsteps_nogrp; fstep; ftactic =>
            have hJfail : J () mem := hJ () mem <| by
              sym =>
                fsteps_nogrp; tactic =>
                  exact dot4_fail hQ (by assumption)
                    (len_chain4 (by assumption) (by assumption)
                      (by assumption) (by assumption) hs4L)
                    (len_chain4 (by assumption) (by assumption)
                      (by assumption) (by assumption) ha2L)
            clear hJ
            sym =>
              fsteps_nogrp; tactic =>
                have hkEq : k.toNat = n.toNat :=
                  Nat.le_antisymm hkLe (Nat.le_of_not_lt (by assumption))
                have hb0 := col_finish_bounds hc0Eq hkEq hFS0 hFX0 hFN0
                  (by assumption) (by assumption)
                have hb1 := col_finish_bounds hc1Eq hkEq hFS1 hFX1 hFN1
                  (by assumption) (by assumption)
                have hb2 := col_finish_bounds hc2Eq hkEq hFS2 hFX2 hFN2
                  (by assumption) (by assumption)
                have hb3 := col_finish_bounds hc3Eq hkEq hFS3 hFX3 hFN3
                  (by assumption) (by assumption)
                exact dot4_ok_set4 hQ hs4L ha2L (by assumption)
                  (eq_set4_chain (by assumption) (by assumption) (by assumption) (by assumption))
                  (eq_set4_chain (by assumption) (by assumption) (by assumption) (by assumption))
                  hb0.1 hb0.2 hb1.2 hb2.2 hb3.2

private theorem iv_dot4_vec_core {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {xBasePtr thPtr n : BitVec 64} {c0 c1 c2 c3 thWs : List (BitVec 64)}
    {Rx0 Rx1 Rx2 Rx3 Rt : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 →
      V4 → V4 → V4 → V4 → V4 → V4 → V4 → V4 → Expr Val Cont [.bool]}
    (hc0L : c0.length = n.toNat) (hc1L : c1.length = n.toNat)
    (hc2L : c2.length = n.toNat) (hc3L : c3.length = n.toNat)
    (hthL : thWs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hRx0 : (array64 xBasePtr c0 ⋆ Rx0) mem)
    (hRx1 : (array64 (xBasePtr + n * 8#64) c1 ⋆ Rx1) mem)
    (hRx2 : (array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆ Rx2) mem)
    (hRx3 : (array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ Rx3) mem)
    (hRt : (array64 thPtr thWs ⋆ Rt) mem)
    (hK : ∀ (iVal : BitVec 64) (vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3 : V4),
      Dot4VecInv c0 c1 c2 c3 thWs (n.toNat - n.toNat % 4) iVal
        vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3 →
      wp Γ Q X (k (xBasePtr + n * 8#64) (xBasePtr + 2#64 * n * 8#64)
        (xBasePtr + 3#64 * n * 8#64) iVal vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3) mem) :
    wp Γ Q X (ivDot4VecSlice xBasePtr thPtr n k) mem := by
  dsimp only [ivDot4VecSlice]
  let n4 := n.toNat - n.toNat % 4
  have hn4Eq : (n.toNat &&& 18446744073709551612) = n4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same
        (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64,
                Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64])
        (fun (i, vs0, vs1, vs2, vs3, vx0, vx1, vx2, vx3, ()) =>
          Dot4VecInv c0 c1 c2 c3 thWs n4 i vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3)
        (fun (i, _, _, _, _, _, _, _, _, ()) => n4 - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic => exact dot4VecInv_init c0 c1 c2 c3 thWs n4)
        (fun J1 (i, vs0, vs1, vs2, vs3, vx0, vx1, vx2, vx3, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩
      have hiMod := hS0.2.2.1
      have hiMul : i.toNat = 4 * (i.toNat / 4) := mul4_div4_of_mod4 hiMod
      have hn4Mul : (n.toNat &&& 18446744073709551612) = 4 * (n.toNat / 4) :=
        hn4Eq.trans (sub_mod4_eq_mul4_div4 n.toNat)
      have hn4Bound : 4 * (n.toNat / 4) ≤ n.toNat := Nat.mul_div_le n.toNat 4
      generalize xBasePtr + n * 8#64 = p1 at hRx1 hK ⊢
      generalize xBasePtr + 2#64 * n * 8#64 = p2 at hRx2 hK ⊢
      generalize xBasePtr + 3#64 * n * 8#64 = p3 at hRx3 hK ⊢
      sym =>
        fstep; fstep
        · fsteps_nogrp
          fstep using hRt; fsteps_nogrp
          fstep using hRx0; fsteps_nogrp
          fstep using hRx1; fsteps_nogrp
          fstep using hRx2; fsteps_nogrp
          fstep using hRx3; fsteps_nogrp
          · tactic => exact sub_lt_of_add4 (show i.toNat < n4 from hn4Eq ▸ (by assumption)) hn58
          · tactic =>
              rename_i vs0' hrS0 vx0' hrX0 vs1' hrS1 vx1' hrX1 vs2' hrS2 vx2' hrX2 vs3' hrS3 hrX3
              have hiLt : i.toNat < n4 := hn4Eq ▸ (by assumption)
              have hiAdd4 : i.toNat + 4 ≤ n.toNat := add4_le_of_lt_n4 hiLt hiMod
              have hl := fun (xs : List (BitVec 64)) (hlx : xs.length = n.toNat) (l : Fin 4) =>
                lane_vecF64OfList_slice (d := 2) (i := i.toNat) (xs := xs) (hlx ▸ hiAdd4) l.isLt
              exact ⟨vecFma_step4 hiLt hn58 hS0 hrS0 (hl c0 hc0L) (hl thWs hthL),
                vecFma_step4 hiLt hn58 hS1 hrS1 (hl c1 hc1L) (hl thWs hthL),
                vecFma_step4 hiLt hn58 hS2 hrS2 (hl c2 hc2L) (hl thWs hthL),
                vecFma_step4 hiLt hn58 hS3 hrS3 (hl c3 hc3L) (hl thWs hthL),
                vecFma_step4 hiLt hn58 hX0 hrX0 (hl c0 hc0L) (hl c0 hc0L),
                vecFma_step4 hiLt hn58 hX1 hrX1 (hl c1 hc1L) (hl c1 hc1L),
                vecFma_step4 hiLt hn58 hX2 hrX2 (hl c2 hc2L) (hl c2 hc2L),
                vecFma_step4 hiLt hn58 hX3 hrX3 (hl c3 hc3L) (hl c3 hc3L),
                vecFmaNonneg_step hnn0 hrX0, vecFmaNonneg_step hnn1 hrX1,
                vecFmaNonneg_step hnn2 hrX2, vecFmaNonneg_step hnn3 hrX3⟩
        · tactic =>
            exact hK i vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3
              ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩

private theorem iv_dot4_entry_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {n s4Ptr a2Ptr : BitVec 64} {x4Ws thWs s4_0 a2_0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64} {k : Expr Val Cont [.bool]}
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4)
    (hm : (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) mem)
    (hQ : Dot4Cont Q s4Ptr a2Ptr x4Ws thWs n.toNat R)
    (hK : wp Γ Q X k mem) :
    wp Γ Q X (ivDot4EntrySlice n s4Ptr a2Ptr k) mem := by
  dsimp only [ivDot4EntrySlice]
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn0 : n.toNat = 0 := congrArg BitVec.toNat (by assumption : n = 0#64)
        exact dot4_ok_set4 hQ hs4L ha2L (by assumption)
          (eq_set4_chain (by assumption) (by assumption) (by assumption) (by assumption))
          (eq_set4_chain (by assumption) (by assumption) (by assumption) (by assumption))
          (fun i => (fin_zero_false hn0 i).elim)
          (dot4ColOk_zero hn0) (dot4ColOk_zero hn0) (dot4ColOk_zero hn0) (dot4ColOk_zero hn0)
    · tactic =>
        exact dot4_fail hQ (by assumption)
          (len_chain4 (by assumption) (by assumption) (by assumption) (by assumption) hs4L)
          (len_chain4 (by assumption) (by assumption) (by assumption) (by assumption) ha2L)
    · tactic => exact hK

public theorem iv_dot4_and_norm_f64_wp (Γ : Env) :
    ∀ xs m Q X, ivDot4AndNormF64Spec xs m Q X →
      Func.wp Γ iv_dot4_and_norm_f64_body xs m Q X := by
  rintro ⟨xBasePtr, thPtr, n, s4Ptr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨x4Ws, thWs, s4_0, a2_0, R, hm, hXT, hx4L, hthL, hs4L, ha2L, hn58, hQ⟩
  refine FC.Ext.func_wp_eq (ivDot4Split_eq xBasePtr thPtr n s4Ptr a2Ptr)
    (iv_dot4_entry_slice_wp hs4L ha2L hm hQ ?_)
  obtain ⟨Rx, hRx⟩ := sep_lift_r hm (fun mR h => (hXT mR h).1)
  obtain ⟨Rt, hRt⟩ := sep_lift_r hm (fun mR h => (hXT mR h).2)
  rw [array64_split4 xBasePtr x4Ws n hx4L] at hRx
  exact iv_dot4_vec_core (colSlice_len hx4L (by decide)) (colSlice_len hx4L (by decide))
    (colSlice_len hx4L (by decide)) (colSlice_len hx4L (by decide)) hthL hn58
    (sep4_1 hRx) (sep4_2 hRx) (sep4_3 hRx) (sep4_4 hRx) hRt fun _ _ _ _ _ _ _ _ _ hVec =>
      iv_dot4_tail_wp rfl rfl rfl rfl hx4L hthL hn58 hm hs4L ha2L
        (sep4_1 hRx) (sep4_2 hRx) (sep4_3 hRx) (sep4_4 hRx) hRt hVec hQ

#assert_std3 iv_dot4_and_norm_f64_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Dot4
