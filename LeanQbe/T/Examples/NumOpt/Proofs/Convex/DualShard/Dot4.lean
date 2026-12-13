/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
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
# `NumOpt.Proofs.DualShard.Dot4`: Verified 4-Col AVX2 `iv_dot4_and_norm_f64` WP Proof (`<= std3`)

Verifies `iv_dot4_and_norm_f64` (`bwen_dual_shard.h`) against `ivDot4AndNormF64Spec` using
`VecF64LoopKit` and modular `c0_subexpr!` splits (`ivDot4TailSub`, `ivDot4VecSub`) so EVERY
proof runs well within the default `200,000` heartbeats (`0` `maxHeartbeats` overrides!).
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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure FMA Tail & 4-Column Slice Helpers -/

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ 1 + u)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; grind] at h2
  rw [Rat.natCast_add]; grind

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
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, by rw [hi1]; omega,
    by rw [hi1]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := by omega
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hstep

private theorem vecFmaNonneg_zeroV4 : VecFmaNonneg 2 ((0#64, 0#64), (0#64, 0#64)) :=
  fun ⟨l, hl⟩ => by
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsNonnegOrPosInfOrNaN_zero
    | _ + 4, hl => omega

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) := by
  unfold rangeFold dot
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n =
      finSum (fun i : Fin n =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) := by
  unfold rangeFold
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem normSq_eq_abs_prod {n : Nat} (a : RVec n) :
    finSum (fun i : Fin n => (a i * a i).abs) = normSq a := by
  unfold normSq
  exact finSum_congr fun i => by rw [rat_abs_eq]; exact ite_eq_left (ratSq_nonneg (a i))

private theorem colSlice_getD {x4Ws : List (BitVec 64)} {n k i : Nat}
    (hi : i < n) :
    ((x4Ws.drop (k * n)).take n).getD i 0#64 = x4Ws.getD (k * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

private theorem array64_split4 (base : BitVec 64) (xs : List (BitVec 64)) (n : BitVec 64)
    (hlen : xs.length = 4 * n.toNat) (hn58 : n.toNat < 2 ^ 58) :
    array64 base xs =
      (array64 base (xs.take n.toNat) ⋆
       array64 (base + n * 8#64) ((xs.drop n.toNat).take n.toNat) ⋆
       array64 (base + 2#64 * n * 8#64) ((xs.drop (2 * n.toNat)).take n.toNat) ⋆
       array64 (base + 3#64 * n * 8#64) ((xs.drop (3 * n.toNat)).take n.toNat)) := by
  have h1 := array64_split_at base xs n.toNat (by omega)
  have h2 := array64_split_at (base + n * 8#64) (xs.drop n.toNat) n.toNat (by simp; omega)
  have h3 := array64_split_at (base + 2#64 * n * 8#64) (xs.drop (2 * n.toNat)) n.toNat
    (by simp; omega)
  have ha1 : base + BitVec.ofNat 64 (8 * n.toNat) = base + n * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha2 : base + n * 8#64 + BitVec.ofNat 64 (8 * n.toNat) = base + 2#64 * n * 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have ha3 : base + 2#64 * n * 8#64 + BitVec.ofNat 64 (8 * n.toNat) = base + 3#64 * n * 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hdrop4 : (xs.drop (2 * n.toNat)).drop n.toNat =
      (xs.drop (3 * n.toNat)).take n.toNat := by
    rw [List.drop_drop, show 2 * n.toNat + n.toNat = 3 * n.toNat by omega,
        List.take_of_length_le (by rw [List.length_drop]; omega)]
  rw [h1, ha1, h2, ha2, List.drop_drop, show n.toNat + n.toNat = 2 * n.toNat by omega,
      h3, ha3, hdrop4]
  ac_rfl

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
  have hnEq : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt64 (by omega)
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

/-! ## 2. Split `v4f64` Loop & Scalar Tail Sub-Lemmas (`0` `maxHeartbeats` overrides) -/

private def Dot4VecInv (c0 c1 c2 c3 thWs : List (BitVec 64)) (n4 : Nat)
    (i : BitVec 64) (vs0 vs1 vs2 vs3 vx0 vx1 vx2 vx3 : Val (Ty.vec 2 f64)) : Prop :=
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

private theorem lane_zeroV4 :
    (fun l : Fin 4 => lane 2 (((0#64, 0#64), (0#64, 0#64)) : Val (Ty.vec 2 f64)) l.val) =
      fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => omega

private c0_subexpr! ivDot4VecSub from iv_dot4_and_norm_f64_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! ivDot4TailSub from iv_dot4_and_norm_f64_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private theorem getD_set4 {xs : List (BitVec 64)} (hl : xs.length = 4) (v0 v1 v2 v3 : BitVec 64) :
    let ys := (((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3
    ys.length = 4 ∧ ys.getD 0 0#64 = v0 ∧ ys.getD 1 0#64 = v1 ∧
    ys.getD 2 0#64 = v2 ∧ ys.getD 3 0#64 = v3 := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases hl
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem iv_dot4_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {x0Ptr thPtr n s4Ptr a2Ptr x1Ptr x2Ptr x3Ptr : BitVec 64}
    {c0 c1 c2 c3 thWs x4Ws s4_0 a2_0 : List (BitVec 64)}
    {R Rx0 Rx1 Rx2 Rx3 Rt : Mem 64 → Prop} {mem : Mem 64}
    {iVal : BitVec 64}
    {v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3 : Val (Ty.vec 2 f64)}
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
    (hVec : Dot4VecInv c0 c1 c2 c3 thWs (n.toNat - n.toNat % 4) iVal
      v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3)
    (hiEq : iVal.toNat = n.toNat - n.toNat % 4)
    (hQ : ∀ (ok : Bool) (s4' a2' : List (BitVec 64)) (m' : Mem 64),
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
      Q (ok, ()) m') :
    wp Γ Q X (ivDot4TailSub x0Ptr thPtr n s4Ptr a2Ptr x1Ptr x2Ptr x3Ptr
      iVal v_vs0 v_vs1 v_vs2 v_vs3 v_vx0 v_vx1 v_vx2 v_vx3) mem := by
  unfold ivDot4TailSub
  have hc0L : c0.length = n.toNat := by rw [hc0Eq]; simp; omega
  have hc1L : c1.length = n.toNat := by rw [hc1Eq]; simp; omega
  have hc2L : c2.length = n.toNat := by rw [hc2Eq]; simp; omega
  have hc3L : c3.length = n.toNat := by rw [hc3Eq]; simp; omega
  have hfail : ∀ {s4' a2' : List (BitVec 64)} {m' : Mem 64},
      (array64 s4Ptr s4' ⋆ (array64 a2Ptr a2' ⋆ R)) m' →
      s4'.length = 4 → a2'.length = 4 → Q (false, ()) m' :=
    fun hm' h1 h2 => hQ false _ _ _ h1 h2 (sep_cast hm' (by ac_rfl)) (fun h => nomatch h)
  rcases hVec with ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i s0a hs0a s0b hs0b s0I hs0I s1a hs1a s1b hs1b s1I hs1I
        s2a hs2a s2b hs2b s2I hs2I s3a hs3a s3b hs3b s3I hs3I
        x0a hx0a x0b hx0b a0I ha0I x1a hx1a x1b hx1b a1I ha1I
        x2a hx2a x2b hx2b a2I ha2I x3a hx3a x3b hx3b ha3I
      have hTInit : Dot4TailInv c0 c1 c2 c3 thWs n.toNat s0I s1I s2I s3I a0I a1I a2I r iVal :=
        ⟨vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hS0 hs0a hs0b hs0I) (fun _ =>
          by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hS1 hs1a hs1b hs1I) (fun _ =>
           by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hS2 hs2a hs2b hs2I) (fun _ =>
           by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hS3 hs3a hs3b hs3I) (fun _ =>
           by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hX0 hx0a hx0b ha0I) (fun _ =>
           by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hX1 hx1a hx1b ha1I) (fun _ =>
           by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hX2 hx2a hx2b ha2I) (fun _ =>
           by omega),
         vecFmaTreeInv_to_fmaTailInv (by omega) (vecFmaTreeInv4_hsum hX3 hx3a hx3b ha3I) (fun _ =>
           by omega),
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
        · tactic =>
            have hkLt : k.toNat < n.toNat := by assumption
            have hk1 := bv64_add1_toNat k (by omega)
            rw [hk1]; omega
        · tactic =>
            rename_i s0' hs0' a0' ha0' s1' hs1' a1' ha1' s2' hs2' a2' ha2' s3' hs3' ha3'
            have hkLt : k.toNat < n.toNat := by assumption
            rw [getElem_eq_getD thWs 0#64 (by omega) rfl] at hs0' hs1' hs2' hs3'
            rw [getElem_eq_getD c0 0#64 (by omega) rfl] at hs0' ha0'
            rw [getElem_eq_getD c1 0#64 (by omega) rfl] at hs1' ha1'
            rw [getElem_eq_getD c2 0#64 (by omega) rfl] at hs2' ha2'
            rw [getElem_eq_getD c3 0#64 (by omega) rfl] at hs3' ha3'
            exact ⟨fmaTailInv_step hkLt hn58 hFS0 hs0', fmaTailInv_step hkLt hn58 hFS1 hs1',
              fmaTailInv_step hkLt hn58 hFS2 hs2', fmaTailInv_step hkLt hn58 hFS3 hs3',
              fmaTailInv_step hkLt hn58 hFX0 ha0', fmaTailInv_step hkLt hn58 hFX1 ha1',
              fmaTailInv_step hkLt hn58 hFX2 ha2', fmaTailInv_step hkLt hn58 hFX3 ha3',
              f64Fma_self_nonneg_rel hFN0 ha0', f64Fma_self_nonneg_rel hFN1 ha1',
              f64Fma_self_nonneg_rel hFN2 ha2', f64Fma_self_nonneg_rel hFN3 ha3'⟩
        · fsteps_nogrp
          fstep
          ftactic =>
            have hJfail : J () mem := by
              apply hJ () mem
              sym =>
                fsteps_nogrp
                tactic =>
                  apply hfail
                  · assumption
                  · omega
                  · omega
            clear hJ
            sym =>
              fsteps_nogrp
              tactic =>
                have hkEq : k.toNat = n.toNat := by omega
                have hkBv : k = BitVec.ofNat 64 n.toNat := by
                  apply BitVec.eq_of_toNat_eq; rw [hkEq, toNat_ofNat_lt64 (by omega)]
                subst hkBv
                have hs0F : f64IsFinite s0 = true :=
                  (f64IsFinite_iff_expMask s0).mpr (by assumption)
                have hs1F : f64IsFinite s1 = true :=
                  (f64IsFinite_iff_expMask s1).mpr (by assumption)
                have hs2F : f64IsFinite s2 = true :=
                  (f64IsFinite_iff_expMask s2).mpr (by assumption)
                have hs3F : f64IsFinite s3 = true :=
                  (f64IsFinite_iff_expMask s3).mpr (by assumption)
                have ha0F : f64IsFinite a0 = true :=
                  (f64IsFinite_iff_expMask a0).mpr (by assumption)
                have ha1F : f64IsFinite a1 = true :=
                  (f64IsFinite_iff_expMask a1).mpr (by assumption)
                have ha2F : f64IsFinite a2 = true :=
                  (f64IsFinite_iff_expMask a2).mpr (by assumption)
                have ha3F : f64IsFinite a3 = true :=
                  (f64IsFinite_iff_expMask a3).mpr (by assumption)
                rw [hc0Eq] at hFS0 hFX0; rw [hc1Eq] at hFS1 hFX1
                rw [hc2Eq] at hFS2 hFX2; rw [hc3Eq] at hFS3 hFX3
                have hb0 := col_finish_bounds hFS0 hFX0 hn58 hFN0 hs0F ha0F
                have hb1 := col_finish_bounds hFS1 hFX1 hn58 hFN1 hs1F ha1F
                have hb2 := col_finish_bounds hFS2 hFX2 hn58 hFN2 hs2F ha2F
                have hb3 := col_finish_bounds hFS3 hFX3 hn58 hFN3 hs3F ha3F
                have hgS := getD_set4 hs4L s0 s1 s2 s3
                have hgA := getD_set4 ha2L a0 a1 a2 a3
                refine hQ true _ _ _ hgS.1 hgA.1 (by framecalc) fun _ =>
                  ⟨hb0.1, fun ⟨j, hj⟩ => ?_⟩
                match j, hj with
                | 0, _ => dsimp only; rw [hgS.2.1, hgA.2.1]; exact hb0.2
                | 1, _ => dsimp only; rw [hgS.2.2.1, hgA.2.2.1]; exact hb1.2
                | 2, _ => dsimp only; rw [hgS.2.2.2.1, hgA.2.2.2.1]; exact hb2.2
                | 3, _ => dsimp only; rw [hgS.2.2.2.2, hgA.2.2.2.2]; exact hb3.2

private theorem iv_dot4_vec_core {Γ : Env} {Q : Post [.bool]} {X : XPost}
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
    (hQ : ∀ (ok : Bool) (s4' a2' : List (BitVec 64)) (m' : Mem 64),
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
      Q (ok, ()) m') :
    wp Γ Q X (ivDot4VecSub xBasePtr thPtr n s4Ptr a2Ptr) mem := by
  unfold ivDot4VecSub
  have hc0L : c0.length = n.toNat := by rw [hc0Eq]; simp; omega
  have hc1L : c1.length = n.toNat := by rw [hc1Eq]; simp; omega
  have hc2L : c2.length = n.toNat := by rw [hc2Eq]; simp; omega
  have hc3L : c3.length = n.toNat := by rw [hc3Eq]; simp; omega
  have hn4Eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := n.toNat - n.toNat % 4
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
          sym => fsteps_nogrp; tactic =>
            unfold Dot4VecInv
            rw [show (fun l : Fin 4 => lane 2 (((0, 0), 0, 0) : Val (Ty.vec 2 f64)) l.val) =
              fun _ => 0#64 from lane_zeroV4]
            exact ⟨vecFmaDotInv_init (L := 4) (by decide) c0 thWs n4,
              vecFmaDotInv_init (L := 4) (by decide) c1 thWs n4,
              vecFmaDotInv_init (L := 4) (by decide) c2 thWs n4,
              vecFmaDotInv_init (L := 4) (by decide) c3 thWs n4,
              vecFmaDotInv_init (L := 4) (by decide) c0 c0 n4,
              vecFmaDotInv_init (L := 4) (by decide) c1 c1 n4,
              vecFmaDotInv_init (L := 4) (by decide) c2 c2 n4,
              vecFmaDotInv_init (L := 4) (by decide) c3 c3 n4,
              vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4,
              vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4⟩)
        (fun J1 (i, vs0, vs1, vs2, vs3, vx0, vx1, vx2, vx3, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩
      have hiLe := hS0.2.1; have hiMod := hS0.2.2.1
      have hiMul : i.toNat = 4 * (i.toNat / 4) := by omega
      have hn4Mul : (n.toNat &&& 18446744073709551612) = 4 * (n.toNat / 4) := by omega
      have hn4Bound : 4 * (n.toNat / 4) ≤ n.toNat := by omega
      generalize xBasePtr + n * 8#64 = p1 at hRx1 ⊢
      generalize xBasePtr + 2#64 * n * 8#64 = p2 at hRx2 ⊢
      generalize xBasePtr + 3#64 * n * 8#64 = p3 at hRx3 ⊢
      sym =>
        fstep; fstep
        · fsteps_nogrp
          fstep using hRt; fsteps_nogrp
          fstep using hRx0; fsteps_nogrp
          fstep using hRx1; fsteps_nogrp
          fstep using hRx2; fsteps_nogrp
          fstep using hRx3; fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n4 := by omega
              have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
              rw [hi4]; omega
          · tactic =>
              rename_i vs0' hrS0 vx0' hrX0 vs1' hrS1 vx1' hrX1 vs2' hrS2 vx2' hrX2 vs3' hrS3 hrX3
              have hiLt : i.toNat < n4 := by omega
              have hl := fun (xs : List (BitVec 64)) (hlx : xs.length = n.toNat) (l : Fin 4) =>
                lane_vecF64OfList_slice (d := 2) (i := i.toNat) (xs := xs) (by omega) l.isLt
              exact ⟨vecFmaDotInv_step1 (d :=
                2) (by decide) hiLt (by omega) (by omega) hS0 hrS0 (hl c0 hc0L) (hl thWs hthL),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hS1 hrS1 (hl c1 hc1L) (hl thWs hthL),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hS2 hrS2 (hl c2 hc2L) (hl thWs hthL),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hS3 hrS3 (hl c3 hc3L) (hl thWs hthL),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hX0 hrX0 (hl c0 hc0L) (hl c0 hc0L),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hX1 hrX1 (hl c1 hc1L) (hl c1 hc1L),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hX2 hrX2 (hl c2 hc2L) (hl c2 hc2L),
                vecFmaDotInv_step1 (d :=
                  2) (by decide) hiLt (by omega) (by omega) hX3 hrX3 (hl c3 hc3L) (hl c3 hc3L),
                vecFmaNonneg_step hnn0 hrX0, vecFmaNonneg_step hnn1 hrX1,
                vecFmaNonneg_step hnn2 hrX2, vecFmaNonneg_step hnn3 hrX3⟩
        · ftactic =>
            have hiEq : i.toNat = n4 := by omega
            fsplit_wp (iv_dot4_tail_wp hc0Eq hc1Eq hc2Eq hc3Eq hx4L hthL hn58 hm hs4L ha2L
              hRx0 hRx1 hRx2 hRx3 hRt
              ⟨hS0, hS1, hS2, hS3, hX0, hX1, hX2, hX3, hnn0, hnn1, hnn2, hnn3⟩ hiEq hQ)

private theorem iv_dot4_vec_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {xBasePtr thPtr n s4Ptr a2Ptr : BitVec 64}
    {x4Ws thWs s4_0 a2_0 : List (BitVec 64)}
    {R Rx Rt : Mem 64 → Prop} {mem : Mem 64}
    (hx4L : x4Ws.length = 4 * n.toNat) (hthL : thWs.length = n.toNat)
    (hs4L : s4_0.length = 4) (ha2L : a2_0.length = 4) (hn58 : n.toNat < 2 ^ 58)
    (hm : (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) mem)
    (hRx : (array64 xBasePtr x4Ws ⋆ Rx) mem) (hRt : (array64 thPtr thWs ⋆ Rt) mem)
    (hQ : ∀ (ok : Bool) (s4' a2' : List (BitVec 64)) (m' : Mem 64),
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
      Q (ok, ()) m') :
    wp Γ Q X (ivDot4VecSub xBasePtr thPtr n s4Ptr a2Ptr) mem := by
  rw [array64_split4 xBasePtr x4Ws n hx4L hn58] at hRx
  let c0 := (x4Ws.drop (0 * n.toNat)).take n.toNat
  let c1 := (x4Ws.drop (1 * n.toNat)).take n.toNat
  let c2 := (x4Ws.drop (2 * n.toNat)).take n.toNat
  let c3 := (x4Ws.drop (3 * n.toNat)).take n.toNat
  have hRxC : (array64 xBasePtr c0 ⋆ array64 (xBasePtr + n * 8#64) c1 ⋆
      array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆
      array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ Rx) mem := by
    simpa only [c0, c1, c2, c3, Nat.zero_mul, Nat.one_mul, List.drop_zero] using hRx
  have hRx0 : (array64 xBasePtr c0 ⋆ (array64 (xBasePtr + n * 8#64) c1 ⋆
      array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆
      array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ Rx)) mem := sep_cast hRxC (by ac_rfl)
  have hRx1 : (array64 (xBasePtr + n * 8#64) c1 ⋆ (array64 xBasePtr c0 ⋆
      array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆
      array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ Rx)) mem := sep_cast hRxC (by ac_rfl)
  have hRx2 : (array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆ (array64 xBasePtr c0 ⋆
      array64 (xBasePtr + n * 8#64) c1 ⋆
      array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ Rx)) mem := sep_cast hRxC (by ac_rfl)
  have hRx3 : (array64 (xBasePtr + 3#64 * n * 8#64) c3 ⋆ (array64 xBasePtr c0 ⋆
      array64 (xBasePtr + n * 8#64) c1 ⋆
      array64 (xBasePtr + 2#64 * n * 8#64) c2 ⋆ Rx)) mem := sep_cast hRxC (by ac_rfl)
  exact iv_dot4_vec_core rfl rfl rfl rfl hx4L hthL hs4L ha2L hn58 hm
    hRx0 hRx1 hRx2 hRx3 hRt hQ

public theorem iv_dot4_and_norm_f64_wp (Γ : Env) :
    ∀ xs m Q X, ivDot4AndNormF64Spec xs m Q X →
      Func.wp Γ iv_dot4_and_norm_f64_body xs m Q X := by
  rintro ⟨xBasePtr, thPtr, n, s4Ptr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨x4Ws, thWs, s4_0, a2_0, R, hm, hXT, hx4L, hthL, hs4L, ha2L, hn58, hQ⟩
  unfold Func.wp iv_dot4_and_norm_f64_body
  have hfail : ∀ {s4' a2' : List (BitVec 64)} {m' : Mem 64},
      (array64 s4Ptr s4' ⋆ (array64 a2Ptr a2' ⋆ R)) m' →
      s4'.length = 4 → a2'.length = 4 → Q (false, ()) m' :=
    fun hm' h1 h2 => hQ false _ _ _ h1 h2 (sep_cast hm' (by ac_rfl)) (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        have hgS := getD_set4 hs4L 0#64 0#64 0#64 0#64
        have hgA := getD_set4 ha2L 0#64 0#64 0#64 0#64
        refine hQ true _ _ _ hgS.1 hgA.1 (by framecalc) fun _ =>
          ⟨fun i => absurd i.isLt (by omega), fun ⟨k, hk⟩ => ?_⟩
        have hd0 : dot (fun i : Fin n.toNat => f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64))
            (fun i : Fin n.toNat => f64ValRat (thWs.getD i.val 0#64)) = 0 := by
          unfold dot
          rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]; rfl
        have hn0' : normSq (fun i : Fin n.toNat =>
          f64ValRat (x4Ws.getD (k * n.toNat + i.val) 0#64)) = 0 := by
          unfold normSq
          rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]; rfl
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
          ⟨f64IsFinite_zero, f64IsFinite_zero, by rw [f64ValRat_zero]; decide,
            fun i => absurd i.isLt (by omega),
            ⟨0, 0, Nat.zero_le _, by simp [hn0], by
              rw [hd0, f64ValRat_zero]; simp [ratPow_zero]; grind⟩,
            ⟨0, 0, Nat.zero_le _, by simp [hn0], by
              rw [hn0', f64ValRat_zero]; simp [ratPow_zero]; grind⟩⟩
        match k, hk with
        | 0, _ => dsimp only; rw [hgS.2.1, hgA.2.1]; exact hz
        | 1, _ => dsimp only; rw [hgS.2.2.1, hgA.2.2.1]; exact hz
        | 2, _ => dsimp only; rw [hgS.2.2.2.1, hgA.2.2.2.1]; exact hz
        | 3, _ => dsimp only; rw [hgS.2.2.2.2, hgA.2.2.2.2]; exact hz
    · tactic =>
        apply hfail
        · assumption
        · omega
        · omega
    · ftactic =>
        have hXT_m : (∃ Rx, (array64 xBasePtr x4Ws ⋆ Rx) mem) ∧
            (∃ Rt, (array64 thPtr thWs ⋆ Rt) mem) := by
          have hm1 : ((array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0) ⋆ R) mem := sep_cast hm (by ac_rfl)
          rw [sep_iff] at hm1
          rcases hm1 with ⟨m1, m2, rfl, hdisj, h1, h2⟩
          obtain ⟨⟨Rx, hRx⟩, ⟨Rt, hRt⟩⟩ := hXT m2 h2
          exact ⟨⟨(array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0) ⋆ Rx,
            sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩) (by ac_rfl)⟩,
            ⟨(array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0) ⋆ Rt,
            sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRt⟩) (by ac_rfl)⟩⟩
        obtain ⟨⟨Rx, hRx⟩, ⟨Rt, hRt⟩⟩ := hXT_m
        fsplit_wp (iv_dot4_vec_wp hx4L hthL hs4L ha2L hn58 hm hRx hRt hQ)

#assert_std3 iv_dot4_and_norm_f64_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Dot4
