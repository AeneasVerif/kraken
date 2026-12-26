/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0DepthPsd
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdEvalHelpers`: DepthPSD Eval Helpers (`<= std3`)

Decouples pure arithmetic, IEEE-754 dyadic weights, Cauchy-Schwarz `m`-dimension constants,
lower-triangular dot-product enclosure, compact `BwenL0C1StateMem` splits, `PsdSubScanInv`,
`PsdALoopInv`, `PsdTLoopInv`, and `l0_depth_psd_mc_cached_dual_bound` assembly from the C0 WP
stepper proofs in `DepthPsdEval.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdEvalHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

@[expose] public section

/-! ## 1. Pure Nat / BitVec / `f64` / `Rat` Micro-Kit -/

theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
theorem n_mul8_lt64 {a : Nat} (h : a < 2 ^ 58) : 8 * a < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : p + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := by
    rw [Nat.div_add_mod]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))) p
  rw [Nat.mul_comm] at h1; exact Nat.le_of_add_le_add_right h1

theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_mul_toNat_of_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32))] at h1; exact h1

theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun hab => h (by rw [hab])

theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
theorem fcmpLeaf_ge_zero_pinf : fcmpLeaf .ge .d ivPInfBits 0#64 = true := by decide
theorem fcmpLeaf_le_zero_ninf : fcmpLeaf .le .d ivNInfBits 0#64 = true := by decide
theorem fcmpLeaf_lt_zero_pinf' : fcmpLeaf .lt .d ivPInfBits 0 = false := by decide
theorem fcmpLeaf_gt_zero_ninf' : fcmpLeaf .gt .d ivNInfBits 0 = false := by decide

theorem decodeLoBound_cases {b : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound b = some lo) :
    (f64IsFinite b = true ∧ lo = some (f64ValRat b)) ∨ (b = ivNInfBits ∧ lo = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp heq, h.symm⟩
    · cases h

theorem decodeHiBound_cases {b : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound b = some hi) :
    (f64IsFinite b = true ∧ hi = some (f64ValRat b)) ∨ (b = ivPInfBits ∧ hi = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp heq, h.symm⟩
    · cases h

theorem decodeHiBound_neg_lo {b : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound b = some lo) :
    decodeHiBound (b ^^^ 0x8000000000000000#64) = some (lo.map (fun l => -l)) := by
  rcases decodeLoBound_cases h with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · unfold decodeHiBound
    have hnf : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

theorem pow2_48_mul_pow2Z_neg48 : ((2 ^ 48 : Nat) : Rat) * pow2Z (-48) = 1 := by
  rw [← pow2Z_ofNat_eq 48, ← pow2Z_add]
  change pow2Z 0 = 1
  exact pow2Z_zero

theorem dyadic48Weight_one : dyadic48Weight (2 ^ 48) = 1 := by
  unfold dyadic48Weight; exact pow2_48_mul_pow2Z_neg48

private theorem one_lt_maxFinP : (1 : Rat) < f64ValRat ivMaxFinP := by
  rw [f64ValRat_maxFinP]
  have hp : (1 : Rat) ≤ pow2Z 971 := by
    rw [← pow2Z_zero]; exact pow2Z_le_of_le (d_true rfl)
  have hm : (1 : Rat) < ((2 ^ 53 - 1 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (d_true rfl)
  have hmul := Rat.mul_le_mul_of_nonneg_left hp (by grind : (0 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat))
  grind

/-- Exact IEEE-754 dyadic weight multiplication `wt = (f64)mt * 2^-48` (`0` rounding error). -/
theorem psd_wt_exact {mt wt : BitVec 64}
    (h1 : 1 ≤ mt.toNat) (hhi : mt.toNat ≤ 2 ^ 48)
    (hrel : floatResultRel .d
      (UnpackedFloat.mul .binary64
        (unpackFloat .d (f64OfInt (mt.toNat : Int)))
        (unpackFloat .d 0x3CF0000000000000#64)) wt) :
    f64IsFinite wt = true ∧
    f64ValRat wt = dyadic48Weight mt.toNat ∧
    0 ≤ f64ValRat wt := by
  have hmt := uitofp64_exact_lt_2_53 mt.toNat (Nat.lt_of_le_of_lt hhi (d_true rfl))
  have ⟨hnan, hno⟩ := fmul_nearestOrOverflow hmt.1 f64IsFinite_pow2_neg48
  have hwtEq : wt = f64Mul (f64OfInt (mt.toNat : Int)) 0x3CF0000000000000#64 :=
    floatResultRel_eq_pack_of_res_not_nan hrel hnan
  have hprodNN : 0 ≤ (mt.toNat : Rat) * pow2Z (-48) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos (-48)))
  have hprodLe1 : (mt.toNat : Rat) * pow2Z (-48) ≤ 1 := by
    have hle := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hhi)
      (Rat.le_of_lt (pow2Z_pos (-48)))
    rwa [pow2_48_mul_pow2Z_neg48] at hle
  have habsLt :
      (f64ValRat (f64OfInt (mt.toNat : Int)) * f64ValRat 0x3CF0000000000000#64).abs <
        f64ValRat ivMaxFinP := by
    rw [hmt.2, f64ValRat_pow2_neg48, rat_abs_eq, ite_eq_left hprodNN]
    have h1lt := one_lt_maxFinP; grind
  have hfinMul : f64IsFinite (f64Mul (f64OfInt (mt.toNat : Int)) 0x3CF0000000000000#64) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno habsLt
  have hvalMul := f64_u64_mul_pow2_neg48_exact h1 hhi hfinMul
  rw [← hwtEq] at hfinMul hvalMul
  exact ⟨hfinMul, hvalMul, by rw [hvalMul]; exact hprodNN⟩

/-- Construct `CsConstsOk m mCoeff mEta` from the `m_nu`, `m_den`, `m_coeff`, `m_eta` computations
in `l0c1_psd_fill_cj`. -/
theorem psd_cs_consts_ok {m : Nat} {mNu mDen mCoeff mEtaNum mEta : BitVec 64}
    (hmLe : m ≤ 512)
    (hNu : f64IsFinite mNu = true →
      f64IsFinite (f64OfInt (m : Int)) = true ∧ f64IsFinite ivUBits = true ∧
      f64ValRat (f64OfInt (m : Int)) * f64ValRat ivUBits ≤ f64ValRat mNu)
    (hDen : f64IsFinite mDen = true →
      f64IsFinite 0x3FF0000000000000#64 = true ∧ f64IsFinite mNu = true ∧
      f64ValRat mDen ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat mNu)
    (hDenF : f64IsFinite mDen = true)
    (hDenPos : 0 < f64ValRat mDen)
    (hCoeff : f64IsFinite mCoeff = true →
      f64IsFinite mNu = true ∧ f64IsFinite mDen = true ∧ f64ValRat mDen ≠ 0 ∧
      f64ValRat mNu / f64ValRat mDen ≤ f64ValRat mCoeff)
    (hEtaNum : f64IsFinite mEtaNum = true →
      f64IsFinite (f64OfInt (m : Int)) = true ∧ f64IsFinite ivEtaBits = true ∧
      f64ValRat (f64OfInt (m : Int)) * f64ValRat ivEtaBits ≤ f64ValRat mEtaNum)
    (hEta : f64IsFinite mEta = true →
      f64IsFinite mEtaNum = true ∧ f64IsFinite mDen = true ∧ f64ValRat mDen ≠ 0 ∧
      f64ValRat mEtaNum / f64ValRat mDen ≤ f64ValRat mEta)
    (hCoeffF : f64IsFinite mCoeff = true) (hEtaF : f64IsFinite mEta = true) :
    CsConstsOk m mCoeff mEta ∧ 0 ≤ f64ValRat mCoeff := by
  have hmf := uitofp64_exact_lt_2_53 m (Nat.lt_of_le_of_lt hmLe (by decide))
  obtain ⟨_, hNuF, hDenLe⟩ := hDen hDenF
  rw [f64ValRat_one] at hDenLe
  obtain ⟨_, _, hNuGe⟩ := hNu hNuF
  have hUeq : f64ValRat ivUBits = u64 := f64ValRat_u64
  rw [hmf.2, hUeq] at hNuGe
  obtain ⟨_, _, _, hCoeffGe⟩ := hCoeff hCoeffF
  obtain ⟨hEtaNumF, _, _, hEtaGe⟩ := hEta hEtaF
  obtain ⟨_, _, hEtaNumGe⟩ := hEtaNum hEtaNumF
  have hEtaEq : f64ValRat ivEtaBits = 2 * eta64 := f64ValRat_ivEta
  rw [hmf.2, hEtaEq] at hEtaNumGe
  have hEtaPos : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hMnn : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
  have h1 : (m : Rat) * eta64 ≤ f64ValRat mEtaNum := by
    have hle : eta64 ≤ 2 * eta64 := by grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle hMnn) hEtaNumGe
  have hDiv : ((m : Rat) * eta64) / f64ValRat mDen ≤ f64ValRat mEtaNum / f64ValRat mDen := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hDenPos))
  have hNuNN : 0 ≤ f64ValRat mNu :=
    Rat.le_trans (Rat.mul_nonneg hMnn (Rat.le_of_lt u64_pos)) hNuGe
  have hCoeffNN : 0 ≤ f64ValRat mCoeff :=
    Rat.le_trans (rat_div_nonneg hNuNN hDenPos) hCoeffGe
  exact ⟨⟨hCoeffF, hEtaF, mNu, mDen, hNuF, hDenF, hNuGe, hDenLe, hDenPos, hCoeffGe,
    Rat.le_trans hDiv hEtaGe⟩, hCoeffNN⟩

/-! ## 2. Separation-Logic Array Slicing & Compact `BwenL0C1StateMem` Splits -/

theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = _; rw [sep_emp]

theorem array64_chunk_off (p off off' : BitVec 64) (xs ys : List (BitVec 64))
    (h : off + BitVec.ofNat 64 (8 * xs.length) = off') :
    array64 (p + off) (xs ++ ys) = (array64 (p + off) xs ⋆ array64 (p + off') ys) := by
  rw [array64_append, BitVec.add_assoc, h]

theorem array64_cons_off (p off off' x : BitVec 64) (xs : List (BitVec 64))
    (h : off + 8 = off') :
    array64 (p + off) (x :: xs) = (cell64 (p + off) x ⋆ array64 (p + off') xs) := by
  rw [array64_cons, BitVec.add_assoc, h]

theorem array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right off len) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)] at hm
  exact ⟨array64 base (ws.take off) ⋆
    array64 (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len))
      ((ws.drop off).drop len) ⋆ Rw, by fperm hm⟩

theorem psd_ptr_eq {base offBV : BitVec 64} {off : Nat}
    (hoff : offBV.toNat = off) (h58 : off < 2 ^ 58) :
    base + offBV * 8#64 = base + BitVec.ofNat 64 (8 * off) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hoff]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mul_comm off 8, Nat.mod_eq_of_lt (n_mul8_lt64 h58)]

theorem psd_ptr_add_eq {base aBV bBV : BitVec 64} {a b : Nat}
    (ha : aBV.toNat = a) (hb : bBV.toNat = b) (h58 : a + b < 2 ^ 58) :
    base + aBV * 8#64 + bBV * 8#64 = base + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hb]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  have ha8 := n_mul8_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_right a b) h58)
  have hb8 := n_mul8_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_left b a) h58)
  have hab8 := n_mul8_lt64 h58
  rw [h8, Nat.mul_comm a 8, Nat.mul_comm b 8, Nat.mod_eq_of_lt ha8, Nat.mod_eq_of_lt hb8,
    ← Nat.mul_add 8 a b, Nat.mod_eq_of_lt hab8]

theorem psd_ptr_mul_eq {base rBV cBV : BitVec 64} {r c : Nat}
    (hr : rBV.toNat = r) (hc : cBV.toNat = c) (h58 : r * c < 2 ^ 58) :
    base + rBV * cBV * 8#64 = base + BitVec.ofNat 64 (8 * (r * c)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr, hc]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  have hrc64 : r * c < 2 ^ 64 := Nat.lt_trans h58 (by decide)
  rw [h8, Nat.mod_eq_of_lt hrc64, Nat.mul_comm (r * c) 8, Nat.mod_eq_of_lt (n_mul8_lt64 h58)]

theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left
    (Nat.le_sub_of_add_le' (Nat.succ_mul r stride ▸ Nat.mul_le_mul_right stride hr))

theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

/-! ### Compact State Split for `l0c1_psd_finish_prune` -/

def finStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (cell64 stPtr st.cert.certified ⋆
    array64 (stPtr + 16#64) [st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
      st.pTileAssign, st.pTileTheta] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen] ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos] ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN])

abbrev finStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' lc' md' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 8#64) st.cert.D_lo ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 248#64) sp' ⋆
  cell64 (stPtr + 272#64) lc' ⋆ cell64 (stPtr + 304#64) md' ⋆ finStShield stPtr st

theorem l0c1StMem_split_fin (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      finStCells stPtr st st.cert.err_code st.sp st.leavesChecked st.minDLo := by
  unfold BwenL0C1StateMem finStCells finStShield Shield; rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified]; let a2 := [st.cert.P_hi, st.cert.gap_hi]
  let a4 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta]
  let a6 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta,
    st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride, st.poolLen]
  let a8 := [st.tileCnt, st.curPos]; let a10 := [st.deltaMin, st.nCoeffHi, st.etaN]
  change array64 stPtr (a0 ++ st.cert.D_lo :: (a2 ++ st.cert.err_code :: (a4 ++ st.pTileF64 ::
    (a6 ++ st.sp :: (a8 ++ st.leavesChecked :: (a10 ++ [st.minDLo])))))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 8#64 from rfl,
    array64_cons_off stPtr 8#64 16#64 _ _ rfl, array64_chunk_off stPtr 16#64 32#64 a2 _ rfl,
    array64_cons_off stPtr 32#64 40#64 _ _ rfl, array64_chunk_off stPtr 40#64 128#64 a4 _ rfl,
    array64_cons_off stPtr 128#64 136#64 _ _ rfl, array64_chunk_off stPtr 136#64 248#64 a6 _ rfl,
    array64_cons_off stPtr 248#64 256#64 _ _ rfl, array64_chunk_off stPtr 256#64 272#64 a8 _ rfl,
    array64_cons_off stPtr 272#64 280#64 _ _ rfl, array64_chunk_off stPtr 280#64 304#64 a10 _ rfl,
    array64_one stPtr, array64_one (stPtr + 304#64)]
  sep_perm!

theorem l0c1StMem_join_fin (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' lc' md' : BitVec 64) :
    finStCells stPtr st errC sp' lc' md' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC },
                  sp := sp', leavesChecked := lc', minDLo := md' } :=
  (l0c1StMem_split_fin stPtr
    { st with cert := { st.cert with err_code := errC },
              sp := sp', leavesChecked := lc', minDLo := md' }).symm

/-! ### Compact 12-Cell State Split for `l0c1_psd_fill_cj` -/

def fillStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 104#64) [st.pStackMm, st.pTileAssign, st.pTileTheta] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt] ⋆
    cell64 (stPtr + 176#64) st.pTmpBeta ⋆
    cell64 (stPtr + 192#64) st.cardK ⋆
    array64 (stPtr + 208#64) [st.maxDepth, st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

abbrev fillStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 200#64) st.poolM ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 264#64) st.curPos ⋆ fillStShield stPtr st

theorem l0c1StMem_split_fill (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      fillStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi := by
  unfold BwenL0C1StateMem fillStCells fillStShield Shield; rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk]
  let a4 := [st.pStackMm, st.pTileAssign, st.pTileTheta]
  let a6 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt]
  let a8 := [st.maxDepth, st.nComps, st.nEvents]
  let a10 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ st.cert.err_code :: st.cert.tmp_lo :: st.cert.tmp_hi ::
    (a2 ++ st.pStackAssign :: (a4 ++ st.pTileF64 :: (a6 ++ st.pCjBuf :: st.pTmpBeta ::
    st.flags :: st.cardK :: st.poolM :: (a8 ++ st.stride :: st.poolLen :: st.sp ::
    st.tileCnt :: st.curPos :: a10))))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 32#64 from rfl,
    array64_cons_off stPtr 32#64 40#64 _ _ rfl, array64_cons_off stPtr 40#64 48#64 _ _ rfl,
    array64_cons_off stPtr 48#64 56#64 _ _ rfl, array64_chunk_off stPtr 56#64 96#64 a2 _ rfl,
    array64_cons_off stPtr 96#64 104#64 _ _ rfl, array64_chunk_off stPtr 104#64 128#64 a4 _ rfl,
    array64_cons_off stPtr 128#64 136#64 _ _ rfl, array64_chunk_off stPtr 136#64 168#64 a6 _ rfl,
    array64_cons_off stPtr 168#64 176#64 _ _ rfl, array64_cons_off stPtr 176#64 184#64 _ _ rfl,
    array64_cons_off stPtr 184#64 192#64 _ _ rfl, array64_cons_off stPtr 192#64 200#64 _ _ rfl,
    array64_cons_off stPtr 200#64 208#64 _ _ rfl, array64_chunk_off stPtr 208#64 232#64 a8 _ rfl,
    array64_cons_off stPtr 232#64 240#64 _ _ rfl, array64_cons_off stPtr 240#64 248#64 _ _ rfl,
    array64_cons_off stPtr 248#64 256#64 _ _ rfl, array64_cons_off stPtr 256#64 264#64 _ _ rfl,
    array64_cons_off stPtr 264#64 272#64 _ _ rfl]
  sep_perm!

theorem l0c1StMem_join_fill (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    fillStCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_fill stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

/-! ## 3. Pure DepthPSD Math Bridges: `P_top`, Prune Soundness, Dot Enclosure, & Loop Invariants -/

theorem psd_stack_cons {p stride sp : Nat} {sa : List (BitVec 8)} {sm : List (BitVec 64)}
    (hsp : 0 < sp) :
    decodeL0C1Stack p stride sa sm sp =
      decodeL0C1Node p stride sa sm (sp - 1) :: decodeL0C1Stack p stride sa sm (sp - 1) := by
  cases sp with
  | zero => exact absurd hsp (Nat.not_lt_zero _)
  | succ k => rfl

theorem psd_prune_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {ndTop : L0C1Node P.p} {rest : List (L0C1Node P.p)} {extra : RVec P.p → Prop}
    {poolPHiWs poolBetaWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit tolBit : BitVec 64}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hM1 : 1 ≤ M) (hmuNN : 0 ≤ f64ValRat muB)
    (hInv : L0C1PoolInv P lam0 flags K dmin compId M
      (decodePool P.p poolPHiWs poolBetaWs M) (f64ValRat tolBit) (ndTop :: rest) [] extra)
    (hCb : CachedDualBound P lam0 ndTop fitBit cjWs)
    (hEval : EvalCjTopPost P lam0 flags nComps K M compId ndTop poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hGapLe : f64ValRat (tfWs.getD 1 0#64) ≤ f64ValRat tolBit) :
    L0C1PoolInv P lam0 flags K dmin compId M
      (decodePool P.p poolPHiWs poolBetaWs M) (f64ValRat tolBit) rest [] extra := by
  have hwf : L0C1NodeWf flags compId ndTop := hInv.2.1 ndTop List.mem_cons_self
  have hpoolLen : (decodePool P.p poolPHiWs poolBetaWs M).len = M := by
    simp [decodePool, TopMPool.len]
  refine l0c1_poolInv_multicut_prune hInv hpoolLen hM1 fun β hβ hcons => ?_
  have hwd := l0c1_eval_cj_weak_duality hVal hwf hβ hcons hCb hmuNN hEval
  have hgapGe : (decodePool P.p poolPHiWs poolBetaWs M).pHi (M - 1) - f64ValRat dLoBit ≤
      f64ValRat (tfWs.getD 1 0#64) := by
    have hpHi : (decodePool P.p poolPHiWs poolBetaWs M).pHi (M - 1) =
        f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
      unfold TopMPool.pHi decodePool decodePoolEntry
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (n_sub1_lt hM1), Option.map_some, Option.getD_some]
    rw [hpHi]; exact hEval.2.2.2.1
  grind

theorem unifiedL0ObjSpec_eq_unifiedL0Obj (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) :
    unifiedL0ObjSpec P lam0 β = unifiedL0Obj P lam0 β := by
  unfold unifiedL0ObjSpec unifiedL0Obj
  congr 1; exact finSum_congr fun j => Rat.add_comm _ _

/-- Restrict `P` by pinning box bounds `[0, 0]` on coordinates where `raw j = 1#8` (`FIXED0`),
allowing `l0_depth_psd_mc_cached_dual_bound` to apply directly even when `l0c1_psd_fill_cj` skips
`FIXED0` columns of `psd->cols`. -/
def unifiedProbFix0 (P : UnifiedProb) (raw : Fin P.p → BitVec 8) : UnifiedProb where
  n := P.n; p := P.p; ng := P.ng; hn := P.hn; hp := P.hp; hng := P.hng
  X := P.X; y := P.y; lamPos := P.lamPos; lamNeg := P.lamNeg; rho := P.rho
  lo := fun j => if raw j = 1#8 then some 0 else P.lo j
  hi := fun j => if raw j = 1#8 then some 0 else P.hi j
  hlamPos := P.hlamPos; hlamNeg := P.hlamNeg; hrho := P.hrho
  hbox := fun j => by
    by_cases h1 : raw j = 1#8
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, ↓reduceIte]; exact P.hbox j
  gPtr := P.gPtr; gKind := P.gKind; gWeight := P.gWeight
  hgPtr0 := P.hgPtr0; hgPtrLast := P.hgPtrLast; hgPtrMono := P.hgPtrMono; hgWeight := P.hgWeight

theorem unifiedProbFix0_boxFeas {P : UnifiedProb} {raw : Fin P.p → BitVec 8} {β : RVec P.p}
    (hβ : P.BoxFeas β) (hF0 : ∀ j : Fin P.p, raw j = 1#8 → β j = 0) :
    (unifiedProbFix0 P raw).BoxFeas β := by
  intro j; dsimp only [unifiedProbFix0]
  by_cases h1 : raw j = 1#8
  · simp only [h1, ↓reduceIte, loSat, hiSat, hF0 j h1]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  · simp only [h1, ↓reduceIte]; exact hβ j

theorem unifiedProbFix0_obj_eq (P : UnifiedProb) (raw : Fin P.p → BitVec 8)
    (lam0 β : RVec P.p) :
    unifiedL0ObjSpec (unifiedProbFix0 P raw) lam0 β = unifiedL0Obj P lam0 β :=
  unifiedL0ObjSpec_eq_unifiedL0Obj (unifiedProbFix0 P raw) lam0 β

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d := by
  grind

theorem finSum_prefix_eq_ite {m k : Nat} (hk : k ≤ m) (f : Fin m → Rat) :
    finSum (fun i : Fin k => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
      finSum (fun i : Fin m => if i.val < k then f i else 0) := by
  induction k with
  | zero =>
    change (0 : Rat) = finSum (fun i : Fin m => if i.val < 0 then f i else 0)
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
  | succ j ih =>
    have hjm : j < m := hk
    have hL : finSum (fun i : Fin (j + 1) => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
        finSum (fun i : Fin j => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩) +
        f ⟨j, hjm⟩ := by
      unfold finSum; rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]; rfl
    have hR : finSum (fun i : Fin m => if i.val < j + 1 then f i else 0) =
        finSum (fun i : Fin m => if i.val < j then f i else 0) + f ⟨j, hjm⟩ := by
      rw [← finSum_ite_eq (n := m) ⟨j, hjm⟩ (f ⟨j, hjm⟩), ← finSum_add]
      refine finSum_congr fun i => ?_
      by_cases hlt : i.val < j
      · have hne : i ≠ ⟨j, hjm⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]; grind
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjm⟩ := Fin.ext heq; subst hi; simp; grind
        · have hnot1 : ¬(i.val < j + 1) := by omega
          have hne : i ≠ ⟨j, hjm⟩ := fun h => heq (congrArg Fin.val h)
          simp [hlt, hnot1, hne]; grind
    rw [hL, hR, ih (Nat.le_of_lt hk)]

/-- Prefix `normSq` monotonicity: `‖v[0..k)‖₂² ≤ ‖v[0..m)‖₂²` for `k ≤ m`. -/
theorem normSq_prefix_le {m k : Nat} (hk : k ≤ m) (v : RVec m) :
    normSq (fun i : Fin k => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ≤ normSq v := by
  unfold normSq
  rw [finSum_prefix_eq_ite hk (fun i => ratSq (v i))]
  refine finSum_le fun i => ?_
  by_cases hi : i.val < k
  · simp [hi]
  · simp [hi]; exact ratSq_nonneg (v i)

/-- Truncated prefix dot product of length `a + 1 ≤ m` equals `matVecM Lmat η a` for lower-tri
`Lmat`. -/
theorem lowerTri_dot_prefix_eq_matVecM {m : Nat} {Lmat : Fin m → Fin m → Rat}
    (hTri : IsLowerTri Lmat) (η : RVec m) (a : Fin m) :
    dot (fun k : Fin (a.val + 1) => Lmat a ⟨k.val, Nat.lt_of_lt_of_le k.isLt a.isLt⟩)
        (fun k : Fin (a.val + 1) => η ⟨k.val, Nat.lt_of_lt_of_le k.isLt a.isLt⟩) =
      matVecM Lmat η a := by
  rw [lowerTri_matVecM_trunc hTri η a]
  unfold dot
  rw [finSum_prefix_eq_ite a.isLt (fun k => Lmat a k * η k)]
  exact finSum_congr fun k => by
    by_cases h : k.val ≤ a.val
    · have h' : k.val < a.val + 1 := Nat.lt_succ_of_le h; simp [h, h']
    · have h' : ¬(k.val < a.val + 1) := by omega
      simp [h, h']

/-- End-to-end lifted dual-gradient enclosure `a_lo ≤ (X_S^T y - L η)_a ≤ a_hi` via
`iv_dot_norm_f64` (`len = a + 1 ≤ m`) + `lowerTri_dot_prefix_eq_matVecM` +
`iv64_psd_grad_enclosure`. -/
theorem psd_dot_grad_enc {P : UnifiedProb} {m : Nat} {cols : Fin m → Fin P.p}
    {lWs etaWs : List (BitVec 64)} {a : Fin m} {lenN : Nat}
    {mCoeff mEta lNormHiA sqE2Hi ctHi prodErr errHi leLo leHi xtyLoA xtyHiA aLo aHi : BitVec 64}
    (hlenEq : lenN = a.val + 1)
    (hCs : CsConstsOk m mCoeff mEta)
    (hTri : IsLowerTri (fun i j : Fin m => f64ValRat (lWs.getD (i.val * m + j.val) 0#64)))
    (hlNormNN : 0 ≤ f64ValRat lNormHiA)
    (hlNormBd : normSq (fun k : Fin m => f64ValRat (lWs.getD (a.val * m + k.val) 0#64)) ≤
      ratSq (f64ValRat lNormHiA))
    (hsqNN : 0 ≤ f64ValRat sqE2Hi)
    (hetaNormBd : normSq (fun k : Fin m => f64ValRat (etaWs.getD k.val 0#64)) ≤
      ratSq (f64ValRat sqE2Hi))
    (hctGe : f64ValRat mCoeff * f64ValRat sqE2Hi ≤ f64ValRat ctHi)
    (hProdErr : f64IsFinite prodErr = true →
      f64IsFinite lNormHiA = true ∧ f64IsFinite ctHi = true ∧
      f64ValRat lNormHiA * f64ValRat ctHi ≤ f64ValRat prodErr)
    (hErrHi : f64IsFinite errHi = true →
      f64IsFinite prodErr = true ∧ f64IsFinite mEta = true ∧
      f64ValRat prodErr + f64ValRat mEta ≤ f64ValRat errHi)
    (herrFPos : 1 ≤ lenN → f64IsFinite errHi = true)
    (hDotPos : 1 ≤ lenN →
      ∀ (ca cb nuHi denLo coeffHi etaN : BitVec 64),
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin lenN =>
          f64ValRat (((lWs.drop (a.val * m)).take (a.val + 1)).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin lenN =>
          f64ValRat ((etaWs.take (a.val + 1)).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (lenN : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((lenN : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        f64ValRat leLo ≤
          dot (fun i : Fin lenN =>
              f64ValRat (((lWs.drop (a.val * m)).take (a.val + 1)).getD i.val 0#64))
            (fun i : Fin lenN =>
              f64ValRat ((etaWs.take (a.val + 1)).getD i.val 0#64)) ∧
        dot (fun i : Fin lenN =>
              f64ValRat (((lWs.drop (a.val * m)).take (a.val + 1)).getD i.val 0#64))
            (fun i : Fin lenN =>
              f64ValRat ((etaWs.take (a.val + 1)).getD i.val 0#64)) ≤
          f64ValRat leHi)
    (hxtyLo : f64ValRat xtyLoA ≤ subXty cols P.X P.y a)
    (hxtyHi : subXty cols P.X P.y a ≤ f64ValRat xtyHiA)
    (haLoSpec : f64IsFinite aLo = true →
      f64IsFinite xtyLoA = true ∧ f64IsFinite leHi = true ∧
      f64ValRat aLo ≤ f64ValRat xtyLoA - f64ValRat leHi)
    (haHiSpec : f64IsFinite aHi = true →
      f64IsFinite xtyHiA = true ∧ f64IsFinite leLo = true ∧
      f64ValRat xtyHiA - f64ValRat leLo ≤ f64ValRat aHi)
    (haLoF : f64IsFinite aLo = true) (haHiF : f64IsFinite aHi = true) :
    let Lmat : Fin m → Fin m → Rat := fun i j => f64ValRat (lWs.getD (i.val * m + j.val) 0#64)
    let ηVec : RVec m := fun k => f64ValRat (etaWs.getD k.val 0#64)
    f64ValRat aLo ≤ psdDualGrad P.X P.y cols Lmat ηVec a ∧
    psdDualGrad P.X P.y cols Lmat ηVec a ≤ f64ValRat aHi := by
  subst hlenEq
  have h1 : 1 ≤ a.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have herrF := herrFPos h1
  obtain ⟨hprodF, _, herrLe⟩ := hErrHi herrF
  obtain ⟨_, _, hprodLe⟩ := hProdErr hprodF
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  let Lmat : Fin m → Fin m → Rat := fun i j => f64ValRat (lWs.getD (i.val * m + j.val) 0#64)
  let ηVec : RVec m := fun k => f64ValRat (etaWs.getD k.val 0#64)
  have hLslice : (fun i : Fin (a.val + 1) =>
      f64ValRat (((lWs.drop (a.val * m)).take (a.val + 1)).getD i.val 0#64)) =
      (fun i : Fin (a.val + 1) => Lmat a ⟨i.val, Nat.lt_of_lt_of_le i.isLt a.isLt⟩) :=
    funext fun i => by
      dsimp only [Lmat]; rw [list_getD_take_lt _ _ _ _ i.isLt, list_getD_drop_eq]
  have hEslice : (fun i : Fin (a.val + 1) =>
      f64ValRat ((etaWs.take (a.val + 1)).getD i.val 0#64)) =
      (fun i : Fin (a.val + 1) => ηVec ⟨i.val, Nat.lt_of_lt_of_le i.isLt a.isLt⟩) :=
    funext fun i => by dsimp only [ηVec]; rw [list_getD_take_lt _ _ _ _ i.isLt]
  have hLnorm : normSq (fun i : Fin (a.val + 1) =>
      f64ValRat (((lWs.drop (a.val * m)).take (a.val + 1)).getD i.val 0#64)) ≤
      ratSq (f64ValRat lNormHiA) := by
    rw [hLslice]; exact Rat.le_trans (normSq_prefix_le a.isLt (fun k => Lmat a k)) hlNormBd
  have hEnorm : normSq (fun i : Fin (a.val + 1) =>
      f64ValRat ((etaWs.take (a.val + 1)).getD i.val 0#64)) ≤
      ratSq (f64ValRat sqE2Hi) := by
    rw [hEslice]; exact Rat.le_trans (normSq_prefix_le a.isLt ηVec) hetaNormBd
  have hamLe : ((a.val + 1 : Nat) : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr a.isLt
  have hnuA : ((a.val + 1 : Nat) : Rat) * u64 ≤ f64ValRat nuHi :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hamLe (Rat.le_of_lt u64_pos)) hnu
  have hetaA : (((a.val + 1 : Nat) : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat mEta := by
    have h1' : ((a.val + 1 : Nat) : Rat) * eta64 ≤ (m : Rat) * eta64 :=
      Rat.mul_le_mul_of_nonneg_right hamLe (Rat.le_of_lt eta64_pos)
    have h2' : (((a.val + 1 : Nat) : Rat) * eta64) / f64ValRat denLo ≤
        ((m : Rat) * eta64) / f64ValRat denLo := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right h1' (Rat.le_of_lt (Rat.inv_pos.mpr hdenP))
    exact Rat.le_trans h2' heta
  have herrBound : f64ValRat mCoeff * (f64ValRat lNormHiA * f64ValRat sqE2Hi) + f64ValRat mEta ≤
      f64ValRat errHi := by
    have hmul := Rat.mul_le_mul_of_nonneg_left hctGe hlNormNN
    grind
  have hdot := hDotPos h1 lNormHiA sqE2Hi nuHi denLo mCoeff mEta hlNormNN hsqNN
    hLnorm hEnorm hnuA hden hdenP hcoeff hetaA herrBound
  rw [hLslice, hEslice, lowerTri_dot_prefix_eq_matVecM hTri ηVec a] at hdot
  obtain ⟨_, _, haLoLe⟩ := haLoSpec haLoF
  obtain ⟨_, _, haHiGe⟩ := haHiSpec haHiF
  unfold psdDualGrad
  exact iv64_psd_grad_enclosure hxtyLo hxtyHi hdot.1 hdot.2 haLoLe haHiGe

/-! ## 4. Subset-Scan, Inner `a`-Loop, & Outer `t`-Loop Invariants → `CachedDualBound` -/

/-- Sorted-subset scan invariant for `while (jj < p)` in `l0c1_psd_fill_cj`. -/
def PsdSubScanInv {m p : Nat} (cols : Fin m → Fin p) (raw : Fin p → BitVec 8)
    (jjLim aiLim : Nat) (cjWs : List (BitVec 64)) : Prop :=
  jjLim ≤ p ∧ aiLim ≤ m ∧ cjWs.length = p ∧
  (∀ k < jjLim, cjWs.getD k 0#64 = 0#64) ∧
  (∀ a : Fin m, a.val < aiLim → (cols a).val < jjLim) ∧
  (∀ a : Fin m, aiLim ≤ a.val → jjLim ≤ (cols a).val) ∧
  (∀ j : Fin p, j.val < jjLim → raw j ≠ 1#8 → ∃ a : Fin m, cols a = j)

theorem psdSubScanInv_init {m p : Nat} (cols : Fin m → Fin p) (raw : Fin p → BitVec 8)
    {cjWs : List (BitVec 64)} (hlen : cjWs.length = p) :
    PsdSubScanInv cols raw 0 0 cjWs :=
  ⟨Nat.zero_le p, Nat.zero_le m, hlen,
    fun _ hk => absurd hk (Nat.not_lt_zero _),
    fun _ ha => absurd ha (Nat.not_lt_zero _),
    fun _ _ => Nat.zero_le _,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem psdSubScanInv_step_match {m p jj ai : Nat} {cols : Fin m → Fin p}
    {raw : Fin p → BitVec 8} {cjWs : List (BitVec 64)}
    (hsort : SortedCols cols) (hjj : jj < p) (hai : ai < m)
    (heq : (cols ⟨ai, hai⟩).val = jj)
    (hprev : PsdSubScanInv cols raw jj ai cjWs) :
    PsdSubScanInv cols raw (jj + 1) (ai + 1) (cjWs.set jj 0#64) := by
  rcases hprev with ⟨_, _, hlen, hzero, hlt, hge, hcov⟩
  refine ⟨hjj, hai, List.length_set.trans hlen, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [list_set_getD_eq _ _ _ _ _ (hlen ▸ hjj)]
    by_cases hkj : k = jj
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]; exact hzero k (n_lt_succ_ne hk hkj)
  · intro a ha
    by_cases haa : a.val = ai
    · have haf : a = ⟨ai, hai⟩ := Fin.ext haa; subst haf; rw [heq]; exact Nat.lt_succ_self jj
    · exact Nat.lt_succ_of_lt (hlt a (n_lt_succ_ne ha haa))
  · intro a ha
    have hltA : ai < a.val := ha
    have hsc := hsort ⟨ai, hai⟩ a hltA
    rw [heq] at hsc; exact hsc
  · intro j hj hne
    by_cases hjj' : j.val = jj
    · exact ⟨⟨ai, hai⟩, Fin.ext (heq.trans hjj'.symm)⟩
    · exact hcov j (n_lt_succ_ne hj hjj') hne

theorem psdSubScanInv_step_fixed0 {m p jj ai : Nat} {cols : Fin m → Fin p}
    {raw : Fin p → BitVec 8} {cjWs : List (BitVec 64)}
    (hsort : SortedCols cols) (hjj : jj < p)
    (hnot : ∀ h : ai < m, (cols ⟨ai, h⟩).val ≠ jj)
    (hf0 : raw ⟨jj, hjj⟩ = 1#8)
    (hprev : PsdSubScanInv cols raw jj ai cjWs) :
    PsdSubScanInv cols raw (jj + 1) ai (cjWs.set jj 0#64) := by
  rcases hprev with ⟨_, haiLe, hlen, hzero, hlt, hge, hcov⟩
  refine ⟨hjj, haiLe, List.length_set.trans hlen, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [list_set_getD_eq _ _ _ _ _ (hlen ▸ hjj)]
    by_cases hkj : k = jj
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]; exact hzero k (n_lt_succ_ne hk hkj)
  · intro a ha; exact Nat.lt_succ_of_lt (hlt a ha)
  · intro a ha
    have hgeA := hge a ha
    by_cases haa : a.val = ai
    · have haiLt : ai < m := haa ▸ a.isLt
      have hne : (cols a).val ≠ jj := by
        have haf : a = ⟨ai, haiLt⟩ := Fin.ext haa; subst haf; exact hnot haiLt
      omega
    · have haiLt : ai < m := Nat.lt_of_le_of_lt ha a.isLt
      have hltA : ai < a.val := Nat.lt_of_le_of_ne ha (Ne.symm haa)
      have hgeI := hge ⟨ai, haiLt⟩ (Nat.le_refl ai)
      have hsc := hsort ⟨ai, haiLt⟩ a hltA
      omega
  · intro j hj hne
    by_cases hjj' : j.val = jj
    · have hjf : j = ⟨jj, hjj⟩ := Fin.ext hjj'; subst hjf; exact absurd hf0 hne
    · exact hcov j (n_lt_succ_ne hj hjj') hne

theorem psdSubScanInv_done {m p ai : Nat} {cols : Fin m → Fin p}
    {raw : Fin p → BitVec 8} {cjWs : List (BitVec 64)}
    (h : PsdSubScanInv cols raw p ai cjWs) :
    cjWs.length = p ∧ (∀ k < p, cjWs.getD k 0#64 = 0#64) ∧ SubspaceCoversRaw cols raw :=
  ⟨h.2.2.1, h.2.2.2.1, fun j hj => h.2.2.2.2.2.2 j j.isLt hj⟩

/-- Nat prefix sum matching the C `m_sum` accumulator in `l0c1_psd_fill_cj`. -/
def prefixSumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixSumNat f k + f k

theorem prefixSumNat_eq_finRange_foldl {T : Nat} (ms : Fin T → Nat) :
    prefixSumNat (fun k => if h : k < T then ms ⟨k, h⟩ else 0) T =
      (List.finRange T).foldl (fun acc t => acc + ms t) 0 := by
  have hcongr : ∀ (a b : Nat → Nat) (n : Nat), (∀ i < n, a i = b i) →
      prefixSumNat a n = prefixSumNat b n := by
    intro a b n
    induction n with
    | zero => intro _; rfl
    | succ n' ihn =>
      intro h; unfold prefixSumNat
      rw [ihn (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n' (Nat.lt_succ_self n')]
  have hgo : ∀ k : Nat, (f : Fin k → Nat) →
      prefixSumNat (fun i => if h : i < k then f ⟨i, h⟩ else 0) k =
        (List.finRange k).foldl (fun acc t => acc + f t) 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro f
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
      change prefixSumNat (fun i => if h : i < k' + 1 then f ⟨i, h⟩ else 0) k' +
        (if h : k' < k' + 1 then f ⟨k', h⟩ else 0) = _
      have hc := hcongr
        (fun i => if h : i < k' + 1 then f ⟨i, h⟩ else 0)
        (fun i => if h : i < k' then f ⟨i, Nat.lt_succ_of_lt h⟩ else 0) k'
        (fun i hi => by simp [hi, Nat.lt_succ_of_lt hi])
      rw [hc, ih (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      rfl
  exact hgo T ms

/-- Inner `a < m` loop invariant at cut `t < T` in `l0c1_psd_fill_cj`. -/
def PsdALoopInv (P : UnifiedProb) {m T : Nat} (cols : Fin m → Fin P.p)
    (Lmat : Fin m → Fin m → Rat) (rhoEff : RVec m)
    (raw : Fin P.p → BitVec 8) (ms : Fin T → Nat) (η : Fin T → RVec m)
    (cPrev : Fin T → Fin m → Rat) (cjPrev : List (BitVec 64))
    (t : Nat) (ht : t < T) (aLim : Nat) (cjA : List (BitVec 64)) : Prop :=
  aLim ≤ m ∧ cjA.length = P.p ∧
  (∀ j : Fin P.p, f64IsFinite (cjA.getD j.val 0#64) = true) ∧
  (∀ a : Fin m, aLim ≤ a.val → cjA.getD (cols a).val 0#64 = cjPrev.getD (cols a).val 0#64) ∧
  ∃ cRow : Fin m → Rat,
    (∀ a : Fin m, a.val < aLim → raw (cols a) ≠ 1#8 →
      (∀ z : Rat, loSat (P.lo (cols a)) z → hiSat (P.hi (cols a)) z →
        psdDualGrad P.X P.y cols Lmat (η ⟨t, ht⟩) a * z ≤
          penCoordWithRho (P.lamPos (cols a)) (P.lamNeg (cols a)) (rhoEff a) z + cRow a) ∧
      rangeSum 0 (t + 1)
        (fun s : Fin T => dyadic48Weight (ms s) * (if s.val = t then cRow a else cPrev s a)) ≤
        f64ValRat (cjA.getD (cols a).val 0#64))

theorem psdALoopInv_init (P : UnifiedProb) {m T : Nat} (cols : Fin m → Fin P.p)
    (Lmat : Fin m → Fin m → Rat) (rhoEff : RVec m)
    (raw : Fin P.p → BitVec 8) (ms : Fin T → Nat) (η : Fin T → RVec m)
    (cPrev : Fin T → Fin m → Rat) {cjPrev : List (BitVec 64)}
    (t : Nat) (ht : t < T) (hlen : cjPrev.length = P.p)
    (hfin : ∀ j : Fin P.p, f64IsFinite (cjPrev.getD j.val 0#64) = true) :
    PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev t ht 0 cjPrev :=
  ⟨Nat.zero_le m, hlen, hfin, fun _ _ => rfl, fun _ => 0,
    fun _ ha => absurd ha (Nat.not_lt_zero _)⟩

theorem psdALoopInv_step_skip {P : UnifiedProb} {m T t a : Nat} {ht : t < T}
    {cols : Fin m → Fin P.p} {Lmat : Fin m → Fin m → Rat} {rhoEff : RVec m}
    {raw : Fin P.p → BitVec 8} {ms : Fin T → Nat} {η : Fin T → RVec m}
    {cPrev : Fin T → Fin m → Rat} {cjPrev cjA : List (BitVec 64)}
    (ha : a < m) (hf0 : raw (cols ⟨a, ha⟩) = 1#8)
    (hprev : PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev t ht a cjA) :
    PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev t ht (a + 1) cjA := by
  rcases hprev with ⟨_, hlen, hfin, hkeep, cRow, hrow⟩
  refine ⟨ha, hlen, hfin, fun b hb => hkeep b (Nat.le_of_succ_le hb), cRow, fun b hb hne => ?_⟩
  by_cases hba : b.val = a
  · have hbf : b = ⟨a, ha⟩ := Fin.ext hba; subst hbf; exact absurd hf0 hne
  · exact hrow b (n_lt_succ_ne hb hba) hne

theorem psdALoopInv_step_active {P : UnifiedProb} {m T t a : Nat} {ht : t < T}
    {cols : Fin m → Fin P.p} {Lmat : Fin m → Fin m → Rat} {rhoEff : RVec m}
    {raw : Fin P.p → BitVec 8} {ms : Fin T → Nat} {η : Fin T → RVec m}
    {cPrev : Fin T → Fin m → Rat} {cjPrev cjA : List (BitVec 64)}
    {cjT cjNew : BitVec 64}
    (hsort : SortedCols cols) (ha : a < m)
    (hprev : PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev t ht a cjA)
    (hPrevSum : rangeSum 0 t (fun s : Fin T => dyadic48Weight (ms s) * cPrev s ⟨a, ha⟩) ≤
      f64ValRat (cjPrev.getD (cols ⟨a, ha⟩).val 0#64))
    (hCjT : ∀ z : Rat, loSat (P.lo (cols ⟨a, ha⟩)) z → hiSat (P.hi (cols ⟨a, ha⟩)) z →
      psdDualGrad P.X P.y cols Lmat (η ⟨t, ht⟩) ⟨a, ha⟩ * z ≤
        penCoordWithRho (P.lamPos (cols ⟨a, ha⟩)) (P.lamNeg (cols ⟨a, ha⟩)) (rhoEff ⟨a, ha⟩) z +
          f64ValRat cjT)
    (hcjNewF : f64IsFinite cjNew = true)
    (hcjStep : rangeSum 0 t (fun s : Fin T => dyadic48Weight (ms s) * cPrev s ⟨a, ha⟩) +
      dyadic48Weight (ms ⟨t, ht⟩) * f64ValRat cjT ≤ f64ValRat cjNew) :
    PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev t ht (a + 1)
      (cjA.set (cols ⟨a, ha⟩).val cjNew) := by
  have _ := hPrevSum
  rcases hprev with ⟨_, hlen, hfin, hkeep, cRow, hrow⟩
  let ca := (cols ⟨a, ha⟩).val
  have hcaLt : ca < cjA.length := hlen ▸ (cols ⟨a, ha⟩).isLt
  have hinj := sortedCols_injective hsort
  refine ⟨ha, List.length_set.trans hlen, ?_, ?_,
    fun b => if b.val = a then f64ValRat cjT else cRow b, ?_⟩
  · intro j
    rw [list_set_getD_eq _ _ _ _ _ hcaLt]
    by_cases hj : j.val = ca
    · simp only [hj, ↓reduceIte]; exact hcjNewF
    · simp only [hj, ↓reduceIte]; exact hfin j
  · intro b hb
    have hne : (cols b).val ≠ ca := fun heq =>
      Nat.ne_of_gt hb (congrArg Fin.val (hinj (Fin.ext heq)))
    rw [list_set_getD_eq _ _ _ _ _ hcaLt, ite_eq_right hne]
    exact hkeep b (Nat.le_of_succ_le hb)
  · intro b hb hneF0
    by_cases hba : b.val = a
    · have hbf : b = ⟨a, ha⟩ := Fin.ext hba; subst hbf
      rw [list_set_getD_eq _ _ _ _ _ hcaLt, ite_eq_left rfl]
      refine ⟨by simpa using hCjT, ?_⟩
      rw [rangeSum_step (Nat.zero_le t) ht]
      dsimp only
      simp only [↓reduceIte]
      have hcg : rangeSum 0 t
          (fun s : Fin T =>
            dyadic48Weight (ms s) * (if s.val = t then f64ValRat cjT else cPrev s ⟨a, ha⟩)) =
        rangeSum 0 t (fun s : Fin T => dyadic48Weight (ms s) * cPrev s ⟨a, ha⟩) := by
        unfold rangeSum
        refine finSum_congr fun s => ?_
        by_cases hlt : s.val < t
        · simp [hlt, Nat.ne_of_lt hlt]
        · simp [hlt]
      rw [hcg]; exact hcjStep
    · have hne : (cols b).val ≠ ca := fun heq =>
        hba (congrArg Fin.val (hinj (Fin.ext heq)))
      rw [list_set_getD_eq _ _ _ _ _ hcaLt, ite_eq_right hne]
      have hOld := hrow b (n_lt_succ_ne hb hba) hneF0
      refine ⟨by simpa [hba] using hOld.1, ?_⟩
      have hcongr : rangeSum 0 (t + 1)
          (fun s : Fin T => dyadic48Weight (ms s) *
            (if s.val = t then (if b.val = a then f64ValRat cjT else cRow b) else cPrev s b)) =
        rangeSum 0 (t + 1)
          (fun s : Fin T => dyadic48Weight (ms s) * (if s.val = t then cRow b else cPrev s b)) := by
        unfold rangeSum; exact finSum_congr fun s => by simp [hba]
      rw [hcongr]; exact hOld.2

/-- Outer `t < T` loop invariant for `l0c1_psd_fill_cj` (unified for `has_w = true` and `false`). -/
def PsdTLoopInv (P : UnifiedProb) {m T : Nat} (cols : Fin m → Fin P.p)
    (Lmat : Fin m → Fin m → Rat) (rhoEff : RVec m)
    (raw : Fin P.p → BitVec 8) (hasW : Bool)
    (ms : Fin T → Nat) (η : Fin T → RVec m)
    (tLim mSum : Nat) (barFit : BitVec 64) (cjWs : List (BitVec 64)) : Prop :=
  tLim ≤ T ∧ cjWs.length = P.p ∧
  f64IsFinite barFit = true ∧
  (∀ j : Fin P.p, f64IsFinite (cjWs.getD j.val 0#64) = true) ∧
  (hasW = true →
    mSum ≤ 2 ^ 48 ∧
    prefixSumNat (fun k => if h : k < T then ms ⟨k, h⟩ else 0) tLim = mSum ∧
    (∀ s : Fin T, s.val < tLim → 0 < ms s)) ∧
  (hasW = false → T = 1 ∧ (∀ s : Fin T, ms s = 2 ^ 48)) ∧
  f64ValRat barFit ≤
    rangeSum 0 tLim (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s)) ∧
  ∃ c : Fin T → Fin m → Rat,
    (∀ s : Fin T, s.val < tLim → ∀ a : Fin m, raw (cols a) ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo (cols a)) z → hiSat (P.hi (cols a)) z →
        psdDualGrad P.X P.y cols Lmat (η s) a * z ≤
          penCoordWithRho (P.lamPos (cols a)) (P.lamNeg (cols a)) (rhoEff a) z + c s a) ∧
    (∀ a : Fin m, raw (cols a) ≠ 1#8 →
      rangeSum 0 tLim (fun s : Fin T => dyadic48Weight (ms s) * c s a) ≤
        f64ValRat (cjWs.getD (cols a).val 0#64))

theorem psdTLoopInv_init (P : UnifiedProb) {m T : Nat} (cols : Fin m → Fin P.p)
    (Lmat : Fin m → Fin m → Rat) (rhoEff : RVec m)
    (raw : Fin P.p → BitVec 8) (hasW : Bool)
    (ms : Fin T → Nat) (η : Fin T → RVec m)
    {cjWs : List (BitVec 64)}
    (hlen : cjWs.length = P.p) (hzero : ∀ k < P.p, cjWs.getD k 0#64 = 0#64)
    (hNoW : hasW = false → T = 1 ∧ (∀ s : Fin T, ms s = 2 ^ 48)) :
    PsdTLoopInv P cols Lmat rhoEff raw hasW ms η 0 0 0#64 cjWs := by
  have hzr : ∀ f : Fin T → Rat, rangeSum 0 0 f = 0 := fun f => by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
  refine ⟨Nat.zero_le T, hlen, f64IsFinite_zero,
    fun j => by rw [hzero j.val j.isLt]; exact f64IsFinite_zero,
    fun _ => ⟨Nat.zero_le _, rfl, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩,
    hNoW, by rw [f64ValRat_zero, hzr]; exact Rat.le_refl,
    fun _ _ => 0, fun _ hs => absurd hs (Nat.not_lt_zero _),
    fun a _ => by rw [hzero (cols a).val (cols a).isLt, f64ValRat_zero, hzr]; exact Rat.le_refl⟩

theorem psdTLoopInv_step {P : UnifiedProb} {m T t mSum mSum' : Nat} {ht : t < T}
    {cols : Fin m → Fin P.p} {Lmat : Fin m → Fin m → Rat} {rhoEff : RVec m}
    {raw : Fin P.p → BitVec 8} {hasW : Bool} {ms : Fin T → Nat} {η : Fin T → RVec m}
    {barFit' : BitVec 64} {cjPrev cjNext : List (BitVec 64)} {cPrev : Fin T → Fin m → Rat}
    (hNoW : hasW = false → T = 1 ∧ (∀ s : Fin T, ms s = 2 ^ 48))
    (hWStep : hasW = true →
      mSum' ≤ 2 ^ 48 ∧ mSum' = mSum + ms ⟨t, ht⟩ ∧ 0 < ms ⟨t, ht⟩ ∧
      prefixSumNat (fun k => if h : k < T then ms ⟨k, h⟩ else 0) t = mSum ∧
      (∀ s : Fin T, s.val < t → 0 < ms s))
    (hbar'F : f64IsFinite barFit' = true)
    (hbar'Le : f64ValRat barFit' ≤
      rangeSum 0 (t + 1) (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s)))
    (hcPrev : ∀ s : Fin T, s.val < t → ∀ a : Fin m, raw (cols a) ≠ 1#8 →
      ∀ z : Rat, loSat (P.lo (cols a)) z → hiSat (P.hi (cols a)) z →
        psdDualGrad P.X P.y cols Lmat (η s) a * z ≤
          penCoordWithRho (P.lamPos (cols a)) (P.lamNeg (cols a)) (rhoEff a) z + cPrev s a)
    (hADone : PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev t ht m cjNext) :
    PsdTLoopInv P cols Lmat rhoEff raw hasW ms η (t + 1) mSum' barFit' cjNext := by
  rcases hADone with ⟨_, hlen, hfin, _, cRow, hrow⟩
  refine ⟨ht, hlen, hbar'F, hfin, ?_, hNoW, hbar'Le,
    fun s a => if s.val = t then cRow a else cPrev s a, ?_, ?_⟩
  · intro hwt
    obtain ⟨hle48, hadd, hposT, hpref, hposPrev⟩ := hWStep hwt
    refine ⟨hle48, ?_, fun s hs => ?_⟩
    · unfold prefixSumNat; rw [hpref]; simp [ht, hadd]
    · by_cases hst : s.val = t
      · have hsf : s = ⟨t, ht⟩ := Fin.ext hst; subst hsf; exact hposT
      · exact hposPrev s (n_lt_succ_ne hs hst)
  · intro s hs a hne z hlo hhi
    by_cases hst : s.val = t
    · have hsf : s = ⟨t, ht⟩ := Fin.ext hst; subst hsf
      simp only [↓reduceIte]; exact (hrow a a.isLt hne).1 z hlo hhi
    · simp only [hst, ↓reduceIte]; exact hcPrev s (n_lt_succ_ne hs hst) a hne z hlo hhi
  · intro a hne; exact (hrow a a.isLt hne).2

/-- **End-to-End `CachedDualBound` Assembly (`<= std3`):**
Turns a completed `PsdTLoopInv` (`tLim = T`) plus `SortedCols`, `SubspaceCoversRaw`, and the active
SDD AM-GM split witness `(B_diag, e)` directly into `CachedDualBound P lam0 ndTop barFit cjWs` via
`l0_depth_psd_mc_cached_dual_bound` on `unifiedProbFix0 P ndTop.raw`! -/
theorem psdTLoopInv_to_cachedDualBound {P : UnifiedProb} {lam0 : RVec P.p} {m T : Nat}
    {cols : Fin m → Fin P.p} {Lmat e : Fin m → Fin m → Rat}
    {B_diag rhoEff : RVec m} {ndTop : L0C1Node P.p}
    {hasW : Bool} {ms : Fin T → Nat} {η : Fin T → RVec m}
    {mSum : Nat} {barFit : BitVec 64} {cjWs : List (BitVec 64)}
    (hsort : SortedCols cols)
    (hcov : SubspaceCoversRaw cols ndTop.raw)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT Lmat a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rhoEff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (hrhoNN : ∀ a : Fin m, 0 ≤ rhoEff a)
    (hWEnd : hasW = true → mSum = 2 ^ 48)
    (hInv : PsdTLoopInv P cols Lmat rhoEff ndTop.raw hasW ms η T mSum barFit cjWs) :
    CachedDualBound P lam0 ndTop barFit cjWs := by
  rcases hInv with ⟨_, _, hbarF, hcjFin, hWClause, hNoWClause, hfitSum, c, hcBd, hcSum⟩
  have hmsPos : ∀ t : Fin T, 0 < ms t := by
    cases hasW
    · obtain ⟨_, hms48⟩ := hNoWClause rfl
      intro t; rw [hms48 t]; decide
    · exact fun t => (hWClause rfl).2.2 t t.isLt
  have hmsSum : (List.finRange T).foldl (fun acc t => acc + ms t) 0 = 2 ^ 48 := by
    rw [← prefixSumNat_eq_finRange_foldl]
    cases hasW
    · obtain ⟨rfl, hms48⟩ := hNoWClause rfl
      change 0 + (if h : 0 < 1 then ms ⟨0, h⟩ else 0) = 2 ^ 48
      simp only [Nat.zero_lt_one, ↓reduceDIte, Nat.zero_add, hms48 ⟨0, Nat.zero_lt_one⟩]
    · rw [(hWClause rfl).2.1, hWEnd rfl]
  have hfitFull : f64ValRat barFit ≤ psdMcDualFit P.y (fun t => dyadic48Weight (ms t)) η := by
    unfold psdMcDualFit
    have hEq : rangeSum 0 T (fun t : Fin T => dyadic48Weight (ms t) * psdDualFit P.y (η t)) =
        finSum (fun t : Fin T => dyadic48Weight (ms t) * psdDualFit P.y (η t)) :=
      finSum_congr fun t => by simp [t.isLt]
    rwa [hEq] at hfitSum
  let Ptop := unifiedProbFix0 P ndTop.raw
  let c' : Fin T → RVec m := fun t a => if ndTop.raw (cols a) = 1#8 then 0 else c t a
  let barC : RVec P.p := fun j =>
    if ndTop.raw j = 1#8 then 0 else f64ValRat (cjWs.getD j.val 0#64)
  have hct : ∀ t : Fin T, ∀ a : Fin m, ∀ z : Rat,
      loSat (Ptop.lo (cols a)) z → hiSat (Ptop.hi (cols a)) z →
      psdDualGrad Ptop.X Ptop.y cols Lmat (η t) a * z ≤
        penCoordWithRho (Ptop.lamPos (cols a)) (Ptop.lamNeg (cols a)) (rhoEff a) z + c' t a := by
    intro t a z hlo hhi
    dsimp only [Ptop, unifiedProbFix0, c'] at hlo hhi ⊢
    by_cases h1 : ndTop.raw (cols a) = 1#8
    · simp only [h1, ↓reduceIte, loSat, hiSat] at hlo hhi ⊢
      have hz : z = 0 := by grind
      subst hz
      unfold penCoordWithRho ratPosPart ratNegPart ratSq
      simp only [Rat.le_refl, ↓reduceIte]; grind
    · simp only [h1, ↓reduceIte] at hlo hhi ⊢
      exact hcBd t t.isLt a h1 z hlo hhi
  have hbarC : ∀ a : Fin m,
      finSum (fun t : Fin T => dyadic48Weight (ms t) * c' t a) ≤ barC (cols a) := by
    intro a; dsimp only [c', barC]
    by_cases h1 : ndTop.raw (cols a) = 1#8
    · simp only [h1, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
      exact Rat.le_refl
    · simp only [h1, ↓reduceIte]
      have hEq : rangeSum 0 T (fun t : Fin T => dyadic48Weight (ms t) * c t a) =
          finSum (fun t : Fin T => dyadic48Weight (ms t) * c t a) :=
        finSum_congr fun t => by simp [t.isLt]
      rw [← hEq]; exact hcSum a h1
  have hMain := l0_depth_psd_mc_cached_dual_bound Ptop lam0 hsort hcov (fun _ h => h)
    Lmat e B_diag rhoEff he heSym hrhoEff ms hmsPos hmsSum η c' barC hfitFull hct hbarC
  have _ := hrhoNN
  refine ⟨hbarF, fun j _ => hcjFin j, fun β hβ hF0 => ?_⟩
  have h1 := hMain β (unifiedProbFix0_boxFeas hβ hF0) hF0
  rw [unifiedProbFix0_obj_eq] at h1
  change f64ValRat barFit -
      finSum (fun j : Fin P.p => if β j ≠ 0 then barC j - lam0 j else 0) ≤
    unifiedL0Obj P lam0 β at h1
  have hsumEq : finSum (fun j : Fin P.p => if β j ≠ 0 then barC j - lam0 j else 0) =
      finSum (fun j : Fin P.p =>
        if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j else 0) :=
    finSum_congr fun j => by
      by_cases hz : β j = 0
      · simp [hz]
      · have hne1 : ndTop.raw j ≠ 1#8 := fun h => hz (hF0 j h)
        dsimp only [barC]; simp [hz, hne1]
  rwa [hsumEq] at h1

/-! ## 5. `l0c1_psd_fill_cj` Sub-Expressions & Inner `a`-Loop / Post-`eta` Sub-Proofs -/

c0_subexpr! psdFillScanSub from l0c1_psd_fill_cj_body at [to_loop 1]
c0_subexpr! psdFillAfterScanSub from psdFillScanSub at [body 0, to_jnz 1, jnzF]
c0_subexpr! psdFillTLoopSub from psdFillAfterScanSub at [to_loop 1]
c0_subexpr! psdFillEtaCopySub from psdFillTLoopSub at [body 0, to_jnz 1, jnzT, to_loop 1]
c0_subexpr! psdFillAfterEtaSub from psdFillEtaCopySub at [body 0, to_jnz 1, jnzF]
c0_subexpr! psdFillALoopSub from psdFillAfterEtaSub at [to_loop 1]

/-- Shared lifted coordinate-conjugate contract (`l0c1_coord_conj_hi_rho`). -/
def psdCoordConjRhoSpec : Spec [i64, i64, f64, f64, f64] [f64] :=
  fun (probPtr, j, rhoEff, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (R : Mem 64 → Prop)
      (hj : j.toNat < P.p),
      (L0C1ProbMem probPtr ps pb ⋆ R) m ∧ ValidatedL0C1Prob ps pb P ∧
      ∀ res : BitVec 64,
        (f64IsFinite res = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          f64IsFinite rhoEff = true ∧ 0 ≤ f64ValRat rhoEff ∧
          ∀ (rhoTrue v z : Rat), f64ValRat rhoEff ≤ rhoTrue →
            f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            v * z ≤ penCoordWithRho (P.lamPos ⟨j.toNat, hj⟩) (P.lamNeg ⟨j.toNat, hj⟩)
              rhoTrue z + f64ValRat res) →
        Q (res, ()) m

/-- Active PSD row invariants shared across `psd_fill_aloop_wp` and `psd_fill_after_eta_wp`. -/
def PsdRowProps (P : UnifiedProb) {m : Nat} (cols : Fin m → Fin P.p)
    (lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs : List (BitVec 64)) : Prop :=
  ∀ a : Fin m,
    f64IsFinite (lNormHiWs.getD a.val 0#64) = true ∧
    0 ≤ f64ValRat (lNormHiWs.getD a.val 0#64) ∧
    normSq (fun k : Fin m => f64ValRat (lWs.getD (a.val * m + k.val) 0#64)) ≤
      ratSq (f64ValRat (lNormHiWs.getD a.val 0#64)) ∧
    f64IsFinite (xtyLoWs.getD a.val 0#64) = true ∧
    f64IsFinite (xtyHiWs.getD a.val 0#64) = true ∧
    f64ValRat (xtyLoWs.getD a.val 0#64) ≤ subXty cols P.X P.y a ∧
    subXty cols P.X P.y a ≤ f64ValRat (xtyHiWs.getD a.val 0#64) ∧
    f64IsFinite (rhoEffWs.getD a.val 0#64) = true ∧
    0 ≤ f64ValRat (rhoEffWs.getD a.val 0#64)

/-- Common 16-atom inner-loop frame shared by `psdALoopMem`, `Rdot`, `Rconj`, and `Rnorm`. -/
abbrev psdALoopCore (stPtr psdPtr topPtr errC pCjBuf
    pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf : BitVec 64)
    (colsWs : List (BitVec 32))
    (lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cj : List (BitVec 64))
    (topRow : List (BitVec 8)) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 168#64) pCjBuf ⋆
  array (t := i8) topPtr topRow ⋆ array64 pCjBuf cj ⋆
  cell64 psdPtr pCols ⋆ cell64 (psdPtr + 8#64) pL ⋆
  cell64 (psdPtr + 16#64) pLNormHi ⋆ cell64 (psdPtr + 24#64) pRhoEff ⋆
  cell64 (psdPtr + 40#64) pXtyLo ⋆ cell64 (psdPtr + 48#64) pXtyHi ⋆
  cell64 (psdPtr + 56#64) pEtaBuf ⋆
  array (t := i32) pCols colsWs ⋆ array64 pL lWs ⋆
  array64 pLNormHi lNormHiWs ⋆ array64 pRhoEff rhoEffWs ⋆
  array64 pXtyLo xtyLoWs ⋆ array64 pXtyHi xtyHiWs

/-- Minimal 21-atom separation-logic view for the inner `a < m` loop of `l0c1_psd_fill_cj`. -/
abbrev psdALoopMem (probPtr stPtr psdPtr topPtr errC tlo thi pCjBuf
    pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (colsWs : List (BitVec 32))
    (lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cj eta : List (BitVec 64))
    (topRow : List (BitVec 8)) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem probPtr ps pb) ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  psdALoopCore stPtr psdPtr topPtr errC pCjBuf pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf
    colsWs lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cj topRow ⋆
  array64 pEtaBuf eta ⋆ Rrest

/-- Inner `while (a < m)` loop of `l0c1_psd_fill_cj`. -/
theorem psd_fill_aloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConjRho : Γ.Has "l0c1_coord_conj_hi_rho" psdCoordConjRhoSpec)
    {probPtr stPtr psdPtr topPtr err0 tlo0 thi0 pCjBuf pCols pL pLNormHi pRhoEff pXtyLo pXtyHi
     pEtaBuf mBV mCoeff mEta wt sqE2Hi ctHi barFit' mSum' tIter : BitVec 64}
    {hasW : Bool} {mCap T : Nat} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {cols : Fin mBV.toNat → Fin P.p} {ms : Fin T → Nat} {η : Fin T → RVec mBV.toNat}
    {cPrev : Fin T → Fin mBV.toNat → Rat} {colsWs : List (BitVec 32)}
    {lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cjPrev etaT : List (BitVec 64)}
    {topRow : List (BitVec 8)} {raw : Fin P.p → BitVec 8} {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    {Jt : Cont [f64, i64, i64]}
    (hVal : ValidatedL0C1Prob ps pb P) (hcolsL : colsWs.length = mCap)
    (hlL : lWs.length = mCap * mCap) (hlnL : lNormHiWs.length = mCap)
    (hreL : rhoEffWs.length = mCap) (hxlL : xtyLoWs.length = mCap)
    (hxhL : xtyHiWs.length = mCap) (hetaL : etaT.length = mCap) (hmCap512 : mCap ≤ 512)
    (hmLeCap : mBV.toNat ≤ mCap)
    (hColVal : ∀ a : Fin mBV.toNat, (cols a).val = (colsWs.getD a.val 0#32).toNat)
    (hSort : SortedCols cols)
    (hTri : IsLowerTri (fun i j : Fin mBV.toNat =>
      f64ValRat (lWs.getD (i.val * mBV.toNat + j.val) 0#64)))
    (hPsdRows : PsdRowProps P cols lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs)
    (hCs : CsConstsOk mBV.toNat mCoeff mEta) (htLt : tIter.toNat < T) (hT16 : T ≤ l0c1TileB)
    (hNoW : hasW = false → T = 1 ∧ (∀ s : Fin T, ms s = 2 ^ 48))
    (hwtVal : f64ValRat wt = dyadic48Weight (ms ⟨tIter.toNat, htLt⟩)) (hwtNN : 0 ≤ f64ValRat wt)
    (hsqNN : 0 ≤ f64ValRat sqE2Hi) (hctGe : f64ValRat mCoeff * f64ValRat sqE2Hi ≤ f64ValRat ctHi)
    (hetaMatch : ∀ k : Fin mBV.toNat, f64ValRat (etaT.getD k.val 0#64) = η ⟨tIter.toNat, htLt⟩ k)
    (hetaNorm : normSq (fun k : Fin mBV.toNat => f64ValRat (etaT.getD k.val 0#64)) ≤
      ratSq (f64ValRat sqE2Hi))
    (htopL : topRow.length = bwenAlign8 P.p)
    (hTopRaw : ∀ k : Fin P.p, topRow.getD k.val 0#8 = raw k)
    (hcjPrevL : cjPrev.length = P.p)
    (hcjPrevFin : ∀ j : Fin P.p, f64IsFinite (cjPrev.getD j.val 0#64) = true)
    (hPrevSum : ∀ a : Fin mBV.toNat, raw (cols a) ≠ 1#8 →
      rangeSum 0 tIter.toNat (fun s : Fin T => dyadic48Weight (ms s) * cPrev s a) ≤
        f64ValRat (cjPrev.getD (cols a).val 0#64))
    (hm0 : psdALoopMem probPtr stPtr psdPtr topPtr err0 tlo0 thi0 pCjBuf
      pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
      xtyLoWs xtyHiWs cjPrev etaT topRow Rrest m0)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cj' : List (BitVec 64)) (m' : Mem 64),
      cj'.length = P.p →
      psdALoopMem probPtr stPtr psdPtr topPtr errC tlo thi pCjBuf
        pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
        xtyLoWs xtyHiWs cj' etaT topRow Rrest m' →
      Q (false, ()) m')
    (hDone : ∀ (tlo' thi' : BitVec 64) (cj' : List (BitVec 64)) (m' : Mem 64),
      psdALoopMem probPtr stPtr psdPtr topPtr err0 tlo' thi' pCjBuf
        pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
        xtyLoWs xtyHiWs cj' etaT topRow Rrest m' →
      PsdALoopInv P cols
        (fun i j : Fin mBV.toNat => f64ValRat (lWs.getD (i.val * mBV.toNat + j.val) 0#64))
        (fun a : Fin mBV.toNat => f64ValRat (rhoEffWs.getD a.val 0#64))
        raw ms η cPrev cjPrev tIter.toNat htLt mBV.toNat cj' →
      Jt (barFit', mSum', tIter + 1#64, ()) m') :
    wp Γ Q X (psdFillALoopSub probPtr stPtr psdPtr mBV hasW topPtr mEta (Jt, ())
      tIter mSum' wt ctHi barFit') m0 := by
  have _ := hT16; have _ := hwtNN
  unfold psdFillALoopSub
  let m := mBV.toNat
  let Lmat : Fin m → Fin m → Rat := fun i j => f64ValRat (lWs.getD (i.val * m + j.val) 0#64)
  let rhoEff : RVec m := fun a => f64ValRat (rhoEffWs.getD a.val 0#64)
  have hm512 : m ≤ 512 := Nat.le_trans hmLeCap hmCap512
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  refine wp_loop_inv (ts := [i64])
    (fun (aBV, ()) mA =>
      ∃ (tloA thiA : BitVec 64) (cjA : List (BitVec 64)),
        psdALoopMem probPtr stPtr psdPtr topPtr err0 tloA thiA pCjBuf
          pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
          xtyLoWs xtyHiWs cjA etaT topRow Rrest mA ∧
        PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev tIter.toNat htLt aBV.toNat cjA)
    (fun (aBV, ()) _ => m - aBV.toNat)
    (fun Ja hJa => by
      sym => fsteps; tactic =>
        exact ⟨tlo0, thi0, cjPrev, hm0,
          psdALoopInv_init P cols Lmat rhoEff raw ms η cPrev tIter.toNat htLt hcjPrevL hcjPrevFin⟩)
    (fun Ja (aBV, ()) mA ⟨tloA, thiA, cjA, hmA, hAInv⟩ ihA => ?_)
  by_cases haDone : m ≤ aBV.toNat
  · have haEq : aBV.toNat = m := Nat.le_antisymm hAInv.1 haDone
    sym => fsteps_nogrp; tactic =>
      exact hDone tloA thiA cjA mA hmA (by rw [haEq] at hAInv; exact hAInv)
  · have haLt : aBV.toNat < m := Nat.lt_of_not_ge haDone
    have haLtCap : aBV.toNat < mCap := Nat.lt_of_lt_of_le haLt hmLeCap
    have ha1 := bv64_add1_toNat aBV (by omega)
    have ha1' : (aBV + 1#64).toNat = aBV.toNat + 1 := ha1
    let aF : Fin m := ⟨aBV.toNat, haLt⟩
    have hcaEq32 : (colsWs[aBV.toNat]'(hcolsL ▸ haLtCap)).toNat = (cols aF).val := by
      rw [getElem_eq_getD colsWs 0#32 (hcolsL ▸ haLtCap) rfl, ← hColVal aF]
    let caBV : BitVec 64 := BitVec.setWidth 64 (colsWs[aBV.toNat]'(hcolsL ▸ haLtCap))
    have hcaNat : caBV.toNat = (cols aF).val := by
      dsimp only [caBV]; rw [FC.bv32_setWidth64_toNat, hcaEq32]
    have hcaLtP : caBV.toNat < P.p := hcaNat ▸ (cols aF).isLt
    have hcaLtTop : caBV.toNat < topRow.length := htopL ▸ Nat.lt_of_lt_of_le hcaLtP hStrGeP
    have hcjAL : cjA.length = P.p := hAInv.2.1
    sym =>
      fsteps_nogrp
      fstep
      ftactic =>
        have hJnext : ∀ (tlo' thi' : BitVec 64) (cj' : List (BitVec 64)) (m' : Mem 64),
            psdALoopMem probPtr stPtr psdPtr topPtr err0 tlo' thi' pCjBuf
              pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
              xtyLoWs xtyHiWs cj' etaT topRow Rrest m' →
            PsdALoopInv P cols Lmat rhoEff raw ms η cPrev cjPrev tIter.toNat htLt
              (aBV.toNat + 1) cj' →
            J () m' := by
          intro tlo' thi' cj' m' hm' hInv'
          apply hJ () m'
          sym =>
            fsteps_nogrp
            · tactic => rw [ha1]; exact n_sub_succ_lt haLt
            · tactic => exact ⟨tlo', thi', cj', hm', by rw [ha1]; exact hInv'⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · fcall hMulHi; rename_i prodErr hProdErr
            fcall hAddHi; rename_i errHi hErrHi
            fsteps_nogrp
            ftactic =>
              have hneF0 : raw (cols aF) ≠ 1#8 := by
                rw [← hTopRaw (cols aF), ← hcaNat, ← getElem_eq_getD topRow 0#8 hcaLtTop rfl]
                exact bv8_ne_of_setWidth32_ne (by assumption)
              have hLfit : aBV.toNat * m + (aBV.toNat + 1) ≤ lWs.length := by
                rw [hlL]
                have h1 : aBV.toNat * m + (aBV.toNat + 1) ≤ m * m := by
                  have := Nat.mul_le_mul_right m (show aBV.toNat + 1 ≤ m from haLt)
                  rw [Nat.succ_mul] at this; omega
                exact Nat.le_trans h1 (Nat.mul_le_mul hmLeCap hmLeCap)
              have hEfit : aBV.toNat + 1 ≤ etaT.length := hetaL ▸ haLtCap
              have hLptr : pL + aBV * mBV * 8#64 = pL + BitVec.ofNat 64 (8 * (aBV.toNat * m)) :=
                psd_ptr_mul_eq rfl rfl
                  (by have := Nat.mul_le_mul (show aBV.toNat ≤ 512 by omega) hm512; omega)
              let lSlice := (lWs.drop (aBV.toNat * m)).take (aBV.toNat + 1)
              let eSlice := etaT.take (aBV.toNat + 1)
              let Rdot : Mem 64 → Prop :=
                Shield (L0C1ProbMem probPtr ps pb) ⋆
                psdALoopCore stPtr psdPtr topPtr err0 pCjBuf pCols pL pLNormHi pRhoEff pXtyLo pXtyHi
                  pEtaBuf colsWs lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cjA topRow ⋆
                array64 pEtaBuf etaT ⋆ Rrest
              refine head_wp_call
                (vs := (pL + aBV * mBV * 8#64, pEtaBuf, aBV + 1#64, errHi,
                  stPtr + 40#64, stPtr + 48#64, ())) rfl
                (hDotNorm _ mA _ X
                  ⟨lSlice, eSlice, tloA, thiA, Rdot, by dsimp only [Rdot, psdALoopMem]; fperm hmA,
                    fun mR hmR => ⟨by
                      dsimp only [Rdot, psdALoopCore] at hmR; rw [hLptr]
                      exact array64_slice_ro (base := pL) (ws := lWs)
                        (off := aBV.toNat * m) (len := aBV.toNat + 1) (by fperm hmR) hLfit,
                      by
                      dsimp only [Rdot, psdALoopCore] at hmR
                      rw [array64_split_at pEtaBuf etaT (aBV.toNat + 1) hEfit] at hmR
                      exact ⟨_, fperm% hmR⟩⟩,
                    by dsimp only [lSlice]; rw [List.length_take, List.length_drop, ha1']
                       exact Nat.min_eq_left (Nat.le_sub_of_add_le' hLfit),
                    by dsimp only [eSlice]; rw [List.length_take, ha1']
                       exact Nat.min_eq_left hEfit,
                    by dsimp only; rw [ha1']; omega,
                    fun okD leLo leHi mD hmD hokD => ?_⟩)
              have hmD' : psdALoopMem probPtr stPtr psdPtr topPtr err0 leLo leHi pCjBuf
                  pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs
                  rhoEffWs xtyLoWs xtyHiWs cjA etaT topRow Rrest mD := by
                dsimp only [psdALoopMem, Rdot] at hmD ⊢; fperm hmD
              clear hmD
              cases okD
              · sym => fsteps_nogrp; tactic => exact hErrRet 5#64 leLo leHi cjA _ hcjAL (by fperm)
              obtain ⟨_, _, _, _, hDotPos, hErrFPos⟩ := hokD rfl
              sym =>
                fsteps_nogrp
                fcall hSubLo; rename_i aLo hALo
                fsteps_nogrp
                fcall hSubHi; rename_i aHi hAHi
                fsteps_nogrp
                ftactic =>
                  let Rconj : Mem 64 → Prop :=
                    cell64 (stPtr + 40#64) leLo ⋆ cell64 (stPtr + 48#64) leHi ⋆
                    psdALoopCore stPtr psdPtr topPtr err0 pCjBuf pCols pL pLNormHi pRhoEff pXtyLo
                      pXtyHi pEtaBuf colsWs lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cjA topRow ⋆
                    array64 pEtaBuf etaT ⋆ Rrest
                  refine head_wp_call
                    (vs := (probPtr, caBV, rhoEffWs[aBV.toNat]'(hreL ▸ haLtCap), aLo, aHi, ())) rfl
                    (hConjRho _ mD _ X
                      ⟨ps, pb, P, Rconj, hcaLtP,
                        by
                          dsimp only [Rconj, psdALoopMem] at hmD' ⊢; unfold Shield at hmD'
                          fperm hmD',
                        hVal, fun cjT hCjT => ?_⟩)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcjTF : f64IsFinite cjT = true :=
                          (f64IsFinite_iff_expMask cjT).mpr (by assumption)
                        obtain ⟨haLoF, haHiF, _, _, hCjTBd⟩ := hCjT hcjTF
                        have hRowA := hPsdRows aF
                        have hlnEq := getElem_eq_getD lNormHiWs 0#64 (hlnL ▸ haLtCap) rfl
                        have hxlEq := getElem_eq_getD xtyLoWs 0#64 (hxlL ▸ haLtCap) rfl
                        have hxhEq := getElem_eq_getD xtyHiWs 0#64 (hxhL ▸ haLtCap) rfl
                        have hreEq := getElem_eq_getD rhoEffWs 0#64 (hreL ▸ haLtCap) rfl
                        rw [hlnEq] at hProdErr; rw [hxlEq] at hALo; rw [hxhEq] at hAHi
                        have hGrad := psd_dot_grad_enc (P := P) (cols := cols) (a := aF)
                          ha1 hCs hTri hRowA.2.1 hRowA.2.2.1 hsqNN hetaNorm hctGe
                          hProdErr hErrHi hErrFPos hDotPos hRowA.2.2.2.2.2.1 hRowA.2.2.2.2.2.2.1
                          hALo hAHi haLoF haHiF
                        have hEtaVecEq : (fun k : Fin m => f64ValRat (etaT.getD k.val 0#64)) =
                            η ⟨tIter.toNat, htLt⟩ := funext hetaMatch
                        rw [hEtaVecEq] at hGrad
                        have hCaFinEq : (⟨caBV.toNat, hcaLtP⟩ : Fin P.p) = cols aF :=
                          Fin.ext hcaNat
                        have hCjTFinal : ∀ z : Rat, loSat (P.lo (cols aF)) z →
                            hiSat (P.hi (cols aF)) z →
                            psdDualGrad P.X P.y cols Lmat (η ⟨tIter.toNat, htLt⟩) aF * z ≤
                              penCoordWithRho (P.lamPos (cols aF)) (P.lamNeg (cols aF))
                                (rhoEff aF) z + f64ValRat cjT := by
                          intro z hloS hhiS
                          have h1 := hCjTBd (rhoEff aF)
                            (psdDualGrad P.X P.y cols Lmat (η ⟨tIter.toNat, htLt⟩) aF) z
                            (by rw [hreEq]; exact Rat.le_refl) hGrad.1 hGrad.2
                            (hCaFinEq.symm ▸ hloS) (hCaFinEq.symm ▸ hhiS)
                          rw [hCaFinEq] at h1; exact h1
                        have hPrevA := hPrevSum aF hneF0
                        have hKeepA :
                            cjA.getD (cols aF).val 0#64 = cjPrev.getD (cols aF).val 0#64 :=
                          hAInv.2.2.2.1 aF (Nat.le_refl _)
                        refine wp_join_group_eb (ts := [f64])
                          (fun (cjNew, ()) mJ =>
                            mJ = mD ∧
                            (f64IsFinite cjNew = true →
                              rangeSum 0 tIter.toNat
                                (fun s : Fin T => dyadic48Weight (ms s) * cPrev s aF) +
                                dyadic48Weight (ms ⟨tIter.toNat, htLt⟩) * f64ValRat cjT ≤
                                f64ValRat cjNew))
                          (fun Jw hJw => ?_)
                          (fun _ (cjNew, ()) mJ ⟨hmJEq, hCjNewBd⟩ => ?_)
                        · cases hasW
                          · sym => fsteps_nogrp; tactic =>
                              obtain ⟨hT1, hms48⟩ := hNoW rfl
                              have ht0 : tIter.toNat = 0 := by omega
                              refine ⟨rfl, fun _ => ?_⟩
                              rw [hms48 ⟨tIter.toNat, htLt⟩, dyadic48Weight_one, ht0]
                              have hzr : rangeSum 0 0
                                  (fun s : Fin T => dyadic48Weight (ms s) * cPrev s aF) = 0 := by
                                unfold rangeSum
                                rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp),
                                  finSum_zero]
                              rw [hzr, Rat.zero_add, Rat.one_mul]; exact Rat.le_refl
                          · sym =>
                              fsteps_nogrp
                              fcall hMulHi; rename_i prodCj hProdCj
                              fcall hAddHi; rename_i sumCj hSumCj
                              fsteps_nogrp
                              tactic =>
                                refine ⟨rfl, fun hsumF => ?_⟩
                                obtain ⟨_, hprodF, haddLe⟩ := hSumCj hsumF
                                obtain ⟨_, _, hmulLe⟩ := hProdCj hprodF
                                have hcjEq : cjA[(colsWs[aBV.toNat]'(hcolsL ▸ haLtCap)).toNat]'(
                                    hcjAL ▸ hcaEq32 ▸ (cols aF).isLt) =
                                    cjA.getD (cols aF).val 0#64 :=
                                  getElem_eq_getD cjA 0#64 _ hcaEq32
                                rw [hcjEq, hKeepA] at haddLe; rw [hwtVal] at hmulLe
                                exact Rat.le_trans (rat_add_le_add hPrevA hmulLe) haddLe
                        · subst hmJEq
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hidx :
                                    (colsWs[aBV.toNat]'(hcolsL ▸ haLtCap)).toNat < cjA.length :=
                                  hcjAL ▸ hcaEq32 ▸ (cols aF).isLt
                                have hNewF : f64IsFinite cjNew = true := by
                                  have hget : (cjA.set (colsWs[aBV.toNat]'(hcolsL ▸ haLtCap)).toNat
                                      cjNew)[(colsWs[aBV.toNat]'(hcolsL ▸ haLtCap)).toNat]'(
                                      List.length_set.symm ▸ hidx) = cjNew :=
                                    List.getElem_set_self (List.length_set.symm ▸ hidx)
                                  rw [← hget]
                                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                                refine hJnext leLo leHi (cjA.set (cols aF).val cjNew) _
                                  (by rw [← hcaEq32]; subst_vars; fperm!) ?_
                                exact psdALoopInv_step_active hSort haLt hAInv hPrevA hCjTFinal
                                  hNewF (hCjNewBd hNewF)
                            · tactic =>
                                exact hErrRet 5#64 leLo leHi
                                  (cjA.set (colsWs[aBV.toNat]'(hcolsL ▸ haLtCap)).toNat cjNew) _
                                  (List.length_set.trans hcjAL) (by subst_vars; fperm!)
                    · tactic => exact hErrRet 4#64 leLo leHi cjA _ hcjAL (by fperm)
          · tactic =>
              have hf0 : raw (cols aF) = 1#8 := by
                rw [← hTopRaw (cols aF), ← hcaNat, ← getElem_eq_getD topRow 0#8 hcaLtTop rfl]
                exact bv8_eq_of_setWidth32_eq (b := 1#8) (by assumption)
              exact hJnext tloA thiA cjA mA hmA (psdALoopInv_step_skip haLt hf0 hAInv)

/-- Post-`eta_buf`-copy cut body of `l0c1_psd_fill_cj`. -/
theorem psd_fill_after_eta_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConjRho : Γ.Has "l0c1_coord_conj_hi_rho" psdCoordConjRhoSpec)
    {probPtr stPtr psdPtr topPtr err0 tlo0 thi0 pCjBuf pCols pL pLNormHi pRhoEff pXtyLo pXtyHi
     pEtaBuf mBV y2Lo mCoeff mEta barFit mSum' tIter wt : BitVec 64}
    {hasW : Bool} {mCap T : Nat} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {cols : Fin mBV.toNat → Fin P.p} {ms : Fin T → Nat} {η : Fin T → RVec mBV.toNat}
    {cPrev : Fin T → Fin mBV.toNat → Rat} {colsWs : List (BitVec 32)}
    {lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cjPrev etaT : List (BitVec 64)}
    {topRow : List (BitVec 8)} {raw : Fin P.p → BitVec 8} {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    {Jt : Cont [f64, i64, i64]}
    (hVal : ValidatedL0C1Prob ps pb P) (hcolsL : colsWs.length = mCap)
    (hlL : lWs.length = mCap * mCap) (hlnL : lNormHiWs.length = mCap)
    (hreL : rhoEffWs.length = mCap) (hxlL : xtyLoWs.length = mCap)
    (hxhL : xtyHiWs.length = mCap) (hetaL : etaT.length = mCap) (hmCap512 : mCap ≤ 512)
    (hmLeCap : mBV.toNat ≤ mCap) (hy2Le : f64ValRat y2Lo ≤ normSq P.y)
    (hColVal : ∀ a : Fin mBV.toNat, (cols a).val = (colsWs.getD a.val 0#32).toNat)
    (hSort : SortedCols cols)
    (hTri : IsLowerTri (fun i j : Fin mBV.toNat =>
      f64ValRat (lWs.getD (i.val * mBV.toNat + j.val) 0#64)))
    (hPsdRows : PsdRowProps P cols lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs)
    (hCs : CsConstsOk mBV.toNat mCoeff mEta) (htLt : tIter.toNat < T) (hT16 : T ≤ l0c1TileB)
    (hNoW : hasW = false → T = 1 ∧ (∀ s : Fin T, ms s = 2 ^ 48))
    (hwtVal : f64ValRat wt = dyadic48Weight (ms ⟨tIter.toNat, htLt⟩)) (hwtNN : 0 ≤ f64ValRat wt)
    (hbarLe : f64ValRat barFit ≤
      rangeSum 0 tIter.toNat (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s)))
    (hetaMatch : ∀ k : Fin mBV.toNat, f64ValRat (etaT.getD k.val 0#64) = η ⟨tIter.toNat, htLt⟩ k)
    (htopL : topRow.length = bwenAlign8 P.p)
    (hTopRaw : ∀ k : Fin P.p, topRow.getD k.val 0#8 = raw k)
    (hcjPrevL : cjPrev.length = P.p)
    (hcjPrevFin : ∀ j : Fin P.p, f64IsFinite (cjPrev.getD j.val 0#64) = true)
    (hPrevSum : ∀ a : Fin mBV.toNat, raw (cols a) ≠ 1#8 →
      rangeSum 0 tIter.toNat (fun s : Fin T => dyadic48Weight (ms s) * cPrev s a) ≤
        f64ValRat (cjPrev.getD (cols a).val 0#64))
    (hm0 : (psdALoopMem probPtr stPtr psdPtr topPtr err0 tlo0 thi0 pCjBuf
      pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
      xtyLoWs xtyHiWs cjPrev etaT topRow (cell64 (psdPtr + 104#64) y2Lo ⋆ Rrest)) m0)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cj' : List (BitVec 64)) (m' : Mem 64),
      cj'.length = P.p →
      (psdALoopMem probPtr stPtr psdPtr topPtr errC tlo thi pCjBuf
        pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
        xtyLoWs xtyHiWs cj' etaT topRow (cell64 (psdPtr + 104#64) y2Lo ⋆ Rrest)) m' →
      Q (false, ()) m')
    (hDone : ∀ (tlo' thi' barFit' : BitVec 64) (cj' : List (BitVec 64)) (m' : Mem 64),
      (psdALoopMem probPtr stPtr psdPtr topPtr err0 tlo' thi' pCjBuf
        pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
        xtyLoWs xtyHiWs cj' etaT topRow (cell64 (psdPtr + 104#64) y2Lo ⋆ Rrest)) m' →
      f64IsFinite barFit' = true →
      f64ValRat barFit' ≤
        rangeSum 0 (tIter.toNat + 1)
          (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s)) →
      PsdALoopInv P cols
        (fun i j : Fin mBV.toNat => f64ValRat (lWs.getD (i.val * mBV.toNat + j.val) 0#64))
        (fun a : Fin mBV.toNat => f64ValRat (rhoEffWs.getD a.val 0#64))
        raw ms η cPrev cjPrev tIter.toNat htLt mBV.toNat cj' →
      Jt (barFit', mSum', tIter + 1#64, ()) m') :
    wp Γ Q X (psdFillAfterEtaSub probPtr stPtr psdPtr mBV hasW topPtr mCoeff mEta (Jt, ())
      barFit tIter mSum' wt) m0 := by
  unfold psdFillAfterEtaSub
  let m := mBV.toNat
  have hm512 : m ≤ 512 := Nat.le_trans hmLeCap hmCap512
  have hEtaSplit := array64_split_at pEtaBuf etaT m (hetaL ▸ hmLeCap)
  let Rnorm : Mem 64 → Prop :=
    Shield (L0C1ProbMem probPtr ps pb) ⋆
    psdALoopCore stPtr psdPtr topPtr err0 pCjBuf pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf
      colsWs lWs lNormHiWs rhoEffWs xtyLoWs xtyHiWs cjPrev topRow ⋆
    array64 (pEtaBuf + BitVec.ofNat 64 (8 * m)) (etaT.drop m) ⋆
    cell64 (psdPtr + 104#64) y2Lo ⋆ Rrest
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (pEtaBuf, mBV, stPtr + 40#64, stPtr + 48#64, ())) rfl
        (hNorm _ m0 _ X
          ⟨etaT.take m, tlo0, thi0, Rnorm,
            by dsimp only [Rnorm, psdALoopMem] at hm0 ⊢; rw [hEtaSplit] at hm0; fperm hm0,
            by rw [List.length_take]; exact Nat.min_eq_left (hetaL ▸ hmLeCap),
            by dsimp only; omega,
            fun okN e2Lo e2Hi mN hmN hokN => ?_⟩)
      have hmN' : psdALoopMem probPtr stPtr psdPtr topPtr err0 e2Lo e2Hi pCjBuf
          pCols pL pLNormHi pRhoEff pXtyLo pXtyHi pEtaBuf ps pb colsWs lWs lNormHiWs rhoEffWs
          xtyLoWs xtyHiWs cjPrev etaT topRow (cell64 (psdPtr + 104#64) y2Lo ⋆ Rrest) mN := by
        dsimp only [psdALoopMem, Rnorm] at hmN ⊢; rw [hEtaSplit]; fperm hmN
      clear hmN
      cases okN
      · sym => fsteps_nogrp; tactic => exact hErrRet 5#64 e2Lo e2Hi cjPrev _ hcjPrevL (by fperm)
      obtain ⟨_, _, _, _, _, he2GeRaw⟩ := hokN rfl
      have he2Ge : normSq (fun k : Fin m => f64ValRat (etaT.getD k.val 0#64)) ≤ f64ValRat e2Hi := by
        have hEq : (fun k : Fin m => f64ValRat ((etaT.take m).getD k.val 0#64)) =
            (fun k : Fin m => f64ValRat (etaT.getD k.val 0#64)) :=
          funext fun k => by rw [list_getD_take_lt _ _ _ _ k.isLt]
        rwa [hEq] at he2GeRaw
      sym =>
        fsteps_nogrp
        fcall hMulLo; rename_i halfY2 hHalfY2
        fcall hMulHi; rename_i halfE2 hHalfE2
        fcall hSubLo; rename_i fitT hFitT
        fcall hSqrtHi; rename_i sqE2Hi hSqE2Hi
        fcall hMulHi; rename_i ctHi hCtHi
        fstep
        ftactic =>
          have hJnf : J () mN := by
            apply hJ () mN; sym => fsteps_nogrp; tactic =>
              exact hErrRet 5#64 e2Lo e2Hi cjPrev _ hcjPrevL (by fperm)
          clear hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              have hfitTF : f64IsFinite fitT = true :=
                (f64IsFinite_iff_expMask fitT).mpr (by assumption)
              have hctHiF : f64IsFinite ctHi = true :=
                (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
              obtain ⟨hhyF, hheF, hfitSubLe⟩ := hFitT hfitTF
              obtain ⟨_, _, hhyLe⟩ := hHalfY2 hhyF
              obtain ⟨_, _, hheGe⟩ := hHalfE2 hheF
              have hHalfEq : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
              rw [hHalfEq] at hhyLe hheGe
              have hEtaEq : (fun k : Fin m => f64ValRat (etaT.getD k.val 0#64)) =
                  η ⟨tIter.toNat, htLt⟩ := funext hetaMatch
              have hfitDual : f64ValRat fitT ≤ psdDualFit P.y (η ⟨tIter.toNat, htLt⟩) := by
                unfold psdDualFit
                exact iv64_psd_fit_lo_sound hy2Le (hEtaEq ▸ he2Ge) hhyLe hheGe hfitSubLe
              obtain ⟨_, hsqF, hctGe⟩ := hCtHi hctHiF
              obtain ⟨_, _, hsqNN, hsqGe⟩ := hSqE2Hi hsqF
              have hetaNormSq : normSq (fun k : Fin m => f64ValRat (etaT.getD k.val 0#64)) ≤
                  ratSq (f64ValRat sqE2Hi) := Rat.le_trans he2Ge hsqGe
              refine wp_join_group_eb (ts := [f64])
                (fun (barFit', ()) mB =>
                  mB = mN ∧
                  (f64IsFinite barFit' = true →
                    f64ValRat barFit' ≤
                      rangeSum 0 (tIter.toNat + 1)
                        (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s))))
                (fun Jb hJb => ?_)
                (fun _ (barFit', ()) mB ⟨hmBEq, hbar'Bd⟩ => ?_)
              · cases hasW
                · sym => fsteps_nogrp; tactic =>
                    obtain ⟨hT1, hms48⟩ := hNoW rfl
                    have ht0 : tIter.toNat = 0 := by omega
                    refine ⟨rfl, fun _ => ?_⟩
                    rw [ht0, rangeSum_step (Nat.zero_le 0) (ht0 ▸ htLt),
                      hms48 ⟨0, ht0 ▸ htLt⟩, dyadic48Weight_one]
                    have hzr : rangeSum 0 0
                        (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s)) = 0 := by
                      unfold rangeSum
                      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
                    rw [hzr]
                    have hfe : (⟨0, ht0 ▸ htLt⟩ : Fin T) = ⟨tIter.toNat, htLt⟩ := Fin.ext ht0.symm
                    rw [hfe, Rat.zero_add, Rat.one_mul]; exact hfitDual
                · sym =>
                    fsteps_nogrp
                    fcall hMulLo; rename_i prodFit hProdFit
                    fcall hAddLo; rename_i sumFit hSumFit
                    fsteps_nogrp
                    tactic =>
                      refine ⟨rfl, fun hsumF => ?_⟩
                      obtain ⟨_, hprodF, haddLe⟩ := hSumFit hsumF
                      obtain ⟨_, _, hmulLe⟩ := hProdFit hprodF
                      rw [rangeSum_step (Nat.zero_le tIter.toNat) htLt]
                      have hmul2 := Rat.mul_le_mul_of_nonneg_left hfitDual hwtNN
                      rw [hwtVal] at hmulLe hmul2
                      exact Rat.le_trans haddLe (rat_add_le_add hbarLe (Rat.le_trans hmulLe hmul2))
              · subst hmBEq
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hbar'F : f64IsFinite barFit' = true :=
                        (f64IsFinite_iff_expMask barFit').mpr (by assumption)
                      fsplit_wp (psd_fill_aloop_wp hAddHi hSubLo hSubHi hMulHi hDotNorm hConjRho
                        hVal hcolsL hlL hlnL hreL hxlL hxhL hetaL hmCap512 hmLeCap hColVal hSort
                        hTri hPsdRows hCs htLt hT16 hNoW hwtVal hwtNN hsqNN hctGe hetaMatch
                        hetaNormSq htopL hTopRaw hcjPrevL hcjPrevFin hPrevSum hmN' hErrRet
                        (fun tlo' thi' cj' m' hm' hAInv =>
                          hDone tlo' thi' barFit' cj' m' hm' hbar'F (hbar'Bd hbar'F) hAInv))
                  · tactic => exact hErrRet 5#64 e2Lo e2Hi cjPrev _ hcjPrevL (by fperm)

end

#assert_std3 psd_wt_exact
#assert_std3 psd_cs_consts_ok
#assert_std3 l0c1StMem_split_fin
#assert_std3 l0c1StMem_split_fill
#assert_std3 psd_prune_sound
#assert_std3 psd_dot_grad_enc
#assert_std3 psdSubScanInv_step_match
#assert_std3 psdSubScanInv_step_fixed0
#assert_std3 psdALoopInv_step_active
#assert_std3 psdTLoopInv_to_cachedDualBound
#assert_std3 psd_fill_aloop_wp
#assert_std3 psd_fill_after_eta_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdEvalHelpers
