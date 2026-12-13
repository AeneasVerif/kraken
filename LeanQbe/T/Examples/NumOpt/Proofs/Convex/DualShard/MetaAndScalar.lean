/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.MetaAndScalar`: WP Proofs for Metadata,
  Parsing & Scalar Leaves (`<= std3`)

Verifies the `10` metadata, wire-parsing, context-setup, and outward-rounded scalar leaves of
`bwen_dual_shard.h` with `0` `maxHeartbeats` overrides and `0` `sorry`:
1. `bwen_ds_prob_bytes_size_wp`
2. `bwen_ds_parse_prob_bytes_wp`
3. `bwen_ds_validate_meta_wp`
4. `bwen_ds_validate_col_meta_wp`
5. `bwen_ds_coord_reg_hi_wp`
6. `bwen_ds_setup_dual_ctx_wp`
7. `bwen_ds_dual_fit_lo_wp`
8. `bwen_ds_enclose_col_wp`
9. `bwen_ds_enclose_cache_wp`
10. `bwen_ds_finalize_gap_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.MetaAndScalar

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers -/

private theorem bv64_toNat_zero : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_infMask :
    ((9218868437227405312 : BitVec 64)).toNat = 9218868437227405312 := rfl
private theorem bv32_toNat_two : ((2 : BitVec 32)).toNat = 2 := rfl

private theorem bv64_and_absMask_toNat (b : BitVec 64) :
    (b &&& (9223372036854775807 : BitVec 64)).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show ((9223372036854775807 : BitVec 64)).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat)) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  have hmanLt := f64Mant_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 := by omega
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hnn
    rw [f64AbsBits_eq_exp_mant, he2047] at hnotLt
    have hm0 : f64Mant b = 0 := by omega
    have hdec := f64_toNat_decomp b
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

private theorem lo_hi_decoded_of_checks {lj hj : BitVec 64}
    (hnl : ¬((9218868437227405312 : BitVec 64).toNat < (lj &&& 9223372036854775807).toNat))
    (hnh : ¬((9218868437227405312 : BitVec 64).toNat < (hj &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d lj hj = true)
    (hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false)
    (hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      optBoundLe loO hiO = true := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso
      have h1 := (fcmpLeaf_eq_pinf_iff ivPInfBits).mpr rfl
      exact Bool.false_ne_true (hlne.symm.trans h1)
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso
      have h1 := (fcmpLeaf_eq_ninf_iff ivNInfBits).mpr rfl
      exact Bool.false_ne_true (hhne.symm.trans h1)
  have hiff := (f64_le_of_lo_hi_bounds hlCases hhCases).mp hle
  cases hdl : decodeLoBound lj with
  | none => rw [hdl] at hiff; cases hiff
  | some loO =>
    cases hdh : decodeHiBound hj with
    | none => rw [hdl, hdh] at hiff; cases hiff
    | some hiO =>
      rw [hdl, hdh] at hiff
      exact ⟨loO, hiO, rfl, rfl, hiff⟩

private theorem loSat_hiSat_of_fcmp {lj hj bj : BitVec 64} {loO hiO : Option Rat}
    (hbF : f64IsFinite bj = true)
    (hdl : decodeLoBound lj = some loO) (hdh : decodeHiBound hj = some hiO)
    (hlo : fcmpLeaf .le .d lj bj = true) (hhi : fcmpLeaf .le .d bj hj = true) :
    loSat loO (f64ValRat bj) ∧ hiSat hiO (f64ValRat bj) := by
  constructor
  · unfold decodeLoBound at hdl
    by_cases hf : f64IsFinite lj = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hdl
      rw [← hdl]; exact (fcmpLeaf_eq_rat_le hf hbF).mp hlo
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdl
      by_cases hni : (lj == 0xFFF0000000000000#64) = true
      · simp only [hni, ↓reduceIte, Option.some.injEq] at hdl; rw [← hdl]; trivial
      · simp only [hni, Bool.false_eq_true, ↓reduceIte] at hdl; cases hdl
  · unfold decodeHiBound at hdh
    by_cases hf : f64IsFinite hj = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hdh
      rw [← hdh]; exact (fcmpLeaf_eq_rat_le hbF hf).mp hhi
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdh
      by_cases hpi : (hj == 0x7FF0000000000000#64) = true
      · simp only [hpi, ↓reduceIte, Option.some.injEq] at hdh; rw [← hdh]; trivial
      · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hdh; cases hdh

private theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

private theorem bwenProbBytesSize_eq_zero_of_bad {n p ng : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > bwenMaxDim ∨ ng > p) :
    bwenProbBytesSize n p ng = 0 := by
  unfold bwenProbBytesSize
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte]

private theorem valid_dims_of_bwenProbBytesSize_ne_zero {n p ng : Nat}
    (h : bwenProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    omega

private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem bwenProb_ptrs_core (bufPtr nW pW : BitVec 64) :
    let n := nW.toNat; let p := pW.toNat
    let oY := 64#64 + nW * pW * 8#64
    let oLp := oY + nW * 8#64
    let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64
    let oLo := oRho + pW * 8#64
    let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    let offY := 8 + n * p
    let offLp := offY + n
    let offLn := offLp + p
    let offRho := offLn + p
    let offLo := offRho + p
    let offHi := offLo + p
    let offGp := offHi + p
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * offY) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * offLp) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * offLn) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * offRho) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * offLo) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * offHi) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * offGp) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private theorem bwenProb_ptrs_grp (bufPtr nW pW ngW : BitVec 64) (hngM : ngW.toNat ≤ bwenMaxDim) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
    let oGp := 64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + n * p + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  unfold bwenMaxDim at hngM
  have h1 : ((ngW + 1#64) * 4#64).toNat = (ngW.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, bv64_add_toNat ngW 1#64 (by simp; omega)]
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 ((ngW.toNat + 1) * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), h1]
  have h2 : (ngW * 4#64).toNat = ngW.toNat * 4 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (ngW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq' _ (by omega), h2]
  have hD1 := bwenAlign8_div8_mul8 ((ngW.toNat + 1) * 4)
  have hD2 := bwenAlign8_div8_mul8 (ngW.toNat * 4)
  dsimp only; rw [ha1, ha2]
  constructor <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1; grind)

private theorem decodeProbWords_some_hdr {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧
    pws.getD 0 0#64 = bwenWireMagic ∧
    pws.getD 1 0#64 = bwenWireVersion ∧
    pws.getD 5 0#64 = 0#64 ∧
    1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
    1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
    (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
    bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 4 0#64).toNat ≠ 0 ∧
    (pws.getD 7 0#64).toNat =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ∧
    pws.length * 8 =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat := by
  unfold decodeProbWords at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hge hhdr
      exact ⟨by omega, hhdr⟩
    · cases h

private theorem bytes64_inj'' {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-! ## 2. `bwen_ds_prob_bytes_size_wp` & `bwen_ds_parse_prob_bytes_wp` -/

public theorem bwen_ds_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenProbBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_ds_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_ds_prob_bytes_size_body
  dsimp only [bwenProbBytesSizeSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · tactic =>
        have hgt : p.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hgt))))] at hQ
        exact hQ
    · tactic =>
        have hgt : ng.toNat > p.toNat := by assumption
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr hgt))))] at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        unfold bwenMaxDim at hnp
        have hdiv : n * p / n = p := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_udiv, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
          exact Nat.mul_div_cancel_left p.toNat (by omega)
        exact absurd hdiv (by assumption)
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hngP : ng.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < ng.toNat) := by assumption
          omega
        have hngPos : ng.toNat > 0 := by
          have hgt : (0 : BitVec 64).toNat < ng.toNat := by assumption
          rw [bv64_toNat_zero] at hgt; omega
        have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
        simp only [hngPos, ↓reduceIte] at hsz
        have hng1 : (ng + 1#64).toNat = ng.toNat + 1 := by
          rw [bv64_add_toNat ng 1#64 (by simp; unfold bwenMaxDim at hpM; omega)]; rfl
        have hng1_4 : ((ng + 1#64) * 4#64).toNat = (ng.toNat + 1) * 4 := by
          rw [BitVec.toNat_mul, hng1]; simp only [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by unfold bwenMaxDim at hpM; omega)
        have hng_4 : (ng * 4#64).toNat = ng.toNat * 4 := by
          rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by unfold bwenMaxDim at hpM; omega)
        have ha1 : (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            bwenAlign8 ((ng.toNat + 1) * 4) := by
          have h :=
            bwenAlign8_bv_eq ((ng + 1#64) * 4#64) (by rw [hng1_4]; unfold bwenMaxDim at hpM; omega)
          rwa [hng1_4] at h
        have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            bwenAlign8 (ng.toNat * 4) := by
          have h := bwenAlign8_bv_eq (ng * 4#64) (by rw [hng_4]; unfold bwenMaxDim at hpM; omega)
          rwa [hng_4] at h
        have hEq :
            ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40 +
              (((ng + 1) * 4 + 7) &&& ~~~7) + ((ng * 4 + 7) &&& ~~~7) + ng * 8) =
            BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hlt := bwenProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat
          rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
          unfold bwenWireHdrBytes; unfold bwenMaxDim at hnM hpM hnp
          have hA1 : bwenAlign8 ((ng.toNat + 1) * 4) ≤ 8 * 1048576 + 16 := by
            unfold bwenAlign8; omega
          have hA2 : bwenAlign8 (ng.toNat * 4) ≤ 8 * 1048576 + 16 := by unfold bwenAlign8; omega
          have h64 : ((64 : BitVec 64)).toNat = 64 := rfl
          have h8 : ((8 : BitVec 64)).toNat = 8 := rfl
          have h40 : ((40 : BitVec 64)).toNat = 40 := rfl
          have hnp8 : (n * p * (8 : BitVec 64)).toNat = n.toNat * p.toNat * 8 := by
            simp only [BitVec.toNat_mul, h8]
            rw [Nat.mod_eq_of_lt (by omega : n.toNat * p.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : n.toNat * p.toNat * 8 < 2 ^ 64)]
          have hn8 : (n * (8 : BitVec 64)).toNat = n.toNat * 8 := by
            simp only [BitVec.toNat_mul, h8]; exact Nat.mod_eq_of_lt (by omega)
          have hp40 : (p * (40 : BitVec 64)).toNat = p.toNat * 40 := by
            simp only [BitVec.toNat_mul, h40]; exact Nat.mod_eq_of_lt (by omega)
          have hng8 : (ng * (8 : BitVec 64)).toNat = ng.toNat * 8 := by
            simp only [BitVec.toNat_mul, h8]; exact Nat.mod_eq_of_lt (by omega)
          simp only [BitVec.toNat_add, Nat.mod_add_mod, h64, hnp8, hn8, hp40, hng8, ha1, ha2]
          exact Nat.mod_eq_of_lt (by omega)
        rwa [hEq]
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hngP : ng.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < ng.toNat) := by assumption
          omega
        have hng0 : ¬(ng.toNat > 0) := by
          have hle : ¬((0 : BitVec 64).toNat < ng.toNat) := by assumption
          rw [bv64_toNat_zero] at hle; omega
        have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
        simp only [hng0, ↓reduceIte] at hsz
        have hEq :
            ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40) =
            BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hlt := bwenProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat
          rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
          unfold bwenWireHdrBytes; unfold bwenMaxDim at hnM hpM hnp
          have h64 : ((64 : BitVec 64)).toNat = 64 := rfl
          have h8 : ((8 : BitVec 64)).toNat = 8 := rfl
          have h40 : ((40 : BitVec 64)).toNat = 40 := rfl
          have hnp8 : (n * p * (8 : BitVec 64)).toNat = n.toNat * p.toNat * 8 := by
            simp only [BitVec.toNat_mul, h8]
            rw [Nat.mod_eq_of_lt (by omega : n.toNat * p.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : n.toNat * p.toNat * 8 < 2 ^ 64)]
          have hn8 : (n * (8 : BitVec 64)).toNat = n.toNat * 8 := by
            simp only [BitVec.toNat_mul, h8]; exact Nat.mod_eq_of_lt (by omega)
          have hp40 : (p * (40 : BitVec 64)).toNat = p.toNat * 40 := by
            simp only [BitVec.toNat_mul, h40]; exact Nat.mod_eq_of_lt (by omega)
          simp only [BitVec.toNat_add, Nat.mod_add_mod, h64, hnp8, hn8, hp40]
          exact Nat.mod_eq_of_lt (by omega)
        rwa [hEq]

public theorem bwen_ds_parse_prob_bytes_wp (Γ : Env)
    (hSz : Γ.Has "bwen_ds_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenParseProbBytesSpec xs m Q X →
      Func.wp Γ bwen_ds_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hblen, hlen60, hQ⟩
  unfold Func.wp bwen_ds_parse_prob_bytes_body
  have hRetFalse :
      (bufPtr ≠ 0#64 → probOutPtr ≠ 0#64 → ((bufPtr ||| blen) &&& 7#64) = 0#64 →
        ¬∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) →
      Q (false, ()) mem := fun hno =>
    hQ false ps0 mem hm (fun h1 h2 h3 hex => absurd hex (hno h1 h2 h3)) (fun hc => nomatch hc)
  by_cases hbuf0 : bufPtr = 0#64
  · subst hbuf0; sym => fsteps; tactic => exact hRetFalse fun h => absurd rfl h
  by_cases hpo0 : probOutPtr = 0#64
  · subst hpo0; sym => fsteps; tactic => exact hRetFalse fun _ h => absurd rfl h
  by_cases hlt64 : blen.toNat < 64
  · sym => fsteps; tactic =>
      refine hRetFalse fun _ _ _ ⟨pws, P, hb, hdec⟩ => ?_
      have hhdr := decodeProbWords_some_hdr hdec
      have hl : pBs.length = 8 * pws.length := by rw [← hb, bytes64_length]
      omega
  by_cases hal : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · have hmod8 : pBs.length % 8 = 0 := by rw [← hblen]; exact mod8_of_or_and7 bufPtr blen hal
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs (by omega)
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := by omega
    have hpwsGe8 : 8 ≤ pws.length := by omega
    have hSplit8 := array64_split_at bufPtr pws 8 hpwsGe8
    rw [list_take8_eq pws hpwsGe8] at hSplit8
    have hm1 : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
        array64 probOutPtr [ps0.n, ps0.p, ps0.nGroups, ps0.pX, ps0.pY, ps0.pLamPos, ps0.pLamNeg,
          ps0.pRho, ps0.pLo, ps0.pHi, ps0.pGroupPtr, ps0.pGroupKind, ps0.pGroupW] ⋆ R) mem := by
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8] at hm
      dsimp only [BwenProbMem, BwenProbStruct.toWords] at hm
      exact sep_cast hm (by ac_rfl)
    have hBack : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
         BwenProbMem probOutPtr ps' ⋆ R) m' →
        (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      exact sep_cast hm' (by ac_rfl)
    have hDecSame : ∀ (pws' : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws' = pBs → decodeProbWords pws' = some P → decodeProbWords pws = some P := by
      intro pws' P hb hdec; have heq := bytes64_inj'' (hb.trans hpwsB.symm); rwa [← heq]
    clear hm
    sym =>
      fsteps
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          exact (show pws.getD 0 0#64 ≠ bwenWireMagic from by assumption)
            (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.1
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          exact (show pws.getD 1 0#64 ≠ bwenWireVersion from by assumption)
            (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.1
      · tactic =>
          refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
          exact (show pws.getD 5 0#64 ≠ 0#64 from by assumption)
            (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.1
      · ftactic =>
          let nW := pws.getD 2 0#64; let pW := pws.getD 3 0#64
          let ngW := pws.getD 4 0#64; let totW := pws.getD 7 0#64
          refine head_wp_call (vs := (nW, pW, ngW, ())) rfl (hSz (nW, pW, ngW, ()) mem _ X ?_)
          dsimp only [bwenProbBytesSizeSpec]
          let expNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
          let expBv := BitVec.ofNat 64 expNat
          have hexpLt := bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
          have hexpToNat : expBv.toNat = expNat := toNat_ofNat_lt64 (by omega)
          sym =>
            fsteps
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have h0 : expBv = 0#64 := by assumption
                exact (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.2.2.2.2.2.2.1
                  (by change expNat = 0; rw [← hexpToNat, h0]; rfl)
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                exact (show totW ≠ expBv from by assumption) (BitVec.eq_of_toNat_eq
                  ((decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.2.2.2.2.2.2.2.1.trans
                    hexpToNat.symm))
            · tactic =>
                refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
                have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
                exact (show blen ≠ expBv from by assumption) (BitVec.eq_of_toNat_eq (by
                  rw [hexpToNat]; dsimp only [expNat, nW, pW, ngW]
                  rw [← hhdr.2.2.2.2.2.2.2.2.2.2.2]; omega))
            · tactic =>
                have hexpNe : expBv ≠ 0#64 := by assumption
                have hexpNatNe : bwenProbBytesSize nW.toNat pW.toNat ngW.toNat ≠ 0 :=
                  fun h0 => hexpNe (BitVec.eq_of_toNat_eq (by
                    rw [hexpToNat]; exact h0))
                obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                  valid_dims_of_bwenProbBytesSize_ne_zero hexpNatNe
                have hblEq : blen = expBv := by assumption
                have htotEq : totW = expBv := by assumption
                have hszEq : expNat = pws.length * 8 := by
                  have h1 := congrArg BitVec.toNat hblEq; rw [hexpToNat] at h1; omega
                have htotNat : totW.toNat = pws.length * 8 := by rw [htotEq, hexpToNat, hszEq]
                have hngPos : ngW.toNat > 0 := by
                  have h : (0 : BitVec 64).toNat < ngW.toNat := by assumption
                  rw [bv64_toNat_zero] at h; omega
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p; let offLo := offRho + p
                let offHi := offLo + p; let offGPtr := offHi + p
                let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
                let offGW := offGKind + bwenAlign8 (ng * 4) / 8
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX), bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp), bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho), bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi), bufPtr + BitVec.ofNat 64 (8 * offGPtr),
                   bufPtr + BitVec.ofNat 64 (8 * offGKind), bufPtr + BitVec.ofNat 64 (8 * offGW)⟩
                have hLay : ParsedProbLayout bufPtr pws ps' (dsProbBufsOfWords pws n p ng) := by
                  refine ⟨hpwsGe8, by assumption, by assumption, by assumption,
                    rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hszEq, htotNat,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun _ => ⟨rfl, rfl, rfl,
                      (by dsimp only [dsProbBufsOfWords, n, p, ng, ps']
                          simp only [hngPos, ↓reduceIte]),
                      (by dsimp only [dsProbBufsOfWords, n, p, ng, ps']
                          simp only [hngPos, ↓reduceIte]),
                      (by dsimp only [dsProbBufsOfWords, n, p, ng, ps']
                          simp only [hngPos, ↓reduceIte])⟩,
                    fun h0 => absurd h0 (by dsimp only [ps']; omega)⟩
                obtain ⟨Rtail, hToProb, hFromProb⟩ :=
                  bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                have hGrp := bwenProb_ptrs_grp bufPtr nW pW ngW (by omega)
                refine hQ true ps' _ ?_ (fun _ _ _ _ => rfl) fun _ =>
                  ⟨hbuf0, hpo0, pws, dsProbBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
                    fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                    fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
                apply hBack
                dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
                  offLn, offRho, offLo, offHi, offGPtr, offGKind, offGW, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.2,
                  ← hGrp.1, ← hGrp.2]
                framecalc
            · tactic =>
                have hexpNe : expBv ≠ 0#64 := by assumption
                have hexpNatNe : bwenProbBytesSize nW.toNat pW.toNat ngW.toNat ≠ 0 :=
                  fun h0 => hexpNe (BitVec.eq_of_toNat_eq (by
                    rw [hexpToNat]; exact h0))
                obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                  valid_dims_of_bwenProbBytesSize_ne_zero hexpNatNe
                have hblEq : blen = expBv := by assumption
                have htotEq : totW = expBv := by assumption
                have hszEq : expNat = pws.length * 8 := by
                  have h1 := congrArg BitVec.toNat hblEq; rw [hexpToNat] at h1; omega
                have htotNat : totW.toNat = pws.length * 8 := by rw [htotEq, hexpToNat, hszEq]
                have hng0 : ngW.toNat = 0 := by
                  have h : ¬((0 : BitVec 64).toNat < ngW.toNat) := by assumption
                  rw [bv64_toNat_zero] at h; omega
                let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
                let offX := 8; let offY := offX + n * p; let offLp := offY + n
                let offLn := offLp + p; let offRho := offLn + p; let offLo := offRho + p
                let offHi := offLo + p
                let ps' : BwenProbStruct :=
                  ⟨nW, pW, ngW,
                   bufPtr + BitVec.ofNat 64 (8 * offX), bufPtr + BitVec.ofNat 64 (8 * offY),
                   bufPtr + BitVec.ofNat 64 (8 * offLp), bufPtr + BitVec.ofNat 64 (8 * offLn),
                   bufPtr + BitVec.ofNat 64 (8 * offRho), bufPtr + BitVec.ofNat 64 (8 * offLo),
                   bufPtr + BitVec.ofNat 64 (8 * offHi), 0#64, 0#64, 0#64⟩
                have hLay : ParsedProbLayout bufPtr pws ps' (dsProbBufsOfWords pws n p ng) := by
                  refine ⟨hpwsGe8, by assumption, by assumption, by assumption,
                    rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hszEq, htotNat,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    fun hpos => absurd hpos (by dsimp only [ps']; omega),
                    fun _ => ⟨rfl, rfl, rfl⟩⟩
                obtain ⟨Rtail, hToProb, hFromProb⟩ :=
                  bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
                have hCore := bwenProb_ptrs_core bufPtr nW pW
                refine hQ true ps' _ ?_ (fun _ _ _ _ => rfl) fun _ =>
                  ⟨hbuf0, hpo0, pws, dsProbBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
                    fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
                    fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
                apply hBack
                dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
                  offLn, offRho, offLo, offHi, n, p, ng]
                rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
                  ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1]
                framecalc
  · sym => fsteps; tactic => exact hRetFalse fun _ _ h _ => hal h

/-! ## 3. `bwen_ds_validate_meta_wp`, `bwen_ds_validate_col_meta_wp`, `bwen_ds_coord_reg_hi_wp` -/

private def DsValMetaGrpInv (pb : ProbBufs) (pN ngN : Nat) : BitVec 64 × PUnit → Prop :=
  fun (g, ()) =>
    g.toNat ≤ ngN ∧
    ∀ k : Fin ngN, k.val < g.toNat →
      (pb.gPtrWs.getD k.val 0#32).toNat < (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ∧
      (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ≤ pN ∧
      (decodeBlockKind (pb.gKindWs.getD k.val 0#32).toNat).isSome = true ∧
      f64IsFinite (pb.gWws.getD k.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.gWws.getD k.val 0#64)

private theorem dsValMetaGrpInv_step {pb : ProbBufs} {pN ngN : Nat} {g : BitVec 64}
    (hpM : pN ≤ bwenMaxDim) (hngLe : ngN ≤ pN)
    (hgpL : pb.gPtrWs.length = ngN + 1) (hgkL : pb.gKindWs.length = ngN)
    (hgwL : pb.gWws.length = ngN)
    (hgLt : g.toNat < ngN)
    (hPrev : DsValMetaGrpInv pb pN ngN (g, ()))
    (hlt : (pb.gPtrWs[g.toNat]'(by omega)).toNat < (pb.gPtrWs[g.toNat + 1]'(by omega)).toNat)
    (hleP : (pb.gPtrWs[g.toNat + 1]'(by omega)).toNat ≤ pN)
    (hkd : (pb.gKindWs[g.toNat]'(by omega)).toNat ≤ 2)
    (hgwFin : (pb.gWws[g.toNat]'(by omega) &&& 9218868437227405312#64) ≠ 9218868437227405312#64)
    (hgwGe : fcmpLeaf .ge .d (pb.gWws[g.toNat]'(by omega)) 0#64 = true) :
    DsValMetaGrpInv pb pN ngN (g + 1, ()) := by
  have hg1 := bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
  refine ⟨by rw [hg1]; omega, fun k hk => ?_⟩
  rw [hg1] at hk
  by_cases hkg : k.val < g.toNat
  · exact hPrev.2 k hkg
  · have hkeq : k.val = g.toNat := by omega
    rw [hkeq]
    have hgpA : pb.gPtrWs[g.toNat]'(by omega) = pb.gPtrWs.getD g.toNat 0#32 :=
      getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
    have hgpB : pb.gPtrWs[g.toNat + 1]'(by omega) = pb.gPtrWs.getD (g.toNat + 1) 0#32 :=
      getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
    have hgkA : pb.gKindWs[g.toNat]'(by omega) = pb.gKindWs.getD g.toNat 0#32 :=
      getElem_eq_getD pb.gKindWs 0#32 (by omega) rfl
    have hgwA : pb.gWws[g.toNat]'(by omega) = pb.gWws.getD g.toNat 0#64 :=
      getElem_eq_getD pb.gWws 0#64 (by omega) rfl
    rw [hgpA, hgpB] at hlt
    rw [hgpB] at hleP
    rw [hgkA] at hkd
    have hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true :=
      hgwA ▸ (f64IsFinite_iff_expMask _).mpr hgwFin
    have hgwNN : 0 ≤ f64ValRat (pb.gWws.getD g.toNat 0#64) :=
      (fcmpLeaf_ge_zero_iff hgwF).mp (hgwA ▸ hgwGe)
    exact ⟨hlt, hleP, decodeBlockKind_isSome_of_le_two hkd, hgwF, hgwNN⟩

private c0_subexpr! dsValMetaGrpSub from bwen_ds_validate_meta_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, entry]

private def DsValMetaGrpOk (ps : BwenProbStruct) (pb : ProbBufs) : Prop :=
  ps.nGroups.toNat ≤ ps.p.toNat ∧
  (ps.nGroups.toNat > 0 →
    ps.pGroupPtr ≠ 0#64 ∧ ps.pGroupKind ≠ 0#64 ∧ ps.pGroupW ≠ 0#64 ∧
    pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
    pb.gKindWs.length = ps.nGroups.toNat ∧
    pb.gWws.length = ps.nGroups.toNat ∧
    (pb.gPtrWs.getD 0 0#32).toNat = 0 ∧
    (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat ∧
    ∀ g : Fin ps.nGroups.toNat,
      (pb.gPtrWs.getD g.val 0#32).toNat < (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ∧
      (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ≤ ps.p.toNat ∧
      (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).isSome = true ∧
      f64IsFinite (pb.gWws.getD g.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.gWws.getD g.val 0#64))

set_option framecalc.normIdx true in
set_option framecalc.foldPk true in
private theorem ds_val_meta_grp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {J : Cont []}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hpM : ps.p.toNat ≤ bwenMaxDim)
    (hgL : ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat)
    (hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem)
    (hRetF : Q (false, ()) mem)
    (hRetOk : DsValMetaGrpOk ps pb → J () mem) :
    wp Γ Q X (dsValMetaGrpSub probPtr ps.p (J, ())) mem := by
  unfold dsValMetaGrpSub
  sym =>
    fsteps_nogrp
    all_goals ftactic => try (guard_target = Q (false, ()) mem; exact hRetF)
    · -- `n_groups > 0`: group validation loop
      ftactic =>
        have hngPos : ps.nGroups.toNat > 0 := by
          have h : (0 : BitVec 64).toNat < ps.nGroups.toNat := by assumption
          rw [bv64_toNat_zero] at h; exact h
        have hngLe : ps.nGroups.toNat ≤ ps.p.toNat := by
          have h : ¬(ps.p.toNat < ps.nGroups.toNat) := by assumption
          omega
        have hngNe : ps.nGroups ≠ 0#64 := fun h => by rw [h] at hngPos; cases hngPos
        obtain ⟨hgpL, hgkL, hgwL⟩ := hgL hngPos hngLe
        simp only [hngNe, ↓reduceIte] at hmU
        have hmGrp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws ⋆
            (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
             array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
             array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
             array64 ps.pHi pb.hiWs ⋆ R)) mem := sep_cast hmU (by ac_rfl)
        clear hmU
        generalize (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
          array64 ps.pHi pb.hiWs ⋆ R) = Rgrp at hmGrp
        sym =>
          fsteps_nogrp
          all_goals ftactic => try (guard_target = Q (false, ()) mem; exact hRetF)
          ftactic =>
            have hgp0 : (pb.gPtrWs.getD 0 0#32).toNat = 0 := by
              rw [← getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
              have h0 : BitVec.zeroExtend 64 (pb.gPtrWs[0]'(by omega)) = 0#64 := by assumption
              have h1 := congrArg BitVec.toNat h0
              have hlt : (pb.gPtrWs[0]'(by omega)).toNat < 2 ^ 64 :=
                Nat.lt_trans (BitVec.isLt _) (by decide)
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt] at h1
              exact h1
            have hpp0 : ps.pGroupPtr ≠ 0#64 := by assumption
            have hpk0 : ps.pGroupKind ≠ 0#64 := by assumption
            have hpw0 : ps.pGroupW ≠ 0#64 := by assumption
            refine wp_loop_inv_same (ts := [i64])
              (DsValMetaGrpInv pb ps.p.toNat ps.nGroups.toNat)
              (fun (g, ()) => ps.nGroups.toNat - g.toNat)
              (fun Jg hJg => by
                sym => fsteps
                       tactic =>
                         exact ⟨Nat.zero_le _, fun _ hk => by rw [bv64_toNat_zero] at hk; omega⟩)
              (fun Jg (g, ()) hinvG ihG => ?_)
            sym =>
              fsteps
              · tactic =>
                  have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                  have hg1 := bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
                  rw [hg1]; omega
              · tactic =>
                  exact dsValMetaGrpInv_step hpM hngLe hgpL hgkL hgwL (by assumption)
                    hinvG (by assumption) (by assumption) (by assumption)
                    (by assumption) (by assumption)
              · tactic =>
                  have hgpLast : (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat := by
                    rw [← getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl]
                    have h : BitVec.zeroExtend 64 (pb.gPtrWs[ps.nGroups.toNat]'(by omega)) =
                      ps.p := by assumption
                    have h1 := congrArg BitVec.toNat h
                    have ha : (pb.gPtrWs[ps.nGroups.toNat]'(by omega)).toNat < 2 ^ 64 :=
                      Nat.lt_trans (BitVec.isLt _) (by decide)
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha] at h1; exact h1
                  have hgLe := hinvG.1
                  have hgEq : g.toNat = ps.nGroups.toNat := by omega
                  exact ⟨hngLe, fun _ =>
                    ⟨hpp0, hpk0, hpw0, hgpL, hgkL, hgwL, hgp0, hgpLast,
                     fun k => hinvG.2 k (by omega)⟩⟩
    · -- `n_groups == 0`
      tactic =>
        have hng0 : ps.nGroups.toNat = 0 := by
          have h : ¬((0 : BitVec 64).toNat < ps.nGroups.toNat) := by assumption
          rw [bv64_toNat_zero] at h; omega
        exact ⟨by omega, fun hpos => absurd hpos (by omega)⟩

public theorem bwen_ds_validate_meta_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsValidateMetaSpec xs m Q X →
      Func.wp Γ bwen_ds_validate_meta_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  unfold Func.wp bwen_ds_validate_meta_body
  by_cases hp0 : probPtr = 0#64
  · subst hp0; sym => fsteps; tactic => rfl
  obtain ⟨ps, pb, R, hm, hLens, hQ⟩ := hNonNull hp0
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
  clear hm
  sym =>
    fsteps
    all_goals ftactic => try exact hRetF
    · -- `y[0..n)` finiteness loop
      ftactic =>
        have hn1 : 1 ≤ ps.n.toNat := by
          have hne : ps.n ≠ 0#64 := by assumption
          have : ps.n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hp1 : 1 ≤ ps.p.toNat := by
          have hne : ps.p ≠ 0#64 := by assumption
          have : ps.p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : ps.n.toNat ≤ bwenMaxDim := by
          have h : ¬((1048576 : BitVec 64).toNat < ps.n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at h; unfold bwenMaxDim; omega
        have hpM : ps.p.toNat ≤ bwenMaxDim := by
          have h : ¬((1048576 : BitVec 64).toNat < ps.p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at h; unfold bwenMaxDim; omega
        obtain ⟨hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL⟩ := hLens hnM hpM
        refine wp_loop_inv_same (ts := [i64])
          (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
            ∀ k, k < i.toNat → f64IsFinite (pb.yWs.getD k 0#64) = true)
          (fun (i, ()) => ps.n.toNat - i.toNat)
          (fun J1 hJ1 => by
            sym => fsteps
                   tactic =>
                     exact ⟨Nat.zero_le _, fun _ hk => by rw [bv64_toNat_zero] at hk; omega⟩)
          (fun J1 (i, ()) hinv1 ih1 => ?_)
        rcases hinv1 with ⟨hiLe, hyFin⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < ps.n.toNat := by assumption
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
              rw [hi1]; omega
          · tactic =>
              have hiLt : i.toNat < ps.n.toNat := by assumption
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
              refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
              rw [hi1] at hk
              by_cases hki : k < i.toNat
              · exact hyFin k hki
              · obtain rfl : k = i.toNat := by omega
                rw [← getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                exact (f64IsFinite_iff_expMask _).mpr (by assumption)
          · tactic => exact hRetF
          · -- After `y` loop: `if (n_groups > 0)` via `ds_val_meta_grp_wp`
            fsteps_nogrp
            fstep
            ftactic =>
              have hpx : ps.pX ≠ 0#64 := by assumption
              have hpy : ps.pY ≠ 0#64 := by assumption
              have hplp : ps.pLamPos ≠ 0#64 := by assumption
              have hpln : ps.pLamNeg ≠ 0#64 := by assumption
              have hprho : ps.pRho ≠ 0#64 := by assumption
              have hplo : ps.pLo ≠ 0#64 := by assumption
              have hphi : ps.pHi ≠ 0#64 := by assumption
              have hiEq : i.toNat = ps.n.toNat := by omega
              have hRetOk : DsValMetaGrpOk ps pb → J () mem := fun ⟨hngLe, hGrps⟩ => by
                apply hJ () mem; sym => fsteps; tactic =>
                  exact hQ true fun _ =>
                    ⟨hn1, hnM, hp1, hpM, hngLe, hpx, hpy, hplp, hpln, hprho, hplo, hphi,
                     hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
                     fun k => hyFin k.val (by omega), hGrps⟩
              clear hJ ih1
              fsplit_wp (ds_val_meta_grp_wp hpM hgL hmU hRetF hRetOk)

public theorem bwen_ds_validate_col_meta_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsValidateColMetaSpec xs m Q X →
      Func.wp Γ bwen_ds_validate_col_meta_body xs m Q X := by
  rintro ⟨probPtr, j, bj, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hQ⟩
  unfold Func.wp bwen_ds_validate_col_meta_body
  rcases hMeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, hloL, hhiL, _, _⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
  clear hm
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  sym =>
    fsteps
    all_goals ftactic => try exact hRetF
    tactic =>
      have glp : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
      have gln : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
      have grh : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
      have glo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.loWs 0#64 (by omega) rfl
      have ghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
        getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
      have hlpF : f64IsFinite (pb.lpWs.getD j.toNat 0#64) = true :=
        glp ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
      have hlnF : f64IsFinite (pb.lnWs.getD j.toNat 0#64) = true :=
        gln ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
      have hrhF : f64IsFinite (pb.rhoWs.getD j.toNat 0#64) = true :=
        grh ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
      have hbjF : f64IsFinite bj = true := (f64IsFinite_iff_expMask bj).mpr (by assumption)
      have hlpNN : 0 ≤ f64ValRat (pb.lpWs.getD j.toNat 0#64) :=
        (fcmpLeaf_ge_zero_iff hlpF).mp (glp ▸ by assumption)
      have hlnNN : 0 ≤ f64ValRat (pb.lnWs.getD j.toNat 0#64) :=
        (fcmpLeaf_ge_zero_iff hlnF).mp (gln ▸ by assumption)
      have hrhNN : 0 ≤ f64ValRat (pb.rhoWs.getD j.toNat 0#64) :=
        (fcmpLeaf_ge_zero_iff hrhF).mp (grh ▸ by assumption)
      obtain ⟨loO, hiO, hdl, hdh, hob⟩ := lo_hi_decoded_of_checks
        (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
        (by rw [← glo, bv64_and_absMask_toNat, bv64_toNat_infMask]; omega)
        (by rw [← ghi, bv64_and_absMask_toNat, bv64_toNat_infMask]; omega)
        (glo ▸ ghi ▸ by assumption) (glo ▸ by assumption) (ghi ▸ by assumption)
      obtain ⟨hloS, hhiS⟩ := loSat_hiSat_of_fcmp hbjF hdl hdh
        (glo ▸ by assumption) (ghi ▸ by assumption)
      exact hQ true fun _ =>
        ⟨⟨hlpF, hlpNN, hlnF, hlnNN, hrhF, hrhNN, loO, hiO, hdl, hdh, hob⟩,
         ⟨hbjF, loO, hiO, hdl, hdh, hloS, hhiS⟩⟩

public theorem bwen_ds_coord_reg_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenDsCoordRegHiSpec xs m Q X →
      Func.wp Γ bwen_ds_coord_reg_hi_body xs m Q X := by
  rintro ⟨probPtr, j, bj, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hCol, hbjF, hQ⟩
  unfold Func.wp bwen_ds_coord_reg_hi_body
  rcases hMeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, _, _, _, _⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
  clear hm
  have glp : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
  have gln : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
  have grh : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
    getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
  have hL1Inv : ∀ (r1 : BitVec 64),
      (f64IsFinite r1 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
          P.lamPos ⟨j.toNat, hj⟩ * ratPosPart (f64ValRat bj) +
            P.lamNeg ⟨j.toNat, hj⟩ * ratNegPart (f64ValRat bj) ≤ f64ValRat r1) →
      ∀ (J : Cont [f64]),
        (∀ r, (f64IsFinite r = true → ∀ P, ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
          P.penCoord ⟨j.toNat, hj⟩ (f64ValRat bj) ≤ f64ValRat r) → J (r, ()) mem) →
        True := fun _ _ _ _ => trivial
  -- Direct branch-join via FrameCalc
  have hPost : ∀ r1 : BitVec 64,
      (f64IsFinite r1 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
          P.lamPos ⟨j.toNat, hj⟩ * ratPosPart (f64ValRat bj) +
            P.lamNeg ⟨j.toNat, hj⟩ * ratNegPart (f64ValRat bj) ≤ f64ValRat r1) →
      ∀ r2 : BitVec 64,
      (f64IsFinite r2 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
          (P.rho ⟨j.toNat, hj⟩ / 2) * ratSq (f64ValRat bj) ≤ f64ValRat r2) →
      ∀ r3 : BitVec 64,
      (f64IsFinite r3 = true → f64IsFinite r1 = true ∧ f64IsFinite r2 = true ∧
        f64ValRat r1 + f64ValRat r2 ≤ f64ValRat r3) →
      f64IsFinite r3 = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
        P.penCoord ⟨j.toNat, hj⟩ (f64ValRat bj) ≤ f64ValRat r3 := by
    intro r1 h1 r2 h2 r3 h3 hr3F P hVal hj
    obtain ⟨hr1F, hr2F, hadd⟩ := h3 hr3F
    have hL1 := h1 hr1F P hVal hj
    have hQ2 := h2 hr2F P hVal hj
    unfold UnifiedProb.penCoord; grind
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJrho : ∀ r1 : BitVec 64,
          (f64IsFinite r1 = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hj : j.toNat < P.p,
              P.lamPos ⟨j.toNat, hj⟩ * ratPosPart (f64ValRat bj) +
                P.lamNeg ⟨j.toNat, hj⟩ * ratNegPart (f64ValRat bj) ≤ f64ValRat r1) →
          J (r1, ()) mem := by
        intro r1 hr1
        apply hJ (r1, ()) mem
        sym =>
          fsteps
          · fcall hMulHi; rename_i b2 hb2
            fsteps
            fcall hMulHi; rename_i rb2 hrb2
            fsteps
            fcall hMulHi; rename_i hrb hhrb
            fsteps
            fcall hAddHi; rename_i rTot hrTot
            fsteps
            tactic =>
              intro hF P hVal hj
              refine hPost r1 hr1 hrb ?_ rTot hrTot hF P hVal hj
              intro hhrbF P' hVal' hj'
              have hCj' := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj'⟩
              obtain ⟨_, hrb2F, h1⟩ := hhrb hhrbF
              obtain ⟨_, hb2F, h2⟩ := hrb2 hrb2F
              obtain ⟨_, _, h3⟩ := hb2 hb2F
              have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
              have hrhoEq : f64ValRat (pb.rhoWs[j.toNat]'(by omega)) = P'.rho ⟨j.toNat, hj'⟩ := by
                rw [grh]; exact hCj'.2.2.2.2.2.1
              have hrhoNN : 0 ≤ P'.rho ⟨j.toNat, hj'⟩ := P'.hrho ⟨j.toNat, hj'⟩
              rw [hhalf] at h1; rw [hrhoEq] at h2
              have hm1 := Rat.mul_le_mul_of_nonneg_left h3 hrhoNN
              have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm1 h2)
                (rat_div_nonneg (a := (1 : Rat)) (b := (2 : Rat)) (by decide) (by decide))
              unfold ratSq; grind
          · tactic =>
              intro hF P hVal hj
              have hb0 : f64ValRat bj = 0 := by
                by_cases h0 : f64ValRat bj = 0
                · exact h0
                · exfalso
                  have hne := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
                  have hf : fcmpLeaf .ne .d bj 0#64 = false := by assumption
                  exact Bool.false_ne_true (hf.symm.trans hne)
              have hL1 := hr1 hF P hVal hj
              unfold UnifiedProb.penCoord ratSq; rw [hb0]; grind
          · tactic =>
              intro hF P hVal hj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              have hr0 : P.rho ⟨j.toNat, hj⟩ = 0 := by
                have hle0 : ¬(0 < P.rho ⟨j.toNat, hj⟩) := by
                  intro hpos
                  have hgt := (fcmpLeaf_gt_zero_iff hCj.2.2.2.2.1).mpr (hCj.2.2.2.2.2.1.symm ▸ hpos)
                  rw [← grh] at hgt
                  have hf : fcmpLeaf .gt .d (pb.rhoWs[j.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  exact Bool.false_ne_true (hf.symm.trans hgt)
                have hnn := P.hrho ⟨j.toNat, hj⟩; grind
              have hL1 := hr1 hF P hVal hj
              unfold UnifiedProb.penCoord; rw [hr0]; grind
      clear hJ
      have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
      by_cases hgt : fcmpLeaf .gt .d bj 0#64 = true
      · have hpos : 0 < f64ValRat bj := (fcmpLeaf_gt_zero_iff hbjF).mp hgt
        have hltF : fcmpLeaf .lt .d bj 0#64 = false :=
          Bool.eq_false_iff.mpr fun hlt => by have := (fcmpLeaf_lt_zero_iff hbjF).mp hlt; grind
        sym =>
          fsteps
          · fcall hMulHi; rename_i m1 hm1
            fsteps
            fcall hAddHi; rename_i r1 hr1
            fsteps
            tactic =>
              intro hr1F P hVal hj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              obtain ⟨_, hm1F, hadd⟩ := hr1 hr1F
              obtain ⟨_, _, hmul⟩ := hm1 hm1F
              have hlpEq : f64ValRat (pb.lpWs[j.toNat]'(by omega)) = P.lamPos ⟨j.toNat, hj⟩ := by
                rw [glp]; exact hCj.2.1
              rw [hlpEq] at hmul; rw [hz0] at hadd
              unfold ratPosPart ratNegPart; simp only [show 0 ≤ f64ValRat bj by grind,
                show ¬(f64ValRat bj ≤ 0) by grind, ↓reduceIte]; grind
          · tactic =>
              intro _ P hVal hj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
              have hlp0 : P.lamPos ⟨j.toNat, hj⟩ = 0 := by
                have hle : ¬(0 < P.lamPos ⟨j.toNat, hj⟩) := fun hp => by
                  have hgt' := (fcmpLeaf_gt_zero_iff hCj.1).mpr (hCj.2.1.symm ▸ hp)
                  rw [← glp] at hgt'
                  have hf : fcmpLeaf .gt .d (pb.lpWs[j.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  exact Bool.false_ne_true (hf.symm.trans hgt')
                have := P.hlamPos ⟨j.toNat, hj⟩; grind
              rw [hz0, hlp0]
              unfold ratPosPart ratNegPart; simp only [show 0 ≤ f64ValRat bj by grind,
                show ¬(f64ValRat bj ≤ 0) by grind, ↓reduceIte]; grind
      · have hgtF : fcmpLeaf .gt .d bj 0#64 = false := Bool.eq_false_iff.mpr hgt
        by_cases hlt : fcmpLeaf .lt .d bj 0#64 = true
        · have hneg : f64ValRat bj < 0 := (fcmpLeaf_lt_zero_iff hbjF).mp hlt
          sym =>
            fsteps
            · fcall hMulHi; rename_i m1 hm1
              fsteps
              fcall hAddHi; rename_i r1 hr1
              fsteps
              tactic =>
                intro hr1F P hVal hj
                have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
                obtain ⟨_, hm1F, hadd⟩ := hr1 hr1F
                obtain ⟨_, _, hmul⟩ := hm1 hm1F
                have hlnEq : f64ValRat (pb.lnWs[j.toNat]'(by omega)) = P.lamNeg ⟨j.toNat, hj⟩ := by
                  rw [gln]; exact hCj.2.2.2.1
                rw [hlnEq, f64ValRat_neg] at hmul; rw [hz0] at hadd
                unfold ratPosPart ratNegPart; simp only [show ¬(0 ≤ f64ValRat bj) by grind,
                  show f64ValRat bj ≤ 0 by grind, ↓reduceIte]; grind
            · tactic =>
                intro _ P hVal hj
                have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
                have hln0 : P.lamNeg ⟨j.toNat, hj⟩ = 0 := by
                  have hle : ¬(0 < P.lamNeg ⟨j.toNat, hj⟩) := fun hp => by
                    have hgt' := (fcmpLeaf_gt_zero_iff hCj.2.2.1).mpr (hCj.2.2.2.1.symm ▸ hp)
                    rw [← gln] at hgt'
                    have hf : fcmpLeaf .gt .d (pb.lnWs[j.toNat]'(by omega)) 0#64 = false := by
                      assumption
                    exact Bool.false_ne_true (hf.symm.trans hgt')
                  have := P.hlamNeg ⟨j.toNat, hj⟩; grind
                rw [hz0, hln0]
                unfold ratPosPart ratNegPart; simp only [show ¬(0 ≤ f64ValRat bj) by grind,
                  show f64ValRat bj ≤ 0 by grind, ↓reduceIte]; grind
        · have hltF : fcmpLeaf .lt .d bj 0#64 = false := Bool.eq_false_iff.mpr hlt
          sym =>
            fsteps
            tactic =>
              intro _ P hVal hj
              have hnotGt : ¬(0 < f64ValRat bj) := fun hp =>
                hgt ((fcmpLeaf_gt_zero_iff hbjF).mpr hp)
              have hnotLt : ¬(f64ValRat bj < 0) := fun hn =>
                hlt ((fcmpLeaf_lt_zero_iff hbjF).mpr hn)
              have hb0 : f64ValRat bj = 0 := by grind
              rw [hz0, hb0]; unfold ratPosPart ratNegPart; simp; grind

/-! ## 4. `bwen_ds_setup_dual_ctx_wp`, `bwen_ds_dual_fit_lo_wp`, `bwen_ds_enclose_{col,cache}_wp`,
`bwen_ds_finalize_gap_wp` -/

public theorem bwen_ds_setup_dual_ctx_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, bwenDsSetupDualCtxSpec xs m Q X →
      Func.wp Γ bwen_ds_setup_dual_ctx_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, thetaWs, out0, R, hm, hMeta, hthL, hQ⟩
  unfold Func.wp bwen_ds_setup_dual_ctx_body
  rcases hMeta with ⟨hn1, hnM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hFail : ∀ (out' : BwenDsOutStruct) (m' : Mem 64),
      out'.pS4 = out0.pS4 → out'.pA2_4 = out0.pA2_4 →
      out'.pCacheVlo = out0.pCacheVlo → out'.pCacheVhi = out0.pCacheVhi →
      out'.pCacheCn = out0.pCacheCn →
      out'.pScreenOut = out0.pScreenOut → out'.screenBase = out0.screenBase →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
      Q (false, ()) m' := fun out' m' h1 h2 h3 h4 h5 h6 h7 hm' =>
    hQ false out' m' h1 h2 h3 h4 h5 h6 h7 hm' (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 thetaPtr thetaWs ⋆ array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
        out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
        out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn,
        out0.pScreenOut, out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
          R) mem := by
    unfold ProbMem BwenProbMem BwenDsOutMem BwenProbStruct.toWords BwenDsOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
          ∀ k, k < i.toNat → f64IsFinite (thetaWs.getD k 0#64) = true)
        (fun (i, ()) => ps.n.toNat - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp
                 tactic => exact ⟨Nat.zero_le _, fun _ hk => by rw [bv64_toNat_zero] at hk; omega⟩)
        (fun J1 (i, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hiLe, hthFin⟩
      sym =>
        fsteps_nogrp
        · tactic =>
            have hiLt : i.toNat < ps.n.toNat := by assumption
            have hi1 := bv64_add1_toNat i (by omega)
            rw [hi1]; omega
        · tactic =>
            have hiLt : i.toNat < ps.n.toNat := by assumption
            have hi1 := bv64_add1_toNat i (by omega)
            refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
            rw [hi1] at hk
            by_cases hki : k < i.toNat
            · exact hthFin k hki
            · obtain rfl : k = i.toNat := by omega
              rw [← getElem_eq_getD thetaWs 0#64 (by omega) rfl]
              exact (f64IsFinite_iff_expMask _).mpr (by assumption)
        · tactic =>
            refine hFail { out0 with errCode := bwenErrDualNonfin } _ rfl rfl rfl rfl rfl rfl rfl ?_
            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
              BwenDsOutStruct.toWords, bwenErrDualNonfin]
            framecalc
        · -- Call `iv_norm2_sq_f64`
          ftactic =>
            have hmN : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                array64 thetaPtr thetaWs ⋆
                (ProbMem probPtr ps pb ⋆
                 array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                 array64 (outPtr + 48#64)
                   [out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
                    out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi,
                    out0.pCacheCn, out0.pScreenOut, out0.screenBase, out0.certified,
                    out0.screenedCount, out0.errCode] ⋆ R)) mem := by
              have h1 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr out0 ⋆ R) mem := by
                dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                  BwenDsOutStruct.toWords]
                exact sep_cast hmU (by ac_rfl)
              rw [bwenDsOutMem_split_tmp] at h1
              exact sep_cast h1 (by ac_rfl)
            refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
              (hNorm _ mem _ X ⟨thetaWs, out0.tmp_lo, out0.tmp_hi, _,
                hmN, hthL, hn58, fun ok lo' hi' m' hm' hok => ?_⟩)
            let out1 : BwenDsOutStruct := { out0 with tmp_lo := lo', tmp_hi := hi' }
            have hm1 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out1 ⋆ R) m' := by
              rw [bwenDsOutMem_split_tmp]; dsimp only [out1] at hm' ⊢
              exact sep_cast hm' (by ac_rfl)
            have hm1U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                (if ps.nGroups = 0#64 then emp
                 else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                      array64 ps.pGroupW pb.gWws) ⋆
                array64 thetaPtr thetaWs ⋆
                  array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                  out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
                    out1.partial_conj_hi,
                  out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo, out1.pCacheVhi,
                    out1.pCacheCn,
                  out1.pScreenOut, out1.screenBase, out1.certified, out1.screenedCount,
                    out1.errCode] ⋆ R) m' := by
              unfold ProbMem BwenProbMem BwenDsOutMem BwenProbStruct.toWords
                BwenDsOutStruct.toWords at hm1
              exact sep_cast hm1 (by ac_rfl)
            clear hm' hm1 hmN hmU
            cases ok
            · sym =>
                fsteps
                tactic =>
                  refine hFail { out1 with errCode :=
                    bwenErrDualNonfin } _ rfl rfl rfl rfl rfl rfl rfl ?_
                  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                    BwenDsOutStruct.toWords, out1, bwenErrDualNonfin]; framecalc
            sym =>
              fsteps_nogrp
              fcall hSqrtHi; rename_i tauHi hTau
              fsteps_nogrp
              fcall hMulHi; rename_i nuHi hNu
              fsteps_nogrp
              fcall hSubLo; rename_i denomLo hDen
              fsteps_nogrp
              fstep
              ftactic =>
                have hFail1 : J () m' := by
                  apply hJ () m'; sym => fsteps; tactic =>
                    refine hFail { out1 with errCode :=
                      bwenErrDualNonfin } _ rfl rfl rfl rfl rfl rfl rfl ?_
                    dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                      BwenDsOutStruct.toWords, out1, bwenErrDualNonfin]; framecalc
                clear hJ
                sym =>
                  fsteps_nogrp
                  fcall hDivHi; rename_i coeffHi hCoeff
                  fsteps_nogrp
                  fcall hMulHi; rename_i nEta hNEta
                  fsteps_nogrp
                  fcall hDivHi; rename_i etaN hEtaN
                  fsteps_nogrp
                  fcall hSubLo; rename_i oneMcLo h1mc
                  fsteps_nogrp
                  fstep
                  ftactic =>
                    have hFail2 : J () m' := by
                      apply hJ () m'; sym => fsteps; tactic =>
                        refine hFail { out1 with errCode :=
                          bwenErrDualNonfin } _ rfl rfl rfl rfl rfl rfl rfl ?_
                        dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                          BwenDsOutStruct.toWords, out1, bwenErrDualNonfin]; framecalc
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      fcall hDivHi; rename_i inv1mcHi hInv1mc
                      fsteps_nogrp
                      fcall hMulHi; rename_i ctHi hCt
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hFail3 : J () m' := by
                          apply hJ () m'; sym => fsteps; tactic =>
                            refine hFail { out1 with errCode :=
                              bwenErrDualNonfin } _ rfl rfl rfl rfl rfl rfl rfl ?_
                            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                              BwenDsOutStruct.toWords, out1, bwenErrDualNonfin]; framecalc
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            let out2 : BwenDsOutStruct :=
                              { out1 with inv_1mc_hi := inv1mcHi, ct_hi := ctHi, eta_n := etaN }
                            refine hQ true out2 _ rfl rfl rfl rfl rfl rfl rfl ?_ fun _ => ?_
                            · dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                BwenDsOutMem,
                                BwenDsOutStruct.toWords, out2, out1]; framecalc
                            · have htauF : f64IsFinite tauHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hinvF : f64IsFinite inv1mcHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hetaNF : f64IsFinite etaN = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hctF : f64IsFinite ctHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hdenF : f64IsFinite denomLo = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have h1mcF : f64IsFinite oneMcLo = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hdenPos : 0 < f64ValRat denomLo :=
                                (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                              have h1mcPos : 0 < f64ValRat oneMcLo :=
                                (fcmpLeaf_gt_zero_iff h1mcF).mp (by assumption)
                              obtain ⟨_, hhiF, _, hthAll, _, hnormLe⟩ := hok rfl
                              obtain ⟨_, _, htauNN, htauSq⟩ := hTau htauF
                              obtain ⟨_, _, _, hinvLe⟩ := hInv1mc hinvF
                              obtain ⟨hcoeffF, _, hctLe⟩ := hCt hctF
                              obtain ⟨hnuF, _, _, hcoeffLe⟩ := hCoeff hcoeffF
                              obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hEtaN hetaNF
                              obtain ⟨_, _, hnuLe⟩ := hNu hnuF
                              obtain ⟨_, _, hdenLe⟩ := hDen hdenF
                              obtain ⟨_, _, hnEtaLe⟩ := hNEta hnEtaF
                              obtain ⟨_, _, h1mcLe⟩ := h1mc h1mcF
                              have hnfExact :=
                                uitofp64_exact_lt_2_53 ps.n.toNat
                                  (by unfold bwenMaxDim at hnM; omega)
                              change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat
                                0x3CA0000000000000#64 ≤
                                f64ValRat nuHi at hnuLe
                              change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat 1#64 ≤
                                f64ValRat nEta at hnEtaLe
                              rw [hnfExact.2, f64ValRat_u64] at hnuLe
                              rw [hnfExact.2, f64ValRat_ivEta] at hnEtaLe
                              have h1Eq : f64ValRat (4607182418800017408 : BitVec 64) = 1 :=
                                f64ValRat_one
                              rw [h1Eq] at hdenLe h1mcLe hinvLe
                              have hetaNLe' : ((ps.n.toNat : Rat) * eta64) / f64ValRat denomLo ≤
                                f64ValRat etaN := by
                                have hnEta1 : (ps.n.toNat : Rat) * eta64 ≤ f64ValRat nEta := by
                                  have h0 : (0 : Rat) ≤ (ps.n.toNat : Rat) := Rat.natCast_nonneg
                                  have he0 : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
                                  have := Rat.mul_nonneg h0 he0; grind
                                have hmul := Rat.mul_le_mul_of_nonneg_right hnEta1
                                  (rat_div_nonneg (a := (1 : Rat)) (by decide) hdenPos)
                                have he1 : ((ps.n.toNat : Rat) * eta64) * (1 / f64ValRat denomLo) =
                                    ((ps.n.toNat : Rat) * eta64) / f64ValRat denomLo := by grind
                                have he2 : f64ValRat nEta * (1 / f64ValRat denomLo) =
                                    f64ValRat nEta / f64ValRat denomLo := by grind
                                rw [he1, he2] at hmul
                                exact Rat.le_trans hmul hetaNLe
                              have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
                                Rat.le_trans (rat_div_nonneg (a :=
                                  (1 : Rat)) (by decide) h1mcPos) hinvLe
                              have hnuNN : 0 ≤ f64ValRat nuHi :=
                                Rat.le_trans
                                  (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuLe
                              have hcoeffNN : 0 ≤ f64ValRat coeffHi :=
                                Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeffLe
                              have hctNN : 0 ≤ f64ValRat ctHi :=
                                Rat.le_trans (Rat.mul_nonneg hcoeffNN htauNN) hctLe
                              have hetaNN : 0 ≤ f64ValRat etaN :=
                                Rat.le_trans (rat_div_nonneg
                                  (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos))
                                    hdenPos) hetaNLe'
                              exact ⟨hthL, hthAll, hinvF, hinvNN, hctF, hctNN, hetaNF, hetaNN,
                                tauHi, nuHi, denomLo, coeffHi, oneMcLo, htauF, htauNN,
                                Rat.le_trans hnormLe htauSq, hnuLe, hdenLe, hdenPos, hcoeffLe,
                                  hetaNLe',
                                h1mcLe, h1mcPos, hinvLe, hctLe⟩

public theorem bwen_ds_dual_fit_lo_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, bwenDsDualFitLoSpec xs m Q X →
      Func.wp Γ bwen_ds_dual_fit_lo_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, thetaWs, out0, R, hm, hMeta, hthL, hQ⟩
  unfold Func.wp bwen_ds_dual_fit_lo_body
  rcases hMeta with ⟨hn1, hnM, _, _, _, _, _, _, _, _, _, _, _, hyL, _, _, _, _, _, _, _⟩
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hFail : ∀ (out' : BwenDsOutStruct) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
      Q (ivNInfBits, ()) m' := fun out' m' hme hm' =>
    hQ ivNInfBits out' m' hme hm' (fun h => by rw [f64IsFinite_ninf] at h; cases h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 thetaPtr thetaWs ⋆ array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
        out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
        out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn,
        out0.pScreenOut, out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
          R) mem := by
    unfold ProbMem BwenProbMem BwenDsOutMem BwenProbStruct.toWords BwenDsOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
          ∀ k, k < i.toNat → f64IsFinite (thetaWs.getD k 0#64) = true)
        (fun (i, ()) => ps.n.toNat - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp
                 tactic => exact ⟨Nat.zero_le _, fun _ hk => by rw [bv64_toNat_zero] at hk; omega⟩)
        (fun J1 (i, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hiLe, hthFin⟩
      sym =>
        fsteps_nogrp
        · tactic =>
            have hiLt : i.toNat < ps.n.toNat := by assumption
            have hi1 := bv64_add1_toNat i (by omega)
            rw [hi1]; omega
        · tactic =>
            have hiLt : i.toNat < ps.n.toNat := by assumption
            have hi1 := bv64_add1_toNat i (by omega)
            refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
            rw [hi1] at hk
            by_cases hki : k < i.toNat
            · exact hthFin k hki
            · obtain rfl : k = i.toNat := by omega
              rw [← getElem_eq_getD thetaWs 0#64 (by omega) rfl]
              exact (f64IsFinite_iff_expMask _).mpr (by assumption)
        · tactic =>
            refine hFail { out0 with errCode := bwenErrDualNonfin } _
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
              BwenDsOutStruct.toWords, bwenErrDualNonfin]
            framecalc
        · -- Call `iv_dot_f64(y, theta, n, &out->tmp_lo, &out->tmp_hi)`
          ftactic =>
            have hmD : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                 array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                 array64 (outPtr + 48#64)
                   [out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
                    out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi,
                    out0.pCacheCn, out0.pScreenOut, out0.screenBase, out0.certified,
                    out0.screenedCount, out0.errCode] ⋆ R)) mem := by
              have h1 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr out0 ⋆ R) mem := by
                dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                  BwenDsOutStruct.toWords]
                exact sep_cast hmU (by ac_rfl)
              rw [bwenDsOutMem_split_tmp] at h1; exact sep_cast h1 (by ac_rfl)
            refine head_wp_call (vs :=
              (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
              (hDot _ mem _ X ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _,
                hmD, fun mR hmR =>
                  ⟨⟨BwenProbMem probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                        array64 ps.pLo pb.loWs ⋆
                      array64 ps.pHi pb.hiWs ⋆
                      (if ps.nGroups = 0#64 then emp
                       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                            array64 ps.pGroupW pb.gWws) ⋆
                      array64 thetaPtr thetaWs ⋆
                      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                      array64 (outPtr + 48#64)
                        [out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
                         out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi,
                         out0.pCacheCn, out0.pScreenOut, out0.screenBase, out0.certified,
                         out0.screenedCount, out0.errCode] ⋆ R,
                    by dsimp only; unfold ProbMem at hmR; exact sep_cast hmR (by ac_rfl)⟩,
                   ⟨ProbMem probPtr ps pb ⋆
                      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                      array64 (outPtr + 48#64)
                        [out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
                         out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi,
                         out0.pCacheCn, out0.pScreenOut, out0.screenBase, out0.certified,
                         out0.screenedCount, out0.errCode] ⋆ R,
                    by dsimp only; exact sep_cast hmR (by ac_rfl)⟩⟩,
                hyL, hthL, hn58, fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
            let out1 : BwenDsOutStruct := { out0 with tmp_lo := ytLo, tmp_hi := ytHi }
            have hm1Full : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr out1 ⋆ R) m1 := by
              rw [bwenDsOutMem_split_tmp]; dsimp only [out1] at hm1 ⊢
              exact sep_cast hm1 (by ac_rfl)
            have hm1U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                (if ps.nGroups = 0#64 then emp
                 else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                      array64 ps.pGroupW pb.gWws) ⋆
                array64 thetaPtr thetaWs ⋆
                  array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                  out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
                    out1.partial_conj_hi,
                  out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo, out1.pCacheVhi,
                    out1.pCacheCn,
                  out1.pScreenOut, out1.screenBase, out1.certified, out1.screenedCount,
                    out1.errCode] ⋆ R) m1 := by
              unfold ProbMem BwenProbMem BwenDsOutMem BwenProbStruct.toWords
                BwenDsOutStruct.toWords at hm1Full
              exact sep_cast hm1Full (by ac_rfl)
            clear hmD hmU hm1
            cases ok1
            · clear hm1Full
              sym =>
                fsteps
                tactic =>
                  refine hFail { out1 with errCode := bwenErrDualNonfin } _
                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
                  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                    BwenDsOutStruct.toWords, out1, bwenErrDualNonfin]; framecalc
            clear hm1Full
            sym =>
              fsteps
              ftactic =>
                have hm1Full' : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr out1 ⋆ R) m1 := by
                  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                    BwenDsOutStruct.toWords
                  exact sep_cast hm1U (by ac_rfl)
                have hmN : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                    cell64 (outPtr + 40#64) out1.tmp_hi ⋆ array64 thetaPtr thetaWs ⋆
                    (ProbMem probPtr ps pb ⋆
                     array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out1.inv_1mc_hi, out1.ct_hi, out1.eta_n, out1.partial_conj_hi,
                        out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo, out1.pCacheVhi,
                        out1.pCacheCn, out1.pScreenOut, out1.screenBase, out1.certified,
                        out1.screenedCount, out1.errCode] ⋆ R)) m1 := by
                  rw [bwenDsOutMem_split_tmp] at hm1Full'; exact sep_cast hm1Full' (by ac_rfl)
                clear hm1Full' hm1U
                refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hNorm _ m1 _ X ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _,
                    hmN, hthL, hn58, fun ok2 ttLo ttHi m2 hm2 hok2 => ?_⟩)
                let out2 : BwenDsOutStruct := { out1 with tmp_lo := ttLo, tmp_hi := ttHi }
                have hm2Full : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr out2 ⋆ R) m2 := by
                  rw [bwenDsOutMem_split_tmp]; dsimp only [out2] at hm2 ⊢
                  exact sep_cast hm2 (by ac_rfl)
                have hm2U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                  ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
                    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    (if ps.nGroups = 0#64 then emp
                     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                          array64 ps.pGroupW pb.gWws) ⋆
                    array64 thetaPtr thetaWs ⋆
                      array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
                      out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
                        out2.partial_conj_hi,
                      out2.partial_reg_hi, out2.pS4, out2.pA2_4, out2.pCacheVlo, out2.pCacheVhi,
                        out2.pCacheCn,
                      out2.pScreenOut, out2.screenBase, out2.certified, out2.screenedCount,
                        out2.errCode] ⋆ R) m2 := by
                  unfold ProbMem BwenProbMem BwenDsOutMem BwenProbStruct.toWords
                    BwenDsOutStruct.toWords at hm2Full
                  exact sep_cast hm2Full (by ac_rfl)
                clear hmN hm2
                cases ok2
                · clear hm2Full
                  sym =>
                    fsteps
                    tactic =>
                      refine hFail { out2 with errCode := bwenErrDualNonfin } _
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
                      dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                        BwenDsOutStruct.toWords, out2, out1, bwenErrDualNonfin]; framecalc
                clear hm2Full
                sym =>
                  fsteps_nogrp
                  fcall hMulHi; rename_i halfTt hHalfTt
                  fsteps_nogrp
                  fcall hSubLo; rename_i fitLo hFitLo
                  fsteps_nogrp
                  · tactic =>
                      have hm2F' : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                          BwenDsOutMem outPtr out2 ⋆ R) m2 := by
                        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                          BwenDsOutStruct.toWords
                        exact sep_cast hm2U (by ac_rfl)
                      refine hQ fitLo out2 m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                        hm2F' fun hfitF => ?_
                      obtain ⟨_, _, _, hytLe, _⟩ := hok1 rfl
                      obtain ⟨_, _, _, hthAll, _, httGe⟩ := hok2 rfl
                      obtain ⟨_, hhtF, hsub⟩ := hFitLo hfitF
                      obtain ⟨_, _, hmul⟩ := hHalfTt hhtF
                      have hhalf : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                        f64ValRat_half
                      rw [hhalf] at hmul
                      refine ⟨hthAll, fun P hVal => ?_⟩
                      have hPn : ps.n.toNat = P.n := hVal.1
                      have hY := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      have hdotEq : dot (fun i : Fin ps.n.toNat =>
                        f64ValRat (pb.yWs.getD i.val 0#64))
                          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                          dot P.y (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) := by
                        unfold dot
                        have hf : ∀ k (hk1 : k < ps.n.toNat) (hk2 : k < P.n),
                            f64ValRat (pb.yWs.getD k 0#64) * f64ValRat (thetaWs.getD k 0#64) =
                            P.y ⟨k, hk2⟩ * f64ValRat (thetaWs.getD k 0#64) := fun k _ hk2 => by
                          rw [(hY ⟨k, hk2⟩).2]
                        have hEqFn : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 →
                          Rat) (f2 : Fin m2 → Rat),
                            (∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) →
                            finSum f1 = finSum f2 := by
                          intro m1 m2 hm f1 f2 hall; subst hm
                          exact finSum_congr fun i => hall i.val i.isLt i.isLt
                        exact hEqFn hPn _ _ hf
                      have hnsEq : normSq (fun i : Fin ps.n.toNat =>
                        f64ValRat (thetaWs.getD i.val 0#64)) =
                          normSq (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) := by
                        unfold normSq
                        have hEqFn : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 →
                          Rat) (f2 : Fin m2 → Rat),
                            (∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) →
                            finSum f1 = finSum f2 := by
                          intro m1 m2 hm f1 f2 hall; subst hm
                          exact finSum_congr fun i => hall i.val i.isLt i.isLt
                        exact hEqFn hPn _ _ fun _ _ _ => rfl
                      rw [hdotEq] at hytLe; rw [hnsEq] at httGe
                      grind
                  · tactic =>
                      refine hFail { out2 with errCode := bwenErrDualNonfin } _
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
                      dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                        BwenDsOutStruct.toWords, out2, out1, bwenErrDualNonfin]; framecalc

public theorem bwen_ds_enclose_col_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenDsEncloseColSpec xs m Q X →
      Func.wp Γ bwen_ds_enclose_col_body xs m Q X := by
  rintro ⟨s, a2, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  unfold Func.wp bwen_ds_enclose_col_body
  have hmU : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
      out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
      out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn,
      out0.pScreenOut, out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
        R) mem := hm
  clear hm
  have hFail : ∀ m',
    (BwenDsOutMem outPtr { out0 with tmp_lo := ivNInfBits, tmp_hi := ivPInfBits } ⋆ R) m' →
      Q (ivPInfBits, ()) m' := fun m' hm' =>
    hQ ivPInfBits { out0 with tmp_lo := ivNInfBits, tmp_hi := ivPInfBits } m'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hm'
      (fun h => by rw [f64IsFinite_pinf] at h; cases h)
  sym =>
    fsteps
    fcall hAddHi; rename_i sum1 hSum1
    fsteps
    fcall hMulHi; rename_i a2Hi hA2Hi
    fsteps
    fcall hSqrtHi; rename_i cnHi hCnHi
    fsteps
    fcall hMulHi; rename_i ctCn hCtCn
    fsteps
    fcall hAddHi; rename_i errHi hErrHi
    fsteps
    fcall hSubLo; rename_i vLo hVLo
    fsteps
    fcall hAddHi; rename_i vHi hVHi
    fsteps
    all_goals ftactic =>
      try (refine hFail _ ?_;
           dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, ivNInfBits, ivPInfBits]; framecalc)
    · tactic =>
        have hcnF : f64IsFinite cnHi = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
        have hvLoF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
        have hvHiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
        obtain ⟨_, herrF, hloLe⟩ := hVLo hvLoF
        obtain ⟨_, _, hhiGe⟩ := hVHi hvHiF
        obtain ⟨hctCnF, _, herrLe⟩ := hErrHi herrF
        obtain ⟨_, _, hctCnLe⟩ := hCtCn hctCnF
        obtain ⟨ha2HiF, _, hcnNN, hcnSq⟩ := hCnHi hcnF
        obtain ⟨_, hsum1F, ha2HiLe⟩ := hA2Hi ha2HiF
        obtain ⟨_, _, hsum1Le⟩ := hSum1 hsum1F
        let out' : BwenDsOutStruct := { out0 with tmp_lo := vLo, tmp_hi := vHi }
        refine hQ cnHi out' _
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_ fun _ =>
          ⟨hvLoF, hvHiF, hcnNN, fun hInvNN _ =>
            ⟨errHi, herrF,
             Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsum1Le hInvNN) ha2HiLe)
               hcnSq,
             by grind, hloLe, hhiGe⟩⟩
        dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, out']; framecalc

public theorem bwen_ds_enclose_cache_wp (Γ : Env)
    (hEnc : Γ.Has "bwen_ds_enclose_col" bwenDsEncloseColSpec) :
    ∀ xs m Q X, bwenDsEncloseCacheSpec xs m Q X →
      Func.wp Γ bwen_ds_enclose_cache_body xs m Q X := by
  rintro ⟨s, a2, j, outPtr, ⟨⟩⟩ mem Q X ⟨out0, vloWs, vhiWs, cnWs, R, hm, hLen, hQ⟩
  unfold Func.wp bwen_ds_enclose_cache_body
  let Rcache : Mem 64 → Prop :=
    if out0.pCacheVlo = 0#64 then emp
    else array64 out0.pCacheVlo vloWs ⋆ array64 out0.pCacheVhi vhiWs ⋆ array64 out0.pCacheCn cnWs
  sym =>
    fsteps
    ftactic =>
      refine head_wp_call (vs := (s, a2, outPtr, ())) rfl
        (hEnc _ mem _ X ⟨out0, Rcache ⋆ R, sep_cast hm (by dsimp only [Rcache]; ac_rfl),
          fun cn out1 m1 hme hrad hscr hreg1 hm1 hcn => ?_⟩)
      dsimp only at hm1
      have hm1U : (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
          out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n, out1.partial_conj_hi,
          out1.partial_reg_hi, out1.pS4, out1.pA2_4, out1.pCacheVlo, out1.pCacheVhi, out1.pCacheCn,
          out1.pScreenOut, out1.screenBase, out1.certified, out1.screenedCount, out1.errCode] ⋆
            Rcache ⋆ R) m1 := by
        unfold BwenDsOutMem BwenDsOutStruct.toWords at hm1; exact sep_cast hm1 (by ac_rfl)
      clear hm hm1
      sym =>
        fsteps_nogrp
        · -- `iv_is_finite(cn)`: check `out->cache_vlo != NULL`
          ftactic =>
            have hcnF : f64IsFinite cn = true := (f64IsFinite_iff_expMask cn).mpr (by assumption)
            obtain ⟨hvLoF, hvHiF, hcnNN, hBd⟩ := hcn hcnF
            have hPost : ∀ vlo' vhi' cn' m',
                vlo'.length = vloWs.length → vhi'.length = vhiWs.length → cn'.length = cnWs.length →
                (BwenDsOutMem outPtr out1 ⋆
                  (if out0.pCacheVlo = 0#64 then emp
                   else array64 out0.pCacheVlo vlo' ⋆ array64 out0.pCacheVhi vhi' ⋆
                        array64 out0.pCacheCn cn') ⋆ R) m' →
                Q (true, ()) m' := fun vlo' vhi' cn' m' hl1 hl2 hl3 hm' =>
              hQ true out1 vlo' vhi' cn' m' hme hreg1 hl1 hl2 hl3 hm' fun _ =>
                ⟨hvLoF, hvHiF, fun h1 h2 =>
                  let ⟨errHi, herrF, hcaSq, herrLe, hloLe, hhiGe⟩ := hBd h1 h2
                  ⟨errHi, cn, herrF, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩⟩
            by_cases hc0 : out0.pCacheVlo = 0#64
            · have h1 : out1.pCacheVlo = 0#64 := hme.2.2.2.2.2.1.trans hc0
              sym =>
                fsteps
                tactic =>
                  refine hPost vloWs vhiWs cnWs m1 rfl rfl rfl ?_
                  dsimp only [Rcache] at hm1U; unfold BwenDsOutMem BwenDsOutStruct.toWords
                  exact hm1U
            · have h1 : out1.pCacheVlo ≠ 0#64 := fun he => hc0 (hme.2.2.2.2.2.1.symm.trans he)
              obtain ⟨hjL, hvhiL, hcnL⟩ := hLen hc0
              dsimp only [Rcache] at hm1U
              simp only [hc0, ↓reduceIte] at hm1U
              rw [← hme.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.2.1] at hm1U
              sym =>
                fsteps
                tactic =>
                  refine hPost (vloWs.set j.toNat out1.tmp_lo) (vhiWs.set j.toNat out1.tmp_hi)
                    (cnWs.set j.toNat cn) _ (by simp) (by simp) (by simp) ?_
                  simp only [hc0, ↓reduceIte]
                  rw [← hme.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.2.1]
                  dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords]; framecalc
        · -- `!iv_is_finite(cn)` -> return false
          tactic =>
            let outE : BwenDsOutStruct := { out1 with errCode := bwenErrDualNonfin }
            refine hQ false outE vloWs vhiWs cnWs _
              ⟨hme.1, hme.2.1, hme.2.2.1, hme.2.2.2.1, hme.2.2.2.2.1, hme.2.2.2.2.2.1,
               hme.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.2⟩
              hreg1 rfl rfl rfl ?_ (fun h => nomatch h)
            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]
            change (array64 outPtr _ ⋆ Rcache ⋆ R) _
            framecalc

public theorem bwen_ds_finalize_gap_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenDsFinalizeGapSpec xs m Q X →
      Func.wp Γ bwen_ds_finalize_gap_body xs m Q X := by
  rintro ⟨pHi, dLo, tol, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  unfold Func.wp bwen_ds_finalize_gap_body
  have hmU : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi,
      out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi,
      out0.partial_reg_hi, out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn,
      out0.pScreenOut, out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
        R) mem := hm
  clear hm
  let outE : BwenDsOutStruct := { out0 with
    P_hi := pHi, D_lo := dLo, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, errCode := bwenErrDualNonfin }
  have hFailE : ∀ m', (BwenDsOutMem outPtr outE ⋆ R) m' → Q (false, ()) m' := fun m' hm' =>
    hQ false outE m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGap
    fsteps_nogrp
    fstep
    ftactic =>
      have hJfail : ∀ m1,
          (array64 outPtr [dLo, pHi, out0.gap_hi, out0.rad_hi,
            out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi, out0.eta_n,
            out0.partial_conj_hi, out0.partial_reg_hi, out0.pS4, out0.pA2_4,
            out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
            out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m1 →
          J () m1 := by
        intro m1 hm1
        apply hJ () m1
        sym =>
          fsteps
          tactic =>
            refine hFailE _ ?_
            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE, ivPInfBits, bwenErrDualNonfin]
            framecalc
      clear hJ
      sym =>
        fsteps_nogrp
        · fcall hMulHi; rename_i twoG hTwoG
          fsteps_nogrp
          fcall hSqrtHi; rename_i radHi hRad
          fsteps_nogrp
          · tactic =>
              have hgapF : f64IsFinite gapHi = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hgapNN : 0 ≤ f64ValRat gapHi := (fcmpLeaf_ge_zero_iff hgapF).mp (by assumption)
              obtain ⟨hpF, hdF, hsub⟩ := hGap hgapF
              let outOk : BwenDsOutStruct := { out0 with
                P_hi := pHi, D_lo := dLo, gap_hi := gapHi, rad_hi := radHi,
                certified := 1#64, errCode := bwenErrOk }
              refine hQ true outOk _
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ fun _ =>
                ⟨rfl, rfl, rfl, rfl, hgapF, hgapNN, hpF, hdF, hsub, fun htolF =>
                  (fcmpLeaf_eq_rat_le hgapF htolF).mp (by assumption)⟩
              dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outOk, bwenErrOk]; framecalc
          · tactic =>
              let outHi : BwenDsOutStruct := { out0 with
                P_hi := pHi, D_lo := dLo, gap_hi := gapHi, rad_hi := radHi,
                certified := 0#64, errCode := bwenErrGapAboveTol }
              refine hQ false outHi _
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ (fun h => nomatch h)
              dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outHi, bwenErrGapAboveTol]
              framecalc
        · tactic => assumption
        · tactic => assumption

#assert_std3 bwen_ds_prob_bytes_size_wp
#assert_std3 bwen_ds_parse_prob_bytes_wp
#assert_std3 bwen_ds_validate_meta_wp
#assert_std3 bwen_ds_validate_col_meta_wp
#assert_std3 bwen_ds_coord_reg_hi_wp
#assert_std3 bwen_ds_setup_dual_ctx_wp
#assert_std3 bwen_ds_dual_fit_lo_wp
#assert_std3 bwen_ds_enclose_col_wp
#assert_std3 bwen_ds_enclose_cache_wp
#assert_std3 bwen_ds_finalize_gap_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.MetaAndScalar
