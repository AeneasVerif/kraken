/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec

/-!
# Cached `Expr.Data`/`Level.Data` Invariants & Pure Soundness Proofs (`Core/ProofsData.lean`)

Zero-`sorry`, `<= std3` mathematical soundness proofs for `LK-2b`:
1. **Bit-Field Projection & App-Data Equivalence** (`lkLevelMkData`, `lkExprMkData`,
   `lkExprMkAppData_eq_mkData`).
2. **Cached `Level.Data` Invariant** (`lkLevel_data_invariant`) and **Cached `Expr.Data`
   Invariant** (`lkExpr_data_invariant`) linking every constructor's 64-bit cached metadata
   (`looseBVarRange`, `hasFVar`, `hasExprMVar`, `hasLevelMVar`, `hasLevelParam`, `approxDepth`)
   to pure structural predicates on `LkLevel` / `LkExpr`.
3. **Short-Circuit Soundness** for `liftLooseBVarsPure`, `lowerLooseBVarsPure`,
   `instantiatePure` (`instantiate` & `instantiate_rev`), `abstractPure`, `instantiateLParamsPure`,
   and `LkLevel.substParams` against pure structural substitution.
4. **`Level` Semantic Soundness**: `mkMax`, `mkIMax`, `isNeverZero`, `isAlwaysZero`, `geqCore`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsData

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Core.Spec

public section

/-! ## 1. Bit-Field Projection & `lkExprMkAppData` Equivalence -/

private theorem bv64_bit_lt_pow {w : BitVec 64} {k i : Nat} (hw : w.toNat < 2 ^ k) (hge : k ≤ i) :
    w.getLsbD i = false := by
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hge))
  · exact BitVec.getLsbD_of_ge w i (by omega)

private theorem bv32_bit_lt_pow {w : BitVec 32} {k i : Nat} (hw : w.toNat < 2 ^ k) (hge : k ≤ i) :
    w.getLsbD i = false := by
  by_cases hi : i < 32
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hge))
  · exact BitVec.getLsbD_of_ge w i (by omega)

private theorem bv64_mask_bit_lt {k i : Nat} (hk : k ≤ 64) (hi : i < k) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = true := by
  rw [BitVec.getLsbD_ofNat]
  simp only [show i < 64 by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem bv64_mask_bit_ge {k i : Nat} (hk : k ≤ 64) (hge : k ≤ i) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = false :=
  bv64_bit_lt_pow (k := k) (by
    rw [BitVec.toNat_ofNat]
    have h1 : 2 ^ k - 1 < 2 ^ 64 := Nat.lt_of_lt_of_le
      (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) hge

private theorem bv64_shl_one_bit (s i : Nat) (hs : s < 64) :
    ((1#64 : BitVec 64) <<< s).getLsbD i = decide (i = s) := by
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < s
    · simp [hi, hlt, show i ≠ s by omega]
    · by_cases heq : i = s
      · subst heq; simp [hi]
      · have h0 := bv64_bit_lt_pow (w := 1#64) (k := 1) (i := i - s) (by decide) (by omega)
        simp [hi, hlt, heq, h0]
  · rw [BitVec.getLsbD_of_ge ((1#64 : BitVec 64) <<< s) i (by omega)]
    simp [show i ≠ s by omega]

private theorem bv64_getBit_eq_one_iff (x : BitVec 64) (k : Nat) (_hk : k < 64) :
    (((x >>> k) &&& 1#64) == 1#64) = x.getLsbD k := by
  have heq : ((x >>> k) &&& 1#64) = if x.getLsbD k then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    cases j with
    | zero =>
      cases hx : x.getLsbD k <;> simp [hx]
    | succ m =>
      have h0 := bv64_bit_lt_pow (w := 1#64) (k := 1) (i := m + 1) (by decide) (by omega)
      cases x.getLsbD k <;> simp [BitVec.getLsbD_and, h0]
  rw [heq]; cases x.getLsbD k <;> rfl

theorem lkLvlDataHash_mkData (h : BitVec 64) (dp : Nat) (hm hp : Bool) :
    lkLvlDataHash (lkLevelMkData h dp hm hp) = h &&& 0xFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkLvlDataHash lkLevelMkData
  dsimp only
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h32 : i < 32
  · have hm32 : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = true :=
      bv64_mask_bit_lt (k := 32) (by decide) h32
    have h40 :
        (BitVec.ofNat 64 (if dp > lkLevelMaxDepth then lkLevelMaxDepth else dp) <<< 40).getLsbD i =
          false := by
      rw [BitVec.getLsbD_shiftLeft]; simp [show i < 40 by omega]
    have h1 : ((1#64 : BitVec 64) <<< 32).getLsbD i = false := by
      rw [bv64_shl_one_bit 32 i (by decide)]; simp [show i ≠ 32 by omega]
    have h2 : ((1#64 : BitVec 64) <<< 33).getLsbD i = false := by
      rw [bv64_shl_one_bit 33 i (by decide)]; simp [show i ≠ 33 by omega]
    cases hm <;> cases hp <;>
      simp only [Bool.false_eq_true, eq_self, ite_true, ite_false,
        BitVec.getLsbD_zero, hm32, h40, h1, h2, Bool.and_true, Bool.or_false]
  · have hm32 : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = false :=
      bv64_mask_bit_ge (k := 32) (by decide) (by omega)
    simp [hm32]

theorem lkLvlDataHasMVar_mkData (h : BitVec 64) (dp : Nat) (hm hp : Bool) :
    lkLvlDataHasMVar (lkLevelMkData h dp hm hp) = hm := by
  unfold lkLvlDataHasMVar
  rw [bv64_getBit_eq_one_iff _ 32 (by decide)]
  unfold lkLevelMkData; dsimp only
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  have hm32 : (0xFFFFFFFF#64 : BitVec 64).getLsbD 32 = false :=
    bv64_mask_bit_ge (k := 32) (by decide) (by decide)
  have h40 :
      (BitVec.ofNat 64 (if dp > lkLevelMaxDepth then lkLevelMaxDepth else dp) <<< 40).getLsbD 32 =
        false := by
    rw [BitVec.getLsbD_shiftLeft]; simp
  have h1 : ((1#64 : BitVec 64) <<< 32).getLsbD 32 = true := by
    rw [bv64_shl_one_bit 32 32 (by decide)]; rfl
  have h2 : ((1#64 : BitVec 64) <<< 33).getLsbD 32 = false := by
    rw [bv64_shl_one_bit 33 32 (by decide)]; rfl
  cases hm <;> cases hp <;>
    simp only [Bool.false_eq_true, eq_self, ite_true, ite_false,
      BitVec.getLsbD_zero, hm32, h40, h1, h2,
      Bool.and_false, Bool.or_false, Bool.or_true]

theorem lkLvlDataHasParam_mkData (h : BitVec 64) (dp : Nat) (hm hp : Bool) :
    lkLvlDataHasParam (lkLevelMkData h dp hm hp) = hp := by
  unfold lkLvlDataHasParam
  rw [bv64_getBit_eq_one_iff _ 33 (by decide)]
  unfold lkLevelMkData; dsimp only
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  have hm32 : (0xFFFFFFFF#64 : BitVec 64).getLsbD 33 = false :=
    bv64_mask_bit_ge (k := 32) (by decide) (by decide)
  have h40 :
      (BitVec.ofNat 64 (if dp > lkLevelMaxDepth then lkLevelMaxDepth else dp) <<< 40).getLsbD 33 =
        false := by
    rw [BitVec.getLsbD_shiftLeft]; simp
  have h1 : ((1#64 : BitVec 64) <<< 32).getLsbD 33 = false := by
    rw [bv64_shl_one_bit 32 33 (by decide)]; rfl
  have h2 : ((1#64 : BitVec 64) <<< 33).getLsbD 33 = true := by
    rw [bv64_shl_one_bit 33 33 (by decide)]; rfl
  cases hm <;> cases hp <;>
    simp only [Bool.false_eq_true, eq_self, ite_true, ite_false,
      BitVec.getLsbD_zero, hm32, h40, h1, h2,
      Bool.and_false, Bool.or_false, Bool.or_true]

theorem lkLvlDataDepth_mkData_clamp (h : BitVec 64) (dp : Nat) (hm hp : Bool) :
    lkLvlDataDepth (lkLevelMkData h dp hm hp) = Nat.min dp lkLevelMaxDepth := by
  unfold lkLvlDataDepth lkLevelMkData; dsimp only
  let d : Nat := if dp > lkLevelMaxDepth then lkLevelMaxDepth else dp
  have hd_eq : d = Nat.min dp lkLevelMaxDepth := by
    dsimp [d, lkLevelMaxDepth]; unfold Nat.min
    by_cases hdp : dp > 0xFFFFFF <;> simp [hdp] <;> omega
  have hlt : d < 2 ^ 24 := by
    dsimp [d, lkLevelMaxDepth]; by_cases hdp : dp > 0xFFFFFF <;> simp [hdp] <;> omega
  have heq :
      (((h &&& 0xFFFFFFFF#64) |||
        (if hm then (1#64 <<< 32) else 0#64) |||
        (if hp then (1#64 <<< 33) else 0#64) |||
        (BitVec.ofNat 64 d <<< 40)) >>> 40) = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and]
    have hm32 : (0xFFFFFFFF#64 : BitVec 64).getLsbD (40 + i) = false :=
      bv64_mask_bit_ge (k := 32) (by decide) (by omega)
    have h1 : ((1#64 : BitVec 64) <<< 32).getLsbD (40 + i) = false := by
      rw [bv64_shl_one_bit 32 (40 + i) (by decide)]; simp [show 40 + i ≠ 32 by omega]
    have h2 : ((1#64 : BitVec 64) <<< 33).getLsbD (40 + i) = false := by
      rw [bv64_shl_one_bit 33 (40 + i) (by decide)]; simp [show 40 + i ≠ 33 by omega]
    by_cases h24 : i < 24
    · have h40 : (BitVec.ofNat 64 d <<< 40).getLsbD (40 + i) = (BitVec.ofNat 64 d).getLsbD i := by
        rw [BitVec.getLsbD_shiftLeft]
        simp [show 40 + i < 64 by omega, show ¬ (40 + i < 40) by omega,
          show 40 + i - 40 = i by omega]
      cases hm <;> cases hp <;>
        simp only [Bool.false_eq_true, eq_self, ite_true, ite_false,
          BitVec.getLsbD_zero, hm32, h1, h2, h40,
          Bool.and_false, Bool.false_or, Bool.or_false]
    · have hdp0 : (BitVec.ofNat 64 d).getLsbD i = false :=
        bv64_bit_lt_pow (k := 24)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt)
          (by omega)
      have h40 : (BitVec.ofNat 64 d <<< 40).getLsbD (40 + i) = false :=
        BitVec.getLsbD_of_ge _ _ (by omega)
      cases hm <;> cases hp <;>
        simp only [Bool.false_eq_true, eq_self, ite_true, ite_false,
          BitVec.getLsbD_zero, hdp0, hm32, h1, h2, h40,
          Bool.and_false, Bool.or_false]
  change ((((h &&& 0xFFFFFFFF#64) |||
      (if hm then (1#64 <<< 32) else 0#64) |||
      (if hp then (1#64 <<< 33) else 0#64) |||
      (BitVec.ofNat 64 d <<< 40)) >>> 40).toNat) = _
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hd_eq]

theorem lkLvlDataDepth_mkData (h : BitVec 64) (dp : Nat) (hm hp : Bool)
    (hdp : dp ≤ lkLevelMaxDepth) :
    lkLvlDataDepth (lkLevelMkData h dp hm hp) = dp := by
  rw [lkLvlDataDepth_mkData_clamp]; unfold Nat.min; omega

theorem lkDataHash_mkDataFlags (h : BitVec 32) (bvr dp : Nat) (fl : BitVec 32) :
    lkDataHash (lkExprMkDataFlags h bvr dp fl) = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkDataHash lkExprMkDataFlags
  simp [hi]

theorem lkDataHash_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool) :
    lkDataHash (lkExprMkData h bvr dp fv em lm lp) = h :=
  lkDataHash_mkDataFlags h bvr dp (lkExprFlagsWord fv em lm lp)

theorem lkDataApproxDepth_mkDataFlags (h : BitVec 32) (bvr dp : Nat) (fl : BitVec 32) :
    lkDataApproxDepth (lkExprMkDataFlags h bvr dp fl) = Nat.min dp lkExprMaxDepth := by
  unfold lkDataApproxDepth lkExprMkDataFlags
  let d : Nat := if dp > lkExprMaxDepth then lkExprMaxDepth else dp
  let b : Nat := if bvr > lkExprMaxBvr then lkExprMaxBvr else bvr
  have hd_eq : d = Nat.min dp lkExprMaxDepth := by
    dsimp [d, lkExprMaxDepth]; unfold Nat.min; by_cases hdp : dp > 255 <;> simp [hdp] <;> omega
  have hd_lt : d < 256 := by
    dsimp [d, lkExprMaxDepth]; by_cases hdp : dp > 255 <;> simp [hdp] <;> omega
  have hbv :
      (((h.setWidth 64 ||| (BitVec.ofNat 64 d <<< 32) |||
         ((fl &&& 15#32).setWidth 64 <<< 40) |||
         (BitVec.ofNat 64 b <<< 44)) >>> 32) &&& 255#64) =
      BitVec.ofNat 64 d := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · have hm8 : (255#64 : BitVec 64).getLsbD i = true :=
        bv64_mask_bit_lt (k := 8) (by decide) h8
      simp [hm8, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
        show 32 + i < 40 by omega, show 32 + i < 44 by omega, show 32 + i - 32 = i by omega]
    · have hm8 : (255#64 : BitVec 64).getLsbD i = false :=
        bv64_mask_bit_ge (k := 8) (by decide) (by omega)
      have hd0 : (BitVec.ofNat 64 d).getLsbD i = false :=
        bv64_bit_lt_pow (k := 8)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hd_lt)
          (by omega)
      simp [hm8, hd0]
  change ((((h.setWidth 64 ||| (BitVec.ofNat 64 d <<< 32) |||
      ((fl &&& 15#32).setWidth 64 <<< 40) |||
      (BitVec.ofNat 64 b <<< 44)) >>> 32) &&& 255#64).toNat) = _
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hd_eq]

theorem lkDataApproxDepth_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool) :
    lkDataApproxDepth (lkExprMkData h bvr dp fv em lm lp) = Nat.min dp 255 :=
  lkDataApproxDepth_mkDataFlags h bvr dp (lkExprFlagsWord fv em lm lp)

private theorem lkExprMkData_flag_bit (h : BitVec 32) (bvr dp : Nat) (fl : BitVec 32)
    (k : Nat) (hk : k < 4) :
    (lkExprMkDataFlags h bvr dp fl).getLsbD (40 + k) = fl.getLsbD k := by
  unfold lkExprMkDataFlags; dsimp only
  have hd_lt : (if dp > lkExprMaxDepth then lkExprMaxDepth else dp) < 256 := by
    unfold lkExprMaxDepth; by_cases hdp : dp > 255 <;> simp [hdp] <;> omega
  have hd0 : (BitVec.ofNat 64 (if dp > lkExprMaxDepth then lkExprMaxDepth else dp)).getLsbD
      (8 + k) = false :=
    bv64_bit_lt_pow (k := 8)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hd_lt) (by omega)
  have hh0 : h.getLsbD (40 + k) = false := BitVec.getLsbD_of_ge h _ (by omega)
  have hm15 : (15#32 : BitVec 32).getLsbD k = true :=
    (by decide : ∀ j : Fin 4, (15#32 : BitVec 32).getLsbD j.val = true) ⟨k, hk⟩
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, show 40 + k < 64 by omega, show ¬ (40 + k < 32) by omega,
    show ¬ (40 + k < 40) by omega, show 40 + k < 44 by omega, show 40 + k - 32 = 8 + k by omega,
    show 40 + k - 40 = k by omega, show k < 64 by omega, hd0, hh0, hm15,
    decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
    Bool.and_true, Bool.false_or, Bool.or_false]

private theorem lkExprFlagsWord_getLsbD (fv em lm lp : Bool) :
    (lkExprFlagsWord fv em lm lp).getLsbD 0 = fv ∧
    (lkExprFlagsWord fv em lm lp).getLsbD 1 = em ∧
    (lkExprFlagsWord fv em lm lp).getLsbD 2 = lm ∧
    (lkExprFlagsWord fv em lm lp).getLsbD 3 = lp := by
  cases fv <;> cases em <;> cases lm <;> cases lp <;> decide

theorem lkDataHasFVar_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool) :
    lkDataHasFVar (lkExprMkData h bvr dp fv em lm lp) = fv := by
  unfold lkDataHasFVar lkExprMkData
  rw [bv64_getBit_eq_one_iff _ 40 (by decide), lkExprMkData_flag_bit h bvr dp _ 0 (by decide)]
  exact (lkExprFlagsWord_getLsbD fv em lm lp).1

theorem lkDataHasExprMVar_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool) :
    lkDataHasExprMVar (lkExprMkData h bvr dp fv em lm lp) = em := by
  unfold lkDataHasExprMVar lkExprMkData
  rw [bv64_getBit_eq_one_iff _ 41 (by decide), lkExprMkData_flag_bit h bvr dp _ 1 (by decide)]
  exact (lkExprFlagsWord_getLsbD fv em lm lp).2.1

theorem lkDataHasLevelMVar_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool) :
    lkDataHasLevelMVar (lkExprMkData h bvr dp fv em lm lp) = lm := by
  unfold lkDataHasLevelMVar lkExprMkData
  rw [bv64_getBit_eq_one_iff _ 42 (by decide), lkExprMkData_flag_bit h bvr dp _ 2 (by decide)]
  exact (lkExprFlagsWord_getLsbD fv em lm lp).2.2.1

theorem lkDataHasLevelParam_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool) :
    lkDataHasLevelParam (lkExprMkData h bvr dp fv em lm lp) = lp := by
  unfold lkDataHasLevelParam lkExprMkData
  rw [bv64_getBit_eq_one_iff _ 43 (by decide), lkExprMkData_flag_bit h bvr dp _ 3 (by decide)]
  exact (lkExprFlagsWord_getLsbD fv em lm lp).2.2.2

theorem lkDataLooseBVarRange_mkDataFlags_clamp (h : BitVec 32) (bvr dp : Nat) (fl : BitVec 32) :
    lkDataLooseBVarRange (lkExprMkDataFlags h bvr dp fl) = Nat.min bvr lkExprMaxBvr := by
  unfold lkDataLooseBVarRange lkExprMkDataFlags; dsimp only
  let b : Nat := if bvr > lkExprMaxBvr then lkExprMaxBvr else bvr
  have hb_eq : b = Nat.min bvr lkExprMaxBvr := by
    dsimp [b, lkExprMaxBvr]; unfold Nat.min; by_cases hb : bvr > 0xFFFFF <;> simp [hb] <;> omega
  have hlt : b < 2 ^ 20 := by
    dsimp [b, lkExprMaxBvr]; by_cases hb : bvr > 0xFFFFF <;> simp [hb] <;> omega
  have hd_lt : (if dp > lkExprMaxDepth then lkExprMaxDepth else dp) < 256 := by
    unfold lkExprMaxDepth; split <;> omega
  have heq :
      ((h.setWidth 64 |||
        (BitVec.ofNat 64 (if dp > lkExprMaxDepth then lkExprMaxDepth else dp) <<< 32) |||
        ((fl &&& 15#32).setWidth 64 <<< 40) |||
        (BitVec.ofNat 64 b <<< 44)) >>> 44) = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h20 : i < 20
    · have hd0 : (BitVec.ofNat 64 (if dp > lkExprMaxDepth then lkExprMaxDepth else dp)).getLsbD
          (44 + i - 32) = false :=
        bv64_bit_lt_pow (k := 8)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hd_lt) (by omega)
      have hf0 : (15#32 : BitVec 32).getLsbD (44 + i - 40) = false :=
        bv32_bit_lt_pow (k := 4) (by decide) (by omega)
      have hh0 : h.getLsbD (44 + i) = false := BitVec.getLsbD_of_ge h _ (by omega)
      simp [show 44 + i < 64 by omega, show ¬ (44 + i < 32) by omega,
        show ¬ (44 + i < 40) by omega, show ¬ (44 + i < 44) by omega,
        show 44 + i - 44 = i by omega, hd0, hf0, hh0]
    · have hb0 : (BitVec.ofNat 64 b).getLsbD i = false :=
        bv64_bit_lt_pow (k := 20)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt) (by omega)
      simp [show ¬ (44 + i < 64) by omega, hb0]
  change (((h.setWidth 64 |||
      (BitVec.ofNat 64 (if dp > lkExprMaxDepth then lkExprMaxDepth else dp) <<< 32) |||
      ((fl &&& 15#32).setWidth 64 <<< 40) |||
      (BitVec.ofNat 64 b <<< 44)) >>> 44).toNat) = _
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hb_eq]

theorem lkDataLooseBVarRange_mkDataFlags_pos (h : BitVec 32) (bvr dp : Nat) (fl : BitVec 32)
    (hpos : 0 < bvr) :
    0 < lkDataLooseBVarRange (lkExprMkDataFlags h bvr dp fl) := by
  rw [lkDataLooseBVarRange_mkDataFlags_clamp]
  unfold lkExprMaxBvr Nat.min; omega

theorem lkDataLooseBVarRange_mkDataFlags (h : BitVec 32) (bvr dp : Nat) (fl : BitVec 32)
    (hbvr : bvr ≤ lkExprMaxBvr) :
    lkDataLooseBVarRange (lkExprMkDataFlags h bvr dp fl) = bvr := by
  rw [lkDataLooseBVarRange_mkDataFlags_clamp]; unfold Nat.min; omega

theorem lkDataLooseBVarRange_mkData (h : BitVec 32) (bvr dp : Nat) (fv em lm lp : Bool)
    (hbvr : bvr ≤ lkExprMaxBvr) :
    lkDataLooseBVarRange (lkExprMkData h bvr dp fv em lm lp) = bvr :=
  lkDataLooseBVarRange_mkDataFlags h bvr dp _ hbvr

private theorem bv64_and_255_lt (x : BitVec 64) : (x &&& 255#64).toNat < 256 := by
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem bv64_app_depth_eq (fd ad : BitVec 64) (hfd : fd.toNat < 256)
    (had : ad.toNat < 256) :
    (if (if fd.toNat > ad.toNat then fd else ad).toNat < 254
     then (if fd.toNat > ad.toNat then fd else ad) + 1#64
     else 255#64) =
    BitVec.ofNat 64
      (if Nat.max fd.toNat ad.toNat + 1 > lkExprMaxDepth
       then lkExprMaxDepth else Nat.max fd.toNat ad.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  unfold lkExprMaxDepth Nat.max
  by_cases hgt : fd.toNat > ad.toNat
  · simp only [hgt, ↓reduceIte]
    by_cases h254 : fd.toNat < 254
    · simp only [h254, ↓reduceIte, show ¬ (max fd.toNat ad.toNat + 1 > 255) by omega]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : fd.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : max fd.toNat ad.toNat + 1 < 2 ^ 64)]; omega
    · simp only [h254, ↓reduceIte]
      by_cases h255 : max fd.toNat ad.toNat + 1 > 255
      · simp [h255]
      · simp only [h255, ↓reduceIte, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 255 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : max fd.toNat ad.toNat + 1 < 2 ^ 64)]; omega
  · simp only [hgt, ↓reduceIte]
    by_cases h254 : ad.toNat < 254
    · simp only [h254, ↓reduceIte, show ¬ (max fd.toNat ad.toNat + 1 > 255) by omega]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ad.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : max fd.toNat ad.toNat + 1 < 2 ^ 64)]; omega
    · simp only [h254, ↓reduceIte]
      by_cases h255 : max fd.toNat ad.toNat + 1 > 255
      · simp [h255]
      · simp only [h255, ↓reduceIte, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 255 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : max fd.toNat ad.toNat + 1 < 2 ^ 64)]; omega

/-- Exact equivalence between fast `lkExprMkAppData` (matching `lean_expr_mk_app_data` disassembly)
and general `lkExprMkData`! -/
theorem lkExprMkAppData_eq_mkData (fData aData : BitVec 64) :
    lkExprMkAppData fData aData =
      lkExprMkData (lkMixHash32 (lkDataHash fData) (lkDataHash aData))
        (Nat.max (lkDataLooseBVarRange fData) (lkDataLooseBVarRange aData))
        (Nat.max (lkDataApproxDepth fData) (lkDataApproxDepth aData) + 1)
        (lkDataHasFVar fData || lkDataHasFVar aData)
        (lkDataHasExprMVar fData || lkDataHasExprMVar aData)
        (lkDataHasLevelMVar fData || lkDataHasLevelMVar aData)
        (lkDataHasLevelParam fData || lkDataHasLevelParam aData) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkExprMkAppData lkExprMkData lkExprMkDataFlags
    lkDataHash lkDataApproxDepth lkDataLooseBVarRange
    lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam
  dsimp only
  have hfd : ((fData >>> 32) &&& 255#64).toNat < 256 := bv64_and_255_lt _
  have had : ((aData >>> 32) &&& 255#64).toNat < 256 := bv64_and_255_lt _
  have hdEq := bv64_app_depth_eq ((fData >>> 32) &&& 255#64) ((aData >>> 32) &&& 255#64) hfd had
  have hdLt : (BitVec.ofNat 64
      (if Nat.max ((fData >>> 32) &&& 255#64).toNat ((aData >>> 32) &&& 255#64).toNat + 1 >
          lkExprMaxDepth
       then lkExprMaxDepth
       else
         Nat.max ((fData >>> 32) &&& 255#64).toNat ((aData >>> 32) &&& 255#64).toNat + 1)).toNat <
      256 := by
    rw [BitVec.toNat_ofNat]; unfold lkExprMaxDepth
    split <;> (rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hmaxBvr_le : Nat.max (fData >>> 44).toNat (aData >>> 44).toNat ≤ lkExprMaxBvr := by
    have h1 : (fData >>> 44).toNat < 2 ^ 20 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := fData.isLt; omega
    have h2 : (aData >>> 44).toNat < 2 ^ 20 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := aData.isLt; omega
    unfold lkExprMaxBvr Nat.max; omega
  have hmaxBvr_clamp :
      (if Nat.max (fData >>> 44).toNat (aData >>> 44).toNat > lkExprMaxBvr
       then lkExprMaxBvr
       else Nat.max (fData >>> 44).toNat (aData >>> 44).toNat) =
      Nat.max (fData >>> 44).toNat (aData >>> 44).toNat :=
    ite_eq_right (by omega)
  have hmaxBvr :
      (if (fData >>> 44).toNat > (aData >>> 44).toNat then fData >>> 44 else aData >>> 44) =
      BitVec.ofNat 64 (Nat.max (fData >>> 44).toNat (aData >>> 44).toNat) := by
    apply BitVec.eq_of_toNat_eq; unfold Nat.max
    by_cases h : (fData >>> 44).toNat > (aData >>> 44).toNat
    · simp only [h, ↓reduceIte]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [h, ↓reduceIte]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hflagMask : ∀ k, k < 64 →
      (0x00000F0000000000#64 : BitVec 64).getLsbD k = decide (40 ≤ k ∧ k < 44) :=
    fun k hk => (by decide : ∀ j : Fin 64,
      (0x00000F0000000000#64 : BitVec 64).getLsbD j.val = decide (40 ≤ j.val ∧ j.val < 44)) ⟨k, hk⟩
  rw [hdEq, hmaxBvr, hmaxBvr_clamp]
  by_cases h32 : i < 32
  · have hm : (0x00000F0000000000#64 : BitVec 64).getLsbD i = false := by
      rw [hflagMask i hi]; simp [show ¬ (40 ≤ i) by omega]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hm, hi, h32, show i < 40 by omega, show i < 44 by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false]
  · have hh0 : (lkMixHash32 (fData.setWidth 32) (aData.setWidth 32)).getLsbD i = false :=
      BitVec.getLsbD_of_ge _ i (by omega)
    by_cases h40 : i < 40
    · have hm : (0x00000F0000000000#64 : BitVec 64).getLsbD i = false := by
        rw [hflagMask i hi]; simp [show ¬ (40 ≤ i) by omega]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, hm, hi, h32, h40, hh0, show i < 44 by omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.false_or, Bool.or_false]
    · by_cases h44 : i < 44
      · have hm : (0x00000F0000000000#64 : BitVec 64).getLsbD i = true := by
          rw [hflagMask i hi]; simp [show 40 ≤ i by omega, h44]
        have hd0 := bv64_bit_lt_pow (k := 8) (i := i - 32) hdLt (by omega)
        have hm15 : (15#32 : BitVec 32).getLsbD (i - 40) = true :=
          (by decide : ∀ j : Fin 4, (15#32 : BitVec 32).getLsbD j.val = true) ⟨i - 40, by omega⟩
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, hm, hi, h32, h40, h44, hd0, hh0, hm15,
          show i - 40 < 64 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
          Bool.false_or, Bool.or_false]
        rw [bv64_getBit_eq_one_iff fData 40 (by decide),
            bv64_getBit_eq_one_iff aData 40 (by decide),
            bv64_getBit_eq_one_iff fData 41 (by decide),
            bv64_getBit_eq_one_iff aData 41 (by decide),
            bv64_getBit_eq_one_iff fData 42 (by decide),
            bv64_getBit_eq_one_iff aData 42 (by decide),
            bv64_getBit_eq_one_iff fData 43 (by decide),
            bv64_getBit_eq_one_iff aData 43 (by decide)]
        have hfl := lkExprFlagsWord_getLsbD
          (fData.getLsbD 40 || aData.getLsbD 40)
          (fData.getLsbD 41 || aData.getLsbD 41)
          (fData.getLsbD 42 || aData.getLsbD 42)
          (fData.getLsbD 43 || aData.getLsbD 43)
        have hi4 : i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact hfl.1.symm
        · exact hfl.2.1.symm
        · exact hfl.2.2.1.symm
        · exact hfl.2.2.2.symm
      · have hm : (0x00000F0000000000#64 : BitVec 64).getLsbD i = false := by
          rw [hflagMask i hi]; simp [h44]
        have hd0 := bv64_bit_lt_pow (k := 8) (i := i - 32) hdLt (by omega)
        have hf0 : (15#32 : BitVec 32).getLsbD (i - 40) = false :=
          bv32_bit_lt_pow (k := 4) (by decide) (by omega)
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, hm, hi, h32, h40, h44, hd0, hh0, hf0,
          show i - 40 < 64 by omega, decide_true, decide_false, Bool.not_false,
          Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]

/-! ## 2. Cached `Level.Data` & `Expr.Data` Invariant Theorems (`<= std3`) -/

/-- **Cached `Level.Data` Invariant Theorem:** For every depth-bounded `LkLevel`, the 64-bit
cached `u.data` agrees exactly with pure structural `hasMVar`, `hasParam`, and `depth`. -/
theorem lkLevel_data_invariant (u : LkLevel) (hb : u.DepthBounded) :
    lkLvlDataHasMVar u.data = u.structHasMVar ∧
    lkLvlDataHasParam u.data = u.structHasParam ∧
    lkLvlDataDepth u.data = u.structDepth := by
  induction u with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | mvar n =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam, LkLevel.structDepth]
    exact ⟨lkLvlDataHasMVar_mkData _ 0 true false,
      lkLvlDataHasParam_mkData _ 0 true false,
      lkLvlDataDepth_mkData _ 0 true false (by unfold lkLevelMaxDepth; omega)⟩
  | param n =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam, LkLevel.structDepth]
    exact ⟨lkLvlDataHasMVar_mkData _ 0 false true,
      lkLvlDataHasParam_mkData _ 0 false true,
      lkLvlDataDepth_mkData _ 0 false true (by unfold lkLevelMaxDepth; omega)⟩
  | succ u ih =>
    unfold LkLevel.DepthBounded LkLevel.structDepth at hb
    obtain ⟨hm, hp, hd⟩ := ih (by unfold LkLevel.DepthBounded; omega)
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam, LkLevel.structDepth]
    rw [hm, hp, hd]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _,
      lkLvlDataHasParam_mkData _ _ _ _,
      lkLvlDataDepth_mkData _ _ _ _ (by omega)⟩
  | max u v ihu ihv =>
    unfold LkLevel.DepthBounded LkLevel.structDepth Nat.max at hb
    obtain ⟨hmu, hpu, hdu⟩ := ihu (by unfold LkLevel.DepthBounded; omega)
    obtain ⟨hmv, hpv, hdv⟩ := ihv (by unfold LkLevel.DepthBounded; omega)
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam, LkLevel.structDepth]
    rw [hmu, hpu, hdu, hmv, hpv, hdv]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _,
      lkLvlDataHasParam_mkData _ _ _ _,
      lkLvlDataDepth_mkData _ _ _ _ (by unfold Nat.max; exact hb)⟩
  | imax u v ihu ihv =>
    unfold LkLevel.DepthBounded LkLevel.structDepth Nat.max at hb
    obtain ⟨hmu, hpu, hdu⟩ := ihu (by unfold LkLevel.DepthBounded; omega)
    obtain ⟨hmv, hpv, hdv⟩ := ihv (by unfold LkLevel.DepthBounded; omega)
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam, LkLevel.structDepth]
    rw [hmu, hpu, hdu, hmv, hpv, hdv]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _,
      lkLvlDataHasParam_mkData _ _ _ _,
      lkLvlDataDepth_mkData _ _ _ _ (by unfold Nat.max; exact hb)⟩

theorem lkExpr_structLooseBVarRange_le (e : LkExpr) (hb : e.BVarRangeBounded) :
    e.structLooseBVarRange ≤ lkExprMaxBvr := by
  induction e with
  | bvar i =>
    unfold LkExpr.BVarRangeBounded at hb
    unfold LkExpr.structLooseBVarRange; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    simp [LkExpr.structLooseBVarRange]
  | app f a ihf iha =>
    obtain ⟨hbf, hba⟩ := hb
    have := ihf hbf; have := iha hba
    unfold LkExpr.structLooseBVarRange Nat.max; omega
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    obtain ⟨hbt, hbb⟩ := hb
    have := iht hbt; have := ihb hbb
    unfold LkExpr.structLooseBVarRange Nat.max; omega
  | letE _ t v b _ iht ihv ihb =>
    obtain ⟨hbt, hbv, hbb⟩ := hb
    have := iht hbt; have := ihv hbv; have := ihb hbb
    unfold LkExpr.structLooseBVarRange Nat.max; omega
  | mdata _ e ih | proj _ _ e ih => exact ih hb

private theorem list_any_eq_of_forall {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem min_succ_255 (a : Nat) : Nat.min (Nat.min a 255 + 1) 255 = Nat.min (a + 1) 255 := by
  unfold Nat.min; omega

private theorem min_max_succ_255 (a b : Nat) :
    Nat.min (Nat.max (Nat.min a 255) (Nat.min b 255) + 1) 255 = Nat.min (Nat.max a b + 1) 255 := by
  unfold Nat.min Nat.max; omega

private theorem min_max3_succ_255 (a b c : Nat) :
    Nat.min (Nat.max (Nat.max (Nat.min a 255) (Nat.min b 255)) (Nat.min c 255) + 1) 255 =
      Nat.min (Nat.max (Nat.max a b) c + 1) 255 := by
  unfold Nat.min Nat.max; omega

/-- **THE Cached `Expr.Data` Invariant Theorem (`<= std3`, all 12 `Expr` constructors):**
Links all 6 cached fields of 64-bit `Expr.Data` (`looseBVarRange`, `hasFVar`, `hasExprMVar`,
`hasLevelMVar`, `hasLevelParam`, and clamped `approxDepth`) on every constructor to their
independent pure structural predicates on `LkExpr`! -/
theorem lkExpr_data_invariant (e : LkExpr) (hb : e.BVarRangeBounded) :
    lkDataLooseBVarRange e.data = e.structLooseBVarRange ∧
    lkDataHasFVar e.data = e.structHasFVar ∧
    lkDataHasExprMVar e.data = e.structHasExprMVar ∧
    lkDataHasLevelMVar e.data = e.structHasLevelMVar ∧
    lkDataHasLevelParam e.data = e.structHasLevelParam ∧
    lkDataApproxDepth e.data = Nat.min e.structApproxDepth 255 := by
  induction e with
  | bvar i =>
    have hi : i + 1 ≤ lkExprMaxBvr := by unfold LkExpr.BVarRangeBounded at hb; omega
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    exact ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ hi,
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _,
      lkDataApproxDepth_mkData _ _ _ _ _ _ _⟩
  | fvar _ | mvar _ | lit _ =>
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    exact ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ (Nat.zero_le _),
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _,
      lkDataApproxDepth_mkData _ _ _ _ _ _ _⟩
  | sort u =>
    obtain ⟨hlm, hlp, _⟩ := lkLevel_data_invariant u hb
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    rw [hlm, hlp]
    exact ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ (Nat.zero_le _),
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _,
      lkDataApproxDepth_mkData _ _ _ _ _ _ _⟩
  | const n us =>
    have hlm : us.any (fun u => lkLvlDataHasMVar u.data) = us.any LkLevel.structHasMVar :=
      list_any_eq_of_forall us _ _ (fun u hu => (lkLevel_data_invariant u (hb u hu)).1)
    have hlp : us.any (fun u => lkLvlDataHasParam u.data) = us.any LkLevel.structHasParam :=
      list_any_eq_of_forall us _ _ (fun u hu => (lkLevel_data_invariant u (hb u hu)).2.1)
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    rw [hlm, hlp]
    exact ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ (Nat.zero_le _),
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _,
      lkDataApproxDepth_mkData _ _ _ _ _ _ _⟩
  | app f a ihf iha =>
    obtain ⟨hbf, hba⟩ := hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ihf hbf
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := iha hba
    have hle : Nat.max f.structLooseBVarRange a.structLooseBVarRange ≤ lkExprMaxBvr :=
      lkExpr_structLooseBVarRange_le (.app f a) ⟨hbf, hba⟩
    simp only [LkExpr.data, lkExprMkAppData_eq_mkData, LkExpr.structLooseBVarRange,
      LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structHasLevelParam, LkExpr.structApproxDepth]
    rw [f1, f2, f3, f4, f5, f6, a1, a2, a3, a4, a5, a6]
    refine ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ hle,
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _, ?_⟩
    rw [lkDataApproxDepth_mkData, min_max_succ_255]
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    obtain ⟨hbt, hbb⟩ := hb
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := iht hbt
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ihb hbb
    have hle : Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1) ≤ lkExprMaxBvr :=
      lkExpr_structLooseBVarRange_le (.lam n t b bi) ⟨hbt, hbb⟩
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    rw [t1, t2, t3, t4, t5, t6, b1, b2, b3, b4, b5, b6]
    refine ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ hle,
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _, ?_⟩
    rw [lkDataApproxDepth_mkData, min_max_succ_255]
  | letE n t v b nd iht ihv ihb =>
    obtain ⟨hbt, hbv, hbb⟩ := hb
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := iht hbt
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := ihv hbv
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ihb hbb
    have hle :
        Nat.max (Nat.max t.structLooseBVarRange v.structLooseBVarRange)
          (b.structLooseBVarRange - 1) ≤ lkExprMaxBvr :=
      lkExpr_structLooseBVarRange_le (.letE n t v b nd) ⟨hbt, hbv, hbb⟩
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    rw [t1, t2, t3, t4, t5, t6, v1, v2, v3, v4, v5, v6, b1, b2, b3, b4, b5, b6]
    refine ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ hle,
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _, ?_⟩
    rw [lkDataApproxDepth_mkData, min_max3_succ_255]
  | mdata _ e ih | proj _ _ e ih =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih hb
    have hle : e.structLooseBVarRange ≤ lkExprMaxBvr := lkExpr_structLooseBVarRange_le e hb
    simp only [LkExpr.data, LkExpr.structLooseBVarRange, LkExpr.structHasFVar,
      LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam,
      LkExpr.structApproxDepth]
    rw [e1, e2, e3, e4, e5, e6]
    refine ⟨lkDataLooseBVarRange_mkData _ _ _ _ _ _ _ hle,
      lkDataHasFVar_mkData _ _ _ _ _ _ _,
      lkDataHasExprMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelMVar_mkData _ _ _ _ _ _ _,
      lkDataHasLevelParam_mkData _ _ _ _ _ _ _, ?_⟩
    rw [lkDataApproxDepth_mkData, min_succ_255]

/-! ## 3. Short-Circuit Soundness Theorems (Against Pure Substitution) -/

private theorem nat_max_le_split {a b s : Nat} (h : Nat.max a b ≤ s) : a ≤ s ∧ b ≤ s := by
  unfold Nat.max at h; omega

theorem liftLooseBVarsPure_shortCircuit (e : LkExpr) (s d : Nat)
    (h : e.structLooseBVarRange ≤ s ∨ d = 0) :
    e.liftLooseBVarsPure s d = e := by
  induction e generalizing s with
  | bvar i =>
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hle : i + 1 ≤ s := by rcases h with h1 | h0; exact h1; exact absurd h0 hd
      simp [show ¬ (s ≤ i) by omega]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.liftLooseBVarsPure; split <;> rfl
  | app f a ihf iha =>
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hle : Nat.max f.structLooseBVarRange a.structLooseBVarRange ≤ s := by
        rcases h with h1 | h0; exact h1; exact absurd h0 hd
      have ⟨hf, ha⟩ := nat_max_le_split hle
      rw [ihf s (Or.inl hf), iha s (Or.inl ha)]
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hle : Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1) ≤ s := by
        rcases h with h1 | h0; exact h1; exact absurd h0 hd
      have ⟨ht, hb⟩ := nat_max_le_split hle
      rw [iht s (Or.inl ht), ihb (s + 1) (Or.inl (by omega))]
  | letE n t v b nd iht ihv ihb =>
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hle : Nat.max (Nat.max t.structLooseBVarRange v.structLooseBVarRange)
          (b.structLooseBVarRange - 1) ≤ s := by
        rcases h with h1 | h0; exact h1; exact absurd h0 hd
      have ⟨htv, hb⟩ := nat_max_le_split hle
      have ⟨ht, hv⟩ := nat_max_le_split htv
      rw [iht s (Or.inl ht), ihv s (Or.inl hv), ihb (s + 1) (Or.inl (by omega))]
  | mdata md e ih | proj sn idx e ih =>
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]; rw [ih s h]

theorem liftLooseBVarsPure_data_shortCircuit (e : LkExpr) (hb : e.BVarRangeBounded) (s d : Nat)
    (h : lkDataLooseBVarRange e.data ≤ s ∨ d = 0) :
    e.liftLooseBVarsPure s d = e := by
  rw [(lkExpr_data_invariant e hb).1] at h
  exact liftLooseBVarsPure_shortCircuit e s d h

theorem lowerLooseBVarsPure_shortCircuit (e : LkExpr) (s d : Nat)
    (h : e.structLooseBVarRange ≤ s ∨ d = 0 ∨ s < d) :
    e.lowerLooseBVarsPure s d = e := by
  induction e generalizing s with
  | bvar i =>
    unfold LkExpr.lowerLooseBVarsPure
    by_cases hsd : d = 0 ∨ s < d
    · simp [hsd]
    · simp only [hsd, ↓reduceIte]
      have hle : i + 1 ≤ s := by rcases h with h1 | h2; exact h1; exact absurd h2 hsd
      simp [show ¬ (s ≤ i) by omega]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.lowerLooseBVarsPure; split <;> rfl
  | app f a ihf iha =>
    unfold LkExpr.lowerLooseBVarsPure
    by_cases hsd : d = 0 ∨ s < d
    · simp [hsd]
    · simp only [hsd, ↓reduceIte]
      have hle : Nat.max f.structLooseBVarRange a.structLooseBVarRange ≤ s := by
        rcases h with h1 | h2; exact h1; exact absurd h2 hsd
      have ⟨hf, ha⟩ := nat_max_le_split hle
      rw [ihf s (Or.inl hf), iha s (Or.inl ha)]
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    unfold LkExpr.lowerLooseBVarsPure
    by_cases hsd : d = 0 ∨ s < d
    · simp [hsd]
    · simp only [hsd, ↓reduceIte]
      have hle : Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1) ≤ s := by
        rcases h with h1 | h2; exact h1; exact absurd h2 hsd
      have ⟨ht, hb⟩ := nat_max_le_split hle
      rw [iht s (Or.inl ht), ihb (s + 1) (Or.inl (by omega))]
  | letE n t v b nd iht ihv ihb =>
    unfold LkExpr.lowerLooseBVarsPure
    by_cases hsd : d = 0 ∨ s < d
    · simp [hsd]
    · simp only [hsd, ↓reduceIte]
      have hle : Nat.max (Nat.max t.structLooseBVarRange v.structLooseBVarRange)
          (b.structLooseBVarRange - 1) ≤ s := by
        rcases h with h1 | h2; exact h1; exact absurd h2 hsd
      have ⟨htv, hb⟩ := nat_max_le_split hle
      have ⟨ht, hv⟩ := nat_max_le_split htv
      rw [iht s (Or.inl ht), ihv s (Or.inl hv), ihb (s + 1) (Or.inl (by omega))]
  | mdata md e ih | proj sn idx e ih =>
    unfold LkExpr.lowerLooseBVarsPure
    by_cases hsd : d = 0 ∨ s < d
    · simp [hsd]
    · simp only [hsd, ↓reduceIte]; rw [ih s h]

theorem lowerLooseBVarsPure_data_shortCircuit (e : LkExpr) (hb : e.BVarRangeBounded) (s d : Nat)
    (h : lkDataLooseBVarRange e.data ≤ s ∨ d = 0 ∨ s < d) :
    e.lowerLooseBVarsPure s d = e := by
  rw [(lkExpr_data_invariant e hb).1] at h
  exact lowerLooseBVarsPure_shortCircuit e s d h

theorem instantiatePure_shortCircuit (e : LkExpr) (off : Nat) (subst : List LkExpr) (rev : Bool)
    (h : e.structLooseBVarRange ≤ off ∨ subst = []) :
    e.instantiatePure off subst rev = e := by
  induction e generalizing off with
  | bvar i =>
    unfold LkExpr.instantiatePure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      have hle : i + 1 ≤ off := by rcases h with h1 | h0; exact h1; exact absurd h0 hne
      simp [show i < off by omega]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.instantiatePure; split <;> rfl
  | app f a ihf iha =>
    unfold LkExpr.instantiatePure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      have hle : Nat.max f.structLooseBVarRange a.structLooseBVarRange ≤ off := by
        rcases h with h1 | h0; exact h1; exact absurd h0 hne
      have ⟨hf, ha⟩ := nat_max_le_split hle
      rw [ihf off (Or.inl hf), iha off (Or.inl ha)]
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    unfold LkExpr.instantiatePure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      have hle : Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1) ≤ off := by
        rcases h with h1 | h0; exact h1; exact absurd h0 hne
      have ⟨ht, hb⟩ := nat_max_le_split hle
      rw [iht off (Or.inl ht), ihb (off + 1) (Or.inl (by omega))]
  | letE n t v b nd iht ihv ihb =>
    unfold LkExpr.instantiatePure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      have hle : Nat.max (Nat.max t.structLooseBVarRange v.structLooseBVarRange)
          (b.structLooseBVarRange - 1) ≤ off := by
        rcases h with h1 | h0; exact h1; exact absurd h0 hne
      have ⟨htv, hb⟩ := nat_max_le_split hle
      have ⟨ht, hv⟩ := nat_max_le_split htv
      rw [iht off (Or.inl ht), ihv off (Or.inl hv), ihb (off + 1) (Or.inl (by omega))]
  | mdata md e ih | proj sn idx e ih =>
    unfold LkExpr.instantiatePure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; rw [ih off h]

theorem instantiatePure_data_shortCircuit (e : LkExpr) (hb : e.BVarRangeBounded)
    (off : Nat) (subst : List LkExpr) (rev : Bool)
    (h : lkDataLooseBVarRange e.data ≤ off ∨ subst = []) :
    e.instantiatePure off subst rev = e := by
  rw [(lkExpr_data_invariant e hb).1] at h
  exact instantiatePure_shortCircuit e off subst rev h

theorem abstractPure_shortCircuit (e : LkExpr) (off : Nat) (subst : List LkExpr)
    (h : (e.structHasFVar = false ∧ e.structHasExprMVar = false) ∨ subst = []) :
    e.abstractPure off subst = e := by
  induction e generalizing off with
  | fvar _ =>
    unfold LkExpr.abstractPure
    rcases h with ⟨hf, _⟩ | rfl
    · simp [LkExpr.structHasFVar] at hf
    · rfl
  | mvar _ =>
    unfold LkExpr.abstractPure
    rcases h with ⟨_, hm⟩ | rfl
    · simp [LkExpr.structHasExprMVar] at hm
    · rfl
  | bvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.abstractPure; split <;> rfl
  | app f a ihf iha =>
    unfold LkExpr.abstractPure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      rcases h with ⟨hf, hm⟩ | h0
      · simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hf hm
        rw [ihf off (Or.inl ⟨hf.1, hm.1⟩), iha off (Or.inl ⟨hf.2, hm.2⟩)]
      · exact absurd h0 hne
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    unfold LkExpr.abstractPure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      rcases h with ⟨hf, hm⟩ | h0
      · simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hf hm
        rw [iht off (Or.inl ⟨hf.1, hm.1⟩), ihb (off + 1) (Or.inl ⟨hf.2, hm.2⟩)]
      · exact absurd h0 hne
  | letE n t v b nd iht ihv ihb =>
    unfold LkExpr.abstractPure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hne : subst ≠ [] := by intro h0; subst h0; simp at hs
      rcases h with ⟨hf, hm⟩ | h0
      · simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hf hm
        rw [iht off (Or.inl ⟨hf.1.1, hm.1.1⟩), ihv off (Or.inl ⟨hf.1.2, hm.1.2⟩),
          ihb (off + 1) (Or.inl ⟨hf.2, hm.2⟩)]
      · exact absurd h0 hne
  | mdata md e ih | proj sn idx e ih =>
    unfold LkExpr.abstractPure
    by_cases hs : subst.isEmpty = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; rw [ih off h]

theorem abstractPure_data_shortCircuit (e : LkExpr) (hb : e.BVarRangeBounded)
    (off : Nat) (subst : List LkExpr)
    (h : (lkDataHasFVar e.data = false ∧ lkDataHasExprMVar e.data = false) ∨ subst = []) :
    e.abstractPure off subst = e := by
  have inv := lkExpr_data_invariant e hb
  rw [inv.2.1, inv.2.2.1] at h
  exact abstractPure_shortCircuit e off subst h

theorem lkLevel_substParams_shortCircuit (u : LkLevel) (ps : List LkName) (vs : List LkLevel)
    (h : u.structHasParam = false) :
    u.substParams ps vs = u := by
  unfold LkLevel.substParams; simp [h]

theorem lkLevel_substParams_data_shortCircuit (u : LkLevel) (hb : u.DepthBounded)
    (ps : List LkName) (vs : List LkLevel) (h : lkLvlDataHasParam u.data = false) :
    u.substParams ps vs = u := by
  rw [(lkLevel_data_invariant u hb).2.1] at h
  exact lkLevel_substParams_shortCircuit u ps vs h

private theorem list_map_id_of_any_false (us : List LkLevel) (ps : List LkName)
    (vs : List LkLevel) (h : us.any LkLevel.structHasParam = false) :
    us.map (fun u => u.substParams ps vs) = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons]
    rw [lkLevel_substParams_shortCircuit u ps vs h.1, ih h.2]

theorem instantiateLParamsPure_shortCircuit (e : LkExpr) (ps : List LkName) (vs : List LkLevel)
    (h : e.structHasLevelParam = false ∨ ps = [] ∨ vs = []) :
    e.instantiateLParamsPure ps vs = e := by
  by_cases hps : ps = []
  · subst hps; unfold LkExpr.instantiateLParamsPure; rfl
  · by_cases hvs : vs = []
    · subst hvs; unfold LkExpr.instantiateLParamsPure; simp
    · have hpv : ¬ (ps.isEmpty = true ∨ vs.isEmpty = true) := by
        rintro (h1 | h2)
        · exact hps (List.isEmpty_iff.mp h1)
        · exact hvs (List.isEmpty_iff.mp h2)
      have hlp : e.structHasLevelParam = false := by
        rcases h with h1 | h2 | h3; exact h1; exact absurd h2 hps; exact absurd h3 hvs
      induction e with
      | sort u =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]; dsimp only
        rw [lkLevel_substParams_shortCircuit u ps vs hlp]
      | const n us =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]; dsimp only
        rw [list_map_id_of_any_false us ps vs hlp]
      | bvar _ | fvar _ | mvar _ | lit _ =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]
      | app f a ihf iha =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]; dsimp only
        simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hlp
        rw [ihf (Or.inl hlp.1) hlp.1, iha (Or.inl hlp.2) hlp.2]
      | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]; dsimp only
        simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hlp
        rw [iht (Or.inl hlp.1) hlp.1, ihb (Or.inl hlp.2) hlp.2]
      | letE n t v b nd iht ihv ihb =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]; dsimp only
        simp only [LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hlp
        rw [iht (Or.inl hlp.1.1) hlp.1.1, ihv (Or.inl hlp.1.2) hlp.1.2, ihb (Or.inl hlp.2) hlp.2]
      | mdata md e ih | proj sn idx e ih =>
        unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv]; dsimp only
        rw [ih (Or.inl hlp) hlp]

theorem instantiateLParamsPure_data_shortCircuit (e : LkExpr) (hb : e.BVarRangeBounded)
    (ps : List LkName) (vs : List LkLevel)
    (h : lkDataHasLevelParam e.data = false ∨ ps = [] ∨ vs = []) :
    e.instantiateLParamsPure ps vs = e := by
  rw [(lkExpr_data_invariant e hb).2.2.2.2.1] at h
  exact instantiateLParamsPure_shortCircuit e ps vs h

/-! ## 4. `Level` Semantic Soundness (`mkMax`, `mkIMax`, `isNeverZero`, `geqCore`) -/

theorem lkLevel_eval_getOffset (ρ : LkName → Nat) (u : LkLevel) :
    u.eval ρ = u.getLevelOffset.eval ρ + u.getOffset := by
  induction u with
  | succ u ih =>
    simp only [LkLevel.eval, LkLevel.getLevelOffset, LkLevel.getOffset]; omega
  | zero | max _ _ | imax _ _ | param _ | mvar _ =>
    simp [LkLevel.getLevelOffset, LkLevel.getOffset]

theorem lkLevel_isExplicit_eval (ρ : LkName → Nat) (u : LkLevel) (h : u.isExplicit = true) :
    u.eval ρ = u.getOffset := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [LkLevel.isExplicit, Bool.and_eq_true] at h
    simp only [LkLevel.eval, LkLevel.getOffset]
    rw [ih h.2]
  | max _ _ | imax _ _ | param _ | mvar _ =>
    simp [LkLevel.isExplicit] at h

theorem lkLevel_isNeverZero_sem (ρ : LkName → Nat) (u : LkLevel) (h : u.isNeverZero = true) :
    0 < u.eval ρ := by
  induction u with
  | zero | param _ | mvar _ => simp [LkLevel.isNeverZero] at h
  | succ _ => simp [LkLevel.eval]
  | max u v ihu ihv =>
    simp only [LkLevel.isNeverZero, Bool.or_eq_true] at h
    simp only [LkLevel.eval, Nat.max]
    rcases h with hu | hv
    · have := ihu hu; omega
    · have := ihv hv; omega
  | imax u v _ ihv =>
    simp only [LkLevel.isNeverZero] at h
    have hv := ihv h
    simp only [LkLevel.eval, lkNatIMax, Nat.max]
    have hne : v.eval ρ ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

theorem lkLevel_isAlwaysZero_sem (ρ : LkName → Nat) (u : LkLevel) (h : u.isAlwaysZero = true) :
    u.eval ρ = 0 := by
  induction u with
  | zero => rfl
  | succ _ | param _ | mvar _ => simp [LkLevel.isAlwaysZero] at h
  | max u v ihu ihv =>
    simp only [LkLevel.isAlwaysZero, Bool.and_eq_true] at h
    simp [LkLevel.eval, ihu h.1, ihv h.2]
  | imax u v _ ihv =>
    simp only [LkLevel.isAlwaysZero] at h
    simp [LkLevel.eval, lkNatIMax, ihv h]

theorem lkLevel_subsumes_sem (ρ : LkName → Nat) (u v : LkLevel) (h : u.subsumes v = true) :
    v.eval ρ ≤ u.eval ρ := by
  unfold LkLevel.subsumes at h
  split at h
  · rename_i hexp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
    rw [lkLevel_isExplicit_eval ρ v hexp.1, lkLevel_eval_getOffset ρ u]; omega
  · cases u with
    | max u1 u2 =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      simp only [LkLevel.eval, Nat.max]
      rcases h with rfl | rfl <;> omega
    | zero | succ _ | imax _ _ | param _ | mvar _ => simp at h

theorem lkLevel_mkMax_sem (ρ : LkName → Nat) (u v : LkLevel) :
    (LkLevel.mkMax u v).eval ρ = Nat.max (u.eval ρ) (v.eval ρ) := by
  unfold LkLevel.mkMax
  by_cases heq : (u == v) = true
  · simp only [heq, ↓reduceIte]; rw [beq_iff_eq.mp heq]; unfold Nat.max; omega
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : (u == .zero) = true
    · simp only [hu0, ↓reduceIte]; rw [beq_iff_eq.mp hu0]; simp [LkLevel.eval]
    · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
      by_cases hv0 : (v == .zero) = true
      · simp only [hv0, ↓reduceIte]; rw [beq_iff_eq.mp hv0]; simp [LkLevel.eval]
      · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
        by_cases hsu : u.subsumes v = true
        · simp only [hsu, ↓reduceIte]
          have := lkLevel_subsumes_sem ρ u v hsu; unfold Nat.max; omega
        · simp only [hsu, Bool.false_eq_true, ↓reduceIte]
          by_cases hsv : v.subsumes u = true
          · simp only [hsv, ↓reduceIte]
            have := lkLevel_subsumes_sem ρ v u hsv; unfold Nat.max; omega
          · simp only [hsv, Bool.false_eq_true, ↓reduceIte]
            by_cases hbase : (u.getLevelOffset == v.getLevelOffset) = true
            · simp only [hbase, ↓reduceIte]
              have hb := beq_iff_eq.mp hbase
              have hu := lkLevel_eval_getOffset ρ u
              have hv := lkLevel_eval_getOffset ρ v
              rw [hb] at hu
              by_cases hge : u.getOffset ≥ v.getOffset
              · simp only [hge, ↓reduceIte, Nat.max]; omega
              · simp only [hge, ↓reduceIte, Nat.max]; omega
            · simp [hbase, LkLevel.eval]

theorem lkLevel_mkIMax_sem (ρ : LkName → Nat) (u v : LkLevel) :
    (LkLevel.mkIMax u v).eval ρ = lkNatIMax (u.eval ρ) (v.eval ρ) := by
  unfold LkLevel.mkIMax
  by_cases hnz : v.isNeverZero = true
  · simp only [hnz, ↓reduceIte, lkLevel_mkMax_sem, lkNatIMax]
    have hv := lkLevel_isNeverZero_sem ρ v hnz
    simp [show v.eval ρ ≠ 0 by omega]
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    by_cases hv0 : (v == .zero) = true
    · simp only [hv0, ↓reduceIte]; rw [beq_iff_eq.mp hv0]; simp [LkLevel.eval, lkNatIMax]
    · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
      by_cases hu01 : (u == .zero || u == .succ .zero) = true
      · simp only [hu01, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at hu01
        rcases hu01 with rfl | rfl
        · simp only [LkLevel.eval, lkNatIMax]
          by_cases h : v.eval ρ = 0 <;> simp [h]
        · simp only [LkLevel.eval, lkNatIMax]
          by_cases h : v.eval ρ = 0
          · simp [h]
          · simp only [h, ↓reduceIte, Nat.max]; omega
      · simp only [hu01, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : (u == v) = true
        · simp only [heq, ↓reduceIte]; rw [beq_iff_eq.mp heq]
          simp only [lkNatIMax]
          by_cases h : v.eval ρ = 0 <;> simp [h]
        · simp [heq, LkLevel.eval]

private theorem lkLevel_k_leaf_sem (ρ : LkName → Nat) (u v : LkLevel)
    (h : ((u.getLevelOffset == v.getLevelOffset || v.getLevelOffset == .zero) &&
      decide (u.getOffset ≥ v.getOffset)) = true) :
    v.eval ρ ≤ u.eval ρ := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hu := lkLevel_eval_getOffset ρ u
  have hv := lkLevel_eval_getOffset ρ v
  rcases h.1 with hb | hz
  · rw [hb] at hu; omega
  · rw [hz] at hv; simp only [LkLevel.eval] at hv; omega

private theorem nat_max_le_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  unfold Nat.max; omega

private theorem nat_le_max_left {a b c : Nat} (h : a ≤ b) : a ≤ Nat.max b c := by
  unfold Nat.max; omega

private theorem nat_le_max_right {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c := by
  unfold Nat.max; omega

private theorem nat_imax_le_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    lkNatIMax a b ≤ c := by
  unfold lkNatIMax; split; exact Nat.zero_le _; exact nat_max_le_of_le ha hb

/-- **Semantic soundness of `LkLevel.geqCore`:** if `u.geqCore v = true`, then `v.eval ρ ≤ u.eval ρ`
under EVERY universe variable valuation `ρ : LkName → Nat`! -/
theorem lkLevel_geqCore_sem (ρ : LkName → Nat) (u v : LkLevel)
    (h : u.geqCore v = true) : v.eval ρ ≤ u.eval ρ := by
  unfold LkLevel.geqCore at h
  by_cases heq : (u == v) = true
  · rw [beq_iff_eq.mp heq]; exact Nat.le_refl _
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    cases u with
    | max u1 u2 =>
      cases v with
      | zero => simp [LkLevel.eval]
      | max v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_max_le_of_le
          (lkLevel_geqCore_sem ρ (.max u1 u2) v1 h.1)
          (lkLevel_geqCore_sem ρ (.max u1 u2) v2 h.2)
      | imax v1 v2 =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with (h1 | h2) | ⟨h3, h4⟩
        · exact nat_le_max_left (lkLevel_geqCore_sem ρ u1 (.imax v1 v2) h1)
        · exact nat_le_max_right (lkLevel_geqCore_sem ρ u2 (.imax v1 v2) h2)
        · exact nat_imax_le_of_le
            (lkLevel_geqCore_sem ρ (.max u1 u2) v1 h3)
            (lkLevel_geqCore_sem ρ (.max u1 u2) v2 h4)
      | succ _ | param _ | mvar _ =>
        simp only [Bool.or_eq_true] at h
        rcases h with (h1 | h2) | hk
        · exact nat_le_max_left (lkLevel_geqCore_sem ρ u1 _ h1)
        · exact nat_le_max_right (lkLevel_geqCore_sem ρ u2 _ h2)
        · exact lkLevel_k_leaf_sem ρ (.max u1 u2) _ hk
    | imax u1 u2 =>
      cases v with
      | zero => simp [LkLevel.eval]
      | max v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_max_le_of_le
          (lkLevel_geqCore_sem ρ (.imax u1 u2) v1 h.1)
          (lkLevel_geqCore_sem ρ (.imax u1 u2) v2 h.2)
      | succ _ | imax _ _ | param _ | mvar _ =>
        have h2 := lkLevel_geqCore_sem ρ u2 _ h
        simp only [LkLevel.eval, lkNatIMax]
        by_cases h0 : u2.eval ρ = 0
        · rw [h0] at h2; simp only [h0, ↓reduceIte]; exact h2
        · simp only [h0, ↓reduceIte]; exact nat_le_max_right h2
    | succ u' =>
      cases v with
      | zero => simp [LkLevel.eval]
      | max v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_max_le_of_le
          (lkLevel_geqCore_sem ρ (.succ u') v1 h.1)
          (lkLevel_geqCore_sem ρ (.succ u') v2 h.2)
      | succ v' =>
        have ih := lkLevel_geqCore_sem ρ u' v' h
        simp only [LkLevel.eval]; omega
      | imax v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_imax_le_of_le
          (lkLevel_geqCore_sem ρ (.succ u') v1 h.1)
          (lkLevel_geqCore_sem ρ (.succ u') v2 h.2)
      | param _ | mvar _ => exact lkLevel_k_leaf_sem ρ (.succ u') _ h
    | zero =>
      cases v with
      | zero => simp [LkLevel.eval]
      | max v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_max_le_of_le
          (lkLevel_geqCore_sem ρ .zero v1 h.1)
          (lkLevel_geqCore_sem ρ .zero v2 h.2)
      | imax v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_imax_le_of_le
          (lkLevel_geqCore_sem ρ .zero v1 h.1)
          (lkLevel_geqCore_sem ρ .zero v2 h.2)
      | succ _ | param _ | mvar _ => exact lkLevel_k_leaf_sem ρ .zero _ h
    | param n =>
      cases v with
      | zero => simp [LkLevel.eval]
      | max v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_max_le_of_le
          (lkLevel_geqCore_sem ρ (.param n) v1 h.1)
          (lkLevel_geqCore_sem ρ (.param n) v2 h.2)
      | imax v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_imax_le_of_le
          (lkLevel_geqCore_sem ρ (.param n) v1 h.1)
          (lkLevel_geqCore_sem ρ (.param n) v2 h.2)
      | succ _ | param _ | mvar _ => exact lkLevel_k_leaf_sem ρ (.param n) _ h
    | mvar n =>
      cases v with
      | zero => simp [LkLevel.eval]
      | max v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_max_le_of_le
          (lkLevel_geqCore_sem ρ (.mvar n) v1 h.1)
          (lkLevel_geqCore_sem ρ (.mvar n) v2 h.2)
      | imax v1 v2 =>
        simp only [Bool.and_eq_true] at h
        exact nat_imax_le_of_le
          (lkLevel_geqCore_sem ρ (.mvar n) v1 h.1)
          (lkLevel_geqCore_sem ρ (.mvar n) v2 h.2)
      | succ _ | param _ | mvar _ => exact lkLevel_k_leaf_sem ρ (.mvar n) _ h
termination_by sizeOf u + sizeOf v

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsData
