/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Configuration Arithmetic & Invariant Lemmas (`Proofs.Config.Basic`)

Pure `BitVec 64`, encoding/decoding, and `M6ExtOk` / `cfgWordOfExt` lemmas shared across
`Kissat.Proofs.Config.*` (`0` `Src.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Config

public section

/-! ## 1. Initialization Bit & `cfgHasFlag` Simplification -/

theorem bit63_cfgFlagInit : cfgFlagInit[63] = true := by decide

theorem or_cfgFlagInit_and_eq_zero (x : BitVec 64) :
    ((x ||| cfgFlagInit) &&& cfgFlagInit == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have h63 := congrArg (fun b : BitVec 64 => b[63]) h
  simp [BitVec.getElem_and, BitVec.getElem_or, bit63_cfgFlagInit] at h63

theorem cfgFlagInit_or_and_eq_zero (x : BitVec 64) :
    ((cfgFlagInit ||| x) &&& cfgFlagInit == 0#64) = false := by
  rw [BitVec.or_comm]
  exact or_cfgFlagInit_and_eq_zero x

theorem cfgDecodeWm4_zero : cfgDecodeWm4 0#64 = cfgDefault := by decide

theorem cfgDefault_and_init_eq_zero : ((cfgDefault &&& cfgFlagInit) == 0#64) = false := by
  decide

theorem cfgWordOfExt_and_init_eq_zero (ext : List (BitVec 64)) :
    ((cfgWordOfExt ext &&& cfgFlagInit) == 0#64) = false := by
  unfold cfgWordOfExt
  split
  · unfold cfgDecodeWm4
    split
    · exact cfgDefault_and_init_eq_zero
    · exact cfgFlagInit_or_and_eq_zero _
  · exact cfgDefault_and_init_eq_zero

theorem cfgHasFlag_cfgWordOfExt (ext : List (BitVec 64)) (flag : BitVec 64) :
    cfgHasFlag (cfgWordOfExt ext) flag = ((cfgWordOfExt ext &&& flag) != 0#64) := by
  unfold cfgHasFlag
  rw [cfgWordOfExt_and_init_eq_zero]
  rfl

theorem cfgStableVal_cfgWordOfExt (ext : List (BitVec 64)) :
    cfgStableVal (cfgWordOfExt ext) =
      if (cfgWordOfExt ext &&& cfgFlagStableOnly) != 0#64 then cfgStablePlainVal
      else if (cfgWordOfExt ext &&& cfgFlagFocusedOnly) != 0#64 then cfgStableUnsatVal
      else cfgStableDefaultVal := by
  simp [cfgStableVal, cfgHasFlag_cfgWordOfExt]

theorem cfgTargetVal_cfgWordOfExt (ext : List (BitVec 64)) :
    cfgTargetVal (cfgWordOfExt ext) =
      if (cfgWordOfExt ext &&& cfgFlagTargetSat) != 0#64 then cfgTargetSatVal
      else cfgTargetDefault := by
  simp [cfgTargetVal, cfgHasFlag_cfgWordOfExt]

theorem cfgRestartintVal_cfgWordOfExt (ext : List (BitVec 64)) :
    cfgRestartintVal (cfgWordOfExt ext) =
      if (cfgWordOfExt ext &&& cfgFlagRestartintSat) != 0#64 then cfgRestartintSatVal
      else cfgRestartintDefault := by
  simp [cfgRestartintVal, cfgHasFlag_cfgWordOfExt]

/-! ## 2. Watermark Read/Write Invariants -/

theorem m6WmCfg_idx_eq : m6WWmBase + (4#64).toNat = m6WmCfgIdx := by decide

theorem m6WmCfg_lt_eight : (4#64).toNat < 8 := by decide

theorem cfgDecodeWm4_of_wmGet {ext ext' : List (BitVec 64)}
    (hExt : M6ExtOk ext)
    (hEq : M6ExtInitOk ext → ext' = ext)
    (hZero : ¬ M6ExtInitOk ext → ∀ j, 26 ≤ j → j < 32 → ext'[j]? = some 0#64) :
    cfgDecodeWm4 (ext'[m6WWmBase + (4#64).toNat]?.getD 0#64) = cfgWordOfExt ext := by
  by_cases hInit : M6ExtInitOk ext
  · rw [hEq hInit, m6WmCfg_idx_eq]
    unfold cfgWordOfExt
    simp only [hInit.2, ↓reduceIte]
  · have hNotMagic : ext[0]? ≠ some m6ExtMagic := fun h0 => hInit ⟨hExt, h0⟩
    have hZ : ext'[m6WWmBase + (4#64).toNat]? = some 0#64 :=
      hZero hInit (m6WWmBase + (4#64).toNat) (by decide) (by decide)
    rw [hZ]
    unfold cfgWordOfExt
    simp only [hNotMagic, ↓reduceIte]
    exact cfgDecodeWm4_zero

theorem wmGet_rawWm4 {ext ext' : List (BitVec 64)}
    (hExt : M6ExtOk ext)
    (hEq : M6ExtInitOk ext → ext' = ext)
    (hZero : ¬ M6ExtInitOk ext → ∀ j, 26 ≤ j → j < 32 → ext'[j]? = some 0#64) :
    ext'[m6WWmBase + (4#64).toNat]?.getD 0#64 = cfgRawWm4 ext := by
  by_cases hInit : M6ExtInitOk ext
  · rw [hEq hInit, m6WmCfg_idx_eq]
    unfold cfgRawWm4
    simp only [hInit.2, ↓reduceIte]
  · have hNotMagic : ext[0]? ≠ some m6ExtMagic := fun h0 => hInit ⟨hExt, h0⟩
    have hZ : ext'[m6WWmBase + (4#64).toNat]? = some 0#64 :=
      hZero hInit (m6WWmBase + (4#64).toNat) (by decide) (by decide)
    rw [hZ]
    unfold cfgRawWm4
    simp only [hNotMagic, ↓reduceIte]
    rfl

/-! ## 3. Preset Encoding/Decoding Round-Trip -/

private theorem getLsbD_m6WmCfgLoMask (k : Nat) (hk : 18 ≤ k) :
    m6WmCfgLoMask.getLsbD k = false := by
  have ht : Nat.testBit 0x3FFFF k = false := by
    apply Nat.testBit_lt_two_pow
    have : 2 ^ 18 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [m6WmCfgLoMask, BitVec.getLsbD_ofNat]
  simp [ht]

private theorem getLsbD_m6WmCfgBitsMask (i : Nat) (hi : i < 64) :
    m6WmCfgBitsMask.getLsbD i = decide (i < 19) := by
  rw [m6WmCfgBitsMask, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h19 : i < 19
  · simp only [h19, decide_true]
    have ht : Nat.testBit (2 ^ 19 - 1) i = true := by
      rw [Nat.testBit_two_pow_sub_one]
      simp [h19]
    simpa using ht
  · simp only [h19, decide_false]
    have hge : 19 ≤ i := by omega
    apply Nat.testBit_lt_two_pow
    have : 2 ^ 19 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    omega

private theorem getLsbD_cfgFlagInit (i : Nat) (hi : i < 64) :
    cfgFlagInit.getLsbD i = decide (i = 63) := by
  have hval : cfgFlagInit = BitVec.ofNat 64 (2 ^ 63) := by decide
  rw [hval, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i = 63
  · subst h; simp
  · simp [h, Ne.symm h]

theorem cfgDecodeWm4_encodeWm4 (old preset : BitVec 64) (hOk : CfgPresetOk preset) :
    cfgDecodeWm4 (cfgEncodeWm4 old preset) = preset := by
  unfold cfgDecodeWm4 cfgEncodeWm4
  rw [or_cfgFlagInit_and_eq_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask := congrArg (fun b => b.getLsbD i) hOk.1
  have hInit := congrArg (fun b => b.getLsbD i) hOk.2
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and,
    getLsbD_cfgFlagInit i hi, getLsbD_m6WmCfgBitsMask i hi] at hMask hInit
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, m6WmCfgShift]
  by_cases h19 : i < 19
  · have hsum : 18 + i < 64 := by omega
    have hlo : m6WmCfgLoMask.getLsbD (18 + i) = false :=
      getLsbD_m6WmCfgLoMask (18 + i) (by omega)
    have hfi : cfgFlagInit.getLsbD (18 + i) = false := by
      rw [getLsbD_cfgFlagInit (18 + i) hsum]
      simp [show 18 + i ≠ 63 by omega]
    have hi63 : i ≠ 63 := by omega
    simp only [Nat.add_sub_cancel_left]
    rw [hlo, hfi, getLsbD_cfgFlagInit i hi, getLsbD_m6WmCfgBitsMask i hi]
    simp [h19, hi63, hsum, show ¬ (18 + i < 18) by omega]
  · by_cases hi63 : i = 63
    · subst hi63
      simpa [h19, bit63_cfgFlagInit, getLsbD_cfgFlagInit 63 (by omega),
        getLsbD_m6WmCfgBitsMask 63 (by omega)] using hInit.symm
    · simp only [h19, hi63, decide_false, Bool.or_false, Bool.and_false] at hMask
      simp [h19, hi63, getLsbD_cfgFlagInit i hi, getLsbD_m6WmCfgBitsMask i hi, hMask]

theorem cfgWordOfExt_after_encode {ext : List (BitVec 64)} {raw preset : BitVec 64}
    (hInit : M6ExtInitOk ext)
    (hWm : ext[m6WmCfgIdx]? = some (cfgEncodeWm4 raw preset))
    (hOk : CfgPresetOk preset) :
    cfgWordOfExt ext = preset := by
  unfold cfgWordOfExt
  simp only [hInit.2, ↓reduceIte, hWm, Option.getD_some]
  exact cfgDecodeWm4_encodeWm4 raw preset hOk

theorem cfgPresetOk_default : CfgPresetOk cfgDefault := ⟨by decide, by decide⟩
theorem cfgPresetOk_plain : CfgPresetOk cfgPlain := ⟨by decide, by decide⟩
theorem cfgPresetOk_basic : CfgPresetOk cfgBasic := ⟨by decide, by decide⟩
theorem cfgPresetOk_sat : CfgPresetOk cfgSat := ⟨by decide, by decide⟩
theorem cfgPresetOk_unsat : CfgPresetOk cfgUnsat := ⟨by decide, by decide⟩

theorem ext_set_wm_self {ext : List (BitVec 64)} (hExt : M6ExtOk ext) (val : BitVec 64) :
    (ext.set m6WmCfgIdx val)[m6WmCfgIdx]? = some val := by
  have hlt : m6WmCfgIdx < ext.length := by
    rw [hExt]
    decide
  rw [List.getElem?_set_self hlt]

theorem ext_set_wm_ne (ext : List (BitVec 64)) (val : BitVec 64) {j : Nat}
    (hj : j ≠ m6WmCfgIdx) :
    (ext.set m6WmCfgIdx val)[j]? = ext[j]? :=
  List.getElem?_set_ne hj.symm

theorem cfgOfId?_default : cfgOfId? cfgIdDefault = some cfgDefault := by decide
theorem cfgOfId?_plain : cfgOfId? cfgIdPlain = some cfgPlain := by decide
theorem cfgOfId?_basic : cfgOfId? cfgIdBasic = some cfgBasic := by decide
theorem cfgOfId?_sat : cfgOfId? cfgIdSat = some cfgSat := by decide
theorem cfgOfId?_unsat : cfgOfId? cfgIdUnsat = some cfgUnsat := by decide

theorem cfgOfId?_none {cfgId : BitVec 64}
    (h0 : cfgId ≠ cfgIdDefault) (h1 : cfgId ≠ cfgIdPlain)
    (h2 : cfgId ≠ cfgIdBasic) (h3 : cfgId ≠ cfgIdSat) (h4 : cfgId ≠ cfgIdUnsat) :
    cfgOfId? cfgId = none := by
  unfold cfgOfId?
  simp [beq_iff_eq, h0, h1, h2, h3, h4]

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
