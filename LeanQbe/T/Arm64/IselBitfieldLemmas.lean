module

public import LeanQbe.T.Arm64.IselBitfield
public import LeanQbe.T.Arm64.IselLemmas30
public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.AsmV2.Encode
public import LeanQbe.T.Arm64.AsmV2.SoundCore
import LeanQbe.T.Arm64.AsmV2.Sound
import Kraken.AArch64.Parser

/-!
# Arm64 Bitfield Instruction Selection Proofs (`IselBitfieldLemmas`)

Proves full Kraken AArch64 semantics (`Program.wp` / `armMach.FallsTo` + 32-bit upper-zeroing +
`.X16` scratch-address preservation + label-freedom), `IselPairLemmas3`-matching purity predicates,
`AsmV2` `encodeInstr`/`decodeWord` round-trips, and `Kraken.AArch64.Parser` `rfl` checks for:
* `UBFX`  (`armUbfx?`,  `armMatchUbfx?`)
* `SBFX`  (`armSbfx?`,  `armMatchSbfxExt?`, `armMatchSbfxShift?`)
* `UBFIZ` (`armUbfiz?`, `armMatchUbfiz?`)
* `BFI`   (`armBfi?`,   `armMatchBfi?`)
* `BFXIL` (`armBfxil?`, `armMatchBfxil?`)

All proofs are strictly `<= std3`, `0` sorry, `0` warnings, `0` `maxHeartbeats`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Width, Bounds, Mask, and Pure Bitvector Identities -/

/-- Valid `armBfWidth?` widths are strictly `32` (`W32`) or `64` (`W64`). -/
theorem armBfWidth?_eq {w : Nat} {rw : RegWidth}
    (h : armBfWidth? w = some rw) :
    (w = 32 ∧ rw = .W32) ∨ (w = 64 ∧ rw = .W64) := by
  unfold armBfWidth? at h
  split at h
  · left; exact ⟨rfl, (Option.some.inj h).symm⟩
  · right; exact ⟨rfl, (Option.some.inj h).symm⟩
  · cases h

private theorem armBfWidth?_bits {w : Nat} {rw : RegWidth} (h : armBfWidth? w = some rw) :
    w = rw.bits := by
  rcases armBfWidth?_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Characterize `armBitfieldBoundsOk` as exact arithmetic inequalities. -/
theorem armBitfieldBoundsOk_iff {w lsb width : Nat} :
    armBitfieldBoundsOk w lsb width = true ↔
      (w = 32 ∨ w = 64) ∧ 1 ≤ width ∧ lsb + width ≤ w := by
  simp only [armBitfieldBoundsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Nat.blt_eq, Nat.ble_eq, and_assoc]; rfl

/-- `armLowMask rw.bits width` equals Kraken's `maskOfLen`. -/
theorem armLowMask_eq_maskOfLen (rw : RegWidth) (width : Nat) :
    armLowMask rw.bits width = maskOfLen (w := rw) width := rfl

/-- Bit-level characterization of `armLowMask w width` for every bit index `i < w`. -/
theorem getLsbD_armLowMask {w : Nat} (width i : Nat) (hi : i < w) :
    (armLowMask w width).getLsbD i = decide (i < width) := by
  unfold armLowMask
  by_cases hge : width ≥ w
  · simp only [hge, ↓reduceIte, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.not_false, Bool.and_true]
    exact (decide_eq_true (Nat.lt_of_lt_of_le hi hge)).symm
  · simp only [hge, ↓reduceIte]
    have hlt : width < w := Nat.lt_of_not_ge hge
    have hpow : 2 ^ width < 2 ^ w := Nat.pow_lt_pow_right (by decide) hlt
    have hpos : 1 ≤ 2 ^ width := Nat.one_le_two_pow
    have hsub : ((1#w <<< width) - 1#w).toNat = 2 ^ width - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpos hpow), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt hpow]
      have h1 : 2 ^ w - 1 + 2 ^ width = (2 ^ width - 1) + 2 ^ w := by
        rw [Nat.add_comm, ← Nat.add_sub_assoc (Nat.le_of_lt (Nat.lt_of_le_of_lt hpos hpow)),
          Nat.sub_add_comm hpos]
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hpow)]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hsub,
      Nat.testBit_two_pow_sub_one]

/-- For every `width ≤ w`, `armLowMask w width = (1#w <<< width) - 1#w`. -/
theorem armLowMask_eq_sub_one {w width : Nat} (hle : width ≤ w) :
    armLowMask w width = (1#w <<< width) - 1#w := by
  unfold armLowMask
  by_cases hge : width ≥ w
  · have heq : width = w := Nat.le_antisymm hle hge
    subst heq; simp only [Nat.le_refl, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have h0 : (1#width <<< width).toNat = 0 := by simp
    rw [BitVec.toNat_not, BitVec.toNat_zero, Nat.sub_zero, BitVec.toNat_sub, h0]
    cases width with
    | zero => decide
    | succ n =>
      have h1lt : 1 < 2 ^ (n + 1) :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le n)))
      have h1 : (1#(n + 1)).toNat = 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
      have hsublt : 2 ^ (n + 1) - 1 < 2 ^ (n + 1) :=
        Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) Nat.zero_lt_one
      simp only [h1, Nat.add_zero, Nat.mod_eq_of_lt hsublt]
  · simp only [hge, ↓reduceIte]

/-- Soundness of `armLowMaskWidth?`: any `some width` certifies `mask = armLowMask w width`. -/
theorem armLowMaskWidth?_sound {w : Nat} {mask : BitVec w} {width : Nat}
    (h : armLowMaskWidth? mask = some width) :
    1 ≤ width ∧ width ≤ w ∧ mask = armLowMask w width := by
  unfold armLowMaskWidth? at h
  split at h
  · cases h
  · split at h
    · rename_i _ hall
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        simp only [Nat.blt_eq] at hw; simp only [beq_iff_eq] at hall
        exact ⟨hw, Nat.le_refl _, by rw [hall]; simp [armLowMask]⟩
      · cases h
    · dsimp only at h
      split at h
      · rename_i hchk
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hchk
        exact ⟨hchk.1.1, hchk.1.2, hchk.2.symm⟩
      · cases h

/-- Soundness of `armShiftedMask?`: any `some (lsb, width)` certifies
`fieldMask = lowMask <<< lsb`. -/
theorem armShiftedMask?_sound {w : Nat} {fieldMask : BitVec w} {lsb width : Nat}
    (h : armShiftedMask? fieldMask = some (lsb, width)) :
    armBitfieldBoundsOk w lsb width = true ∧ fieldMask = armLowMask w width <<< lsb := by
  unfold armShiftedMask? at h
  split at h
  · cases h
  · cases hmw : armLowMaskWidth? (fieldMask >>> armCtzNat fieldMask.toNat w) with
    | none => simp [hmw] at h
    | some wd =>
      simp only [hmw] at h
      split at h
      · rename_i hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1, hchk.2.symm⟩
      · cases h

/-- Kraken's `BitVec.take` is `BitVec.setWidth`. -/
theorem bitvec_take_eq_setWidth {w : Nat} (x : BitVec w) (n : Nat) :
    x.take n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.take, BitVec.extractLsb']

/-- Zero-extending a `width`-bit `take` equals masking with `armLowMask w width`. -/
theorem take_zeroExtend_eq_and_armLowMask {w : Nat} (x : BitVec w) (width : Nat) :
    (x.take width).zeroExtend w = x &&& armLowMask w width := by
  rw [bitvec_take_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, getLsbD_armLowMask width i hi]
  simp only [hi, decide_true, Bool.true_and, Bool.and_comm]

private theorem bf_extract_arith {w lsb width : Nat} (hw1 : 1 ≤ width) (hle : lsb + width ≤ w) :
    lsb % w = lsb ∧ (lsb + width - 1) % w = lsb + width - 1 ∧
      lsb + width - 1 ≥ lsb ∧ lsb + width - 1 - lsb + 1 = width := by
  have h1 : lsb < w := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw1) hle
  have h2 : lsb + width - 1 < w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hw1 (Nat.le_add_left width lsb))
      Nat.zero_lt_one) hle
  have hge : lsb ≤ lsb + width - 1 := by
    rw [Nat.add_sub_assoc hw1]; exact Nat.le_add_right lsb (width - 1)
  have hlen : lsb + width - 1 - lsb + 1 = width := by
    rw [Nat.add_sub_assoc hw1, Nat.add_sub_cancel_left, Nat.sub_add_cancel hw1]
  exact ⟨Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, hge, hlen⟩

private theorem bf_insert_nz_arith {w lsb width : Nat} (hw1 : 1 ≤ width)
    (hle : lsb + width ≤ w) (hnz : lsb ≠ 0) :
    ((w - lsb) % w) % w = w - lsb ∧ (width - 1) % w = width - 1 ∧
      ¬(width - 1 ≥ w - lsb) ∧ width - 1 + 1 = width ∧ w - (w - lsb) = lsb := by
  have hpos : 0 < lsb := Nat.pos_of_ne_zero hnz
  have hwpos : 0 < w :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpos (Nat.le_add_right lsb width)) hle
  have hlsb_le : lsb ≤ w := Nat.le_trans (Nat.le_add_right lsb width) hle
  have hmod1 : (w - lsb) % w = w - lsb := Nat.mod_eq_of_lt (Nat.sub_lt hwpos hpos)
  have h2 : (width - 1) % w = width - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hw1 Nat.zero_lt_one)
      (Nat.le_trans (Nat.le_add_left width lsb) hle))
  have hlt : width - 1 < w - lsb :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hw1 Nat.zero_lt_one) (Nat.le_sub_of_add_le' hle)
  exact ⟨by rw [hmod1, hmod1], h2, Nat.not_le_of_gt hlt, Nat.sub_add_cancel hw1,
    Nat.sub_sub_self hlsb_le⟩

/-- `UBFX` bitvector semantics: `evalUBFM x lsb (lsb + width - 1) = (x >>> lsb) &&& armLowMask`. -/
theorem evalUBFM_ubfx (rw : RegWidth) (x : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalUBFM (w := rw) x lsb (lsb + width - 1) = (x >>> lsb) &&& armLowMask rw.bits width := by
  obtain ⟨h1, h2, hge, hlen⟩ := bf_extract_arith hw1 hle
  dsimp only [evalUBFM]; rw [h1, h2]; simp only [hge, ↓reduceIte]; rw [hlen]
  exact take_zeroExtend_eq_and_armLowMask (x >>> lsb) width

/-- `SBFX` bitvector semantics:
`evalSBFM x lsb (lsb + width - 1) = ((x >>> lsb).setWidth width).signExtend rw.bits`. -/
theorem evalSBFM_sbfx (rw : RegWidth) (x : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalSBFM (w := rw) x lsb (lsb + width - 1) =
      ((x >>> lsb).setWidth width).signExtend rw.bits := by
  obtain ⟨h1, h2, hge, hlen⟩ := bf_extract_arith hw1 hle
  dsimp only [evalSBFM]; rw [h1, h2]
  simp only [hge, ↓reduceIte, bitvec_take_eq_setWidth]; rw [hlen]

/-- Equivalence between `SBFX` sign-extract and the classic `(x <<< shl).sshiftRight ashr` idiom. -/
theorem sbfx_eq_shl_ashr {w : Nat} (x : BitVec w) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ w) :
    ((x >>> lsb).setWidth width).signExtend w =
      (x <<< (w - lsb - width)).sshiftRight (w - width) := by
  have hw_le : width ≤ w := Nat.le_trans (Nat.le_add_left width lsb) hle
  have hshl_le : w - lsb - width ≤ w - width := by
    rw [Nat.sub_right_comm]; exact Nat.sub_le (w - width) lsb
  have hdiff : (w - width) - (w - lsb - width) = lsb := by
    rw [Nat.sub_right_comm w lsb width, Nat.sub_sub_self (Nat.le_sub_of_add_le hle)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and, decide_eq_false (Nat.not_le_of_gt hi), Bool.not_false]
  by_cases hiw : i < width
  · have hlt : w - width + i < w := by
      have := Nat.add_lt_add_left hiw (w - width); rwa [Nat.sub_add_cancel hw_le] at this
    have hge_shl : w - lsb - width ≤ w - width + i :=
      Nat.le_trans hshl_le (Nat.le_add_right _ _)
    have hidx : w - width + i - (w - lsb - width) = lsb + i := by
      rw [Nat.sub_add_comm hshl_le, hdiff]
    simp only [hiw, hlt, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_false (Nat.not_lt_of_ge hge_shl), Bool.not_false, hidx]
  · have hge : ¬(w - width + i < w) := by
      apply Nat.not_lt_of_ge
      have := Nat.add_le_add_left (Nat.le_of_not_lt hiw) (w - width)
      rwa [Nat.sub_add_cancel hw_le] at this
    have hwpos : 0 < w := Nat.lt_of_lt_of_le hw1 hw_le
    have hlast_w : w - 1 < w := Nat.sub_lt hwpos Nat.zero_lt_one
    have hlast_wd : width - 1 < width := Nat.sub_lt hw1 Nat.zero_lt_one
    have hshl_lt : w - lsb - width ≤ w - 1 :=
      Nat.le_trans hshl_le (Nat.sub_le_sub_left hw1 w)
    have hidx : w - 1 - (w - lsb - width) = lsb + (width - 1) := by
      have h1 : w - 1 = (w - width) + (width - 1) := by
        rw [← Nat.add_sub_assoc hw1, Nat.sub_add_cancel hw_le]
      rw [h1, Nat.sub_add_comm hshl_le, hdiff]
    simp only [hiw, hge, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth,
      decide_eq_true hlast_wd, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_true hlast_w, decide_eq_false (Nat.not_lt_of_ge hshl_lt), Bool.not_false, hidx]

/-- `UBFIZ` bitvector semantics:
`evalUBFM x ((w - lsb) % w) (width - 1) = (x &&& lowMask) <<< lsb`. -/
theorem evalUBFM_ubfiz (rw : RegWidth) (x : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalUBFM (w := rw) x ((rw.bits - lsb) % rw.bits) (width - 1) =
      (x &&& armLowMask rw.bits width) <<< lsb := by
  dsimp only [evalUBFM]
  by_cases hlsb : lsb = 0
  · subst hlsb
    have h2 : (width - 1) % rw.bits = width - 1 :=
      Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.sub_lt hw1 Nat.zero_lt_one) (Nat.zero_add width ▸ hle))
    have h1 : (rw.bits - 0) % rw.bits % rw.bits = 0 := by simp
    rw [h1, h2]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero]
    rw [Nat.sub_add_cancel hw1]
    exact take_zeroExtend_eq_and_armLowMask x width
  · obtain ⟨h1, h2, hnotge, hlen, hpos⟩ := bf_insert_nz_arith hw1 hle hlsb
    rw [h1, h2]; simp only [hnotge, ↓reduceIte, hpos]
    rw [hlen, take_zeroExtend_eq_and_armLowMask x width]

/-- `BFI` bitvector semantics via `evalBFM`. -/
theorem evalBFM_bfi (rw : RegWidth) (dst src : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalBFM (w := rw) dst src ((rw.bits - lsb) % rw.bits) (width - 1) =
      (dst &&& ~~~(armLowMask rw.bits width <<< lsb)) |||
        ((src &&& armLowMask rw.bits width) <<< lsb) := by
  dsimp only [evalBFM]
  by_cases hlsb : lsb = 0
  · subst hlsb
    have h2 : (width - 1) % rw.bits = width - 1 :=
      Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.sub_lt hw1 Nat.zero_lt_one) (Nat.zero_add width ▸ hle))
    have h1 : (rw.bits - 0) % rw.bits % rw.bits = 0 := by simp
    rw [h1, h2]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.sub_add_cancel hw1,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, armLowMask_eq_maskOfLen]
  · obtain ⟨h1, h2, hnotge, hlen, hpos⟩ := bf_insert_nz_arith hw1 hle hlsb
    rw [h1, h2]; simp only [hnotge, ↓reduceIte, hlen, hpos, armLowMask_eq_maskOfLen]

/-- `BFXIL` bitvector semantics via `evalBFM`. -/
theorem evalBFM_bfxil (rw : RegWidth) (dst src : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalBFM (w := rw) dst src lsb (lsb + width - 1) =
      (dst &&& ~~~armLowMask rw.bits width) ||| ((src >>> lsb) &&& armLowMask rw.bits width) := by
  obtain ⟨h1, h2, hge, hlen⟩ := bf_extract_arith hw1 hle
  dsimp only [evalBFM]; rw [h1, h2]; simp only [hge, ↓reduceIte, hlen, armLowMask_eq_maskOfLen]

/-- Clamping `width` to `min width (w - lsb)` preserves `(x >>> lsb) &&& armLowMask w width`. -/
theorem ushiftRight_and_armLowMask_clamp {w : Nat} (x : BitVec w) {lsb width : Nat} :
    (x >>> lsb) &&& armLowMask w width =
      (x >>> lsb) &&& armLowMask w (min width (w - lsb)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_armLowMask _ i hi,
    getLsbD_armLowMask _ i hi, BitVec.getLsbD_ushiftRight]
  by_cases hli : lsb + i < w
  · have hlt : i < w - lsb := Nat.lt_sub_of_add_lt (Nat.add_comm lsb i ▸ hli)
    rw [decide_eq_decide.mpr (Nat.lt_min.trans ⟨fun h => h.1, fun h => ⟨h, hlt⟩⟩).symm]
  · rw [BitVec.getLsbD_of_ge x (lsb + i) (Nat.le_of_not_lt hli), Bool.false_and, Bool.false_and]

/-- Clamping `width` to `min width (w - lsb)` preserves `(x &&& armLowMask w width) <<< lsb`. -/
theorem and_armLowMask_shiftLeft_clamp {w : Nat} (x : BitVec w) {lsb width : Nat} :
    (x &&& armLowMask w width) <<< lsb =
      (x &&& armLowMask w (min width (w - lsb))) <<< lsb := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < lsb
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
  · have hle : lsb ≤ i := Nat.le_of_not_lt hlt
    have hilt : i - lsb < w := Nat.lt_of_le_of_lt (Nat.sub_le i lsb) hi
    have hsub : i - lsb < w - lsb := Nat.sub_lt_sub_right hle hi
    simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_and,
      getLsbD_armLowMask (w := w) width (i - lsb) hilt,
      getLsbD_armLowMask (w := w) (min width (w - lsb)) (i - lsb) hilt]
    rw [decide_eq_decide.mpr (Nat.lt_min.trans ⟨fun h => h.1, fun h => ⟨h, hsub⟩⟩).symm]

/-! ## 2. Unary Bitfield WP & `FallsTo` Correctness (`UBFX`, `SBFX`, `UBFIZ`) -/

private theorem if_not_true_eq {α : Type} {a b : α} :
    (if (!true) = true then a else b) = b := rfl

private theorem armBitfieldIns_eq_some {op : ArmBitfieldOp} {w : Nat} {rn : Reg}
    {lsb width : Nat} {rd : Reg} {ci : List Instr} {clob : FlagMask}
    (h : armBitfieldIns op w rn lsb width rd = some (ci, clob)) :
    ∃ rw n d,
      armBitfieldBoundsOk w lsb width = true ∧
      armBfWidth? w = some rw ∧
      rn = .reg n ∧ rd = .reg d ∧
      ci = [armBitfieldInstrI op rw d n lsb width] ∧
      clob = maskNone := by
  unfold armBitfieldIns at h
  cases hb : armBitfieldBoundsOk w lsb width
  · rw [hb] at h; cases h
  · rw [hb, if_not_true_eq] at h
    cases hw : armBfWidth? w with
    | none => rw [hw] at h; cases h
    | some rw =>
      rw [hw] at h
      cases rn with
      | SP => cases h
      | reg n =>
        cases rd with
        | SP => cases h
        | reg d =>
          dsimp only [armBfRegX?] at h
          rcases Option.some.inj h with ⟨rfl, rfl⟩
          exact ⟨rw, n, d, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Any `armBitfield?` result carries `maskNone` flags. -/
theorem armBitfield?_clob_none {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob)) :
    clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  exact (armBitfieldIns_eq_some hci).choose_spec.choose_spec.choose_spec.2.2.2.2.2

/-- Every directive emitted by `armBitfield?` is label-free. -/
theorem armBitfield?_noLab {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

theorem armUbfx?_noLab {w lsb width : Nat} {rn rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armUbfx? w rn lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs := armBitfield?_noLab h l

theorem armSbfx?_noLab {w lsb width : Nat} {rn rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armSbfx? w rn lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs := armBitfield?_noLab h l

theorem armUbfiz?_noLab {w lsb width : Nat} {rn rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armUbfiz? w rn lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs := armBitfield?_noLab h l

/-- Deconstruct a successful `armBitfield?` call into its validated components. -/
theorem armBitfield?_eq_some {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob)) :
    ∃ rw n d,
      armBitfieldBoundsOk w lsb width = true ∧
      armBfWidth? w = some rw ∧
      rn = .reg n ∧ rd = .reg d ∧
      dirs = [armBitfieldDirI op rw d n lsb width] ∧
      clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  rcases armBitfieldIns_eq_some hci with ⟨rw, n, d, hok, hw, rfl, rfl, rfl, rfl⟩
  exact ⟨rw, n, d, hok, hw, rfl, rfl, rfl, rfl⟩

/-- Single-instruction WP for `armBitfieldDirI` (`UBFM`/`SBFM`) updating `rd` and preserving
memory and flags. -/
theorem armBitfieldDir_wp [Host] (op : ArmBitfieldOp) (rw : RegWidth) (rd rn : XReg)
    {lsb width : Nat} (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) (s : MachineData) :
    _root_.Program.wp [armBitfieldDirI op rw rd rn lsb width]
      (fun s' =>
        let vn := (s.regs.getXReg rn).toBitVec.setWidth rw.bits
        s' = wr s rd ((op.eval vn lsb width).setWidth 64))
      (fun _ _ => False) s := by
  cases op <;> cases rw <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      dsimp only [armBitfieldDirI, armBitfieldInstrI, armUbfxInstrI, armSbfxInstrI, armUbfizInstrI,
        armIselInsI]
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
      first | rw [evalUBFM_ubfx _ _ hw1 hle] | rw [evalSBFM_sbfx _ _ hw1 hle]
            | rw [evalUBFM_ubfiz _ _ hw1 hle]
      exact hk _ (by simp [wr, ArmBitfieldOp.eval, RegWidth.bits, MemWidth.bits])

private theorem gprHoldsZ_wr {rw : RegWidth} (s : MachineData) (d : XReg) (v : BitVec rw.bits) :
    GprHoldsZ (armMach.getGpr (wr s d (v.setWidth 64)) (.reg d)) rw.bits v := by
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  refine ⟨⟨hw64, by simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64]⟩, fun h32 => ?_⟩
  cases rw
  · simp [get_wr_same]
  · cases h32

private theorem armBitfield_wp_full [Host] {op : ArmBitfieldOp} {w : Nat} {rn : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (hins : armBitfield? op w rn lsb width rd = some (dirs, clob))
    {s : MachineData} {vn : BitVec w}
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval vn lsb width) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
        (rd ≠ .reg .X16 → armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)))
      (fun _ _ => False) s := by
  rcases armBitfield?_eq_some hins with ⟨rw, n, d, hok, hw, rfl, rfl, rfl, rfl⟩
  have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok
  have hbits := armBfWidth?_bits hw; subst hbits
  have hvn : (s.regs.getXReg n).toBitVec.setWidth rw.bits = vn := hrn.2
  have hdir := armBitfieldDir_wp op rw d n hw1 hle s
  simp only [hvn] at hdir
  refine armWp_mono hdir ?_
  rintro _ rfl
  exact ⟨gprHoldsZ_wr s d _, rfl, frame_wr d _ List.mem_cons_self maskNone,
    fun hne => get_wr_of_ne s d _ (.reg .X16) hne.symm⟩

/-- Full WP theorem for `armBitfield?` with `GprHoldsZ` and `rd :: armScratch` framing. -/
theorem armBitfield_wp [Host] {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (hins : armBitfield? op w rn lsb width rd = some (dirs, clob))
    {s : MachineData} {vn : BitVec w}
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval vn lsb width) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      (fun _ _ => False) s :=
  armWp_mono (armBitfield_wp_full hins hrn) fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

/-- `FallsTo` specification for `armBitfield?` mirroring `GprTargetExt.mulAdd_spec` and
`GprTargetHooks.selectNeg_spec`. -/
theorem armBitfield_spec {h : Host} {k w : Nat} {op : ArmBitfieldOp}
    {rn : Reg} {lsb width : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armBitfield? op w rn lsb width rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := op.eval vn lsb width
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armBitfield_wp hins hrn) ?_)
  rintro s' ⟨hhold, hmem, hfr⟩
  exact ⟨⟨hhold.holds, fun hw32 _ => by subst hw32; exact hhold.zero32, hmem⟩, hfr⟩

/-- Frame-preserving variant of `armBitfield_spec` proving `.X16` (`ScrAddr`) is unmodified. -/
theorem armBitfield_scrReg_spec {h : Host} {k w : Nat} {op : ArmBitfieldOp}
    {rn : Reg} {lsb width : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armBitfield? op w rn lsb width rd = some (dirs, clob))
    (hrd : rd ∉ armScratch)
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := op.eval vn lsb width
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post := by
  letI := h
  have hx16 : rd ≠ .reg .X16 := fun e => hrd (e ▸ x16_mem_scratch)
  refine armFallsTo_of_wp (armWp_mono (armBitfield_wp_full hins hrn) ?_)
  rintro s' ⟨hhold, hmem, hfr, h16⟩
  exact ⟨⟨hhold.holds, fun hw32 _ => by subst hw32; exact hhold.zero32, hmem, h16 hx16⟩, hfr⟩

/-- Direct `UBFX` `FallsTo` specification. -/
theorem armUbfx_spec {h : Host} {k w lsb width : Nat} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armUbfx? w rn lsb width rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := (vn >>> lsb) &&& armLowMask w width
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armBitfield_spec hins hrn

/-- Pattern-matcher `UBFX` `FallsTo` spec directly against `(vn >>> lsb) &&& mask`. -/
theorem armMatchUbfx_spec {h : Host} {k w lsb : Nat} {mask : BitVec w} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armMatchUbfx? w lsb mask rn rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := (vn >>> lsb) &&& mask
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  unfold armMatchUbfx? at hins; split at hins
  · cases hins
  · cases hmw : armLowMaskWidth? mask with
    | none => simp [hmw] at hins
    | some width =>
      simp only [hmw] at hins
      have ⟨_, _, hmeq⟩ := armLowMaskWidth?_sound hmw
      have hspec := armUbfx_spec (h := h) (k := k) (post := post) hins hrn
      have hres : (vn >>> lsb) &&& armLowMask w (min width (w - lsb)) = (vn >>> lsb) &&& mask := by
        rw [hmeq, ← ushiftRight_and_armLowMask_clamp]
      simpa [hres] using hspec

/-- Direct `SBFX` `FallsTo` specification against `((vn >>> lsb).setWidth width).signExtend w`. -/
theorem armSbfx_spec {h : Host} {k w lsb width : Nat} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armSbfx? w rn lsb width rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := ((vn >>> lsb).setWidth width).signExtend w
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armBitfield_spec hins hrn

/-- Pattern-matcher `SBFX` `FallsTo` spec for `sext srcW w (trunc w srcW (x >>> lsb))`. -/
theorem armMatchSbfxExt_spec {h : Host} {k w srcW lsb : Nat} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armMatchSbfxExt? w srcW lsb rn rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := ((vn >>> lsb).setWidth srcW).signExtend w
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armSbfx_spec hins hrn

/-- Pattern-matcher `SBFX` `FallsTo` spec against `(vn <<< shlAmt).sshiftRight ashrAmt`. -/
theorem armMatchSbfxShift_spec {h : Host} {k w shlAmt ashrAmt : Nat} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armMatchSbfxShift? w shlAmt ashrAmt rn rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := (vn <<< shlAmt).sshiftRight ashrAmt
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  unfold armMatchSbfxShift? at hins; split at hins
  · rename_i hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    obtain ⟨hsa, haw⟩ := hchk
    have hw1 : 1 ≤ w - ashrAmt := Nat.sub_pos_of_lt haw
    have hle : (ashrAmt - shlAmt) + (w - ashrAmt) ≤ w := by
      have := Nat.add_le_add_right (Nat.sub_le ashrAmt shlAmt) (w - ashrAmt)
      rwa [Nat.add_sub_of_le (Nat.le_of_lt haw)] at this
    have hshl : w - (ashrAmt - shlAmt) - (w - ashrAmt) = shlAmt := by
      rw [Nat.sub_right_comm, Nat.sub_sub_self (Nat.le_of_lt haw), Nat.sub_sub_self hsa]
    have hashr : w - (w - ashrAmt) = ashrAmt := Nat.sub_sub_self (Nat.le_of_lt haw)
    have hspec := armSbfx_spec (h := h) (k := k) (post := post) hins hrn
    have heq : ((vn >>> (ashrAmt - shlAmt)).setWidth (w - ashrAmt)).signExtend w =
        (vn <<< shlAmt).sshiftRight ashrAmt := by
      rw [sbfx_eq_shl_ashr vn hw1 hle, hshl, hashr]
    simpa [heq] using hspec
  · cases hins

/-- Direct `UBFIZ` `FallsTo` specification. -/
theorem armUbfiz_spec {h : Host} {k w lsb width : Nat} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armUbfiz? w rn lsb width rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := (vn &&& armLowMask w width) <<< lsb
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armBitfield_spec hins hrn

/-- Pattern-matcher `UBFIZ` `FallsTo` spec directly against `(vn &&& mask) <<< lsb`. -/
theorem armMatchUbfiz_spec {h : Host} {k w : Nat} {mask : BitVec w} {lsb : Nat} {rn rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vn : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armMatchUbfiz? w mask lsb rn rd = some (dirs, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn) :
    let res : BitVec w := (vn &&& mask) <<< lsb
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  unfold armMatchUbfiz? at hins; split at hins
  · cases hins
  · cases hmw : armLowMaskWidth? mask with
    | none => simp [hmw] at hins
    | some width =>
      simp only [hmw] at hins
      have ⟨_, _, hmeq⟩ := armLowMaskWidth?_sound hmw
      have hspec := armUbfiz_spec (h := h) (k := k) (post := post) hins hrn
      have hres : (vn &&& armLowMask w (min width (w - lsb))) <<< lsb = (vn &&& mask) <<< lsb := by
        rw [hmeq, ← and_armLowMask_shiftLeft_clamp]
      simpa [hres] using hspec

/-! ## 3. Two-Operand Bitfield Insert WP & `FallsTo` Correctness (`BFI`, `BFXIL`) -/

private theorem xreg_beq_eq {a b : XReg} (h : (a == b) = true) : a = b :=
  XReg.ofNat_ctorIdx a ▸ XReg.ofNat_ctorIdx b ▸ congrArg XReg.ofNat (Nat.eq_of_beq_eq_true h)

private theorem xreg_beq_refl (a : XReg) : (a == a) = true := Nat.beq_refl a.ctorIdx

private theorem armBitfieldInsertIns_eq_some {op : ArmBitfieldInsertOp} {w : Nat}
    {rdst rsrc : Reg} {lsb width : Nat} {rd : Reg} {ci : List Instr} {clob : FlagMask}
    (h : armBitfieldInsertIns op w rdst rsrc lsb width rd = some (ci, clob)) :
    ∃ rw dst src d,
      armBitfieldBoundsOk w lsb width = true ∧
      armBfWidth? w = some rw ∧
      rdst = .reg dst ∧ rsrc = .reg src ∧ rd = .reg d ∧
      clob = maskNone ∧
      ((d = dst ∧ ci = [armBitfieldInsertInstrI op rw d src lsb width]) ∨
       (d ≠ src ∧
         ci = [armBfMovInstrI rw d dst, armBitfieldInsertInstrI op rw d src lsb width]) ∨
       (d = src ∧ dst ≠ .X17 ∧ src ≠ .X17 ∧
         ci = [armBfMovInstrI rw .X17 src, armBfMovInstrI rw d dst,
           armBitfieldInsertInstrI op rw d .X17 lsb width])) := by
  unfold armBitfieldInsertIns at h
  cases hb : armBitfieldBoundsOk w lsb width
  · rw [hb] at h; cases h
  · rw [hb, if_not_true_eq] at h
    cases hw : armBfWidth? w with
    | none => rw [hw] at h; cases h
    | some rw =>
      rw [hw] at h
      cases rdst with
      | SP => cases h
      | reg dst =>
        cases rsrc with
        | SP => cases h
        | reg src =>
          cases rd with
          | SP => cases h
          | reg d =>
            dsimp only [armBfRegX?] at h
            by_cases hddst : (d == dst) = true
            · simp only [hddst, ↓reduceIte] at h
              rcases Option.some.inj h with ⟨rfl, rfl⟩
              exact ⟨rw, dst, src, d, rfl, rfl, rfl, rfl, rfl, rfl,
                Or.inl ⟨xreg_beq_eq hddst, rfl⟩⟩
            · simp only [hddst, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hdsrc : (d != src) = true
              · simp only [hdsrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hne : d ≠ src := fun e => by subst e; simp [bne, xreg_beq_refl] at hdsrc
                exact ⟨rw, dst, src, d, rfl, rfl, rfl, rfl, rfl, rfl,
                  Or.inr (Or.inl ⟨hne, rfl⟩)⟩
              · simp only [hdsrc, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h17 : (dst == .X17 || src == .X17) = true
                · simp only [h17, ↓reduceIte] at h; cases h
                · simp only [h17, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hdst17 : dst ≠ .X17 := fun e => by subst e; simp [xreg_beq_refl] at h17
                  have hsrc17 : src ≠ .X17 := fun e => by subst e; simp [xreg_beq_refl] at h17
                  have hdeq : d = src := by
                    cases hq : (d == src)
                    · simp [bne, hq] at hdsrc
                    · exact xreg_beq_eq hq
                  exact ⟨rw, dst, src, d, rfl, rfl, rfl, rfl, rfl, rfl,
                    Or.inr (Or.inr ⟨hdeq, hdst17, hsrc17, rfl⟩)⟩

/-- Any `armBitfieldInsert?` result carries `maskNone` flags. -/
theorem armBitfieldInsert?_clob_none {op : ArmBitfieldInsertOp} {w : Nat} {rdst rsrc : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob)) :
    clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  rcases armBitfieldInsertIns_eq_some hci with ⟨_, _, _, _, _, _, _, _, _, hcl, _⟩
  exact hcl

/-- Every directive emitted by `armBitfieldInsert?` is label-free. -/
theorem armBitfieldInsert?_noLab {op : ArmBitfieldInsertOp} {w : Nat} {rdst rsrc : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

theorem armBfi?_noLab {w lsb width : Nat} {rdst rsrc rd : Reg} {dirs : List Directive}
    {clob : FlagMask} (h : armBfi? w rdst rsrc lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs := armBitfieldInsert?_noLab h l

theorem armBfxil?_noLab {w lsb width : Nat} {rdst rsrc rd : Reg} {dirs : List Directive}
    {clob : FlagMask} (h : armBfxil? w rdst rsrc lsb width rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs := armBitfieldInsert?_noLab h l

/-- Single-instruction WP for `armBfMovInstrI` (`ORR_s rd, xzr, rs`). -/
private theorem armBfMovDir_wp [Host] (rw : RegWidth) (rd rs : XReg) (s : MachineData) :
    _root_.Program.wp [.instr (armBfMovInstrI rw rd rs)]
      (fun s' => s' = wr s rd (((s.regs.getXReg rs).toBitVec.setWidth rw.bits).setWidth 64))
      (fun _ _ => False) s := by
  cases rw <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [armBfMovInstrI, armIselInsI, t_step_simp, RegWidth.bits, MemWidth.bits]
      exact hk _ (by simp [wr, RegWidth.bits, MemWidth.bits])

/-- Single-instruction WP for `armBitfieldInsertDirI` (`BFM`) updating `rd` in place. -/
theorem armBitfieldInsertDir_wp [Host] (op : ArmBitfieldInsertOp) (rw : RegWidth) (rd rn : XReg)
    {lsb width : Nat} (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) (s : MachineData) :
    _root_.Program.wp [armBitfieldInsertDirI op rw rd rn lsb width]
      (fun s' =>
        let vdst := (s.regs.getXReg rd).toBitVec.setWidth rw.bits
        let vsrc := (s.regs.getXReg rn).toBitVec.setWidth rw.bits
        s' = wr s rd ((op.eval vdst vsrc lsb width).setWidth 64))
      (fun _ _ => False) s := by
  cases op <;> cases rw <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      dsimp only [armBitfieldInsertDirI, armBitfieldInsertInstrI, armBfiInstrI, armBfxilInstrI,
        armIselInsI]
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
      first | rw [evalBFM_bfi _ _ _ hw1 hle] | rw [evalBFM_bfxil _ _ _ hw1 hle]
      exact hk _ (by simp [wr, ArmBitfieldInsertOp.eval, RegWidth.bits, MemWidth.bits])

/-- Full WP theorem for `armBitfieldInsert?` across all three register-aliasing shapes
(`d = dst`, `d ≠ dst ∧ d ≠ src`, and `d ≠ dst ∧ d = src` via `.X17`), proving `GprHoldsZ`,
`mem`, `rd :: armScratch` framing, and `.X16` preservation. -/
theorem armBitfieldInsert_wp [Host] {op : ArmBitfieldInsertOp} {w : Nat} {rdst rsrc : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (hins : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob))
    {s : MachineData} {vdst vsrc : BitVec w}
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval vdst vsrc lsb width) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
        (rd ≠ .reg .X16 → armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)))
      (fun _ _ => False) s := by
  rcases emitCleanPair_eq_some.mp hins with ⟨ci, hci, rfl⟩
  rcases armBitfieldInsertIns_eq_some hci with
    ⟨rw, dst, src, d, hok, hw, rfl, rfl, rfl, rfl, hcases⟩
  have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok
  have hbits := armBfWidth?_bits hw; subst hbits
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have hvd : (s.regs.getXReg dst).toBitVec.setWidth rw.bits = vdst := hdst.2
  have hvs : (s.regs.getXReg src).toBitVec.setWidth rw.bits = vsrc := hsrc.2
  rcases hcases with ⟨rfl, rfl⟩ | ⟨hneSrc, rfl⟩ | ⟨hdEqSrc, hdst17, hsrc17, rfl⟩
  · rw [emitClean_cons, emitClean_nil]
    have hdir := armBitfieldInsertDir_wp op rw d src hw1 hle s
    simp only [hvd, hvs] at hdir
    refine armWp_mono hdir ?_; rintro _ rfl
    exact ⟨gprHoldsZ_wr s d _, rfl, frame_wr d _ List.mem_cons_self maskNone,
      fun hne => get_wr_of_ne s d _ (.reg .X16) hne.symm⟩
  · rw [emitClean_cons, emitClean_cons, emitClean_nil]
    refine armWp_cons (armBfMovDir_wp rw d dst s) ?_; rintro _ rfl
    let s1 := wr s d (((s.regs.getXReg dst).toBitVec.setWidth rw.bits).setWidth 64)
    have hdir := armBitfieldInsertDir_wp op rw d src hw1 hle s1
    have hd1 : (s1.regs.getXReg d).toBitVec.setWidth rw.bits = vdst := by
      simp [s1, Reg64s.getXReg_setXReg_same, BitVec.setWidth_setWidth_of_le _ hw64,
        BitVec.setWidth_eq, hvd]
    have hs1 : (s1.regs.getXReg src).toBitVec.setWidth rw.bits = vsrc := by
      simp [s1, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneSrc, hvs]
    simp only [hd1, hs1] at hdir
    refine armWp_mono hdir ?_; rintro _ rfl
    refine ⟨gprHoldsZ_wr s1 d _, rfl,
      ⟨fun r hr => by
        have hne : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
        dsimp only [armMach]; rw [get_wr_of_ne _ d _ r hne, get_wr_of_ne _ d _ r hne],
       fun v => Empty.elim v, fun _ _ => rfl⟩,
      fun hne => by
        dsimp only [armMach]
        rw [get_wr_of_ne _ d _ (.reg .X16) hne.symm, get_wr_of_ne _ d _ (.reg .X16) hne.symm]⟩
  · have hd17 : d ≠ .X17 := hdEqSrc ▸ hsrc17
    have hx17mem : (.reg .X17 : Reg) ∈ (.reg d :: armScratch) :=
      List.mem_cons_of_mem _ x17_mem_scratch
    let s1 := wr s .X17 (((s.regs.getXReg src).toBitVec.setWidth rw.bits).setWidth 64)
    let s2 := wr s1 d (((s1.regs.getXReg dst).toBitVec.setWidth rw.bits).setWidth 64)
    rw [emitClean_cons, emitClean_cons, emitClean_cons, emitClean_nil]
    refine armWp_cons (armBfMovDir_wp rw .X17 src s) ?_; rintro _ rfl
    refine armWp_cons (armBfMovDir_wp rw d dst s1) ?_; rintro _ rfl
    have hdir := armBitfieldInsertDir_wp op rw d .X17 hw1 hle s2
    have hd2 : (s2.regs.getXReg d).toBitVec.setWidth rw.bits = vdst := by
      simp [s2, s1, Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hdst17.symm,
        BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, hvd]
    have hs2 : (s2.regs.getXReg .X17).toBitVec.setWidth rw.bits = vsrc := by
      simp [s2, s1, Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17,
        BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, hvs]
    simp only [hd2, hs2] at hdir
    refine armWp_mono hdir ?_; rintro _ rfl
    refine ⟨gprHoldsZ_wr s2 d _, rfl,
      ⟨fun r hr => by
        have hneD : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
        have hne17 : r ≠ .reg .X17 := fun e => hr (e ▸ hx17mem)
        dsimp only [armMach]
        rw [get_wr_of_ne _ d _ r hneD, get_wr_of_ne _ d _ r hneD, get_wr_of_ne _ .X17 _ r hne17],
       fun v => Empty.elim v, fun _ _ => rfl⟩,
      fun hne => by
        have h1617 : (.reg .X16 : Reg) ≠ .reg .X17 := by decide
        dsimp only [armMach]
        rw [get_wr_of_ne _ d _ (.reg .X16) hne.symm, get_wr_of_ne _ d _ (.reg .X16) hne.symm,
          get_wr_of_ne _ .X17 _ (.reg .X16) h1617]⟩

/-- `FallsTo` specification for `armBitfieldInsert?` mirroring `GprTargetExt.mulAdd_spec`. -/
theorem armBitfieldInsert_spec {h : Host} {k w : Nat} {op : ArmBitfieldInsertOp}
    {rdst rsrc : Reg} {lsb width : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vdst vsrc : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob))
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    let res : BitVec w := op.eval vdst vsrc lsb width
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armBitfieldInsert_wp hins hdst hsrc) ?_)
  rintro s' ⟨hhold, hmem, hfr, _⟩
  exact ⟨⟨hhold.holds, fun hw32 _ => by subst hw32; exact hhold.zero32, hmem⟩, hfr⟩

/-- Frame-preserving variant of `armBitfieldInsert_spec` proving `.X16` (`ScrAddr`)
is unmodified. -/
theorem armBitfieldInsert_scrReg_spec {h : Host} {k w : Nat} {op : ArmBitfieldInsertOp}
    {rdst rsrc : Reg} {lsb width : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vdst vsrc : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob))
    (hrd : rd ∉ armScratch)
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    let res : BitVec w := op.eval vdst vsrc lsb width
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post := by
  letI := h
  have hx16 : rd ≠ .reg .X16 := fun e => hrd (e ▸ x16_mem_scratch)
  refine armFallsTo_of_wp (armWp_mono (armBitfieldInsert_wp hins hdst hsrc) ?_)
  rintro s' ⟨hhold, hmem, hfr, h16⟩
  exact ⟨⟨hhold.holds, fun hw32 _ => by subst hw32; exact hhold.zero32, hmem, h16 hx16⟩, hfr⟩

/-- Direct `BFI` `FallsTo` specification. -/
theorem armBfi_spec {h : Host} {k w lsb width : Nat} {rdst rsrc rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vdst vsrc : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armBfi? w rdst rsrc lsb width rd = some (dirs, clob))
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    let lowMask := armLowMask w width
    let res : BitVec w := (vdst &&& ~~~(lowMask <<< lsb)) ||| ((vsrc &&& lowMask) <<< lsb)
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armBitfieldInsert_spec hins hdst hsrc

/-- Pattern-matcher `BFI` `FallsTo` spec directly against
`(vdst &&& clearMask) ||| ((vsrc &&& lowMask) <<< lsb)`. -/
theorem armMatchBfi_spec {h : Host} {k w : Nat} {clearMask lowMask : BitVec w} {lsb : Nat}
    {rdst rsrc rd : Reg} {dirs : List Directive} {clob : FlagMask}
    {vdst vsrc : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hins : armMatchBfi? w clearMask lowMask lsb rdst rsrc rd = some (dirs, clob))
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    let res : BitVec w := (vdst &&& clearMask) ||| ((vsrc &&& lowMask) <<< lsb)
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  unfold armMatchBfi? at hins; split at hins
  · cases hins
  · cases hmw : armLowMaskWidth? lowMask with
    | none => simp [hmw] at hins
    | some width =>
      simp only [hmw] at hins; split at hins
      · rename_i hcm
        have hcm' : clearMask = ~~~(armLowMask w (min width (w - lsb)) <<< lsb) :=
          beq_iff_eq.mp hcm
        have ⟨_, _, hmeq⟩ := armLowMaskWidth?_sound hmw
        have hspec := armBfi_spec (h := h) (k := k) (post := post) hins hdst hsrc
        have hres :
            (vdst &&& ~~~(armLowMask w (min width (w - lsb)) <<< lsb)) |||
              ((vsrc &&& armLowMask w (min width (w - lsb))) <<< lsb) =
            (vdst &&& clearMask) ||| ((vsrc &&& lowMask) <<< lsb) := by
          rw [hcm', hmeq, ← and_armLowMask_shiftLeft_clamp]
        simpa [hres] using hspec
      · cases hins

/-- Direct `BFXIL` `FallsTo` specification. -/
theorem armBfxil_spec {h : Host} {k w lsb width : Nat} {rdst rsrc rd : Reg}
    {dirs : List Directive} {clob : FlagMask} {vdst vsrc : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armBfxil? w rdst rsrc lsb width rd = some (dirs, clob))
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    let lowMask := armLowMask w width
    let res : BitVec w := (vdst &&& ~~~lowMask) ||| ((vsrc >>> lsb) &&& lowMask)
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armBitfieldInsert_spec hins hdst hsrc

/-- Pattern-matcher `BFXIL` `FallsTo` spec directly against
`(vdst &&& clearMask) ||| ((vsrc >>> lsb) &&& lowMask)`. -/
theorem armMatchBfxil_spec {h : Host} {k w : Nat} {clearMask lowMask : BitVec w} {lsb : Nat}
    {rdst rsrc rd : Reg} {dirs : List Directive} {clob : FlagMask}
    {vdst vsrc : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hins : armMatchBfxil? w clearMask lowMask lsb rdst rsrc rd = some (dirs, clob))
    (hdst : GprHolds (armMach.getGpr s rdst) (.bits w) vdst)
    (hsrc : GprHolds (armMach.getGpr s rsrc) (.bits w) vsrc) :
    let res : BitVec w := (vdst &&& clearMask) ||| ((vsrc >>> lsb) &&& lowMask)
    armMach.FallsTo armCondReads h k dirs (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armZeroUpper32Bitfield = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  unfold armMatchBfxil? at hins; split at hins
  · cases hins
  · cases hmw : armLowMaskWidth? lowMask with
    | none => simp [hmw] at hins
    | some width =>
      simp only [hmw] at hins; split at hins
      · rename_i hcm
        have hcm' : clearMask = ~~~lowMask := beq_iff_eq.mp hcm
        have ⟨_, _, hmeq⟩ := armLowMaskWidth?_sound hmw
        have hspec := armBfxil_spec (h := h) (k := k) (post := post) hins hdst hsrc
        simpa [hcm', hmeq] using hspec
      · cases hins

/-! ## 4. Purity Predicates Matching `IselPairLemmas3` -/

/-- Structural purity predicate matching `IselPairLemmas.isPureOp` on bitfield & move ops
(zero labels, zero PC-relative expressions, zero memory/branch instructions). Kept independent
of `IselPairLemmas` so `Targ.lean` can import `IselBitfieldLemmas` without cycles. -/
@[expose]
def isBitfieldPureOp {w : RegWidth} : Operation w → Bool
  | .UBFM _ _ _ _ | .SBFM _ _ _ _ | .BFM _ _ _ _ | .ORR_s _ _ _ => true
  | _ => false

/-- Instruction-level purity predicate matching `IselPairLemmas.isPureInstr`. -/
@[expose]
def isBitfieldPureInstr (i : Instr) : Bool :=
  isBitfieldPureOp i.operation

/-- Directive-level purity predicate matching `IselPairLemmas.isPureDir`. -/
@[expose]
def isBitfieldPureDir : Directive → Bool
  | .instr i => isBitfieldPureInstr i
  | _ => false

/-- Bounded pure instruction list matching `IselPairLemmas3.PureIns`. -/
@[expose]
def BitfieldPureIns (bound : Nat) (is : List Instr) : Prop :=
  is.length ≤ bound ∧ ∀ i ∈ is, isBitfieldPureInstr i = true

/-- Bounded pure directive list (`length < 2 ^ 64`) matching `IselPairLemmas3.PureB`. -/
@[expose]
def BitfieldPureB (c : List Directive) : Prop :=
  c.length < 2 ^ 64 ∧ ∀ d ∈ c, isBitfieldPureDir d = true

theorem BitfieldPureIns.emitClean {n : Nat} {is : List Instr} (h : BitfieldPureIns n is)
    (hn : n < 2 ^ 64 := by decide) : BitfieldPureB (emitClean is) := by
  refine ⟨?_, fun d hd => ?_⟩
  · rw [LeanQbe.T.emitClean, List.length_map]; exact Nat.lt_of_le_of_lt h.1 hn
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd; exact h.2 i hi

/-- `armBitfieldIns` always emits at most 1 pure bitfield instruction. -/
theorem armBitfieldIns_pure {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {ci : List Instr} {cl : FlagMask}
    (h : armBitfieldIns op w rn lsb width rd = some (ci, cl)) :
    BitfieldPureIns 1 ci := by
  rcases armBitfieldIns_eq_some h with ⟨_, _, _, _, _, _, _, rfl, _⟩
  refine ⟨Nat.le_refl 1, fun i hi => ?_⟩
  simp only [List.mem_singleton] at hi; subst hi; cases op <;> rfl

/-- `armBitfield?` satisfies `BitfieldPureB` (direct bridge to `IselPairLemmas3.PureB`). -/
theorem armBitfield?_pureB {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {dirs : List Directive} {cl : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, cl)) :
    BitfieldPureB dirs := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  exact (armBitfieldIns_pure hci).emitClean

/-- `armBitfieldInsertIns` always emits at most 3 pure bitfield/move instructions. -/
theorem armBitfieldInsertIns_pure {op : ArmBitfieldInsertOp} {w : Nat} {rdst rsrc : Reg}
    {lsb width : Nat} {rd : Reg} {ci : List Instr} {cl : FlagMask}
    (h : armBitfieldInsertIns op w rdst rsrc lsb width rd = some (ci, cl)) :
    BitfieldPureIns 3 ci := by
  rcases armBitfieldInsertIns_eq_some h with ⟨_, _, _, _, _, _, _, _, _, _, hcases⟩
  rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · refine ⟨Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 1)), fun i hi => ?_⟩
    simp only [List.mem_singleton] at hi; subst hi; cases op <;> rfl
  · refine ⟨Nat.le_succ_of_le (Nat.le_refl 2), fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rfl
    · cases op <;> rfl
  · refine ⟨Nat.le_refl 3, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · rfl
    · cases op <;> rfl

/-- `armBitfieldInsert?` satisfies `BitfieldPureB` (direct bridge to `IselPairLemmas3.PureB`). -/
theorem armBitfieldInsert?_pureB {op : ArmBitfieldInsertOp} {w : Nat} {rdst rsrc : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {cl : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, cl)) :
    BitfieldPureB dirs := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  exact (armBitfieldInsertIns_pure hci).emitClean

/-! ## 5. `AsmV2` `encodeInstr`/`decodeWord` Round-Trip Verification -/

private theorem bf_range_false {a b n : Nat} (ha : a < n) (hb : b < n) :
    (a >= n || b >= n) = false := by
  rw [Bool.or_eq_false_iff, decide_eq_false (Nat.not_le_of_gt ha),
    decide_eq_false (Nat.not_le_of_gt hb)]; exact ⟨rfl, rfl⟩

/-- Every unary bitfield instruction (`UBFX`/`SBFX`/`UBFIZ`) emitted under valid bounds encodes
via `AsmV2.encodeInstr`, decodes via `AsmV2.decodeWord`, and satisfies `AsmV2.ArmMatchesKraken`. -/
theorem armBitfieldInstr_asmV2_roundtrip (op : ArmBitfieldOp) (rw : RegWidth)
    (rd rn : XReg) {lsb width : Nat} (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits)
    (resolveLabel : String → Except String Int) (resolvePool : ConstExpr → Except String Int)
    (pc : Nat) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, AsmV2.evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int)) :
    let ins := armBitfieldInstrI op rw rd rn lsb width
    ∃ w32 dec,
      AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 ∧
      AsmV2.decodeWord w32 = some dec ∧
      AsmV2.ArmMatchesKraken dec ins pc labels poolAddr := by
  intro ins
  have hlt_lsb : lsb < rw.bits := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw1) hle
  have hlt_hi : lsb + width - 1 < rw.bits :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hw1 (Nat.le_add_left width lsb))
      Nat.zero_lt_one) hle
  have hlt_wd : width - 1 < rw.bits :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hw1 Nat.zero_lt_one)
      (Nat.le_trans (Nat.le_add_left width lsb) hle)
  have henc : ∃ w32, AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 := by
    have hfrU32 : AsmV2.findRow .ubfm .W32 =
        some (AsmV2.mkBitfield "UBFM_32M_bitfield" .ubfm .W32 0#1 2#2) := rfl
    have hfrU64 : AsmV2.findRow .ubfm .W64 =
        some (AsmV2.mkBitfield "UBFM_64M_bitfield" .ubfm .W64 1#1 2#2) := rfl
    have hfrS32 : AsmV2.findRow .sbfm .W32 =
        some (AsmV2.mkBitfield "SBFM_32M_bitfield" .sbfm .W32 0#1 0#2) := rfl
    have hfrS64 : AsmV2.findRow .sbfm .W64 =
        some (AsmV2.mkBitfield "SBFM_64M_bitfield" .sbfm .W64 1#1 0#2) := rfl
    cases op <;> cases rw
    all_goals
      simp only [RegWidth.bits, MemWidth.bits] at hlt_lsb hlt_hi hlt_wd
      dsimp only [ins, armBitfieldInstrI, armUbfxInstrI, armSbfxInstrI, armUbfizInstrI,
        armIselInsI, AsmV2.encodeInstr, AsmV2.selectEncoding, AsmV2.emitRow,
        RegWidth.bits, MemWidth.bits]
    · exact ⟨_, by simp only [bf_range_false hlt_lsb hlt_hi, Bool.false_eq_true, ↓reduceIte,
        hfrU32, bind, Except.bind]; rfl⟩
    · exact ⟨_, by simp only [bf_range_false hlt_lsb hlt_hi, Bool.false_eq_true, ↓reduceIte,
        hfrU64, bind, Except.bind]; rfl⟩
    · exact ⟨_, by simp only [bf_range_false hlt_lsb hlt_hi, Bool.false_eq_true, ↓reduceIte,
        hfrS32, bind, Except.bind]; rfl⟩
    · exact ⟨_, by simp only [bf_range_false hlt_lsb hlt_hi, Bool.false_eq_true, ↓reduceIte,
        hfrS64, bind, Except.bind]; rfl⟩
    · exact ⟨_, by simp only [bf_range_false (Nat.mod_lt _ (by decide)) hlt_wd,
        Bool.false_eq_true, ↓reduceIte, hfrU32, bind, Except.bind]; rfl⟩
    · exact ⟨_, by simp only [bf_range_false (Nat.mod_lt _ (by decide)) hlt_wd,
        Bool.false_eq_true, ↓reduceIte, hfrU64, bind, Except.bind]; rfl⟩
  rcases henc with ⟨w32, hw32⟩
  rcases AsmV2.encodeInstr_sound resolveLabel resolvePool pc labels poolAddr hLbl hPool ins w32
    hw32 with ⟨dec, hdec, hmatch⟩
  exact ⟨w32, dec, hw32, hdec, hmatch⟩

/-- End-to-end `AsmV2` `encodeInstr`/`decodeWord` round-trip for every directive emitted by
`armBitfield?` (`UBFX`, `SBFX`, `UBFIZ`). -/
theorem armBitfield?_asmV2_roundtrip {op : ArmBitfieldOp} {w : Nat} {rn : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob))
    (resolveLabel : String → Except String Int) (resolvePool : ConstExpr → Except String Int)
    (pc : Nat) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, AsmV2.evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int)) :
    ∀ d ∈ dirs, ∃ ins w32 dec,
      d = .instr ins ∧
      AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 ∧
      AsmV2.decodeWord w32 = some dec ∧
      AsmV2.ArmMatchesKraken dec ins pc labels poolAddr := by
  rcases armBitfield?_eq_some h with ⟨rw, n, dreg, hok, hw, rfl, rfl, rfl, rfl⟩
  have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok
  have hbits := armBfWidth?_bits hw; subst hbits
  intro dir hdir; simp only [List.mem_singleton] at hdir; subst hdir
  have ⟨w32, dec, henc, hdec, hmatch⟩ :=
    armBitfieldInstr_asmV2_roundtrip op rw dreg n hw1 hle resolveLabel resolvePool
      pc labels poolAddr hLbl hPool
  exact ⟨armBitfieldInstrI op rw dreg n lsb width, w32, dec, rfl, henc, hdec, hmatch⟩

/-- `AsmV2` `encodeInstr`/`decodeWord` round-trip for the `ORR_s` register move used by
non-in-place `armBitfieldInsert?`. -/
theorem armBfMovInstr_asmV2_roundtrip (rw : RegWidth) (rd rs : XReg)
    (resolveLabel : String → Except String Int) (resolvePool : ConstExpr → Except String Int)
    (pc : Nat) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, AsmV2.evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int)) :
    let ins := armBfMovInstrI rw rd rs
    ∃ w32 dec,
      AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 ∧
      AsmV2.decodeWord w32 = some dec ∧
      AsmV2.ArmMatchesKraken dec ins pc labels poolAddr := by
  intro ins
  have henc : ∃ w32, AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 := by
    cases rw
    · have hr : ∃ r, AsmV2.findRow .orrSh .W32 = some r := ⟨_, rfl⟩
      rcases hr with ⟨r, hr⟩
      exact ⟨_, by
        dsimp only [ins, armBfMovInstrI, armIselInsI, sh, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.selectShiftReg, AsmV2.emitRow]
        simp only [hr, bind, Except.bind, RegWidth.bits, MemWidth.bits]; rfl⟩
    · have hr : ∃ r, AsmV2.findRow .orrSh .W64 = some r := ⟨_, rfl⟩
      rcases hr with ⟨r, hr⟩
      exact ⟨_, by
        dsimp only [ins, armBfMovInstrI, armIselInsI, sh, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.selectShiftReg, AsmV2.emitRow]
        simp only [hr, bind, Except.bind, RegWidth.bits, MemWidth.bits]; rfl⟩
  rcases henc with ⟨w32, hw32⟩
  rcases AsmV2.encodeInstr_sound resolveLabel resolvePool pc labels poolAddr hLbl hPool ins w32
    hw32 with ⟨dec, hdec, hmatch⟩
  exact ⟨w32, dec, hw32, hdec, hmatch⟩

/-! ### Standalone ARMv8-A `BFM` `<regdiagram>` Spec & Disjointness (Ready for `A6-WIRE` `AsmV2`) -/

/-- Official ARMv8-A `ISA_A64_xml` `<regdiagram>` row for `BFM_32M_bitfield` / `BFM_64M_bitfield`
(`opc = 0b01`, bits `[28:23] = 100110`, `N = sf`), matching `AsmV2.mkBitfield` (`SBFM` = `0b00`,
`UBFM` = `0b10`). Ready for mechanical insertion into `AsmV2.ArmXmlSpec.grpBitfieldExtr` in
`A6-WIRE` (`ArmXmlOp.bfm`). -/
@[expose]
def armBfmXmlRow (w : RegWidth) : AsmV2.ArmXmlRow :=
  let sf : BitVec 1 := match w with | .W32 => 0#1 | .W64 => 1#1
  let encId := match w with | .W32 => "BFM_32M_bitfield" | .W64 => "BFM_64M_bitfield"
  AsmV2.mkBitfield encId .ubfm w sf 1#2

/-- `FieldEnv` packing for `BFM rd, rn, #immr, #imms`. -/
@[expose]
def armBfmFieldEnv {w : RegWidth} (rd rn : RegOrZr w) (immr imms : Nat) : AsmV2.FieldEnv :=
  [(.immr, immr), (.imms, imms), (.rn, AsmV2.regZrCode rn), (.rd, AsmV2.regZrCode rd)]

/-- Encode a `BFM` instruction into its 32-bit ARMv8-A machine word via `AsmV2.packWord`. -/
@[expose]
def armBfmPackWord {w : RegWidth} (rd rn : RegOrZr w) (immr imms : Nat) : BitVec 32 :=
  AsmV2.packWord (armBfmXmlRow w) (armBfmFieldEnv rd rn immr imms)

/-- Both `BFM_32M_bitfield` and `BFM_64M_bitfield` pass `AsmV2.rowWfB`. -/
theorem armBfmXmlRow_wf (w : RegWidth) : AsmV2.rowWfB (armBfmXmlRow w) = true := by
  cases w <;> decide

/-- Both `BFM` rows refine `AsmV2.grpBitfieldExtr`'s group bit-prefix. -/
theorem armBfmXmlRow_refines_grpBitfieldExtr (w : RegWidth) :
    AsmV2.refinesB AsmV2.grpBitfieldExtr.grpMask.toNat AsmV2.grpBitfieldExtr.grpVal.toNat
      (armBfmXmlRow w).fixedMask.toNat (armBfmXmlRow w).fixedVal.toNat = true := by
  cases w <;> decide

/-- Both `BFM` rows are mutually disjoint from each other and from all 148 existing rows in
`AsmV2.armXmlTable` (`<= std3` via `decide`). -/
theorem armBfmXmlRow_disjoint_table (w : RegWidth) :
    AsmV2.armXmlTable.all (fun r =>
      AsmV2.patternsDisjointB (armBfmXmlRow w).fixedMask.toNat (armBfmXmlRow w).fixedVal.toNat
        r.fixedMask.toNat r.fixedVal.toNat) = true := by
  cases w <;> decide

theorem armBfmXmlRow_w32_w64_disjoint :
    AsmV2.patternsDisjointB (armBfmXmlRow .W32).fixedMask.toNat (armBfmXmlRow .W32).fixedVal.toNat
      (armBfmXmlRow .W64).fixedMask.toNat (armBfmXmlRow .W64).fixedVal.toNat = true := by
  decide

private theorem bv32_shift_ofNat_getLsbD_in {v n lo j : Nat}
    (hj : j < n) (hle32 : lo + n ≤ 32) :
    (BitVec.ofNat 32 v <<< lo).getLsbD (lo + j) = v.testBit j := by
  have hi32 : lo + j < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj lo) hle32
  have hj32 : j < 32 := Nat.lt_of_le_of_lt (Nat.le_add_left j lo) hi32
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  simp only [hi32, decide_true, Bool.true_and,
    decide_eq_false (Nat.not_lt_of_ge (Nat.le_add_right lo j)),
    Bool.not_false, Nat.add_sub_cancel_left, hj32]

private theorem bv32_shift_ofNat_getLsbD_out (n : Nat) {v lo i : Nat}
    (hv : v < 2 ^ n) (hi32 : i < 32) (hout : i < lo ∨ lo + n ≤ i) :
    (BitVec.ofNat 32 v <<< lo).getLsbD i = false := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  rcases hout with hlt | hge
  · simp only [hi32, hlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hlo : lo ≤ i := Nat.le_trans (Nat.le_add_right lo n) hge
    have hge_n : n ≤ i - lo := Nat.le_sub_of_add_le' hge
    simp only [hi32, decide_true, Bool.true_and, decide_eq_false (Nat.not_lt_of_ge hlo),
      Bool.not_false, decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le i lo) hi32)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge_n))

private theorem bv32_extract_zero_getLsbD {x : BitVec 32} {k i : Nat}
    (hz : x.extractLsb' 0 k = 0#k) (hi : i < k) : x.getLsbD i = false := by
  have h := congrArg (fun b : BitVec k => b.getLsbD i) hz
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, Nat.zero_add,
    decide_eq_true hi, Bool.true_and] at h
  exact h

/-- Bit-level `packWord` / `matchRow` / `extractFields` round-trip for every `BFM` instruction
with `immr < w.bits` and `imms < w.bits` (covering all `armBfiInstrI` and `armBfxilInstrI`). -/
theorem armBfmPackWord_roundtrip {w : RegWidth} (rd rn : RegOrZr w) {immr imms : Nat}
    (hr : immr < w.bits) (hs : imms < w.bits) :
    let row := armBfmXmlRow w
    let env := armBfmFieldEnv rd rn immr imms
    let word := armBfmPackWord rd rn immr imms
    AsmV2.matchRow row word = true ∧ AsmV2.extractFields row word = env := by
  have hrd : AsmV2.regZrCode rd < 32 := AsmV2.regZrCode_lt32 rd
  have hrn : AsmV2.regZrCode rn < 32 := AsmV2.regZrCode_lt32 rn
  have hlt64 : immr < 64 ∧ imms < 64 := by
    cases w
    · exact ⟨Nat.lt_trans hr (by decide), Nat.lt_trans hs (by decide)⟩
    · exact ⟨hr, hs⟩
  have hword :
      armBfmPackWord rd rn immr imms =
        (armBfmXmlRow w).fixedVal |||
        (BitVec.ofNat 32 immr <<< 16) |||
        (BitVec.ofNat 32 imms <<< 10) |||
        (BitVec.ofNat 32 (AsmV2.regZrCode rn) <<< 5) |||
        (BitVec.ofNat 32 (AsmV2.regZrCode rd) <<< 0) := by
    cases w <;>
      (dsimp only [armBfmPackWord, armBfmXmlRow, armBfmFieldEnv, AsmV2.mkBitfield, AsmV2.packWord,
        AsmV2.packFields, AsmV2.FieldEnv.fget]
       simp [Nat.mod_eq_of_lt hlt64.1, Nat.mod_eq_of_lt hlt64.2,
         Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hrd])
  have hfixedLow : ∀ {i : Nat}, i < 22 → (armBfmXmlRow w).fixedVal.getLsbD i = false := fun hi =>
    bv32_extract_zero_getLsbD (by cases w <;> decide) hi
  have hmaskLow : ∀ {i : Nat}, i < 22 → (armBfmXmlRow w).fixedMask.getLsbD i = false := fun hi =>
    bv32_extract_zero_getLsbD (by cases w <;> decide) hi
  have hfixedMaskId : (armBfmXmlRow w).fixedVal &&& (armBfmXmlRow w).fixedMask =
      (armBfmXmlRow w).fixedVal := by cases w <;> rfl
  have hextrBit : ∀ (lo len v : Nat), v < 2 ^ len → lo + len ≤ 22 →
      (∀ j, j < len → (armBfmPackWord rd rn immr imms).getLsbD (lo + j) = v.testBit j) →
      ((armBfmPackWord rd rn immr imms).extractLsb' lo len).toNat = v := by
    intro lo len v hv _ hbits
    have hbv : (armBfmPackWord rd rn immr imms).extractLsb' lo len = BitVec.ofNat len v := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, decide_eq_true hj,
        Bool.true_and, Bool.true_and, hbits j hj]
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have e1 : ((armBfmPackWord rd rn immr imms).extractLsb' 16 6).toNat = immr :=
    hextrBit 16 6 immr hlt64.1 (by decide) fun j hj => by
      have hi22 : 16 + j < 22 := Nat.add_lt_add_left hj 16
      have hi32 : 16 + j < 32 := Nat.lt_trans hi22 (by decide)
      have h16 : 16 ≤ 16 + j := Nat.le_add_right 16 j
      rw [hword]; simp only [BitVec.getLsbD_or]
      rw [hfixedLow hi22,
        bv32_shift_ofNat_getLsbD_in hj (by decide),
        bv32_shift_ofNat_getLsbD_out 6 hlt64.2 hi32 (Or.inr h16),
        bv32_shift_ofNat_getLsbD_out 5 hrn hi32 (Or.inr (Nat.le_trans (by decide) h16)),
        bv32_shift_ofNat_getLsbD_out 5 hrd hi32 (Or.inr (Nat.le_trans (by decide) h16))]
      simp only [Bool.false_or, Bool.or_false]
  have e2 : ((armBfmPackWord rd rn immr imms).extractLsb' 10 6).toNat = imms :=
    hextrBit 10 6 imms hlt64.2 (by decide) fun j hj => by
      have hi16 : 10 + j < 16 := Nat.add_lt_add_left hj 10
      have hi22 : 10 + j < 22 := Nat.lt_trans hi16 (by decide)
      have hi32 : 10 + j < 32 := Nat.lt_trans hi22 (by decide)
      have h10 : 10 ≤ 10 + j := Nat.le_add_right 10 j
      rw [hword]; simp only [BitVec.getLsbD_or]
      rw [hfixedLow hi22,
        bv32_shift_ofNat_getLsbD_out 6 hlt64.1 hi32 (Or.inl hi16),
        bv32_shift_ofNat_getLsbD_in hj (by decide),
        bv32_shift_ofNat_getLsbD_out 5 hrn hi32 (Or.inr h10),
        bv32_shift_ofNat_getLsbD_out 5 hrd hi32 (Or.inr (Nat.le_trans (by decide) h10))]
      simp only [Bool.false_or, Bool.or_false]
  have e3 : ((armBfmPackWord rd rn immr imms).extractLsb' 5 5).toNat = AsmV2.regZrCode rn :=
    hextrBit 5 5 _ hrn (by decide) fun j hj => by
      have hi10 : 5 + j < 10 := Nat.add_lt_add_left hj 5
      have hi22 : 5 + j < 22 := Nat.lt_trans hi10 (by decide)
      have hi32 : 5 + j < 32 := Nat.lt_trans hi22 (by decide)
      rw [hword]; simp only [BitVec.getLsbD_or]
      rw [hfixedLow hi22,
        bv32_shift_ofNat_getLsbD_out 6 hlt64.1 hi32 (Or.inl (Nat.lt_trans hi10 (by decide))),
        bv32_shift_ofNat_getLsbD_out 6 hlt64.2 hi32 (Or.inl hi10),
        bv32_shift_ofNat_getLsbD_in hj (by decide),
        bv32_shift_ofNat_getLsbD_out 5 hrd hi32 (Or.inr (Nat.le_add_right 5 j))]
      simp only [Bool.false_or, Bool.or_false]
  have e4 : ((armBfmPackWord rd rn immr imms).extractLsb' 0 5).toNat = AsmV2.regZrCode rd :=
    hextrBit 0 5 _ hrd (by decide) fun j hj => by
      have hi5 : 0 + j < 5 := by rwa [Nat.zero_add]
      have hi22 : 0 + j < 22 := Nat.lt_trans hi5 (by decide)
      have hi32 : 0 + j < 32 := Nat.lt_trans hi22 (by decide)
      rw [hword]; simp only [BitVec.getLsbD_or]
      rw [hfixedLow hi22,
        bv32_shift_ofNat_getLsbD_out 6 hlt64.1 hi32 (Or.inl (Nat.lt_trans hi5 (by decide))),
        bv32_shift_ofNat_getLsbD_out 6 hlt64.2 hi32 (Or.inl (Nat.lt_trans hi5 (by decide))),
        bv32_shift_ofNat_getLsbD_out 5 hrn hi32 (Or.inl hi5),
        bv32_shift_ofNat_getLsbD_in hj (by decide)]
      simp only [Bool.false_or, Bool.or_false]
  have hextr : AsmV2.extractFields (armBfmXmlRow w) (armBfmPackWord rd rn immr imms) =
      armBfmFieldEnv rd rn immr imms := by
    have hfields : (armBfmXmlRow w).fields =
        [⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] := by cases w <;> rfl
    simp only [AsmV2.extractFields, hfields, List.map_cons, List.map_nil, armBfmFieldEnv,
      e1, e2, e3, e4]
  have hmf : AsmV2.matchFixed (armBfmXmlRow w) (armBfmPackWord rd rn immr imms) = true := by
    rw [AsmV2.matchFixed, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hword]
    by_cases h22 : i < 22
    · rw [hmaskLow h22, hfixedLow h22, Bool.and_false]
    · have hge22 : 22 ≤ i := Nat.le_of_not_lt h22
      simp only [BitVec.getLsbD_or]
      rw [bv32_shift_ofNat_getLsbD_out 6 hlt64.1 hi (Or.inr hge22),
        bv32_shift_ofNat_getLsbD_out 6 hlt64.2 hi (Or.inr (Nat.le_trans (by decide) hge22)),
        bv32_shift_ofNat_getLsbD_out 5 hrn hi (Or.inr (Nat.le_trans (by decide) hge22)),
        bv32_shift_ofNat_getLsbD_out 5 hrd hi (Or.inr (Nat.le_trans (by decide) hge22))]
      simp only [Bool.or_false]
      have hfm := congrArg (fun bv => bv.getLsbD i) hfixedMaskId
      rwa [BitVec.getLsbD_and] at hfm
  have hcond : AsmV2.evalCond (armBfmXmlRow w).cond (armBfmFieldEnv rd rn immr imms) = true := by
    cases w
    · change (decide (immr < 32) && decide (imms < 32)) = true
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨hr, hs⟩
    · rfl
  refine ⟨?_, hextr⟩
  rw [AsmV2.matchRow, Bool.and_eq_true, hmf, hextr, hcond]; exact ⟨rfl, rfl⟩

/-- End-to-end encoding verification for every directive emitted by `armBitfieldInsert?`
(`BFI` and `BFXIL`): every move instruction round-trips via `AsmV2.encodeInstr`/`AsmV2.decodeWord`
and every `BFM` instruction has in-range `immr`/`imms` and round-trips via `armBfmPackWord`
against the ARMv8-A `BFM` `<regdiagram>` row. -/
theorem armBitfieldInsert?_asmV2_roundtrip {op : ArmBitfieldInsertOp} {w : Nat}
    {rdst rsrc : Reg} {lsb width : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob))
    (resolveLabel : String → Except String Int) (resolvePool : ConstExpr → Except String Int)
    (pc : Nat) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, AsmV2.evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int)) :
    ∀ d ∈ dirs,
      (∃ ins w32 dec, d = .instr ins ∧
        AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 ∧
        AsmV2.decodeWord w32 = some dec ∧
        AsmV2.ArmMatchesKraken dec ins pc labels poolAddr) ∨
      (∃ (rw : RegWidth) (r1 r2 : RegOrZr rw) (immr imms : Nat),
        d = .instr (armIselInsI (.BFM r1 r2 immr imms)) ∧
        immr < rw.bits ∧ imms < rw.bits ∧
        AsmV2.matchRow (armBfmXmlRow rw) (armBfmPackWord r1 r2 immr imms) = true ∧
        AsmV2.extractFields (armBfmXmlRow rw) (armBfmPackWord r1 r2 immr imms) =
          armBfmFieldEnv r1 r2 immr imms) := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  rcases armBitfieldInsertIns_eq_some hci with
    ⟨rw, dst0, src0, d0, hok, hw, _, _, _, _, hcases⟩
  have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok
  have hbits := armBfWidth?_bits hw; subst hbits
  have hmov : ∀ a b : XReg,
      ∃ ins w32 dec, (Kraken.Directive.instr (armBfMovInstrI rw a b) : Directive) = .instr ins ∧
        AsmV2.encodeInstr resolveLabel resolvePool ins = .ok w32 ∧
        AsmV2.decodeWord w32 = some dec ∧
        AsmV2.ArmMatchesKraken dec ins pc labels poolAddr := fun a b =>
    let ⟨w32, dec, henc, hdec, hm⟩ := armBfMovInstr_asmV2_roundtrip rw a b
      resolveLabel resolvePool pc labels poolAddr hLbl hPool
    ⟨armBfMovInstrI rw a b, w32, dec, rfl, henc, hdec, hm⟩
  have hbfm : ∀ rd0 rn0 : XReg,
      ∃ (rw' : RegWidth) (r1 r2 : RegOrZr rw') (immr imms : Nat),
        (Kraken.Directive.instr (armBitfieldInsertInstrI op rw rd0 rn0 lsb width) : Directive) =
          .instr (armIselInsI (.BFM r1 r2 immr imms)) ∧
        immr < rw'.bits ∧ imms < rw'.bits ∧
        AsmV2.matchRow (armBfmXmlRow rw') (armBfmPackWord r1 r2 immr imms) = true ∧
        AsmV2.extractFields (armBfmXmlRow rw') (armBfmPackWord r1 r2 immr imms) =
          armBfmFieldEnv r1 r2 immr imms := fun rd0 rn0 => by
    cases op
    · have hr : (rw.bits - lsb) % rw.bits < rw.bits := Nat.mod_lt _ (by cases rw <;> decide)
      have hs : width - 1 < rw.bits :=
        Nat.lt_of_lt_of_le (Nat.sub_lt hw1 Nat.zero_lt_one)
          (Nat.le_trans (Nat.le_add_left width lsb) hle)
      have ⟨hm, he⟩ := armBfmPackWord_roundtrip (zr rd0 rw) (zr rn0 rw) hr hs
      exact ⟨rw, zr rd0 rw, zr rn0 rw, (rw.bits - lsb) % rw.bits, width - 1, rfl, hr, hs, hm, he⟩
    · have hr : lsb < rw.bits := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw1) hle
      have hs : lsb + width - 1 < rw.bits :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hw1 (Nat.le_add_left width lsb))
          Nat.zero_lt_one) hle
      have ⟨hm, he⟩ := armBfmPackWord_roundtrip (zr rd0 rw) (zr rn0 rw) hr hs
      exact ⟨rw, zr rd0 rw, zr rn0 rw, lsb, lsb + width - 1, rfl, hr, hs, hm, he⟩
  rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · intro dir hdir
    simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hdir; subst hdir
    exact Or.inr (hbfm d0 src0)
  · intro dir hdir
    simp only [emitClean_cons, emitClean_nil, List.mem_cons, List.not_mem_nil, or_false] at hdir
    rcases hdir with rfl | rfl
    · exact Or.inl (hmov d0 dst0)
    · exact Or.inr (hbfm d0 src0)
  · intro dir hdir
    simp only [emitClean_cons, emitClean_nil, List.mem_cons, List.not_mem_nil, or_false] at hdir
    rcases hdir with rfl | rfl | rfl
    · exact Or.inl (hmov .X17 src0)
    · exact Or.inl (hmov d0 dst0)
    · exact Or.inr (hbfm d0 .X17)

/-! ## 6. Kernel `rfl` `ParserChecks` against `Kraken.AArch64.Parser` -/

section ParserChecks

open Kraken.AArch64.Parser

private example : armUbfx? 32 (.reg .X1) 4 8 (.reg .X0) =
    some (⸨prog| ubfx w0, w1, #4, #8 ⸩, maskNone) := by rfl

private example : armUbfx? 64 (.reg .X1) 12 20 (.reg .X0) =
    some (⸨prog| ubfx x0, x1, #12, #20 ⸩, maskNone) := by rfl

private example : armSbfx? 32 (.reg .X2) 2 10 (.reg .X3) =
    some (⸨prog| sbfx w3, w2, #2, #10 ⸩, maskNone) := by rfl

private example : armSbfx? 64 (.reg .X2) 16 16 (.reg .X3) =
    some (⸨prog| sbfx x3, x2, #16, #16 ⸩, maskNone) := by rfl

private example : armUbfiz? 32 (.reg .X4) 8 8 (.reg .X5) =
    some (⸨prog| ubfiz w5, w4, #8, #8 ⸩, maskNone) := by rfl

private example : armUbfiz? 64 (.reg .X4) 3 32 (.reg .X5) =
    some (⸨prog| ubfiz x5, x4, #3, #32 ⸩, maskNone) := by rfl

private example : armBfi? 32 (.reg .X0) (.reg .X1) 8 8 (.reg .X0) =
    some (⸨prog| bfi w0, w1, #8, #8 ⸩, maskNone) := by rfl

private example : armBfi? 64 (.reg .X0) (.reg .X2) 8 16 (.reg .X0) =
    some (⸨prog| bfi x0, x2, #8, #16 ⸩, maskNone) := by rfl

private example : armBfxil? 32 (.reg .X4) (.reg .X2) 4 8 (.reg .X4) =
    some (⸨prog| bfxil w4, w2, #4, #8 ⸩, maskNone) := by rfl

private example : armBfxil? 64 (.reg .X6) (.reg .X7) 16 24 (.reg .X6) =
    some (⸨prog| bfxil x6, x7, #16, #24 ⸩, maskNone) := by rfl

private example : armBfi? 64 (.reg .X1) (.reg .X2) 8 16 (.reg .X0) =
    some (⸨prog|
      mov x0, x1
      bfi x0, x2, #8, #16
    ⸩, maskNone) := by rfl

private example : armBfxil? 32 (.reg .X1) (.reg .X0) 4 8 (.reg .X0) =
    some (⸨prog|
      mov w17, w0
      mov w0, w1
      bfxil w0, w17, #4, #8
    ⸩, maskNone) := by rfl

end ParserChecks

/-! ## `PureB` Bounds (`Arm64.IselPure`) -/

/-- `isBitfieldPureInstr` implies `IselPure.isPureInstr`. -/
theorem isBitfieldPureInstr_imp_isPureInstr {i : Instr} (h : isBitfieldPureInstr i = true) :
    isPureInstr i = true := by
  rcases i with ⟨w, op⟩
  by_cases hp : isPureOp op = true
  · exact hp
  · exfalso
    cases op with
    | UBFM _ _ _ _ | SBFM _ _ _ _ | BFM _ _ _ _ | ORR_s _ _ _ => exact hp rfl
    | _ => exact Bool.false_ne_true h

/-- `BitfieldPureB` implies `IselPure.PureB`. -/
theorem BitfieldPureB_imp_PureB {c : List Directive} (h : BitfieldPureB c) : PureB c := by
  refine ⟨h.1, fun d hd => ?_⟩
  have hp := h.2 d hd
  cases d with
  | instr i => exact isBitfieldPureInstr_imp_isPureInstr hp
  | _ => cases hp

/-- Direct `IselPure.PureB` proof for `armBitfield?` (`UBFX`/`SBFX`/`UBFIZ`). -/
theorem armBitfield_pureB {op : ArmBitfieldOp} {w : Nat} {rn : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob)) : PureB dirs :=
  BitfieldPureB_imp_PureB (armBitfield?_pureB h)

/-- Direct `IselPure.PureB` proof for `armBitfieldInsert?` (`BFI`/`BFXIL`). -/
theorem armBitfieldInsert_pureB {op : ArmBitfieldInsertOp} {w : Nat}
    {rdst rsrc : Reg} {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob)) : PureB dirs :=
  BitfieldPureB_imp_PureB (armBitfieldInsert?_pureB h)

end LeanQbe.T.Arm64
