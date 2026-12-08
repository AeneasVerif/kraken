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

open LeanQbe.T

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

/-- Characterize `armBitfieldBoundsOk` as exact arithmetic inequalities. -/
theorem armBitfieldBoundsOk_iff {w lsb width : Nat} :
    armBitfieldBoundsOk w lsb width = true ↔
      (w = 32 ∨ w = 64) ∧ 1 ≤ width ∧ lsb + width ≤ w := by
  simp only [armBitfieldBoundsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Nat.blt_eq, Nat.ble_eq]
  omega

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
    exact (decide_eq_true (by omega)).symm
  · simp only [hge, ↓reduceIte]
    have hlt : width < w := by omega
    have hpow : 2 ^ width < 2 ^ w := Nat.pow_lt_pow_right (by decide) hlt
    have hpos : 1 ≤ 2 ^ width := Nat.one_le_two_pow
    have hsub : ((1#w <<< width) - 1#w).toNat = 2 ^ width - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpos hpow), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt hpow]
      have : (2 ^ w - 1 + 2 ^ width) = (2 ^ width - 1) + 2 ^ w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hsub,
      Nat.testBit_two_pow_sub_one]

/-- For every `width ≤ w`, `armLowMask w width = (1#w <<< width) - 1#w`. -/
theorem armLowMask_eq_sub_one {w width : Nat} (hle : width ≤ w) :
    armLowMask w width = (1#w <<< width) - 1#w := by
  unfold armLowMask
  by_cases hge : width ≥ w
  · have heq : width = w := by omega
    subst heq
    simp only [Nat.le_refl, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hpos : 1 ≤ 2 ^ width := Nat.one_le_two_pow
    have h0 : (1#width <<< width).toNat = 0 := by
      simp
    rw [BitVec.toNat_not, BitVec.toNat_zero, Nat.sub_zero, BitVec.toNat_sub, h0]
    cases width with
    | zero => decide
    | succ n =>
      have h1 : (1#(n + 1)).toNat = 1 := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ (n + 1) by
          have := Nat.one_le_two_pow (n := n); omega)]
      rw [h1, Nat.add_zero, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := n + 1); omega)]
      omega
  · simp [hge]

/-- Soundness of `armLowMaskWidth?`: any `some width` certifies `mask = armLowMask w width`. -/
theorem armLowMaskWidth?_sound {w : Nat} {mask : BitVec w} {width : Nat}
    (h : armLowMaskWidth? mask = some width) :
    1 ≤ width ∧ width ≤ w ∧ mask = armLowMask w width := by
  unfold armLowMaskWidth? at h
  split at h
  · cases h
  · split at h
    · rename_i hne hall
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h
        subst h
        simp only [Nat.blt_eq] at hw
        simp only [beq_iff_eq] at hall
        exact ⟨hw, Nat.le_refl _, by rw [hall]; simp [armLowMask]⟩
      · cases h
    · dsimp only at h
      split at h
      · rename_i hchk
        simp only [Option.some.injEq] at h
        subst h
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
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.extractLsb']

/-- Zero-extending a `width`-bit `take` equals masking with `armLowMask w width`. -/
theorem take_zeroExtend_eq_and_armLowMask {w : Nat} (x : BitVec w) (width : Nat) :
    (x.take width).zeroExtend w = x &&& armLowMask w width := by
  rw [bitvec_take_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, getLsbD_armLowMask width i hi]
  simp only [hi, decide_true, Bool.true_and, Bool.and_comm]

/-- `UBFX` bitvector semantics: `evalUBFM x lsb (lsb + width - 1) = (x >>> lsb) &&& armLowMask`. -/
theorem evalUBFM_ubfx (rw : RegWidth) (x : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalUBFM (w := rw) x lsb (lsb + width - 1) = (x >>> lsb) &&& armLowMask rw.bits width := by
  have h1 : lsb % rw.bits = lsb := Nat.mod_eq_of_lt (by omega)
  have h2 : (lsb + width - 1) % rw.bits = lsb + width - 1 := Nat.mod_eq_of_lt (by omega)
  have hge : lsb + width - 1 ≥ lsb := by omega
  have hlen : lsb + width - 1 - lsb + 1 = width := by omega
  dsimp only [evalUBFM]
  rw [h1, h2]
  simp only [hge, ↓reduceIte]
  rw [hlen]
  exact take_zeroExtend_eq_and_armLowMask (x >>> lsb) width

/-- `SBFX` bitvector semantics:
`evalSBFM x lsb (lsb + width - 1) = ((x >>> lsb).setWidth width).signExtend rw.bits`. -/
theorem evalSBFM_sbfx (rw : RegWidth) (x : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalSBFM (w := rw) x lsb (lsb + width - 1) =
      ((x >>> lsb).setWidth width).signExtend rw.bits := by
  have h1 : lsb % rw.bits = lsb := Nat.mod_eq_of_lt (by omega)
  have h2 : (lsb + width - 1) % rw.bits = lsb + width - 1 := Nat.mod_eq_of_lt (by omega)
  have hge : lsb + width - 1 ≥ lsb := by omega
  have hlen : lsb + width - 1 - lsb + 1 = width := by omega
  dsimp only [evalSBFM]
  rw [h1, h2]
  simp only [hge, ↓reduceIte, bitvec_take_eq_setWidth]
  rw [hlen]

/-- Equivalence between `SBFX` sign-extract and the classic `(x <<< shl).sshiftRight ashr` idiom. -/
theorem sbfx_eq_shl_ashr {w : Nat} (x : BitVec w) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ w) :
    ((x >>> lsb).setWidth width).signExtend w =
      (x <<< (w - lsb - width)).sshiftRight (w - width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and, decide_eq_false (by omega : ¬(w ≤ i)),
    Bool.not_false]
  by_cases hiw : i < width
  · have hlt : w - width + i < w := by omega
    simp only [hiw, hlt, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_false (by omega : ¬(w - width + i < w - lsb - width)), Bool.not_false]
    have hidx : w - width + i - (w - lsb - width) = lsb + i := by omega
    rw [hidx]
  · have hge : ¬(w - width + i < w) := by omega
    simp only [hiw, hge, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_setWidth, decide_eq_true (by omega : width - 1 < width), Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_true (by omega : w - 1 < w),
      decide_eq_false (by omega : ¬(w - 1 < w - lsb - width)), Bool.not_false]
    have hidx : w - 1 - (w - lsb - width) = lsb + (width - 1) := by omega
    rw [hidx]

/-- `UBFIZ` bitvector semantics:
`evalUBFM x ((w - lsb) % w) (width - 1) = (x &&& lowMask) <<< lsb`. -/
theorem evalUBFM_ubfiz (rw : RegWidth) (x : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalUBFM (w := rw) x ((rw.bits - lsb) % rw.bits) (width - 1) =
      (x &&& armLowMask rw.bits width) <<< lsb := by
  have h2 : (width - 1) % rw.bits = width - 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [evalUBFM]
  by_cases hlsb : lsb = 0
  · subst hlsb
    have h1 : (rw.bits - 0) % rw.bits % rw.bits = 0 := by simp
    have hlen : width - 1 + 1 = width := by omega
    rw [h1, h2]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero]
    rw [hlen]
    exact take_zeroExtend_eq_and_armLowMask x width
  · have hmod1 : (rw.bits - lsb) % rw.bits = rw.bits - lsb := Nat.mod_eq_of_lt (by omega)
    have h1 : (rw.bits - lsb) % rw.bits % rw.bits = rw.bits - lsb := by rw [hmod1, hmod1]
    have hnotge : ¬(width - 1 ≥ rw.bits - lsb) := by omega
    have hlen : width - 1 + 1 = width := by omega
    have hpos : rw.bits - (rw.bits - lsb) = lsb := by omega
    rw [h1, h2]
    simp only [hnotge, ↓reduceIte, hpos]
    rw [hlen, take_zeroExtend_eq_and_armLowMask x width]

/-- `BFI` bitvector semantics via `evalBFM`. -/
theorem evalBFM_bfi (rw : RegWidth) (dst src : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalBFM (w := rw) dst src ((rw.bits - lsb) % rw.bits) (width - 1) =
      (dst &&& ~~~(armLowMask rw.bits width <<< lsb)) |||
        ((src &&& armLowMask rw.bits width) <<< lsb) := by
  have h2 : (width - 1) % rw.bits = width - 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [evalBFM]
  by_cases hlsb : lsb = 0
  · subst hlsb
    have h1 : (rw.bits - 0) % rw.bits % rw.bits = 0 := by simp
    rw [h1, h2]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      show width - 1 + 1 = width by omega, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
      armLowMask_eq_maskOfLen]
  · have hmod1 : (rw.bits - lsb) % rw.bits = rw.bits - lsb := Nat.mod_eq_of_lt (by omega)
    have h1 : (rw.bits - lsb) % rw.bits % rw.bits = rw.bits - lsb := by rw [hmod1, hmod1]
    have hnotge : ¬(width - 1 ≥ rw.bits - lsb) := by omega
    have hlen : width - 1 + 1 = width := by omega
    have hpos : rw.bits - (rw.bits - lsb) = lsb := by omega
    rw [h1, h2]
    simp only [hnotge, ↓reduceIte, hlen, hpos, armLowMask_eq_maskOfLen]

/-- `BFXIL` bitvector semantics via `evalBFM`. -/
theorem evalBFM_bfxil (rw : RegWidth) (dst src : BitVec rw.bits) {lsb width : Nat}
    (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) :
    evalBFM (w := rw) dst src lsb (lsb + width - 1) =
      (dst &&& ~~~armLowMask rw.bits width) ||| ((src >>> lsb) &&& armLowMask rw.bits width) := by
  have h1 : lsb % rw.bits = lsb := Nat.mod_eq_of_lt (by omega)
  have h2 : (lsb + width - 1) % rw.bits = lsb + width - 1 := Nat.mod_eq_of_lt (by omega)
  have hge : lsb + width - 1 ≥ lsb := by omega
  have hlen : lsb + width - 1 - lsb + 1 = width := by omega
  dsimp only [evalBFM]
  rw [h1, h2]
  simp only [hge, ↓reduceIte, hlen, armLowMask_eq_maskOfLen]

/-- Clamping `width` to `min width (w - lsb)` preserves `(x >>> lsb) &&& armLowMask w width`. -/
theorem ushiftRight_and_armLowMask_clamp {w : Nat} (x : BitVec w) {lsb width : Nat} :
    (x >>> lsb) &&& armLowMask w width =
      (x >>> lsb) &&& armLowMask w (min width (w - lsb)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_armLowMask _ i hi,
    getLsbD_armLowMask _ i hi, BitVec.getLsbD_ushiftRight]
  by_cases hli : lsb + i < w
  · have : (i < width) ↔ (i < min width (w - lsb)) := by omega
    simp [this]
  · rw [BitVec.getLsbD_of_ge x (lsb + i) (by omega)]
    simp

/-- Clamping `width` to `min width (w - lsb)` preserves `(x &&& armLowMask w width) <<< lsb`. -/
theorem and_armLowMask_shiftLeft_clamp {w : Nat} (x : BitVec w) {lsb width : Nat} :
    (x &&& armLowMask w width) <<< lsb =
      (x &&& armLowMask w (min width (w - lsb))) <<< lsb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < lsb
  · simp [hlt]
  · have hilt : i - lsb < w := by omega
    simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_and,
      getLsbD_armLowMask (w := w) width (i - lsb) hilt,
      getLsbD_armLowMask (w := w) (min width (w - lsb)) (i - lsb) hilt]
    have : (i - lsb < width) ↔ (i - lsb < min width (w - lsb)) := by omega
    simp [this]

/-! ## 2. Unary Bitfield WP & `FallsTo` Correctness (`UBFX`, `SBFX`, `UBFIZ`) -/

/-- Any `armBitfield?` result carries `maskNone` flags. -/
theorem armBitfield?_clob_none {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob)) :
    clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  unfold armBitfieldIns at hci
  split at hci
  · cases hci
  · cases hw : armBfWidth? w <;> simp [hw] at hci
    cases hn : armBfRegX? rn <;> simp [hn] at hci
    cases hd : armBfRegX? rd <;> simp [hd] at hci
    exact hci.2.symm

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
  unfold armBitfieldIns at hci
  split at hci
  · cases hci
  · rename_i hok
    have hok' : armBitfieldBoundsOk w lsb width = true := by
      cases hb : armBitfieldBoundsOk w lsb width
      · simp [hb] at hok
      · rfl
    cases hw : armBfWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      cases rn with
      | SP => rw [hw] at hci; cases hci
      | reg n =>
        cases rd with
        | SP => rw [hw] at hci; cases hci
        | reg d =>
          dsimp only [armBfRegX?] at hci
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at hci
          rcases hci with ⟨rfl, rfl⟩
          exact ⟨rw, n, d, hok', rfl, rfl, rfl,
            by simp [emitClean_cons, emitClean_nil, armBitfieldDirI], rfl⟩

/-- Single-instruction WP for `armBitfieldDirI` (`UBFM`/`SBFM`) updating `rd` and preserving
memory and flags. -/
theorem armBitfieldDir_wp [Host] (op : ArmBitfieldOp) (rw : RegWidth) (rd rn : XReg)
    {lsb width : Nat} (hw1 : 1 ≤ width) (hle : lsb + width ≤ rw.bits) (s : MachineData) :
    _root_.Program.wp [armBitfieldDirI op rw rd rn lsb width]
      (fun s' =>
        let vn := (s.regs.getXReg rn).toBitVec.setWidth rw.bits
        s' = wr s rd ((op.eval vn lsb width).setWidth 64))
      (fun _ _ => False) s := by
  cases op
  · -- UBFX
    cases rw <;>
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        dsimp only [armBitfieldDirI, armBitfieldInstrI, armUbfxInstrI, armIselInsI]
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [evalUBFM_ubfx _ _ hw1 hle]
        dsimp only [ArmBitfieldOp.eval] at hk
        exact hk _ (by simp [wr, RegWidth.bits, MemWidth.bits])
  · -- SBFX
    cases rw <;>
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        dsimp only [armBitfieldDirI, armBitfieldInstrI, armSbfxInstrI, armIselInsI]
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [evalSBFM_sbfx _ _ hw1 hle]
        dsimp only [ArmBitfieldOp.eval] at hk
        exact hk _ (by simp [wr, RegWidth.bits, MemWidth.bits])
  · -- UBFIZ
    cases rw <;>
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        dsimp only [armBitfieldDirI, armBitfieldInstrI, armUbfizInstrI, armIselInsI]
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [evalUBFM_ubfiz _ _ hw1 hle]
        dsimp only [ArmBitfieldOp.eval] at hk
        exact hk _ (by simp [wr, RegWidth.bits, MemWidth.bits])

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
      (fun _ _ => False) s := by
  rcases armBitfield?_eq_some hins with ⟨rw, n, d, hok, hw, rfl, rfl, rfl, rfl⟩
  have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok
  have hbits : w = rw.bits := by rcases armBfWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hbits
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have hvn : (s.regs.getXReg n).toBitVec.setWidth rw.bits = vn := by
    simpa [armMach, get_reg, GprHolds] using hrn.2
  have hdir := armBitfieldDir_wp op rw d n hw1 hle s
  simp only [hvn] at hdir
  exact armWrDst_of_eq hw64 d hdir
    (by simpa using BitVec.setWidth_setWidth_of_le (op.eval vn lsb width) hw64)
    (fun _ => rfl)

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
  rcases armBitfield?_eq_some hins with ⟨rw, n, d, hok, hw, rfl, rfl, rfl, rfl⟩
  have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok
  have hbits : w = rw.bits := by rcases armBfWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hbits
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have hvn : (s.regs.getXReg n).toBitVec.setWidth rw.bits = vn := by
    simpa [armMach, get_reg, GprHolds] using hrn.2
  have hx16 : (.reg d : Reg) ≠ .reg .X16 := fun e => hrd (e ▸ x16_mem_scratch)
  have hdir := armBitfieldDir_wp op rw d n hw1 hle s
  simp only [hvn] at hdir
  refine armFallsTo_of_wp (armWp_mono hdir ?_)
  rintro s' rfl
  refine ⟨⟨⟨hw64, by simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64]⟩,
    fun hw32 _ => by
      cases rw
      · simp [get_wr_same]
      · simp [RegWidth.bits, MemWidth.bits] at hw32, rfl,
    get_wr_of_ne s d _ (.reg .X16) hx16.symm⟩,
    frame_wr d _ List.mem_cons_self maskNone⟩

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
  unfold armMatchUbfx? at hins
  split at hins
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
  unfold armMatchSbfxShift? at hins
  split at hins
  · rename_i hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    have hw1 : 1 ≤ w - ashrAmt := by omega
    have hle : (ashrAmt - shlAmt) + (w - ashrAmt) ≤ w := by omega
    have hshl : w - (ashrAmt - shlAmt) - (w - ashrAmt) = shlAmt := by omega
    have hashr : w - (w - ashrAmt) = ashrAmt := by omega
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
  unfold armMatchUbfiz? at hins
  split at hins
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

/-- Any `armBitfieldInsert?` result carries `maskNone` flags. -/
theorem armBitfieldInsert?_clob_none {op : ArmBitfieldInsertOp} {w : Nat} {rdst rsrc : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob)) :
    clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨ci, hci, rfl⟩
  unfold armBitfieldInsertIns at hci
  split at hci
  · cases hci
  · cases hw : armBfWidth? w <;> simp [hw] at hci
    cases hd0 : armBfRegX? rdst <;> simp [hd0] at hci
    cases hs0 : armBfRegX? rsrc <;> simp [hs0] at hci
    cases hr0 : armBfRegX? rd <;> simp [hr0] at hci
    split at hci
    · simp only [Option.some.injEq, Prod.mk.injEq] at hci; exact hci.2.symm
    · split at hci
      · simp only [Option.some.injEq, Prod.mk.injEq] at hci; exact hci.2.symm
      · split at hci
        · cases hci
        · simp only [Option.some.injEq, Prod.mk.injEq] at hci; exact hci.2.symm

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
  cases op
  · -- BFI
    cases rw <;>
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        dsimp only [armBitfieldInsertDirI, armBitfieldInsertInstrI, armBfiInstrI, armIselInsI]
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [evalBFM_bfi _ _ _ hw1 hle]
        dsimp only [ArmBitfieldInsertOp.eval] at hk
        exact hk _ (by simp [wr, RegWidth.bits, MemWidth.bits])
  · -- BFXIL
    cases rw <;>
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        dsimp only [armBitfieldInsertDirI, armBitfieldInsertInstrI, armBfxilInstrI, armIselInsI]
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [evalBFM_bfxil _ _ _ hw1 hle]
        dsimp only [ArmBitfieldInsertOp.eval] at hk
        exact hk _ (by simp [wr, RegWidth.bits, MemWidth.bits])

/-- Helper: reading register `r` after `wr s d v` when `r ≠ d` returns the old value. -/
private theorem getXReg_wr_ne (s : MachineData) (d r : XReg) (v : BitVec 64) (hne : r ≠ d) :
    ((wr s d v).regs.getXReg r).toBitVec = (s.regs.getXReg r).toBitVec := by
  have h := get_wr_of_ne s d v (.reg r) (by intro he; cases he; exact hne rfl)
  simpa [armMach, get_reg] using h

/-- Helper: reading register `d` after `wr s d v` returns `v`. -/
private theorem getXReg_wr_same (s : MachineData) (d : XReg) (v : BitVec 64) :
    ((wr s d v).regs.getXReg d).toBitVec = v := by
  have h := get_wr_same s d v
  simp [get_reg] at h ⊢

private theorem xreg_beq_eq {a b : XReg} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem xreg_beq_refl (a : XReg) : (a == a) = true := by
  cases a <;> rfl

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
  unfold armBitfieldInsertIns at hci
  split at hci
  · cases hci
  · rename_i hok
    have hok' : armBitfieldBoundsOk w lsb width = true := by
      cases hb : armBitfieldBoundsOk w lsb width
      · simp [hb] at hok
      · rfl
    have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok'
    cases hw : armBfWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      have hbits : w = rw.bits := by
        rcases armBfWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      subst hbits
      have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
      cases rdst with
      | SP => rw [hw] at hci; cases hci
      | reg dst =>
        cases rsrc with
        | SP => rw [hw] at hci; cases hci
        | reg src =>
          cases rd with
          | SP => rw [hw] at hci; cases hci
          | reg d =>
            dsimp only [armBfRegX?] at hci
            simp only [hw] at hci
            have hvd : (s.regs.getXReg dst).toBitVec.setWidth rw.bits = vdst := by
              simpa [armMach, get_reg, GprHolds] using hdst.2
            have hvs : (s.regs.getXReg src).toBitVec.setWidth rw.bits = vsrc := by
              simpa [armMach, get_reg, GprHolds] using hsrc.2
            by_cases hddst : (d == dst) = true
            · -- Case 1: in-place 1-instruction BFM
              simp only [hddst, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
              rcases hci with ⟨rfl, rfl⟩
              have heq : d = dst := xreg_beq_eq hddst
              subst heq
              rw [emitClean_cons, emitClean_nil]
              have hdir := armBitfieldInsertDir_wp op rw d src hw1 hle s
              simp only [hvd, hvs] at hdir
              refine armWp_mono hdir ?_
              rintro s' rfl
              refine ⟨⟨⟨hw64, by simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64]⟩,
                fun h32 => by
                  cases rw
                  · simp [get_wr_same]
                  · simp [RegWidth.bits, MemWidth.bits] at h32⟩,
                rfl, frame_wr d _ List.mem_cons_self maskNone,
                fun hne => get_wr_of_ne s d _ (.reg .X16) hne.symm⟩
            · simp only [hddst, Bool.false_eq_true, ↓reduceIte] at hci
              by_cases hdsrc : (d != src) = true
              · -- Case 2: 2-instruction MOV d, dst; BFM d, src
                simp only [hdsrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
                rcases hci with ⟨rfl, rfl⟩
                have hneSrc : src ≠ d := by
                  intro he; subst he; simp [bne, xreg_beq_refl] at hdsrc
                rw [emitClean_cons, emitClean_cons, emitClean_nil]
                refine armWp_cons (armBfMovDir_wp rw d dst s) ?_
                rintro s₁ rfl
                let s1 := wr s d (((s.regs.getXReg dst).toBitVec.setWidth rw.bits).setWidth 64)
                have hdir := armBitfieldInsertDir_wp op rw d src hw1 hle s1
                have hd1 : (s1.regs.getXReg d).toBitVec.setWidth rw.bits = vdst := by
                  simp [s1, Reg64s.getXReg_setXReg_same,
                    BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, hvd]
                have hs1 : (s1.regs.getXReg src).toBitVec.setWidth rw.bits = vsrc := by
                  simp [s1, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneSrc.symm, hvs]
                simp only [hd1, hs1] at hdir
                refine armWp_mono hdir ?_
                rintro s₂ rfl
                refine ⟨⟨⟨hw64, by simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64]⟩,
                  fun h32 => by
                    cases rw
                    · simp [get_wr_same]
                    · simp [RegWidth.bits, MemWidth.bits] at h32⟩,
                  rfl,
                  ⟨fun r hr => by
                    have hne : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
                    dsimp only [armMach]
                    rw [get_wr_of_ne _ d _ r hne, get_wr_of_ne _ d _ r hne],
                   fun v => Empty.elim v,
                   fun _ _ => rfl⟩,
                  fun hne => by
                    dsimp only [armMach]
                    rw [get_wr_of_ne _ d _ (.reg .X16) hne.symm,
                      get_wr_of_ne _ d _ (.reg .X16) hne.symm]⟩
              · -- Case 3: d ≠ dst ∧ d = src, 3-instruction MOV x17, src; MOV d, dst; BFM d, x17
                simp only [hdsrc, Bool.false_eq_true, ↓reduceIte] at hci
                by_cases h17 : (dst == .X17 || src == .X17) = true
                · simp only [h17, ↓reduceIte] at hci; cases hci
                · simp only [h17, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at hci
                  rcases hci with ⟨rfl, rfl⟩
                  have hdst17 : dst ≠ .X17 := by
                    intro he; subst he; simp [xreg_beq_refl] at h17
                  have hsrc17 : src ≠ .X17 := by
                    intro he; subst he; simp [xreg_beq_refl] at h17
                  have hdEqSrc : d = src := by
                    cases hq : (d == src)
                    · simp [bne, hq] at hdsrc
                    · exact xreg_beq_eq hq
                  have hd17 : d ≠ .X17 := hdEqSrc ▸ hsrc17
                  have hx17mem : (.reg .X17 : Reg) ∈ (.reg d :: armScratch) :=
                    List.mem_cons_of_mem _ x17_mem_scratch
                  let s1 := wr s .X17 (((s.regs.getXReg src).toBitVec.setWidth rw.bits).setWidth 64)
                  let s2 := wr s1 d (((s1.regs.getXReg dst).toBitVec.setWidth rw.bits).setWidth 64)
                  rw [emitClean_cons, emitClean_cons, emitClean_cons, emitClean_nil]
                  refine armWp_cons (armBfMovDir_wp rw .X17 src s) ?_
                  rintro _ rfl
                  refine armWp_cons (armBfMovDir_wp rw d dst s1) ?_
                  rintro _ rfl
                  have hdir := armBitfieldInsertDir_wp op rw d .X17 hw1 hle s2
                  have hd2 : (s2.regs.getXReg d).toBitVec.setWidth rw.bits = vdst := by
                    simp [s2, s1, Reg64s.getXReg_setXReg_same,
                      Reg64s.getXReg_setXReg_of_ne _ _ _ _ hdst17.symm,
                      BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, hvd]
                  have hs2 : (s2.regs.getXReg .X17).toBitVec.setWidth rw.bits = vsrc := by
                    simp [s2, s1, Reg64s.getXReg_setXReg_same,
                      Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17,
                      BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, hvs]
                  simp only [hd2, hs2] at hdir
                  refine armWp_mono hdir ?_
                  rintro s₃ rfl
                  refine ⟨⟨⟨hw64, by simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64]⟩,
                    fun h32 => by
                      cases rw
                      · simp [get_wr_same]
                      · simp [RegWidth.bits, MemWidth.bits] at h32⟩,
                    rfl,
                    ⟨fun r hr => by
                      have hneD : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
                      have hne17 : r ≠ .reg .X17 := fun e => hr (e ▸ hx17mem)
                      dsimp only [armMach]
                      rw [get_wr_of_ne _ d _ r hneD, get_wr_of_ne _ d _ r hneD,
                        get_wr_of_ne _ .X17 _ r hne17],
                     fun v => Empty.elim v,
                     fun _ _ => rfl⟩,
                    fun hne => by
                      have h1617 : (.reg .X16 : Reg) ≠ .reg .X17 := by decide
                      dsimp only [armMach]
                      rw [get_wr_of_ne _ d _ (.reg .X16) hne.symm,
                        get_wr_of_ne _ d _ (.reg .X16) hne.symm,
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
  unfold armMatchBfi? at hins
  split at hins
  · cases hins
  · cases hmw : armLowMaskWidth? lowMask with
    | none => simp [hmw] at hins
    | some width =>
      simp only [hmw] at hins
      split at hins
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
  unfold armMatchBfxil? at hins
  split at hins
  · cases hins
  · cases hmw : armLowMaskWidth? lowMask with
    | none => simp [hmw] at hins
    | some width =>
      simp only [hmw] at hins
      split at hins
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
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact h.2 i hi

/-- `armBitfieldIns` always emits at most 1 pure bitfield instruction. -/
theorem armBitfieldIns_pure {op : ArmBitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {ci : List Instr} {cl : FlagMask}
    (h : armBitfieldIns op w rn lsb width rd = some (ci, cl)) :
    BitfieldPureIns 1 ci := by
  unfold armBitfieldIns at h
  split at h
  · cases h
  · cases hw : armBfWidth? w <;> simp [hw] at h
    cases hn : armBfRegX? rn <;> simp [hn] at h
    cases hd : armBfRegX? rd <;> simp [hd] at h
    rcases h with ⟨rfl, _⟩
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.mem_singleton] at hi
    subst hi
    cases op <;> rfl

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
  unfold armBitfieldInsertIns at h
  split at h
  · cases h
  · cases hw : armBfWidth? w <;> simp [hw] at h
    cases hd0 : armBfRegX? rdst <;> simp [hd0] at h
    cases hs0 : armBfRegX? rsrc <;> simp [hs0] at h
    cases hr0 : armBfRegX? rd <;> simp [hr0] at h
    split at h
    · rcases h with ⟨rfl, _⟩
      refine ⟨by simp, fun i hi => ?_⟩
      simp only [List.mem_singleton] at hi; subst hi; cases op <;> rfl
    · split at h
      · rcases h with ⟨rfl, _⟩
        refine ⟨by simp, fun i hi => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · rfl
        · cases op <;> rfl
      · split at h
        · cases h
        · rcases h with ⟨rfl, _⟩
          refine ⟨by simp, fun i hi => ?_⟩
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
    · -- UBFX W32
      simp only [RegWidth.bits, MemWidth.bits] at hle
      have hcond : (lsb >= 32 || lsb + width - 1 >= 32) = false := by
        simp [Bool.or_eq_false_iff]; omega
      exact ⟨_, by
        dsimp only [ins, armBitfieldInstrI, armUbfxInstrI, armIselInsI, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.emitRow, RegWidth.bits, MemWidth.bits]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfrU32, bind, Except.bind]
        rfl⟩
    · -- UBFX W64
      simp only [RegWidth.bits, MemWidth.bits] at hle
      have hcond : (lsb >= 64 || lsb + width - 1 >= 64) = false := by
        simp [Bool.or_eq_false_iff]; omega
      exact ⟨_, by
        dsimp only [ins, armBitfieldInstrI, armUbfxInstrI, armIselInsI, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.emitRow, RegWidth.bits, MemWidth.bits]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfrU64, bind, Except.bind]
        rfl⟩
    · -- SBFX W32
      simp only [RegWidth.bits, MemWidth.bits] at hle
      have hcond : (lsb >= 32 || lsb + width - 1 >= 32) = false := by
        simp [Bool.or_eq_false_iff]; omega
      exact ⟨_, by
        dsimp only [ins, armBitfieldInstrI, armSbfxInstrI, armIselInsI, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.emitRow, RegWidth.bits, MemWidth.bits]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfrS32, bind, Except.bind]
        rfl⟩
    · -- SBFX W64
      simp only [RegWidth.bits, MemWidth.bits] at hle
      have hcond : (lsb >= 64 || lsb + width - 1 >= 64) = false := by
        simp [Bool.or_eq_false_iff]; omega
      exact ⟨_, by
        dsimp only [ins, armBitfieldInstrI, armSbfxInstrI, armIselInsI, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.emitRow, RegWidth.bits, MemWidth.bits]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfrS64, bind, Except.bind]
        rfl⟩
    · -- UBFIZ W32
      simp only [RegWidth.bits, MemWidth.bits] at hle
      have hmod32 : (32 - lsb) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hcond : ((32 - lsb) % 32 >= 32 || width - 1 >= 32) = false := by
        simp [Bool.or_eq_false_iff]; omega
      exact ⟨_, by
        dsimp only [ins, armBitfieldInstrI, armUbfizInstrI, armIselInsI, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.emitRow, RegWidth.bits, MemWidth.bits]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfrU32, bind, Except.bind]
        rfl⟩
    · -- UBFIZ W64
      simp only [RegWidth.bits, MemWidth.bits] at hle
      have hmod64 : (64 - lsb) % 64 < 64 := Nat.mod_lt _ (by decide)
      have hcond : ((64 - lsb) % 64 >= 64 || width - 1 >= 64) = false := by
        simp [Bool.or_eq_false_iff]; omega
      exact ⟨_, by
        dsimp only [ins, armBitfieldInstrI, armUbfizInstrI, armIselInsI, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.emitRow, RegWidth.bits, MemWidth.bits]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfrU64, bind, Except.bind]
        rfl⟩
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
  have hbits : w = rw.bits := by rcases armBfWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hbits
  intro dir hdir
  simp only [List.mem_singleton] at hdir
  subst hdir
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
    · have hfr : ∃ r, AsmV2.findRow .orrSh .W32 = some r := ⟨_, rfl⟩
      rcases hfr with ⟨r, hr⟩
      exact ⟨_, by
        dsimp only [ins, armBfMovInstrI, armIselInsI, sh, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.selectShiftReg, AsmV2.emitRow]
        simp only [hr, bind, Except.bind, RegWidth.bits, MemWidth.bits]
        rfl⟩
    · have hfr : ∃ r, AsmV2.findRow .orrSh .W64 = some r := ⟨_, rfl⟩
      rcases hfr with ⟨r, hr⟩
      exact ⟨_, by
        dsimp only [ins, armBfMovInstrI, armIselInsI, sh, AsmV2.encodeInstr,
          AsmV2.selectEncoding, AsmV2.selectShiftReg, AsmV2.emitRow]
        simp only [hr, bind, Except.bind, RegWidth.bits, MemWidth.bits]
        rfl⟩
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
    cases w <;> simp [RegWidth.bits, MemWidth.bits] at hr hs <;> omega
  -- Prove by direct bitvector extensionality on the 32-bit packed word
  have hword :
      armBfmPackWord rd rn immr imms =
        (armBfmXmlRow w).fixedVal |||
        (BitVec.ofNat 32 immr <<< 16) |||
        (BitVec.ofNat 32 imms <<< 10) |||
        (BitVec.ofNat 32 (AsmV2.regZrCode rn) <<< 5) |||
        BitVec.ofNat 32 (AsmV2.regZrCode rd) := by
    cases w <;>
      (dsimp only [armBfmPackWord, armBfmXmlRow, armBfmFieldEnv, AsmV2.mkBitfield, AsmV2.packWord,
        AsmV2.packFields, AsmV2.FieldEnv.fget]
       simp [Nat.mod_eq_of_lt hlt64.1, Nat.mod_eq_of_lt hlt64.2,
         Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hrd])
  have hgetBit : ∀ (v n lo i : Nat), v < 2 ^ n → lo + n ≤ 32 → i < 32 →
      (BitVec.ofNat 32 v <<< lo).getLsbD i =
        if lo ≤ i ∧ i < lo + n then v.testBit (i - lo) else false := by
    intro v n lo i hv hle32 hi32
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp only [hi32, decide_true, Bool.true_and]
    by_cases h1 : i < lo
    · simp [h1, show ¬(lo ≤ i ∧ i < lo + n) by omega]
    · simp only [h1, decide_false, Bool.not_false, Bool.true_and,
        show i - lo < 32 by omega, decide_true, Bool.true_and]
      by_cases h2 : i < lo + n
      · simp [show lo ≤ i ∧ i < lo + n by omega]
      · simp only [show ¬(lo ≤ i ∧ i < lo + n) by omega, ↓reduceIte]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i - lo)))
  have hfixedLow : ∀ (i : Nat), i < 22 → (armBfmXmlRow w).fixedVal.getLsbD i = false := by
    intro i hi; cases w <;> (match i with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21 => rfl
      | _ + 22 => omega)
  have hmaskLow : ∀ (i : Nat), i < 22 → (armBfmXmlRow w).fixedMask.getLsbD i = false := by
    intro i hi; cases w <;> (match i with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21 => rfl
      | _ + 22 => omega)
  have hfixedMaskId : (armBfmXmlRow w).fixedVal &&& (armBfmXmlRow w).fixedMask =
      (armBfmXmlRow w).fixedVal := by
    cases w <;> rfl
  have hextrField : ∀ (lo len v : Nat),
      (lo = 16 ∧ len = 6 ∧ v = immr) ∨
      (lo = 10 ∧ len = 6 ∧ v = imms) ∨
      (lo = 5  ∧ len = 5 ∧ v = AsmV2.regZrCode rn) ∨
      (lo = 0  ∧ len = 5 ∧ v = AsmV2.regZrCode rd) →
      ((armBfmPackWord rd rn immr imms).extractLsb' lo len).toNat = v := by
    intro lo len v hcase
    have hbv : (armBfmPackWord rd rn immr imms).extractLsb' lo len = BitVec.ofNat len v := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
        hword]
      simp only [BitVec.getLsbD_or]
      rcases hcase with ⟨rfl, rfl, hvEq⟩ | ⟨rfl, rfl, hvEq⟩ | ⟨rfl, rfl, hvEq⟩ | ⟨rfl, rfl, hvEq⟩
      · rw [hvEq, hfixedLow (16 + j) (by omega),
          hgetBit immr 6 16 (16 + j) hlt64.1 (by omega) (by omega),
          hgetBit imms 6 10 (16 + j) hlt64.2 (by omega) (by omega),
          hgetBit (AsmV2.regZrCode rn) 5 5 (16 + j) hrn (by omega) (by omega),
          BitVec.getLsbD_ofNat,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrd
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 16 + j)))]
        simp [show 16 ≤ 16 + j ∧ 16 + j < 22 by omega,
          show ¬(10 ≤ 16 + j ∧ 16 + j < 16) by omega,
          show ¬(5 ≤ 16 + j ∧ 16 + j < 10) by omega]
      · rw [hvEq, hfixedLow (10 + j) (by omega),
          hgetBit immr 6 16 (10 + j) hlt64.1 (by omega) (by omega),
          hgetBit imms 6 10 (10 + j) hlt64.2 (by omega) (by omega),
          hgetBit (AsmV2.regZrCode rn) 5 5 (10 + j) hrn (by omega) (by omega),
          BitVec.getLsbD_ofNat,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrd
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 10 + j)))]
        simp [show ¬(16 ≤ 10 + j ∧ 10 + j < 22) by omega,
          show 10 ≤ 10 + j ∧ 10 + j < 16 by omega,
          show ¬(5 ≤ 10 + j ∧ 10 + j < 10) by omega]
      · rw [hvEq, hfixedLow (5 + j) (by omega),
          hgetBit immr 6 16 (5 + j) hlt64.1 (by omega) (by omega),
          hgetBit imms 6 10 (5 + j) hlt64.2 (by omega) (by omega),
          hgetBit (AsmV2.regZrCode rn) 5 5 (5 + j) hrn (by omega) (by omega),
          BitVec.getLsbD_ofNat,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrd
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 5 + j)))]
        simp [show ¬(16 ≤ 5 + j ∧ 5 + j < 22) by omega,
          show ¬(10 ≤ 5 + j ∧ 5 + j < 16) by omega,
          show 5 ≤ 5 + j ∧ 5 + j < 10 by omega]
      · rw [hvEq, hfixedLow (0 + j) (by omega),
          hgetBit immr 6 16 (0 + j) hlt64.1 (by omega) (by omega),
          hgetBit imms 6 10 (0 + j) hlt64.2 (by omega) (by omega),
          hgetBit (AsmV2.regZrCode rn) 5 5 (0 + j) hrn (by omega) (by omega),
          BitVec.getLsbD_ofNat]
        simp only [Nat.zero_add, show ¬(16 ≤ j ∧ j < 16 + 6) by omega,
          show ¬(10 ≤ j ∧ j < 10 + 6) by omega,
          show ¬(5 ≤ j ∧ j < 5 + 5) by omega,
          ↓reduceIte, Bool.or_false, Bool.false_or,
          decide_eq_true (by omega : j < 32), Bool.true_and]
    rw [hbv, BitVec.toNat_ofNat]
    rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact Nat.mod_eq_of_lt hlt64.1
    · exact Nat.mod_eq_of_lt hlt64.2
    · exact Nat.mod_eq_of_lt hrn
    · exact Nat.mod_eq_of_lt hrd
  have hextr : AsmV2.extractFields (armBfmXmlRow w) (armBfmPackWord rd rn immr imms) =
      armBfmFieldEnv rd rn immr imms := by
    have e1 := hextrField 16 6 immr (Or.inl ⟨rfl, rfl, rfl⟩)
    have e2 := hextrField 10 6 imms (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have e3 := hextrField 5 5 (AsmV2.regZrCode rn) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have e4 := hextrField 0 5 (AsmV2.regZrCode rd) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    have hfields : (armBfmXmlRow w).fields =
        [⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] := by cases w <;> rfl
    simp only [AsmV2.extractFields, hfields, List.map_cons, List.map_nil, armBfmFieldEnv,
      e1, e2, e3, e4]
  have hmf : AsmV2.matchFixed (armBfmXmlRow w) (armBfmPackWord rd rn immr imms) = true := by
    rw [AsmV2.matchFixed, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hword]
    by_cases h22 : i < 22
    · rw [hmaskLow i h22, hfixedLow i h22, Bool.and_false]
    · simp only [BitVec.getLsbD_or]
      rw [hgetBit immr 6 16 i hlt64.1 (by omega) hi,
        hgetBit imms 6 10 i hlt64.2 (by omega) hi,
        hgetBit (AsmV2.regZrCode rn) 5 5 i hrn (by omega) hi,
        BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrd
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))]
      simp only [show ¬(16 ≤ i ∧ i < 22) by omega, show ¬(10 ≤ i ∧ i < 16) by omega,
        show ¬(5 ≤ i ∧ i < 10) by omega, ↓reduceIte, Bool.and_false, Bool.or_false]
      have hfm := congrArg (fun bv => bv.getLsbD i) hfixedMaskId
      rw [BitVec.getLsbD_and] at hfm
      exact hfm
  have hcond : AsmV2.evalCond (armBfmXmlRow w).cond (armBfmFieldEnv rd rn immr imms) = true := by
    cases w
    · have hw32 : (RegWidth.W32 == RegWidth.W32) = true := rfl
      dsimp only [armBfmXmlRow, AsmV2.mkBitfield]
      simp only [hw32, ↓reduceIte, AsmV2.evalCond, armBfmFieldEnv,
        AsmV2.FieldEnv.fget, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq]
      simp only [RegWidth.bits, MemWidth.bits] at hr hs
      exact ⟨hr, hs⟩
    · rfl
  refine ⟨?_, hextr⟩
  rw [AsmV2.matchRow, Bool.and_eq_true, hmf, hextr, hcond]
  trivial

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
  unfold armBitfieldInsertIns at hci
  split at hci
  · cases hci
  · rename_i hok
    have hok' : armBitfieldBoundsOk w lsb width = true := by
      cases hb : armBitfieldBoundsOk w lsb width
      · simp [hb] at hok
      · rfl
    have ⟨_, hw1, hle⟩ := armBitfieldBoundsOk_iff.mp hok'
    cases hw : armBfWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      have hbits : w = rw.bits := by
        rcases armBfWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      subst hbits
      have hbfm : ∀ (rd0 rn0 : XReg),
          ∃ (rw' : RegWidth) (r1 r2 : RegOrZr rw') (immr imms : Nat),
            (Kraken.Directive.instr (armBitfieldInsertInstrI op rw rd0 rn0 lsb width) : Directive) =
              .instr (armIselInsI (.BFM r1 r2 immr imms)) ∧
            immr < rw'.bits ∧ imms < rw'.bits ∧
            AsmV2.matchRow (armBfmXmlRow rw') (armBfmPackWord r1 r2 immr imms) = true ∧
            AsmV2.extractFields (armBfmXmlRow rw') (armBfmPackWord r1 r2 immr imms) =
              armBfmFieldEnv r1 r2 immr imms := by
        intro rd0 rn0
        cases op
        · have hr : (rw.bits - lsb) % rw.bits < rw.bits := Nat.mod_lt _ (by cases rw <;> decide)
          have hs : width - 1 < rw.bits := by omega
          have ⟨hm, he⟩ := armBfmPackWord_roundtrip (zr rd0 rw) (zr rn0 rw) hr hs
          exact ⟨rw, zr rd0 rw, zr rn0 rw, (rw.bits - lsb) % rw.bits, width - 1,
            rfl, hr, hs, hm, he⟩
        · have hr : lsb < rw.bits := by omega
          have hs : lsb + width - 1 < rw.bits := by omega
          have ⟨hm, he⟩ := armBfmPackWord_roundtrip (zr rd0 rw) (zr rn0 rw) hr hs
          exact ⟨rw, zr rd0 rw, zr rn0 rw, lsb, lsb + width - 1, rfl, hr, hs, hm, he⟩
      cases hd0 : armBfRegX? rdst with
      | none => simp [hw, hd0] at hci
      | some dst0 =>
        cases hs0 : armBfRegX? rsrc with
        | none => simp [hw, hd0, hs0] at hci
        | some src0 =>
          cases hr0 : armBfRegX? rd with
          | none => simp [hw, hd0, hs0, hr0] at hci
          | some d0 =>
            simp only [hw, hd0, hs0, hr0] at hci
            split at hci
            · simp only [Option.some.injEq, Prod.mk.injEq] at hci
              rcases hci with ⟨rfl, rfl⟩
              intro dir hdir
              simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hdir
              subst hdir
              exact Or.inr (hbfm d0 src0)
            · split at hci
              · simp only [Option.some.injEq, Prod.mk.injEq] at hci
                rcases hci with ⟨rfl, rfl⟩
                intro dir hdir
                simp only [emitClean_cons, emitClean_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hdir
                rcases hdir with rfl | rfl
                · have ⟨w32, dec, henc, hdec, hm⟩ :=
                    armBfMovInstr_asmV2_roundtrip rw d0 dst0 resolveLabel resolvePool pc labels
                      poolAddr hLbl hPool
                  exact Or.inl ⟨_, w32, dec, rfl, henc, hdec, hm⟩
                · exact Or.inr (hbfm d0 src0)
              · split at hci
                · cases hci
                · simp only [Option.some.injEq, Prod.mk.injEq] at hci
                  rcases hci with ⟨rfl, rfl⟩
                  intro dir hdir
                  simp only [emitClean_cons, emitClean_nil, List.mem_cons, List.not_mem_nil,
                    or_false] at hdir
                  rcases hdir with rfl | rfl | rfl
                  · have ⟨w32, dec, henc, hdec, hm⟩ :=
                      armBfMovInstr_asmV2_roundtrip rw .X17 src0 resolveLabel resolvePool pc labels
                        poolAddr hLbl hPool
                    exact Or.inl ⟨_, w32, dec, rfl, henc, hdec, hm⟩
                  · have ⟨w32, dec, henc, hdec, hm⟩ :=
                      armBfMovInstr_asmV2_roundtrip rw d0 dst0 resolveLabel resolvePool pc labels
                        poolAddr hLbl hPool
                    exact Or.inl ⟨_, w32, dec, rfl, henc, hdec, hm⟩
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
  cases op with
  | UBFM _ _ _ _ | SBFM _ _ _ _ | BFM _ _ _ _ | ORR_s _ _ _ => rfl
  | _ => cases h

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
