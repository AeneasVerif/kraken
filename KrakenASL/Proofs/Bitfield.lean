module

public import KrakenASL.Proofs.CondSel
public import KrakenASL.Proofs.Bitmask

/-! # Bitfield moves and extract: the spec's step in closed form, and Kraken's agreement with it

`SBFM`, `BFM`, `UBFM` (and so their aliases `ASR`, `LSL`, `LSR` (immediate), `SBFIZ`, `SBFX`,
`BFI`, `BFXIL`, `BFC`, `UBFIZ`, `UBFX`, `SXTB`, `SXTH`, `SXTW`, `UXTB`, `UXTH`, which are these with
particular operands) and `EXTR` (and its alias `ROR` (immediate)). Every operand is a register or
`XZR`.

The spec computes a bitfield move from two masks, `wmask` and `tmask`, that `DecodeBitMasks` derives
from `immr` and `imms` (`dbm_bf`); `ubfm_eq`, `sbfm_eq`, `bfm_eq` show that Kraken's `evalUBFM`,
`evalSBFM`, `evalBFM` compute the same values bit by bit. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Bitfield

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch KrakenASL.Proofs.Bitmask
open KrakenASL.Proofs.CondSel (wrPost csPost csPost_fixed rel_post matches_of Xw_zr_run slice0 wrPost_kb)

/-! ## The masks, and Kraken's bitfield moves in terms of them -/

/-- The spec's `wmask` for a bitfield move at width `N`. -/
def wmask (N S R : Nat) : BitVec N := ((BitVec.allOnes (S + 1)).setWidth N).rotateRight R
/-- The spec's `tmask`. -/
def tmask (N S R : Nat) : BitVec N := (BitVec.allOnes ((S + N - R) % N + 1)).setWidth N

theorem rotr_bit {N : Nat} (x : BitVec N) (R i : Nat) (hR : R < N) :
    (x.rotateRight R).getLsbD i = (decide (i < N) && x.getLsbD ((i + R) % N)) := by
  rw [BitVec.getLsbD_rotateRight]
  by_cases hi : i < N
  · simp only [hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hR]
    split
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · rw [show (i + R) % N = i - (N - R) by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
  · simp only [hi, decide_false, Bool.false_and]
    split
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · simp

theorem wmask_bit (N S R i : Nat) (hS : S < N) (hR : R < N) :
    (wmask N S R).getLsbD i = (decide (i < N) && decide ((i + R) % N ≤ S)) := by
  unfold wmask
  rw [rotr_bit _ _ _ hR]
  have : (i + R) % N < N := Nat.mod_lt _ (by omega)
  simp [this, Nat.lt_succ_iff]

theorem tmask_bit (N S R i : Nat) :
    (tmask N S R).getLsbD i = (decide (i < N) && decide (i ≤ (S + N - R) % N)) := by
  unfold tmask
  simp [Nat.lt_succ_iff]

theorem mask_bit {w : RegWidth} (len i : Nat) :
    (maskOfLen (w := w) len : BitVec w.bits).getLsbD i = (decide (i < w.bits) && decide (i < len)) := by
  unfold maskOfLen
  split
  · rename_i h
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_zero, Bool.not_false, Bool.and_true]
    by_cases hi : i < w.bits
    · simp only [hi, decide_true, Bool.true_and]; simp; omega
    · simp only [hi, decide_false, Bool.false_and]
  · rename_i h
    have h1 : ((1 : BitVec w.bits) <<< len) - 1 = BitVec.ofNat w.bits (2 ^ len - 1) := by
      apply BitVec.eq_of_toNat_eq
      have hp : 2 ^ len < 2 ^ w.bits := Nat.pow_lt_pow_right (by decide) (by omega)
      have hp1 : 1 ≤ 2 ^ len := Nat.one_le_two_pow
      cases w <;> simp only [RegWidth.bits, MemWidth.bits] at * <;>
        simp [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hp] <;> omega
    rw [h1]
    simp [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem modR (N R i : Nat) (hR : R < N) (hi : i < N) :
    (i + R) % N = if i + R < N then i + R else i - (N - R) := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem modD (N S R : Nat) (hS : S < N) (hR : R < N) :
    (S + N - R) % N = if R ≤ S then S - R else S + N - R := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · exact Nat.mod_eq_of_lt (by omega)

set_option hygiene false in
macro "bf_close" : tactic => `(tactic|
  (by_cases hb1 : x.getLsbD (i + R) <;> by_cases hb2 : x.getLsbD (i - (32 - R)) <;>
    by_cases hb3 : x.getLsbD (i - (64 - R)) <;> by_cases hb4 : x.getLsbD S <;>
    simp [hb1, hb2, hb3, hb4] <;>
    (try (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, Bool.or_eq_true, Bool.not_eq_true'])) <;> omega))

set_option hygiene false in
macro "bf_close2" : tactic => `(tactic|
  (by_cases hb1 : x.getLsbD (i + R) <;> by_cases hb2 : x.getLsbD (i - (32 - R)) <;>
    by_cases hb3 : x.getLsbD (i - (64 - R)) <;> by_cases hb5 : y.getLsbD i <;>
    simp [hb1, hb2, hb3, hb5] <;>
    (try (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, Bool.or_eq_true, Bool.not_eq_true'])) <;> omega))

theorem ubfm_eq {w : RegWidth} (x : BitVec w.bits) (S R : Nat) (hS : S < w.bits) (hR : R < w.bits) :
    evalUBFM (w := w) x R S = (x.rotateRight R &&& wmask w.bits S R) &&& tmask w.bits S R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, rotr_bit _ _ _ hR, wmask_bit _ _ _ _ hS hR, tmask_bit]
  simp only [evalUBFM, Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hR, BitVec.take]
  cases w <;> simp only [RegWidth.bits, MemWidth.bits] at * <;>
  split <;> simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, hi, Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hR] <;>
  rw [modR _ R i (by omega) (by omega)] <;> (repeat' split) <;> (try rw [Nat.add_comm R i] at *) <;>
  bf_close

theorem sbfm_eq {w : RegWidth} (x : BitVec w.bits) (S R : Nat) (hS : S < w.bits) (hR : R < w.bits) :
    evalSBFM (w := w) x R S = ((BitVec.fill w.bits (x.getLsbD S)) &&& ~~~tmask w.bits S R) |||
      ((x.rotateRight R &&& wmask w.bits S R) &&& tmask w.bits S R) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, rotr_bit _ _ _ hR,
    wmask_bit _ _ _ _ hS hR, tmask_bit, BitVec.getLsbD_fill]
  simp only [evalSBFM, Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hR, BitVec.take]
  cases w <;> simp only [RegWidth.bits, MemWidth.bits] at * <;>
  split <;> simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last, hi,
      Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hR] <;>
  rw [modR _ R i (by omega) (by omega)] <;> (repeat' split) <;> (try rw [Nat.add_comm R i] at *) <;>
  (try rw [show R + (S - R) = S by omega] at *) <;> bf_close

theorem bfm_eq {w : RegWidth} (x y : BitVec w.bits) (S R : Nat) (hS : S < w.bits) (hR : R < w.bits) :
    evalBFM (w := w) y x R S = (y &&& ~~~tmask w.bits S R) |||
      (((y &&& ~~~wmask w.bits S R) ||| (x.rotateRight R &&& wmask w.bits S R)) &&& tmask w.bits S R) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, rotr_bit _ _ _ hR,
    wmask_bit _ _ _ _ hS hR, tmask_bit]
  simp only [evalBFM, Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hR]
  split <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, mask_bit] <;>
  cases w <;> simp only [RegWidth.bits, MemWidth.bits] at * <;>
  simp [hi, Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hR] <;>
  rw [modR _ R i (by omega) (by omega)] <;> (repeat' split) <;> (try rw [Nat.add_comm R i] at *) <;>
  (try simp only [← BitVec.getLsbD_eq_getElem] at *) <;> bf_close2


/-- `EXTR` as the spec computes it: the `N` bits from `lsb` up of the concatenation. -/
theorem extr_eq {N : Nat} (x y : BitVec N) (lsb : Nat) (hl : lsb < N) :
    (if lsb == 0 then y else (x <<< (N - lsb)) ||| (y >>> lsb)) = ((x ++ y) >>> lsb).setWidth N := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  split <;> rename_i h
  · obtain rfl : lsb = 0 := by simpa using h
    simp [BitVec.getLsbD_append, hi]
  · have h0 : lsb ≠ 0 := by simpa using h
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [show i - (N - lsb) = lsb + i - N by omega]
    by_cases hc : lsb + i < N
    · simp [hc, show i < N - lsb by omega]
    · have : y.getLsbD (lsb + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hc, this, show ¬ i < N - lsb by omega]

/-! ## `DecodeBitMasks` for a bitfield move -/

theorem rep1 {n : Nat} (x : BitVec n) : (x.replicate (n / n)).setWidth n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  rw [Nat.div_self hn, BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate]
  simp [hi, Nat.mod_eq_of_lt hi]

theorem dbm_gen (σ : St) (L : Nat) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (n : BitVec 1) (immr imms : BitVec 6)
    (hx2 : 2 ≤ (n ++ ~~~imms).toNat) (hL : Nat.log2 (n ++ ~~~imms).toNat = L)
    (hr : immr.toNat < 2 ^ L) (hs : imms.toNat < 2 ^ L) :
    (DecodeBitMasks ((2 ^ L : Nat) : Int) ⟨1, n⟩ ⟨6, imms⟩ ⟨6, immr⟩ false).run σ =
      .ok ((false, ⟨2 ^ L, ((BitVec.allOnes (imms.toNat + 1)).setWidth (2 ^ L)).rotateRight immr.toNat⟩,
        ⟨2 ^ L, BitVec.ofNat (2 ^ L)
          (2 ^ ((BitVec.ofInt L ((imms.toNat : Int) - immr.toNat)).toNat + 1) - 1)⟩), σ) := by
  generalize hx7 : n ++ ~~~imms = x7 at hx2 hL
  have hx : (⟨1, n⟩ : Bits).concat (Bits.not ⟨6, imms⟩) = ⟨7, x7⟩ := by rw [← hx7]; rfl
  have hmm : Bits.matchMask ⟨7, x7⟩ "000000x" = false := by rw [mm7]; simpa using hx2
  have hE2 : 2 ≤ 2 ^ L := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hL1; simpa using this
  have hpow : (Asl.pow 2 (L : Int) : Spec.M Int) = pure ((2 ^ L : Nat) : Int) := by simp [Asl.pow]
  have hshl : (Asl.shl 1 (L : Int) : Spec.M Int) = pure ((2 ^ L : Nat) : Int) := by simp [Asl.shl]
  have hlev : («ZeroExtend-1» 6 (L : Int) ⟨L, BitVec.allOnes L⟩ : Spec.M Bits) =
      pure ⟨6, BitVec.ofNat 6 (2 ^ L - 1)⟩ := by
    rw [ZE_eq 6 L ⟨L, BitVec.allOnes L⟩ rfl (by omega) (by omega)]; simp
  have h2E : (2 : Int) ≤ ((2 ^ L : Nat) : Int) := by omega
  have hS : imms.toNat % 2 ^ L = imms.toNat := Nat.mod_eq_of_lt hs
  have hR : immr.toNat % 2 ^ L = immr.toNat := Nat.mod_eq_of_lt hr
  simp only [DecodeBitMasks, hx, hmm, hsb_eq x7 hx2, hL, pure_bind, Bool.false_eq_true, hpow,
    decide_eq_true_eq, h2E, ↓reduceIte, Asl.assert, Int.le_refl, decide_true,
    Ones_eq (L : Int) (by omega), Int.toNat_natCast, hlev, and_levels imms L hL6, and_levels immr L hL6, hshl,
    Bool.false_and, hS, hR]
  generalize imms.toNat = S at hs ⊢
  generalize immr.toNat = R at hr ⊢
  have hslice : (Asl.Int.slice ((S : Int) - R) 0 L : Spec.M Bits) =
      pure ⟨L, BitVec.ofInt L (((S : Int) - R) >>> 0)⟩ := by
    simp [Asl.Int.slice]
  have h0 : ((S : Int) - R) >>> 0 = (S : Int) - R := by simp
  rw [h0] at hslice
  generalize hdv : BitVec.ofInt L ((S : Int) - R) = dv at hslice ⊢
  have hdv' := dv.isLt
  have hdL : dv.toNat < 2 ^ L := dv.isLt
  have hd2 : («ZeroExtend-1» ((2 ^ L : Nat) : Int) ((⟨L, dv⟩ : Bits).UInt + 1) ⟨(((⟨L, dv⟩ : Bits).UInt + 1)).toNat,
      BitVec.allOnes (((⟨L, dv⟩ : Bits).UInt + 1)).toNat⟩ : Spec.M Bits) =
      pure ⟨2 ^ L, BitVec.ofNat (2 ^ L) (2 ^ (dv.toNat + 1) - 1)⟩ := by
    rw [ZE_eq _ _ _ (by simp [Bits.UInt]) (by simp only [Bits.UInt]; omega) (by simp only [Bits.UInt]; omega)]
    have e : (((dv.toNat : Int) + 1)).toNat = dv.toNat + 1 := by omega
    simp only [Int.toNat_natCast, Bits.UInt, e, BitVec.toNat_allOnes]
  have hw2 : («ZeroExtend-1» ((2 ^ L : Nat) : Int) ((S : Int) + 1) ⟨((S : Int) + 1).toNat,
      BitVec.allOnes ((S : Int) + 1).toNat⟩ : Spec.M Bits) =
      pure ⟨2 ^ L, (BitVec.allOnes (S + 1)).setWidth (2 ^ L)⟩ := by
    rw [ZE_eq _ _ _ (by simp) (by omega) (by omega)]
    have e : (((S : Int) + 1)).toNat = S + 1 := by omega
    simp only [Int.toNat_natCast, e, BitVec.toNat_allOnes]
    congr 2
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  have hEM : 2 ^ L ∣ 2 ^ L := Nat.dvd_refl _
  simp only [pure_bind, hslice, Ones_eq ((S : Int) + 1) (by omega),
    Ones_eq ((⟨L, dv⟩ : Bits).UInt + 1) (by simp [Bits.UInt]; omega),
    hd2, hw2, ROR_eq (2 ^ L) _ R hr, Rep_eq (2 ^ L) (2 ^ L) _ hE2 hEM, rep1]
  rfl

theorem tm_eq (N k : Nat) (hk : k < N) :
    BitVec.ofNat N (2 ^ (k + 1) - 1) = (BitVec.allOnes (k + 1)).setWidth N := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]

theorem x7_32 : ∀ v : BitVec 6, v.toNat < 32 →
    2 ≤ ((0 : BitVec 1) ++ ~~~v).toNat ∧ Nat.log2 ((0 : BitVec 1) ++ ~~~v).toNat = 5 := by decide

theorem x7_64 : ∀ v : BitVec 6,
    2 ≤ ((1 : BitVec 1) ++ ~~~v).toNat ∧ Nat.log2 ((1 : BitVec 1) ++ ~~~v).toNat = 6 := by decide

/-- The spec's masks for a bitfield move at width `w` (`N = sf`, `immediate` false), for fields
below the width, as the encoder emits them. -/
theorem dbm_bf (σ : St) (w : RegWidth) (immr imms : BitVec 6) (hr : immr.toNat < w.bits)
    (hs : imms.toNat < w.bits) :
    (DecodeBitMasks w.bits ⟨1, sfBit w⟩ ⟨6, imms⟩ ⟨6, immr⟩ false).run σ =
      .ok ((false, ⟨w.bits, wmask w.bits imms.toNat immr.toNat⟩,
        ⟨w.bits, tmask w.bits imms.toNat immr.toNat⟩), σ) := by
  cases w
  · have h := dbm_gen σ 5 (by decide) (by decide) 0 immr imms (x7_32 imms hs).1 (x7_32 imms hs).2 hr hs
    have hd : (BitVec.ofInt 5 ((imms.toNat : Int) - immr.toNat)).toNat = (imms.toNat + 32 - immr.toNat) % 32 := by
      simp only [BitVec.toNat_ofInt]
      have : immr.toNat < 32 := hr
      omega
    rw [hd, tm_eq _ _ (Nat.mod_lt _ (by decide))] at h
    exact h
  · have h := dbm_gen σ 6 (by decide) (by decide) 1 immr imms (x7_64 imms).1 (x7_64 imms).2 hr hs
    have hd : (BitVec.ofInt 6 ((imms.toNat : Int) - immr.toNat)).toNat = (imms.toNat + 64 - immr.toNat) % 64 := by
      simp only [BitVec.toNat_ofInt]
      have : immr.toNat < 64 := hr
      omega
    rw [hd, tm_eq _ _ (Nat.mod_lt _ (by decide))] at h
    exact h

/-! ## The words -/

theorem fld (sf : BitVec 1) (opc : BitVec 2) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 29).setWidth 2 = opc ∧
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 22).setWidth 1 = sf ∧
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 16).setWidth 6 = immr ∧
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 10).setWidth 6 = imms ∧
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((bfmWord sf opc immr imms rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [bfmWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|i <;> first | omega | simp

theorem fld_extr (sf : BitVec 1) (rm : BitVec 5) (imms : BitVec 6) (rn rd : BitVec 5) :
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 29).setWidth 2 = 0 ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 22).setWidth 1 = sf ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 21).setWidth 1 = 0 ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 10).setWidth 6 = imms ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((extrWord sf rm imms rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [extrWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|i <;> first | omega | simp

/-- Which class is which: `SBFM`, `BFM`, `UBFM` and its opcode. -/
def IsBf (cls : Cls) (opc : BitVec 2) : Prop :=
  cls = .instr_sbfm ∧ opc = 0 ∨ cls = .instr_bfm ∧ opc = 1 ∨ cls = .instr_ubfm ∧ opc = 2

theorem matches_bf (sf : BitVec 1) (opc : BitVec 2) (immr imms : BitVec 6) (rn rd : BitVec 5) (cls : Cls)
    (hc : IsBf cls opc) :
    cls.encodings.any (·.matches (bfmWord sf opc immr imms rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      left; ext i hi; simp only [bfmWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      right; ext i hi; simp only [bfmWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- `EXTR`'s exclusion (`op21` is not 11) holds of its words: the encoder sets `op21` to 00. -/
theorem extr_excl (sf : BitVec 1) (rm : BitVec 5) (imms : BitVec 6) (rn rd : BitVec 5) :
    extrWord sf rm imms rn rd &&& 0x60000000#32 ≠ 0x60000000#32 := by
  have h0 : extrWord sf rm imms rn rd &&& 0x60000000#32 = 0#32 := by
    ext i hi
    simp only [extrWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp
  rw [h0]
  decide

/-- At 32 bits the encoder's `EXTR` has `imms<5>` clear, which the 32-bit encoding fixes. -/
theorem matches_extr (sf : BitVec 1) (rm : BitVec 5) (imms : BitVec 6) (rn rd : BitVec 5)
    (h : sf = 1 ∨ imms.toNat < 32) :
    Cls.instr_extr.encodings.any (·.matches (extrWord sf rm imms rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl
  · have h5 : imms[5] = false := by
      have : imms.toNat < 32 := by simpa using h
      have h' : ∀ v : BitVec 6, v.toNat < 32 → v.getLsbD 5 = false := by decide
      rw [← BitVec.getLsbD_eq_getElem]; exact h' imms this
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_cons, List.all_nil,
      Bool.and_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    left; refine ⟨?_, extr_excl _ _ _ _ _⟩
    ext i hi; simp only [extrWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp [h5]
  · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_cons, List.all_nil,
      Bool.and_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    right; refine ⟨?_, extr_excl _ _ _ _ _⟩
    ext i hi; simp only [extrWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-! ## The spec's step in closed form -/

theorem bit5 (w : RegWidth) (v : BitVec 6) (h : v.toNat < w.bits) :
    (Bits.slice (⟨6, v⟩ : Bits) 5 1 : M Bits) = pure ⟨1, (v >>> 5).setWidth 1⟩ ∧
      (w = .W32 → (v >>> 5).setWidth 1 = 0) := by
  refine ⟨by simp [Bits.slice], fun hw => ?_⟩
  subst hw
  have h' : ∀ v : BitVec 6, v.toNat < 32 → (v >>> 5).setWidth 1 = 0 := by decide
  exact h' v h

theorem ubfm_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (immr imms : BitVec 6) (hr : immr.toNat < w.bits) (hs : imms.toNat < w.bits) :
    (Cls.instr_ubfm.run ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((evalUBFM (s.regs.getRegOrZr n) immr.toNat imms.toNat).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 2 immr imms (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hsh : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hur : ({ w := 6, v := immr } : Bits).UInt = (immr.toNat : Int) := rfl
  obtain ⟨hr5, hr5'⟩ := bit5 w immr hr
  obtain ⟨hs5, hs5'⟩ := bit5 w imms hs
  have s1 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (31 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f1]
  have s2 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (30 - 2 + 1) 2 : M Bits) =
      pure ⟨2, 2⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f2]
  have s3 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (22 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f3]
  have s4 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (21 - 6 + 1) 6 : M Bits) =
      pure ⟨6, immr⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f4]
  have s5 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (15 - 6 + 1) 6 : M Bits) =
      pure ⟨6, imms⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f5]
  have s6 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (9 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField n⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f6]
  have s7 : (Bits.slice ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩ (4 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField d⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f7]
  show (instr_ubfm ⟨32, bfmWord (sfBit w) 2 immr imms (zrField n) (zrField d)⟩).run σ = _
  unfold instr_ubfm
  rw [s1, s2, s3, s4, s5, s6, s7]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind]
  have hsf : ((⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 1) && !(⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 1)) = false :=
    Bool.and_not_self _
  simp only [hsf, Bool.false_eq_true, ↓reduceIte]
  have hv : ((((⟨w.bits, (s.regs.getRegOrZr n).rotateRight immr.toNat⟩ : Bits).and
      ⟨w.bits, wmask w.bits imms.toNat immr.toNat⟩).and ⟨w.bits, tmask w.bits imms.toNat immr.toNat⟩)) =
      ⟨w.bits, evalUBFM (s.regs.getRegOrZr n) immr.toNat imms.toNat⟩ := by
    rw [ubfm_eq _ _ _ hs hr]; simp only [Bits.and, Bits.like, BitVec.setWidth_eq]; rfl
  have z0 : (⟨1, 0⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
  have hsl : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  have hX := X_w_run σ s pc hrel n
  cases w
  · have hr0 := hr5' rfl
    have hs0 := hs5' rfl
    have e0 : (⟨1, sfBit .W32⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
    simp only [e0, z0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr5, hs5, hr0, hs0, pure_bind]
    simp only [bind_run, hsh, pure_run, Outcome.ok_bind', hsl, (dbm_bf · _ immr imms hr hs),
      Bool.false_eq_true, ↓reduceIte, hun, hud, hur, hX, ROR_eq _ _ _ hr, hv]
    exact Xw_zr_run σ d _
  · have e1 : (⟨1, sfBit .W64⟩ : Bits).eq (Bits.lit 1 0) = false := by decide
    simp only [e1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    simp only [bind_run, hsh, pure_run, Outcome.ok_bind', hsl, (dbm_bf · _ immr imms hr hs),
      Bool.false_eq_true, ↓reduceIte, hun, hud, hur, hX, ROR_eq _ _ _ hr, hv]
    exact Xw_zr_run σ d _


theorem top_slice {N : Nat} (v : BitVec N) (S : Nat) (hS : S < N) :
    (Bits.slice (⟨N, v⟩ : Bits) (S : Int) 1 : M Bits) = pure ⟨1, (v >>> S).setWidth 1⟩ := by
  simp only [Bits.slice]
  rw [if_pos (by omega)]; rfl

theorem top_rep {N : Nat} (v : BitVec N) (S : Nat) :
    («Replicate-1» (N : Int) 1 ⟨1, (v >>> S).setWidth 1⟩ : M Bits) = pure ⟨N, BitVec.fill N (v.getLsbD S)⟩ := by
  apply M_ext; intro σ
  cases hv : v.getLsbD S
  · have h0 : (v >>> S).setWidth 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      obtain rfl : i = 0 := by omega
      simp [hv]
    simp [«Replicate-1», h0, Bits.slice, Bits.eq, Bits.lit, «Zeros-1», Asl.Int.slice, BitVec.fill]
  · have h0 : (v >>> S).setWidth 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      obtain rfl : i = 0 := by omega
      simp [hv]
    simp [«Replicate-1», h0, Bits.slice, Bits.eq, Bits.lit, «Ones-1», «Zeros-1», Asl.Int.slice, BitVec.fill,
      Bits.not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, BitVec.neg_one_eq_allOnes]

theorem sbfm_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (immr imms : BitVec 6) (hr : immr.toNat < w.bits) (hs : imms.toNat < w.bits) :
    (Cls.instr_sbfm.run ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((evalSBFM (s.regs.getRegOrZr n) immr.toNat imms.toNat).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 0 immr imms (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hsh : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hur : ({ w := 6, v := immr } : Bits).UInt = (immr.toNat : Int) := rfl
  obtain ⟨hr5, hr5'⟩ := bit5 w immr hr
  obtain ⟨hs5, hs5'⟩ := bit5 w imms hs
  have s1 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (31 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f1]
  have s2 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (30 - 2 + 1) 2 : M Bits) =
      pure ⟨2, 0⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f2]
  have s3 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (22 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f3]
  have s4 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (21 - 6 + 1) 6 : M Bits) =
      pure ⟨6, immr⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f4]
  have s5 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (15 - 6 + 1) 6 : M Bits) =
      pure ⟨6, imms⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f5]
  have s6 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (9 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField n⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f6]
  have s7 : (Bits.slice ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩ (4 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField d⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f7]
  show (instr_sbfm ⟨32, bfmWord (sfBit w) 0 immr imms (zrField n) (zrField d)⟩).run σ = _
  unfold instr_sbfm
  rw [s1, s2, s3, s4, s5, s6, s7]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind]
  have hsf : ((⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 1) && !(⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 1)) = false :=
    Bool.and_not_self _
  simp only [hsf, Bool.false_eq_true, ↓reduceIte]
  have hv : (((⟨w.bits, BitVec.fill w.bits ((s.regs.getRegOrZr n).getLsbD imms.toNat)⟩ : Bits).and
      (Bits.not ⟨w.bits, tmask w.bits imms.toNat immr.toNat⟩)).or
      (((⟨w.bits, (s.regs.getRegOrZr n).rotateRight immr.toNat⟩ : Bits).and
      ⟨w.bits, wmask w.bits imms.toNat immr.toNat⟩).and ⟨w.bits, tmask w.bits imms.toNat immr.toNat⟩)) =
      ⟨w.bits, evalSBFM (s.regs.getRegOrZr n) immr.toNat imms.toNat⟩ := by
    rw [sbfm_eq _ _ _ hs hr]; simp only [Bits.and, Bits.or, Bits.not, Bits.like, BitVec.setWidth_eq]; rfl
  have hus : ({ w := 6, v := imms } : Bits).UInt = (imms.toNat : Int) := rfl
  have hts := top_slice (s.regs.getRegOrZr n) imms.toNat hs
  have htr := top_rep (s.regs.getRegOrZr n) imms.toNat
  have z0 : (⟨1, 0⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
  have hsl : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  have hX := X_w_run σ s pc hrel n
  cases w
  · have hr0 := hr5' rfl
    have hs0 := hs5' rfl
    have e0 : (⟨1, sfBit .W32⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
    simp only [e0, z0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr5, hs5, hr0, hs0, pure_bind]
    simp only [bind_run, hsh, pure_run, Outcome.ok_bind', hsl, (dbm_bf · _ immr imms hr hs),
      Bool.false_eq_true, ↓reduceIte, hun, hud, hur, hus, hX, ROR_eq _ _ _ hr, hts, htr, hv]
    exact Xw_zr_run σ d _
  · have e1 : (⟨1, sfBit .W64⟩ : Bits).eq (Bits.lit 1 0) = false := by decide
    simp only [e1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    simp only [bind_run, hsh, pure_run, Outcome.ok_bind', hsl, (dbm_bf · _ immr imms hr hs),
      Bool.false_eq_true, ↓reduceIte, hun, hud, hur, hus, hX, ROR_eq _ _ _ hr, hts, htr, hv]
    exact Xw_zr_run σ d _


theorem bfm_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (immr imms : BitVec 6) (hr : immr.toNat < w.bits) (hs : imms.toNat < w.bits) :
    (Cls.instr_bfm.run ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((evalBFM (s.regs.getRegOrZr d) (s.regs.getRegOrZr n) immr.toNat imms.toNat).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 1 immr imms (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hsh : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hur : ({ w := 6, v := immr } : Bits).UInt = (immr.toNat : Int) := rfl
  obtain ⟨hr5, hr5'⟩ := bit5 w immr hr
  obtain ⟨hs5, hs5'⟩ := bit5 w imms hs
  have s1 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (31 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f1]
  have s2 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (30 - 2 + 1) 2 : M Bits) =
      pure ⟨2, 1⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f2]
  have s3 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (22 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f3]
  have s4 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (21 - 6 + 1) 6 : M Bits) =
      pure ⟨6, immr⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f4]
  have s5 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (15 - 6 + 1) 6 : M Bits) =
      pure ⟨6, imms⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f5]
  have s6 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (9 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField n⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f6]
  have s7 : (Bits.slice ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩ (4 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField d⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f7]
  show (instr_bfm ⟨32, bfmWord (sfBit w) 1 immr imms (zrField n) (zrField d)⟩).run σ = _
  unfold instr_bfm
  rw [s1, s2, s3, s4, s5, s6, s7]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind]
  have hsf : ((⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 1) && !(⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 1)) = false :=
    Bool.and_not_self _
  simp only [hsf, Bool.false_eq_true, ↓reduceIte]
  have hv : (((⟨w.bits, s.regs.getRegOrZr d⟩ : Bits).and
      (Bits.not ⟨w.bits, tmask w.bits imms.toNat immr.toNat⟩)).or
      ((((⟨w.bits, s.regs.getRegOrZr d⟩ : Bits).and (Bits.not ⟨w.bits, wmask w.bits imms.toNat immr.toNat⟩)).or
      ((⟨w.bits, (s.regs.getRegOrZr n).rotateRight immr.toNat⟩ : Bits).and
      ⟨w.bits, wmask w.bits imms.toNat immr.toNat⟩)).and ⟨w.bits, tmask w.bits imms.toNat immr.toNat⟩)) =
      ⟨w.bits, evalBFM (s.regs.getRegOrZr d) (s.regs.getRegOrZr n) immr.toNat imms.toNat⟩ := by
    rw [bfm_eq _ _ _ _ hs hr]; simp only [Bits.and, Bits.or, Bits.not, Bits.like, BitVec.setWidth_eq]; rfl
  have hXd := X_w_run σ s pc hrel d
  have z0 : (⟨1, 0⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
  have hsl : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  have hX := X_w_run σ s pc hrel n
  cases w
  · have hr0 := hr5' rfl
    have hs0 := hs5' rfl
    have e0 : (⟨1, sfBit .W32⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
    simp only [e0, z0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr5, hs5, hr0, hs0, pure_bind]
    simp only [bind_run, hsh, pure_run, Outcome.ok_bind', hsl, (dbm_bf · _ immr imms hr hs),
      Bool.false_eq_true, ↓reduceIte, hun, hud, hur, hX, hXd, ROR_eq _ _ _ hr, hv]
    exact Xw_zr_run σ d _
  · have e1 : (⟨1, sfBit .W64⟩ : Bits).eq (Bits.lit 1 0) = false := by decide
    simp only [e1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    simp only [bind_run, hsh, pure_run, Outcome.ok_bind', hsl, (dbm_bf · _ immr imms hr hs),
      Bool.false_eq_true, ↓reduceIte, hun, hud, hur, hX, hXd, ROR_eq _ _ _ hr, hv]
    exact Xw_zr_run σ d _


theorem extr_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (lsb : BitVec 6) (hl : lsb.toNat < w.bits) :
    (Cls.instr_extr.run ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((((s.regs.getRegOrZr n) ++ (s.regs.getRegOrZr m)) >>> lsb.toNat).setWidth w.bits |>.setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld_extr (sfBit w) (zrField m) lsb (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hsh : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  have hul : ({ w := 6, v := lsb } : Bits).UInt = (lsb.toNat : Int) := rfl
  obtain ⟨hl5, hl5'⟩ := bit5 w lsb hl
  have s1 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (31 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f1]
  have s2 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (30 - 2 + 1) 2 : M Bits) =
      pure ⟨2, 0⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f2]
  have s3 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (22 - 1 + 1) 1 : M Bits) =
      pure ⟨1, sfBit w⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f3]
  have s4 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ 21 1 : M Bits) =
      pure ⟨1, 0⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceToNat, f4]
  have s5 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (20 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField m⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f5]
  have s6 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (15 - 6 + 1) 6 : M Bits) =
      pure ⟨6, lsb⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f6]
  have s7 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (9 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField n⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f7]
  have s8 : (Bits.slice ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩ (4 - 5 + 1) 5 : M Bits) =
      pure ⟨5, zrField d⟩ := by
    rw [slice_word _ _ _ (by decide)]; simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f8]
  show (instr_extr ⟨32, extrWord (sfBit w) (zrField m) lsb (zrField n) (zrField d)⟩).run σ = _
  unfold instr_extr
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind]
  have heq : (⟨1, sfBit w⟩ : Bits).eq ⟨1, sfBit w⟩ = true := by simp [Bits.eq]
  have hsl : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  have hXn := X_w_run σ s pc hrel n
  have hXm := X_w_run σ s pc hrel m
  have hcat : (Bits.slice ((⟨w.bits, s.regs.getRegOrZr n⟩ : Bits).concat ⟨w.bits, s.regs.getRegOrZr m⟩)
      (lsb.toNat : Int) (w.bits : Int) : M Bits) =
      pure ⟨w.bits, (((s.regs.getRegOrZr n) ++ (s.regs.getRegOrZr m)) >>> lsb.toNat).setWidth w.bits⟩ := by
    have hc : (0 ≤ (lsb.toNat : Int) ∧ 0 ≤ (w.bits : Int) ∧ (lsb.toNat : Int) + w.bits ≤
        (((w.bits + w.bits : Nat)) : Int)) := by omega
    simp only [Bits.slice, Bits.concat, hc, and_self, ↓reduceIte, Int.toNat_natCast]
    rfl
  cases w
  · have hl0 := hl5' rfl
    have e0 : (⟨1, sfBit .W32⟩ : Bits).eq (Bits.lit 1 0) = true := by decide
    have e1 : (⟨1, (lsb >>> 5).setWidth 1⟩ : Bits).eq (Bits.lit 1 1) = false := by rw [hl0]; decide
    simp only [heq, Bool.not_true, e0, e1, Bool.false_eq_true, ↓reduceIte, hl5, pure_bind, bind_run, hsh,
      pure_run, Outcome.ok_bind', hsl, hun, hum, hud, hul, hXn, hXm, hcat]
    exact Xw_zr_run σ d _
  · have e0 : (⟨1, sfBit .W64⟩ : Bits).eq (Bits.lit 1 0) = false := by decide
    simp only [heq, Bool.not_true, e0, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_run, hsh,
      pure_run, Outcome.ok_bind', hsl, hun, hum, hud, hul, hXn, hXm, hcat]
    exact Xw_zr_run σ d _

/-! ## Agreement -/

/-- Soundness and completeness of an instruction that writes `f s` (at width `w`) to `d`, given the
spec's step on its word (`hcls`) and Kraken's outcome (`hk`). -/
theorem wr_matches_of [Kraken.Labels] {w : RegWidth} (o : Operation w) (d : RegOrZr w) (e : Enc)
    (p : Std.Rco Int64) (f : MachineData → BitVec w.bits)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (hcls : ∀ s pc σ, Rel ⟨s, pc⟩ σ →
      (e.cls.run ⟨32, e.word⟩).run σ = .ok ((), wrPost σ (zrField d).toNat ((f s).setWidth 64)))
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr d (f s) }, p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ e p ∧ CompleteForAnyPC ⟨w, o⟩ e p := by
  have harm : ∀ s σ, Rel ⟨s, p.lower⟩ σ →
      Arm.run e σ = .ok ((), csPost σ (zrField d).toNat ((f s).setWidth 64)) := by
    intro s σ hrel
    rw [arm_run_of e σ _ hm (hcls s _ _ (rel_kb s _ σ hrel))]
    rw [ite_eq_right_of_eq_false _ _ (by rw [wrPost_kb]; exact eq_false Bool.false_ne_true)]
    rfl
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [harm s σ hs.rel]
    exact ⟨hs.inv.of_fixed (csPost_fixed ..), csPost_fixed .., _,
      rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [harm s σ hs.rel] at ha
    rw [hk]
    exact ha _ (rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

theorem bfmEnc_mem {w : RegWidth} {cls : Cls} {opc : BitVec 2} {rd rn : BitVec 5} {immr imms : Nat} {e : Enc}
    (he : e ∈ bfmEnc w cls opc rd rn immr imms) :
    immr < w.bits ∧ imms < w.bits ∧
      e = ⟨cls, bfmWord (sfBit w) opc (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms) rn rd⟩ := by
  unfold bfmEnc at he
  split at he
  · rename_i h; exact ⟨h.1, h.2, List.mem_singleton.mp he⟩
  · simp at he

theorem ofNat6 (w : RegWidth) (k : Nat) (h : k < w.bits) : (BitVec.ofNat 6 k).toNat = k := by
  have : k < 64 := by cases w <;> simp only [RegWidth.bits, MemWidth.bits] at h <;> omega
  simp [Nat.mod_eq_of_lt this]

theorem mod_bits (w : RegWidth) (k : Nat) (h : k < w.bits) : k % w.bits = k := Nat.mod_eq_of_lt h

theorem ubfm_matches {w} (d n : RegOrZr w) (immr imms : Nat) : MatchesASLAnyPC ⟨w, .UBFM d n immr imms⟩ :=
  matches_of _ fun p e he => by
    obtain ⟨hr, hs, rfl⟩ := bfmEnc_mem (by simpa only [encode] using he)
    refine wr_matches_of _ d _ p (fun s => evalUBFM (s.regs.getRegOrZr n) immr imms)
      (matches_bf _ _ _ _ _ _ _ (.inr (.inr ⟨rfl, rfl⟩))) ?_ ?_
    · intro s pc σ hrel
      have := ubfm_cls σ s pc hrel d n (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms)
        (by rw [ofNat6 w _ hr]; exact hr) (by rw [ofNat6 w _ hs]; exact hs)
      rwa [ofNat6 w _ hr, ofNat6 w _ hs] at this
    · intro s post
      simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr, Kraken.Effects.All]

theorem sbfm_matches {w} (d n : RegOrZr w) (immr imms : Nat) : MatchesASLAnyPC ⟨w, .SBFM d n immr imms⟩ :=
  matches_of _ fun p e he => by
    obtain ⟨hr, hs, rfl⟩ := bfmEnc_mem (by simpa only [encode] using he)
    refine wr_matches_of _ d _ p (fun s => evalSBFM (s.regs.getRegOrZr n) immr imms)
      (matches_bf _ _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩)) ?_ ?_
    · intro s pc σ hrel
      have := sbfm_cls σ s pc hrel d n (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms)
        (by rw [ofNat6 w _ hr]; exact hr) (by rw [ofNat6 w _ hs]; exact hs)
      rwa [ofNat6 w _ hr, ofNat6 w _ hs] at this
    · intro s post
      simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr, Kraken.Effects.All]

theorem bfm_matches {w} (d n : RegOrZr w) (immr imms : Nat) : MatchesASLAnyPC ⟨w, .BFM d n immr imms⟩ :=
  matches_of _ fun p e he => by
    obtain ⟨hr, hs, rfl⟩ := bfmEnc_mem (by simpa only [encode] using he)
    refine wr_matches_of _ d _ p (fun s => evalBFM (s.regs.getRegOrZr d) (s.regs.getRegOrZr n) immr imms)
      (matches_bf _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl⟩))) ?_ ?_
    · intro s pc σ hrel
      have := bfm_cls σ s pc hrel d n (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms)
        (by rw [ofNat6 w _ hr]; exact hr) (by rw [ofNat6 w _ hs]; exact hs)
      rwa [ofNat6 w _ hr, ofNat6 w _ hs] at this
    · intro s post
      simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr, Kraken.Effects.All]

theorem extr_matches {w} (d n m : RegOrZr w) (lsb : Nat) : MatchesASLAnyPC ⟨w, .EXTR d n m lsb⟩ :=
  matches_of _ fun p e he => by
    simp only [encode] at he
    split at he
    case isFalse => simp at he
    rename_i hl
    obtain rfl := List.mem_singleton.mp he
    have h6 := ofNat6 w _ hl
    refine wr_matches_of _ d _ p
      (fun s => (((s.regs.getRegOrZr n) ++ (s.regs.getRegOrZr m)) >>> lsb).setWidth w.bits)
      (matches_extr _ _ _ _ _ (by
        rw [h6]; cases w
        · exact .inr hl
        · exact .inl rfl)) ?_ ?_
    · intro s pc σ hrel
      have := extr_cls σ s pc hrel d n m (BitVec.ofNat 6 lsb) (by rw [h6]; exact hl)
      rwa [h6] at this
    · intro s post
      have hx := extr_eq (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) lsb hl
      simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, mod_bits w lsb hl]
      rw [hx]
      simp [MachineData.setRegOrZr, Kraken.Effects.All]

end KrakenASL.Proofs.Bitfield
