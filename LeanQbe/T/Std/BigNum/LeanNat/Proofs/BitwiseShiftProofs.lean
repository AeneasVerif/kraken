/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.LeanNat.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind
import Kraken.Separation

/-!
# WP Soundness Proofs for `LeanNat` Bitwise & Shift Ops (`LeanNat/Proofs/BitwiseShiftProofs.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`ln_bitwise`, `ln_land`, `ln_lor`, `ln_lxor`, `ln_shift_left`, `ln_shift_right`,
reusing verified `bnBitwiseSpec`, `bnShlSpec`, and `bnShrSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.LeanNat.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.C0Grind
open LeanQbe.T.LimbGrind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Src
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## 1. Pure Bitwise & Shift Bound Helpers -/

private theorem lnLimbs_eq_biLimbs (n : Nat) : lnLimbs n = biLimbs (n : Int) := by
  unfold lnLimbs biLimbs; rfl

private theorem lnDenotes_zero (st : PoolState) : LeanNat.Denotes st 1#64 0 :=
  Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩

private theorem lnDenotes_inline_shr1 {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) (hodd : (h &&& 1#64) ≠ 0#64) :
    n < 2 ^ 62 ∧ h >>> (1 : Nat) = BitVec.ofNat 64 n ∧ (h >>> (1 : Nat)).toNat = n := by
  have hi : isInlineInt (n : Int) := (BigInt.Denotes.inline_iff hd).mp hodd
  have hn : n < 2 ^ 62 := by unfold isInlineInt at hi; omega
  rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
  · have htn := encodeInline_toNat hi
    simp only [show (0 : Int) ≤ (n : Int) by omega, ↓reduceIte, Int.natAbs_natCast] at htn
    have hshNat : (encodeInline (n : Int) >>> (1 : Nat)).toNat = n := by
      rw [BitVec.toNat_ushiftRight, htn, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    have hshBv : encodeInline (n : Int) >>> (1 : Nat) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; rw [hshNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hn, hshBv, hshNat⟩
  · exact absurd hi hni

private theorem lnDenotes_eq_one_iff {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h = 1#64 ↔ n = 0 := by
  rw [BigInt.Denotes.eq_one_iff hd]; omega

private theorem lnDenotes_ne_zero {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h ≠ 0#64 :=
  BigInt.Denotes.ne_zero hd

private theorem lnDenotes_limbs_lt_max {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : lnLimbs n < biMaxLimbs := by
  rw [lnLimbs_eq_biLimbs]; exact BigInt.Denotes.biLimbs_lt_max hd

private theorem lnLimbs_le_one_iff {n : Nat} : lnLimbs n ≤ 1 ↔ n < 2 ^ 64 := by
  constructor
  · intro hle
    have hlt : n < 2 ^ (64 * limbLenNat n) := limbLenNat_lt_pow
    have hpow : 2 ^ (64 * limbLenNat n) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) (by unfold lnLimbs at hle; omega)
    exact Nat.lt_of_lt_of_le hlt hpow
  · intro hlt
    by_cases hn : n = 0
    · subst hn; exact Nat.zero_le 1
    · unfold lnLimbs
      rw [limbLenNat_eq_one_of_pos_lt (Nat.pos_of_ne_zero hn) hlt]
      exact Nat.le_refl 1

private theorem nat_lt_pow_of_testBit_false {x k : Nat}
    (h : ∀ i, k ≤ i → x.testBit i = false) : x < 2 ^ k := by
  by_cases hlt : x < 2 ^ k
  · exact hlt
  · exfalso
    have hle : 2 ^ k ≤ x := Nat.le_of_not_lt hlt
    have hne : x ≠ 0 := by have := Nat.two_pow_pos k; omega
    have hlog : k ≤ x.log2 := (Nat.le_log2 hne).mpr hle
    have htb : x.testBit x.log2 = true := Nat.testBit_log2 hne
    exact absurd (h x.log2 hlog) (by rw [htb]; decide)

private theorem nat_bitwise_lt_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.land a b < 2 ^ k ∧ Nat.lor a b < 2 ^ k ∧ Nat.xor a b < 2 ^ k := by
  have hta : ∀ i, k ≤ i → a.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))
  have htb : ∀ i, k ≤ i → b.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
  refine ⟨nat_lt_pow_of_testBit_false fun i hi => ?_,
          nat_lt_pow_of_testBit_false fun i hi => ?_,
          nat_lt_pow_of_testBit_false fun i hi => ?_⟩
  · change (a &&& b).testBit i = false
    rw [Nat.testBit_and, hta i hi, htb i hi]; rfl
  · change (a ||| b).testBit i = false
    rw [Nat.testBit_or, hta i hi, htb i hi]; rfl
  · change (a ^^^ b).testBit i = false
    rw [Nat.testBit_xor, hta i hi, htb i hi]; rfl

private theorem lnLimbs_bitwise_le (op : BitVec 64) (a b : Nat) :
    lnLimbs (if op = 0#64 then Nat.land a b
             else if op = 1#64 then Nat.lor a b
             else Nat.xor a b) ≤ max (lnLimbs a) (lnLimbs b) := by
  let m := max (lnLimbs a) (lnLimbs b)
  have ha : a < 2 ^ (64 * m) :=
    Nat.lt_of_lt_of_le limbLenNat_lt_pow
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 (Nat.le_max_left _ _)))
  have hb : b < 2 ^ (64 * m) :=
    Nat.lt_of_lt_of_le limbLenNat_lt_pow
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 (Nat.le_max_right _ _)))
  obtain ⟨h1, h2, h3⟩ := nat_bitwise_lt_pow ha hb
  split
  · exact limbLenNat_le_of_lt_pow h1
  · split
    · exact limbLenNat_le_of_lt_pow h2
    · exact limbLenNat_le_of_lt_pow h3

private theorem lnLimbs_shl_le (aVal sVal : Nat) :
    lnLimbs (aVal <<< sVal) ≤ sVal / 64 + lnLimbs aVal + 1 := by
  apply limbLenNat_le_of_lt_pow
  rw [Nat.shiftLeft_eq]
  have ha : aVal < 2 ^ (64 * lnLimbs aVal) := limbLenNat_lt_pow
  have h1 : aVal * 2 ^ sVal < 2 ^ (64 * lnLimbs aVal) * 2 ^ sVal :=
    Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at h1
  have h2 : 2 ^ (64 * lnLimbs aVal + sVal) ≤ 2 ^ (64 * (sVal / 64 + lnLimbs aVal + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le h1 h2

private theorem lnLimbs_shr_le (aVal sVal : Nat) :
    lnLimbs (aVal >>> sVal) ≤ lnLimbs aVal - sVal / 64 := by
  apply limbLenNat_le_of_lt_pow
  rw [Nat.shiftRight_eq_div_pow]
  have ha : aVal < 2 ^ (64 * lnLimbs aVal) := limbLenNat_lt_pow
  by_cases hge : lnLimbs aVal ≤ sVal / 64
  · have hpow : 2 ^ (64 * lnLimbs aVal) ≤ 2 ^ sVal :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)]
    exact Nat.two_pow_pos _
  · have hexp : 64 * (lnLimbs aVal - sVal / 64) + sVal ≥ 64 * lnLimbs aVal := by omega
    have hpow : 2 ^ (64 * lnLimbs aVal) ≤ 2 ^ sVal * 2 ^ (64 * (lnLimbs aVal - sVal / 64)) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le ha hpow)

private theorem nat_shr_eq_zero_of_ge {aVal sVal : Nat} (h : 64 * lnLimbs aVal ≤ sVal) :
    aVal >>> sVal = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  have ha : aVal < 2 ^ (64 * lnLimbs aVal) := limbLenNat_lt_pow
  have hpow : 2 ^ (64 * lnLimbs aVal) ≤ 2 ^ sVal := Nat.pow_le_pow_right (by decide) h
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)

private theorem sep_swap12_bs (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem bipool_box24_32 {pool : BitVec 64} {st : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At pool st ⋆ R) m) :
    (cell64 (pool + 24#64) st.scratchPtr ⋆
     cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
     (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
  have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       (cell64 (pool + 24#64) st.scratchPtr ⋆
        (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
         (array64 st.limbsPtr st.limbs ⋆ (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
    unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
  rw [sep_swap12_bs (cell64 (pool + 16#64) _) (cell64 (pool + 24#64) _),
    sep_swap12_bs (cell64 (pool + 8#64) _) (cell64 (pool + 24#64) _),
    sep_swap12_bs (cell64 pool _) (cell64 (pool + 24#64) _),
    sep_swap12_bs (cell64 (pool + 16#64) _) (cell64 (pool + 32#64) _),
    sep_swap12_bs (cell64 (pool + 8#64) _) (cell64 (pool + 32#64) _),
    sep_swap12_bs (cell64 pool _) (cell64 (pool + 32#64) _)] at h0
  simpa only [sep_assoc] using h0

private theorem bipool_repack_bs {pool : BitVec 64} {st' : PoolState}
    {scr' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hL : scr'.length = st'.scratch.length)
    (hm' : (BiPool.LimbsAt pool st' ⋆ array64 st'.scratchPtr scr' ⋆ R) m') :
    (BiPool.At pool { st' with scratch := scr' } ⋆ R) m' := by
  have heq : BiPool.LimbsAt pool { st' with scratch := scr' } = BiPool.LimbsAt pool st' := by
    unfold BiPool.LimbsAt; dsimp only; rw [hL]
  unfold BiPool.At; rw [heq]; simpa only [sep_assoc] using hm'

private theorem bs_unpack1 {C0 C1 C2 C3 C4 Limbs S1 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs ⋆ S1 ⋆ Rest) m) :
    (C0 ⋆ Limbs ⋆ S1 ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (S1 ⋆ Rest))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_bs C4 Limbs, sep_swap12_bs C3 Limbs, sep_swap12_bs C2 Limbs,
    sep_swap12_bs C1 Limbs, sep_swap12_bs C4 S1, sep_swap12_bs C3 S1,
    sep_swap12_bs C2 S1, sep_swap12_bs C1 S1] at h0
  simpa only [sep_assoc] using h0

private theorem bs_unpack2 {C0 Limbs S1 PM S2 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ S1 ⋆ (PM ⋆ S2 ⋆ Rest)) m) :
    (C0 ⋆ Limbs ⋆ S2 ⋆ (PM ⋆ S1 ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (S1 ⋆ (PM ⋆ (S2 ⋆ Rest))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_bs PM S2, sep_swap12_bs S1 S2, sep_swap12_bs S1 PM] at h0
  simpa only [sep_assoc] using h0

private theorem bs_to_bw3 {C0 Limbs S2 C1 C2 C3 C4 S1 S3 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ S2 ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ S1 ⋆ S3 ⋆ Rest)) m) :
    (S1 ⋆ S2 ⋆ S3 ⋆ ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (S2 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (S1 ⋆ (S3 ⋆ Rest))))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_bs C4 S1, sep_swap12_bs C3 S1, sep_swap12_bs C2 S1, sep_swap12_bs C1 S1,
    sep_swap12_bs S2 S1, sep_swap12_bs Limbs S1, sep_swap12_bs C0 S1,
    sep_swap12_bs Limbs S2, sep_swap12_bs C0 S2,
    sep_swap12_bs C4 S3, sep_swap12_bs C3 S3, sep_swap12_bs C2 S3, sep_swap12_bs C1 S3,
    sep_swap12_bs Limbs S3, sep_swap12_bs C0 S3,
    sep_swap12_bs Limbs C1, sep_swap12_bs Limbs C2, sep_swap12_bs Limbs C3,
    sep_swap12_bs Limbs C4] at h0
  simpa only [sep_assoc] using h0

private theorem bs_to_sh2 {C0 Limbs S1 C1 C2 C3 C4 S2 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ S1 ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ S2 ⋆ Rest)) m) :
    (S1 ⋆ S2 ⋆ ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (S1 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (S2 ⋆ Rest)))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_bs Limbs S1, sep_swap12_bs C0 S1,
    sep_swap12_bs C4 S2, sep_swap12_bs C3 S2, sep_swap12_bs C2 S2, sep_swap12_bs C1 S2,
    sep_swap12_bs Limbs S2, sep_swap12_bs C0 S2,
    sep_swap12_bs Limbs C1, sep_swap12_bs Limbs C2, sep_swap12_bs Limbs C3,
    sep_swap12_bs Limbs C4] at h0
  simpa only [sep_assoc] using h0

private theorem ln_bitwise_inline_finish {pool a b : BitVec 64} {st : PoolState}
    {aVal bVal maxn resVal : Nat} {opBv : BitVec 64 → BitVec 64 → BitVec 64}
    {opNat : Nat → Nat → Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hwf : st.Wf) (hda : LeanNat.Denotes st a aVal) (hdb : LeanNat.Denotes st b bVal)
    (hodd : ((a &&& b) &&& 1#64) ≠ 0#64)
    (hresEq : resVal = opNat aVal bVal)
    (hLt62 : ∀ {x y}, x < 2 ^ 62 → y < 2 ^ 62 → opNat x y < 2 ^ 62)
    (hToNat : ∀ x y : BitVec 64, (opBv x y).toNat = opNat x.toNat y.toNat)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
      res ≠ 0#64 → LeanNat.Denotes st' res resVal →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    Q (((opBv (a >>> OfNat.ofNat 1) (b >>> OfNat.ofNat 1)) <<< OfNat.ofNat 1) ||| 1, ()) m := by
  have haOdd : (a &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
  have hbOdd : (b &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
  obtain ⟨ha62, _, haShN⟩ := lnDenotes_inline_shr1 hda haOdd
  obtain ⟨hb62, _, hbShN⟩ := lnDenotes_inline_shr1 hdb hbOdd
  have hOp62 : opNat aVal bVal < 2 ^ 62 := hLt62 ha62 hb62
  have hbwBv : opBv (a >>> (1 : Nat)) (b >>> (1 : Nat)) = BitVec.ofNat 64 (opNat aVal bVal) := by
    apply BitVec.eq_of_toNat_eq
    rw [hToNat, haShN, hbShN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hret : ((opBv (a >>> (1 : Nat)) (b >>> (1 : Nat))) <<< (1 : Nat)) ||| 1#64 =
      encodeInline (resVal : Int) := by
    rw [hresEq, hbwBv, encodeInline_of_nonneg hOp62]; rfl
  have hret' : ((opBv (a >>> OfNat.ofNat 1) (b >>> OfNat.ofNat 1)) <<< OfNat.ofNat 1) ||| 1 =
      encodeInline (resVal : Int) := hret
  have hden : LeanNat.Denotes st
      (((opBv (a >>> OfNat.ofNat 1) (b >>> OfNat.ofNat 1)) <<< OfNat.ofNat 1) ||| 1) resVal :=
    Or.inl ⟨by unfold isInlineInt; rw [hresEq]; omega, hret'⟩
  exact hQ _ st m hwf (PoolState.Extends.refl st) (by omega)
    (by rw [hret']; exact encodeInline_ne_zero _) hden hm

/-! ## 2. `ln_bitwise_wp`, `ln_land_wp`, `ln_lor_wp`, `ln_lxor_wp` -/

public section

theorem ln_bitwise_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hBw : Γ.Has "bn_bitwise" bnBitwiseSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnBitwiseSpec xs m Q X → Func.wp Γ ln_bitwise.body xs m Q X := by
  rintro ⟨pool, op, a, b, ⟨⟩⟩ m Q X
    ⟨st, aVal, bVal, R, hwf, hop, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := lnLimbs aVal; let nb := lnLimbs bVal
  obtain ⟨maxn, hmaxDef⟩ : ∃ k, k = max na nb := ⟨_, rfl⟩
  obtain ⟨resVal, hresDef⟩ : ∃ v, v =
    (if op = 0#64 then Nat.land aVal bVal
     else if op = 1#64 then Nat.lor aVal bVal
     else Nat.xor aVal bVal) := ⟨_, rfl⟩
  rw [← hmaxDef] at hfree hscr hQ
  rw [← hresDef] at hQ
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  dsimp only [Func.wp, ln_bitwise, ln_bitwise_body]
  sym =>
    fsteps
    · ftactic =>
        have hop0 : op = 0#64 := by assumption
        exact ln_bitwise_inline_finish hwf hda hdb (by c0_grind)
          (by rw [hresDef]; simp [hop0])
          (fun ha hb => (nat_bitwise_lt_pow ha hb).1) BitVec.toNat_and hm hQ
    · ftactic =>
        have hop1 : op = 1#64 := by assumption
        exact ln_bitwise_inline_finish hwf hda hdb (by c0_grind)
          (by rw [hresDef]; simp [hop1, show (1#64 : BitVec 64) ≠ 0#64 by decide])
          (fun ha hb => (nat_bitwise_lt_pow ha hb).2.1) BitVec.toNat_or hm hQ
    · ftactic =>
        have hopNe0 : op ≠ 0#64 := by assumption
        have hopNe1 : op ≠ 1#64 := by assumption
        exact ln_bitwise_inline_finish hwf hda hdb (by c0_grind)
          (by rw [hresDef]; simp [hopNe0, hopNe1])
          (fun ha hb => (nat_bitwise_lt_pow ha hb).2.2) BitVec.toNat_xor hm hQ
    · ftactic =>
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (aVal : Int), R, hwf, hda, hm, ?_⟩
        dsimp only
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (bVal : Int), R, hwf, hdb, hm, ?_⟩
        dsimp only
        rw [← lnLimbs_eq_biLimbs aVal, ← lnLimbs_eq_biLimbs bVal]
        have hmaxLim : maxn ≤ biOpLimbLimit := hmaxDef ▸ Nat.max_le.mpr ⟨hnaLim, hnbLim⟩
        have hnaMax : na ≤ biMaxLimbs := by unfold biOpLimbLimit at hnaLim; unfold biMaxLimbs; omega
        have hnbMax : nb ≤ biMaxLimbs := by unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs; omega
        have hnaToNat : (BitVec.ofNat 64 (lnLimbs aVal)).toNat = na := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
        have hnbToNat : (BitVec.ofNat 64 (lnLimbs bVal)).toNat = nb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
        sym =>
          fsteps_nogrp
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnaLim; unfold biMaxLimbs at hnaMax; c0_grind
          · ftactic =>
              exfalso; unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs at hnbMax; c0_grind
          · ftactic =>
              refine wp_join_group (ts := [i64])
                (fun r m0 => m0 = m ∧ r.1 = BitVec.ofNat 64 maxn) ?_ ?_
              · rintro _ ⟨mn, ⟨⟩⟩ m0 ⟨hm0, hmn⟩
                subst m0; subst hmn
                have hneedEq : BitVec.ofNat 64 (lnLimbs aVal) + BitVec.ofNat 64 (lnLimbs bVal) +
                    BitVec.ofNat 64 maxn = BitVec.ofNat 64 (na + nb + maxn) := by
                  apply BitVec.eq_of_toNat_eq
                  unfold biOpLimbLimit at hnaLim hnbLim hmaxLim; c0_grind
                have hmBox := bipool_box24_32 hm
                generalize hRbw0 : (cell64 pool st.limbsPtr ⋆
                  cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                  array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) =
                  Rbw0 at hmBox
                clear hRbw0
                sym =>
                  fsteps
                  ftactic =>
                      clear hmBox Rbw0
                      unfold BiPool.At BiPool.LimbsAt at hm
                      obtain ⟨s1, s2, s3, s4, hs1L, hs2L, hs3L, hs4L, hsp⟩ :
                          ∃ s1 s2 s3 s4, s1.length = na ∧ s2.length = nb ∧ s3.length = maxn ∧
                            na + nb + maxn + s4.length = st.scratch.length ∧
                            array64 st.scratchPtr st.scratch =
                              (array64 st.scratchPtr s1 ⋆
                               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn)))
                                 s4) :=
                        ⟨st.scratch.take na, (st.scratch.drop na).take nb,
                         (st.scratch.drop (na + nb)).take maxn,
                         st.scratch.drop (na + nb + maxn),
                         List.length_take_of_le (by omega),
                         by simp only [List.length_take, List.length_drop]; omega,
                         by simp only [List.length_take, List.length_drop]; omega,
                         by simp only [List.length_drop]; omega,
                         array64_split4 st.scratchPtr st.scratch na nb maxn hscr⟩
                      have hp1 : st.scratchPtr + BitVec.ofNat 64 (lnLimbs aVal) * 8 =
                          st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
                        bv64_ptr_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim; omega)
                      have hp2 : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
                          BitVec.ofNat 64 (lnLimbs bVal) * 8 =
                          st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
                        bv64_ptr_add_mul8 st.scratchPtr
                          (by unfold biOpLimbLimit at hnaLim; omega)
                          (by unfold biOpLimbLimit at hnbLim; omega)
                      refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
                      refine ⟨st, (aVal : Int), s1,
                        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                        cell64 (pool + 24#64) st.scratchPtr ⋆
                        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn))) s4 ⋆ R,
                        hwf, hda, by rw [← lnLimbs_eq_biLimbs, hs1L]; exact Nat.le_refl _,
                        by rw [hsp] at hm
                           simpa only [sep_assoc] using bs_unpack1 (S1 := array64 st.scratchPtr s1)
                             (by simpa only [sep_assoc] using hm), ?_⟩
                      intro s1' m1 hs1'L hs1'Val _ hm1
                      clear hm hsp
                      simp only [← lnLimbs_eq_biLimbs, Int.natAbs_natCast] at hs1'Val
                      refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
                      rw [hp1]
                      refine ⟨st, (bVal : Int), s2,
                        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                        cell64 (pool + 24#64) st.scratchPtr ⋆
                        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                        array64 st.scratchPtr s1' ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn))) s4 ⋆ R,
                        hwf, hdb, by rw [← lnLimbs_eq_biLimbs, hs2L]; exact Nat.le_refl _,
                        by simpa only [sep_assoc] using bs_unpack2
                             (PM := cell64 (pool + 8#64) _ ⋆ cell64 (pool + 16#64) _ ⋆
                               cell64 (pool + 24#64) _ ⋆ cell64 (pool + 32#64) _)
                             (S2 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2)
                             (by simpa only [sep_assoc] using hm1), ?_⟩
                      intro s2' m2 hs2'L hs2'Val _ hm2
                      clear hm1
                      simp only [← lnLimbs_eq_biLimbs, Int.natAbs_natCast] at hs2'Val
                      refine wp_call_spec hBw ?_; dsimp only [vals, Arg.val]
                      rw [hp2]
                      refine ⟨s1', s2', s3,
                        BiPool.LimbsAt pool st ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn))) s4 ⋆ R,
                        hop, by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
                        by rw [hnaToNat, hnbToNat, hs3L, hmaxDef]; split <;> omega,
                        by unfold BiPool.LimbsAt
                           simpa only [sep_assoc] using bs_to_bw3
                             (C1 := cell64 (pool + 8#64) _) (C2 := cell64 (pool + 16#64) _)
                             (C3 := cell64 (pool + 24#64) _) (C4 := cell64 (pool + 32#64) _)
                             (S1 := array64 st.scratchPtr s1')
                             (S3 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3)
                             (by simpa only [sep_assoc] using hm2), ?_⟩
                      intro s3' m3 hs3'L htnLe hs3'Val hm3
                      clear hm2
                      rw [hnaToNat, hnbToNat, hs1'Val, hs2'Val, ← hresDef] at htnLe hs3'Val ⊢
                      have hresLim : lnLimbs resVal ≤ maxn := by
                        rw [hresDef, hmaxDef]; exact lnLimbs_bitwise_le op aVal bVal
                      have htnToNat : (BitVec.ofNat 64 (limbLenNat resVal)).toNat =
                          limbLenNat resVal := by
                        rw [BitVec.toNat_ofNat]
                        exact Nat.mod_eq_of_lt
                          (by unfold lnLimbs at hresLim; unfold biOpLimbLimit at hmaxLim; omega)
                      refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
                      refine ⟨st, s3',
                        array64 st.scratchPtr s1' ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn))) s4 ⋆ R,
                        hwf, Or.inl rfl, by rw [htnToNat, hs3'L]; exact htnLe,
                        by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat,
                             hs3'Val, ← lnLimbs_eq_biLimbs]
                           unfold biOpLimbLimit at hmaxLim; unfold biMaxLimbs; omega,
                        by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat,
                             hs3'Val, ← lnLimbs_eq_biLimbs]
                           unfold PoolState.freeLimbs at hfree ⊢; omega,
                        by
                          have h0 : (array64 st.scratchPtr s1' ⋆
                              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                               (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3' ⋆
                                (BiPool.LimbsAt pool st ⋆
                                 (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn)))
                                   s4 ⋆ R))))) m3 := by simpa only [sep_assoc] using hm3
                          rw [sep_swap12_bs (array64 _ s3') (BiPool.LimbsAt pool st),
                            sep_swap12_bs (array64 _ s2') (BiPool.LimbsAt pool st),
                            sep_swap12_bs (array64 _ s1') (BiPool.LimbsAt pool st),
                            sep_swap12_bs (array64 _ s2') (array64 _ s3'),
                            sep_swap12_bs (array64 _ s1') (array64 _ s3')] at h0
                          simpa only [sep_assoc] using h0, ?_⟩
                      intro res st' m' hwf' hExt hlen' _ hne' hden' hm'
                      clear hm3
                      dsimp only [wp]
                      simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat,
                        hs3'Val, ← lnLimbs_eq_biLimbs] at hlen' hden'
                      obtain ⟨scr', hscr'Def⟩ : ∃ l, l = s1' ++ s2' ++ s3' ++ s4 := ⟨_, rfl⟩
                      have hscr'L : scr'.length = st.scratch.length := by
                        rw [hscr'Def]
                        simp only [List.length_append, hs1'L, hs2'L, hs3'L, hs1L, hs2L, hs3L]
                        exact hs4L
                      have hwfOut : PoolState.Wf { st' with scratch := scr' } :=
                        ⟨hwf'.1, hwf'.2.1, by dsimp only; rw [hscr'L]; exact hwf3⟩
                      have hExtOut : st.Extends { st' with scratch := scr' } :=
                        ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'L, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
                      refine hQ res { st' with scratch := scr' } m' hwfOut hExtOut
                        (by dsimp only; omega) hne' hden' ?_
                      have hjoin := array64_join4 st.scratchPtr s1' s2' s3' s4 na nb maxn
                        (hs1'L.trans hs1L) (hs2'L.trans hs2L) (hs3'L.trans hs3L)
                      have h0 : (BiPool.LimbsAt pool st' ⋆
                          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3' ⋆
                           (array64 st.scratchPtr s1' ⋆
                            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                             (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn)))
                               s4 ⋆ R))))) m' := by simpa only [sep_assoc] using hm'
                      rw [sep_swap12_bs (array64 _ s3') (array64 _ s1'),
                        sep_swap12_bs (array64 _ s3') (array64 _ s2')] at h0
                      have h1 : (BiPool.LimbsAt pool st' ⋆
                          (array64 st.scratchPtr s1' ⋆
                           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3' ⋆
                           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + maxn))) s4) ⋆
                          R) m' := by simpa only [sep_assoc] using h0
                      rw [hjoin, ← hscr'Def, ← hExt.2.1] at h1
                      exact bipool_repack_bs (hscr'L.trans hExt.2.2.2.1.symm) h1
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      have hgt : nb < na := by
                        have h1 : (BitVec.ofNat 64 (lnLimbs bVal)).toNat <
                            (BitVec.ofNat 64 (lnLimbs aVal)).toNat := by c0_grind
                        rw [hnaToNat, hnbToNat] at h1; exact h1
                      exact ⟨rfl, by congr 1; rw [hmaxDef]; omega⟩
                  · ftactic =>
                      have hle : na ≤ nb := by
                        have h1 : (BitVec.ofNat 64 (lnLimbs aVal)).toNat ≤
                            (BitVec.ofNat 64 (lnLimbs bVal)).toNat := by c0_grind
                        rw [hnaToNat, hnbToNat] at h1; exact h1
                      exact ⟨rfl, by congr 1; rw [hmaxDef]; omega⟩

theorem ln_land_wp (Γ : Env) (hBw : Γ.Has "ln_bitwise" lnBitwiseSpec) :
    ∀ xs m Q X, lnLandSpec xs m Q X → Func.wp Γ ln_land.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_land, ln_land_body]
  refine wp_call_spec hBw ?_; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, R, hwf, Or.inl rfl, hda, hdb, hna, hnb, hfree, hscr, hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  dsimp only [wp, ↓reduceIte] at hden' ⊢
  exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

theorem ln_lor_wp (Γ : Env) (hBw : Γ.Has "ln_bitwise" lnBitwiseSpec) :
    ∀ xs m Q X, lnLorSpec xs m Q X → Func.wp Γ ln_lor.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_lor, ln_lor_body]
  refine wp_call_spec hBw ?_; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, R, hwf, Or.inr (Or.inl rfl), hda, hdb, hna, hnb, hfree, hscr, hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  dsimp only [wp] at hden' ⊢
  simp only [show (1 : BitVec 64) = 1#64 from rfl,
    show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at hden'
  exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

theorem ln_lxor_wp (Γ : Env) (hBw : Γ.Has "ln_bitwise" lnBitwiseSpec) :
    ∀ xs m Q X, lnLxorSpec xs m Q X → Func.wp Γ ln_lxor.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_lxor, ln_lxor_body]
  refine wp_call_spec hBw ?_; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, R, hwf, Or.inr (Or.inr rfl), hda, hdb, hna, hnb, hfree, hscr, hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  dsimp only [wp] at hden' ⊢
  simp only [show (2 : BitVec 64) = 2#64 from rfl, show (2#64 : BitVec 64) ≠ 0#64 by decide,
    show (2#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hden'
  exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

/-! ## 3. `ln_shift_left_wp` & `ln_shift_right_wp` -/

theorem ln_shift_left_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnShiftLeftSpec xs m Q X → Func.wp Γ ln_shift_left.body xs m Q X := by
  rintro ⟨pool, a, s, ⟨⟩⟩ m Q X ⟨st, aVal, sVal, R, hwf, hda, hds, hlim, hfree, hscr, hm, hQ⟩
  let na := lnLimbs aVal
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  dsimp only [Func.wp, ln_shift_left, ln_shift_left_body]
  sym =>
    fsteps
    · ftactic =>
        have ha0 : aVal = 0 := (lnDenotes_eq_one_iff hda).mp (by assumption)
        have hsh0 : aVal <<< sVal = 0 := by rw [ha0, Nat.shiftLeft_eq, Nat.zero_mul]
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hsh0 ▸ lnDenotes_zero st) hm
    · ftactic =>
        have hs0 : sVal = 0 := (lnDenotes_eq_one_iff hds).mp (by assumption)
        have hsh0 : aVal <<< sVal = aVal := by rw [hs0, Nat.shiftLeft_zero]
        exact hQ a st m hwf (PoolState.Extends.refl st) (by omega)
          (lnDenotes_ne_zero hda) (hsh0.symm ▸ hda) hm
    · ftactic =>
        have haNe0 : aVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hda).mpr h; contradiction
        have hsNe0 : sVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hds).mpr h; contradiction
        have hlim' : sVal / 64 + na + 1 < biMaxLimbs := hlim haNe0 hsNe0
        have hs64 : sVal < 2 ^ 64 := by unfold biMaxLimbs at hlim'; omega
        have hsLim1 : lnLimbs sVal = 1 :=
          limbLenNat_eq_one_of_pos_lt (Nat.pos_of_ne_zero hsNe0) hs64
        have hpoolNeed : lnShiftLeftPoolNeed aVal sVal = sVal / 64 + na + 2 := by
          unfold lnShiftLeftPoolNeed; simp [haNe0, hsNe0]; rfl
        have hscrNeed : lnShiftLeftScratchNeed aVal sVal = 2 * na + sVal / 64 + 1 := by
          unfold lnShiftLeftScratchNeed; simp [haNe0, hsNe0]; rfl
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (sVal : Int), R, hwf, hds, hm, ?_⟩
        dsimp only
        rw [← lnLimbs_eq_biLimbs sVal, hsLim1]
        sym =>
          fsteps
          ftactic =>
            refine wp_call_spec hToU64 ?_; dsimp only [vals, Arg.val]
            refine ⟨st, sVal, R, hwf, hds, hm, ?_⟩
            dsimp only
            have hsat : lnToU64Sat sVal = BitVec.ofNat 64 sVal := by
              unfold lnToU64Sat; simp [hs64]
            rw [hsat]
            refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
            refine ⟨st, (aVal : Int), R, hwf, hda, hm, ?_⟩
            dsimp only
            rw [← lnLimbs_eq_biLimbs aVal]
            let ws := sVal / 64; let bs := sVal % 64
            have hwsBv : BitVec.ofNat 64 sVal >>> (6 : Nat) = BitVec.ofNat 64 ws := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hs64, Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 by decide,
                Nat.mod_eq_of_lt (by omega)]
            have hbsBv : BitVec.ofNat 64 sVal &&& 63#64 = BitVec.ofNat 64 bs := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hs64, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
                Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 6 = 64 by decide,
                Nat.mod_eq_of_lt (show bs < 2 ^ 64 by dsimp only [bs]; omega)]
            have hnaToNat : (BitVec.ofNat 64 (lnLimbs aVal)).toNat = na := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hlim'; omega)]
            have hwsToNat : (BitVec.ofNat 64 ws).toNat = ws := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hlim'; omega)]
            have hbsToNat : (BitVec.ofNat 64 bs).toNat = bs := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs < 2 ^ 64 by dsimp only [bs]; omega)]
            have hwsLift : (BitVec.ofNat 64 sVal >>> ((6 : BitVec 64).toNat % 64)) =
                BitVec.ofNat 64 ws := hwsBv
            have hsEq : 64 * ws + bs = sVal := by omega
            have hmBox := bipool_box24_32 hm
            generalize hRsl0 : (cell64 pool st.limbsPtr ⋆
              cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
              array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) =
              Rsl0 at hmBox
            clear hRsl0
            sym =>
              fsteps
              · ftactic =>
                  exfalso; dsimp only [lift2] at *; rw [hwsLift, hwsToNat] at *
                  unfold biMaxLimbs at hlim'; c0_grind
              · ftactic => exfalso; unfold biMaxLimbs at hlim'; c0_grind
              · ftactic =>
                  exfalso; dsimp only [lift2] at *; rw [hwsLift, hwsToNat] at *
                  unfold biMaxLimbs at hlim'; c0_grind
              · ftactic =>
                  exfalso; dsimp only [lift2] at *; rw [hwsLift, hwsToNat] at *
                  rw [hscrNeed] at hscr; unfold biMaxLimbs at hlim'; c0_grind
              · ftactic =>
                  clear hmBox Rsl0
                  unfold BiPool.At BiPool.LimbsAt at hm
                  obtain ⟨outN, houtDef⟩ : ∃ k, k = ws + na + 1 := ⟨_, rfl⟩
                  obtain ⟨s1, s2, s3, hs1L, hs2L, hs3L, hsp⟩ :
                      ∃ s1 s2 s3, s1.length = na ∧ s2.length = outN ∧
                        na + outN + s3.length = st.scratch.length ∧
                        array64 st.scratchPtr st.scratch =
                          (array64 st.scratchPtr s1 ⋆
                           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                           array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3) :=
                    ⟨st.scratch.take na, (st.scratch.drop na).take outN,
                     st.scratch.drop (na + outN),
                     List.length_take_of_le (by rw [hscrNeed] at hscr; omega),
                     by rw [hscrNeed] at hscr
                        simp only [List.length_take, List.length_drop]; omega,
                     by rw [hscrNeed] at hscr; simp only [List.length_drop]; omega,
                     array64_split3 st.scratchPtr st.scratch na outN
                       (by rw [hscrNeed] at hscr; omega)⟩
                  have hp1 : st.scratchPtr + BitVec.ofNat 64 (lnLimbs aVal) * 8 =
                      st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
                    bv64_ptr_mul8 st.scratchPtr (by unfold biMaxLimbs at hlim'; omega)
                  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
                  refine ⟨st, (aVal : Int), s1,
                    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                    cell64 (pool + 24#64) st.scratchPtr ⋆
                    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R,
                    hwf, hda, by rw [← lnLimbs_eq_biLimbs, hs1L]; exact Nat.le_refl _,
                    by rw [hsp] at hm
                       simpa only [sep_assoc] using bs_unpack1 (S1 := array64 st.scratchPtr s1)
                         (by simpa only [sep_assoc] using hm), ?_⟩
                  intro s1' m1 hs1'L hs1'Val _ hm1
                  clear hm hsp
                  simp only [← lnLimbs_eq_biLimbs, Int.natAbs_natCast] at hs1'Val
                  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val, lift2]
                  rw [hp1, hwsLift,
                    show BitVec.ofNat 64 sVal &&& 63 = BitVec.ofNat 64 bs from hbsBv]
                  refine ⟨s1', s2,
                    BiPool.LimbsAt pool st ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R,
                    by rw [hnaToNat]; omega, by rw [hbsToNat]; omega,
                    Or.inr (by rw [hwsToNat, hnaToNat]; omega),
                    by rw [hwsToNat, hnaToNat]; unfold biMaxLimbs at hlim'; omega,
                    by unfold BiPool.LimbsAt
                       simpa only [sep_assoc] using bs_to_sh2
                         (C1 := cell64 (pool + 8#64) _) (C2 := cell64 (pool + 16#64) _)
                         (C3 := cell64 (pool + 24#64) _) (C4 := cell64 (pool + 32#64) _)
                         (S2 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2)
                         (by simpa only [sep_assoc] using hm1), ?_⟩
                  intro s2' m2 hs2'L htnLe hs2'Val hm2
                  clear hm1
                  rw [hnaToNat, hwsToNat, hbsToNat, hs1'Val, hsEq] at htnLe hs2'Val ⊢
                  have hresLim : lnLimbs (aVal <<< sVal) ≤ outN :=
                    houtDef ▸ lnLimbs_shl_le aVal sVal
                  have htnToNat : (BitVec.ofNat 64 (limbLenNat (aVal <<< sVal))).toNat =
                      limbLenNat (aVal <<< sVal) := by
                    rw [BitVec.toNat_ofNat]
                    exact Nat.mod_eq_of_lt
                      (by unfold lnLimbs at hresLim; unfold biMaxLimbs at hlim'; omega)
                  refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
                  refine ⟨st, s2',
                    array64 st.scratchPtr s1' ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R,
                    hwf, Or.inl rfl, by rw [htnToNat, hs2'L]; exact htnLe,
                    by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat,
                         hs2'Val, ← lnLimbs_eq_biLimbs]; omega,
                    by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat,
                         hs2'Val, ← lnLimbs_eq_biLimbs]
                       rw [hpoolNeed] at hfree; omega,
                    by
                      have h0 : (array64 st.scratchPtr s1' ⋆
                          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                           (BiPool.LimbsAt pool st ⋆
                            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆
                             R)))) m2 := by simpa only [sep_assoc] using hm2
                      rw [sep_swap12_bs (array64 _ s2') (BiPool.LimbsAt pool st),
                        sep_swap12_bs (array64 _ s1') (BiPool.LimbsAt pool st),
                        sep_swap12_bs (array64 _ s1') (array64 _ s2')] at h0
                      simpa only [sep_assoc] using h0, ?_⟩
                  intro res st' m' hwf' hExt hlen' _ hne' hden' hm'
                  clear hm2
                  dsimp only [wp]
                  simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat, hs2'Val,
                    ← lnLimbs_eq_biLimbs] at hlen' hden'
                  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = s1' ++ s2' ++ s3 := ⟨_, rfl⟩
                  have hscr'L : scr'.length = st.scratch.length := by
                    rw [hscr'Def]; simp only [List.length_append, hs1'L, hs2'L, hs1L, hs2L]
                    exact hs3L
                  have hwfOut : PoolState.Wf { st' with scratch := scr' } :=
                    ⟨hwf'.1, hwf'.2.1, by dsimp only; omega⟩
                  have hExtOut : st.Extends { st' with scratch := scr' } :=
                    ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'L, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
                  refine hQ res { st' with scratch := scr' } m' hwfOut hExtOut
                    (by dsimp only; rw [hpoolNeed]; omega) hne' hden' ?_
                  have hjoin := array64_join3 st.scratchPtr s1' s2' s3 na outN
                    (hs1'L.trans hs1L) (hs2'L.trans hs2L)
                  have h0 : (BiPool.LimbsAt pool st' ⋆
                      (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                       (array64 st.scratchPtr s1' ⋆
                        (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R))))
                      m' := by simpa only [sep_assoc] using hm'
                  rw [sep_swap12_bs (array64 _ s2') (array64 _ s1')] at h0
                  have h1 : (BiPool.LimbsAt pool st' ⋆
                      (array64 st.scratchPtr s1' ⋆
                       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3) ⋆ R) m' :=
                    by simpa only [sep_assoc] using h0
                  rw [hjoin, ← hscr'Def, ← hExt.2.1] at h1
                  exact bipool_repack_bs (hscr'L.trans hExt.2.2.2.1.symm) h1

theorem ln_shift_right_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnShiftRightSpec xs m Q X → Func.wp Γ ln_shift_right.body xs m Q X := by
  rintro ⟨pool, a, s, ⟨⟩⟩ m Q X ⟨st, aVal, sVal, R, hwf, hda, hds, hfree, hscr, hm, hQ⟩
  let na := lnLimbs aVal
  have hnaMax : na < biMaxLimbs := lnDenotes_limbs_lt_max hda
  have hsMax : lnLimbs sVal < biMaxLimbs := lnDenotes_limbs_lt_max hds
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  dsimp only [Func.wp, ln_shift_right, ln_shift_right_body]
  sym =>
    fsteps
    · ftactic =>
        have ha0 : aVal = 0 := (lnDenotes_eq_one_iff hda).mp (by assumption)
        have hsh0 : aVal >>> sVal = 0 := by rw [ha0, Nat.shiftRight_eq_div_pow, Nat.zero_div]
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hsh0 ▸ lnDenotes_zero st) hm
    · ftactic =>
        have hs0 : sVal = 0 := (lnDenotes_eq_one_iff hds).mp (by assumption)
        have hsh0 : aVal >>> sVal = aVal := by rw [hs0, Nat.shiftRight_zero]
        exact hQ a st m hwf (PoolState.Extends.refl st) (by omega)
          (lnDenotes_ne_zero hda) (hsh0.symm ▸ hda) hm
    · ftactic =>
        have haNe0 : aVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hda).mpr h; contradiction
        have hsNe0 : sVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hds).mpr h; contradiction
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (sVal : Int), R, hwf, hds, hm, ?_⟩
        dsimp only
        rw [← lnLimbs_eq_biLimbs sVal]
        have hsLimToNat : (BitVec.ofNat 64 (lnLimbs sVal)).toNat = lnLimbs sVal := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hsMax; omega)]
        sym =>
          fsteps
          · ftactic =>
              have hsGe2 : 2 ≤ lnLimbs sVal := by
                have : 1 < (BitVec.ofNat 64 (lnLimbs sVal)).toNat := by c0_grind
                omega
              have hsGe64 : 2 ^ 64 ≤ sVal := by
                by_cases hlt : sVal < 2 ^ 64
                · exfalso; have := lnLimbs_le_one_iff.mpr hlt; omega
                · omega
              have hsh0 : aVal >>> sVal = 0 :=
                nat_shr_eq_zero_of_ge (by unfold biMaxLimbs at hnaMax; omega)
              exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
                (hsh0 ▸ lnDenotes_zero st) hm
          · ftactic =>
              have hsLe1 : lnLimbs sVal ≤ 1 := by
                have : (BitVec.ofNat 64 (lnLimbs sVal)).toNat ≤ 1 := by c0_grind
                omega
              have hs64 : sVal < 2 ^ 64 := lnLimbs_le_one_iff.mp hsLe1
              refine wp_call_spec hToU64 ?_; dsimp only [vals, Arg.val]
              refine ⟨st, sVal, R, hwf, hds, hm, ?_⟩
              dsimp only
              have hsat : lnToU64Sat sVal = BitVec.ofNat 64 sVal := by
                unfold lnToU64Sat; simp [hs64]
              rw [hsat]
              refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
              refine ⟨st, (aVal : Int), R, hwf, hda, hm, ?_⟩
              dsimp only
              rw [← lnLimbs_eq_biLimbs aVal]
              let ws := sVal / 64; let bs := sVal % 64
              have hwsBv : BitVec.ofNat 64 sVal >>> (6 : Nat) = BitVec.ofNat 64 ws := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hs64, Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 by decide,
                  Nat.mod_eq_of_lt (by omega)]
              have hbsBv : BitVec.ofNat 64 sVal &&& 63#64 = BitVec.ofNat 64 bs := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hs64, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
                  Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 6 = 64 by decide,
                  Nat.mod_eq_of_lt (show bs < 2 ^ 64 by dsimp only [bs]; omega)]
              have hnaToNat : (BitVec.ofNat 64 (lnLimbs aVal)).toNat = na := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnaMax; omega)]
              have hwsToNat : (BitVec.ofNat 64 ws).toNat = ws := by
                rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show ws < 2 ^ 64 by dsimp only [ws]; omega)]
              have hbsToNat : (BitVec.ofNat 64 bs).toNat = bs := by
                rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show bs < 2 ^ 64 by dsimp only [bs]; omega)]
              have hwsLift : (BitVec.ofNat 64 sVal >>> ((6 : BitVec 64).toNat % 64)) =
                  BitVec.ofNat 64 ws := hwsBv
              sym =>
                fsteps
                · ftactic =>
                    have hge : na ≤ ws := by
                      dsimp only [lift2] at *; rw [hwsLift, hwsToNat] at *
                      c0_grind
                    have hsh0 : aVal >>> sVal = 0 := nat_shr_eq_zero_of_ge (by omega)
                    exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
                      (hsh0.symm ▸ lnDenotes_zero st) hm
                · ftactic =>
                    have hlt : ws < na := by
                      dsimp only [lift2] at *; rw [hwsLift, hwsToNat] at *
                      c0_grind
                    have hpoolNeed : lnShiftRightPoolNeed aVal sVal = na - ws + 1 := by
                      unfold lnShiftRightPoolNeed
                      simp only [show ¬ (aVal = 0 ∨ sVal = 0 ∨ lnLimbs aVal ≤ sVal / 64) by omega,
                        ↓reduceIte]; rfl
                    have hscrNeed : lnShiftRightScratchNeed aVal sVal = 2 * na - ws := by
                      unfold lnShiftRightScratchNeed
                      simp only [show ¬ (aVal = 0 ∨ sVal = 0 ∨ lnLimbs aVal ≤ sVal / 64) by omega,
                        ↓reduceIte]; rfl
                    obtain ⟨outN, houtDef⟩ : ∃ k, k = na - ws := ⟨_, rfl⟩
                    have hmBox := bipool_box24_32 hm
                    generalize hRsr0 : (cell64 pool st.limbsPtr ⋆
                      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                      array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) =
                      Rsr0 at hmBox
                    clear hRsr0
                    sym =>
                      fsteps
                      · ftactic =>
                          exfalso; dsimp only [lift2] at *; rw [hwsLift, hwsToNat] at *
                          rw [hscrNeed] at hscr; unfold biMaxLimbs at hnaMax; c0_grind
                      · ftactic =>
                          clear hmBox Rsr0
                          unfold BiPool.At BiPool.LimbsAt at hm
                          obtain ⟨s1, s2, s3, hs1L, hs2L, hs3L, hsp⟩ :
                              ∃ s1 s2 s3, s1.length = na ∧ s2.length = outN ∧
                                na + outN + s3.length = st.scratch.length ∧
                                array64 st.scratchPtr st.scratch =
                                  (array64 st.scratchPtr s1 ⋆
                                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                                   array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN)))
                                     s3) :=
                            ⟨st.scratch.take na, (st.scratch.drop na).take outN,
                             st.scratch.drop (na + outN),
                             List.length_take_of_le (by rw [hscrNeed] at hscr; omega),
                             by rw [hscrNeed] at hscr
                                simp only [List.length_take, List.length_drop]; omega,
                             by rw [hscrNeed] at hscr; simp only [List.length_drop]; omega,
                             array64_split3 st.scratchPtr st.scratch na outN
                               (by rw [hscrNeed] at hscr; omega)⟩
                          have hp1 : st.scratchPtr + BitVec.ofNat 64 (lnLimbs aVal) * 8 =
                              st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
                            bv64_ptr_mul8 st.scratchPtr (by unfold biMaxLimbs at hnaMax; omega)
                          refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
                          refine ⟨st, (aVal : Int), s1,
                            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                            cell64 (pool + 24#64) st.scratchPtr ⋆
                            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R,
                            hwf, hda, by rw [← lnLimbs_eq_biLimbs, hs1L]; exact Nat.le_refl _,
                            by rw [hsp] at hm
                               simpa only [sep_assoc] using bs_unpack1
                                 (S1 := array64 st.scratchPtr s1)
                                 (by simpa only [sep_assoc] using hm), ?_⟩
                          intro s1' m1 hs1'L hs1'Val _ hm1
                          clear hm hsp
                          simp only [← lnLimbs_eq_biLimbs, Int.natAbs_natCast] at hs1'Val
                          refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val, lift2]
                          rw [hp1, hwsLift,
                            show BitVec.ofNat 64 sVal &&& 63 = BitVec.ofNat 64 bs from hbsBv]
                          refine ⟨s1', s2,
                            BiPool.LimbsAt pool st ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R,
                            by rw [hnaToNat]; omega, by rw [hbsToNat]; omega,
                            Or.inr (by rw [hnaToNat, hwsToNat]; omega),
                            by unfold BiPool.LimbsAt
                               simpa only [sep_assoc] using bs_to_sh2
                                 (C1 := cell64 (pool + 8#64) _) (C2 := cell64 (pool + 16#64) _)
                                 (C3 := cell64 (pool + 24#64) _) (C4 := cell64 (pool + 32#64) _)
                                 (S2 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2)
                                 (by simpa only [sep_assoc] using hm1), ?_⟩
                          intro s2' m2 hs2'L htnLe hs2'Val hm2
                          clear hm1
                          have hshiftEq : 64 * ws + bs = sVal := by omega
                          rw [hnaToNat, hwsToNat, hbsToNat, hs1'Val, hshiftEq] at htnLe hs2'Val ⊢
                          have hresLim : lnLimbs (aVal >>> sVal) ≤ outN :=
                            houtDef ▸ lnLimbs_shr_le aVal sVal
                          have htnToNat : (BitVec.ofNat 64 (limbLenNat (aVal >>> sVal))).toNat =
                              limbLenNat (aVal >>> sVal) := by
                            rw [BitVec.toNat_ofNat]
                            exact Nat.mod_eq_of_lt
                              (by unfold lnLimbs at hresLim; unfold biMaxLimbs at hnaMax; omega)
                          refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
                          refine ⟨st, s2',
                            array64 st.scratchPtr s1' ⋆
                            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆ R,
                            hwf, Or.inl rfl, by rw [htnToNat, hs2'L]; exact htnLe,
                            by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                                 htnToNat, hs2'Val, ← lnLimbs_eq_biLimbs]; omega,
                            by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                                 htnToNat, hs2'Val, ← lnLimbs_eq_biLimbs]
                               rw [hpoolNeed] at hfree; omega,
                            by
                              have h0 : (array64 st.scratchPtr s1' ⋆
                                  (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                                   (BiPool.LimbsAt pool st ⋆
                                    (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN)))
                                      s3 ⋆ R)))) m2 := by simpa only [sep_assoc] using hm2
                              rw [sep_swap12_bs (array64 _ s2') (BiPool.LimbsAt pool st),
                                sep_swap12_bs (array64 _ s1') (BiPool.LimbsAt pool st),
                                sep_swap12_bs (array64 _ s1') (array64 _ s2')] at h0
                              simpa only [sep_assoc] using h0, ?_⟩
                          intro res st' m' hwf' hExt hlen' _ hne' hden' hm'
                          clear hm2
                          dsimp only [wp]
                          simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, htnToNat,
                            hs2'Val, ← lnLimbs_eq_biLimbs] at hlen' hden'
                          obtain ⟨scr', hscr'Def⟩ : ∃ l, l = s1' ++ s2' ++ s3 := ⟨_, rfl⟩
                          have hscr'L : scr'.length = st.scratch.length := by
                            rw [hscr'Def]
                            simp only [List.length_append, hs1'L, hs2'L, hs1L, hs2L]; exact hs3L
                          have hwfOut : PoolState.Wf { st' with scratch := scr' } :=
                            ⟨hwf'.1, hwf'.2.1, by dsimp only; omega⟩
                          have hExtOut : st.Extends { st' with scratch := scr' } :=
                            ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'L, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
                          refine hQ res { st' with scratch := scr' } m' hwfOut hExtOut
                            (by dsimp only; rw [hpoolNeed]; omega) hne' hden' ?_
                          have hjoin := array64_join3 st.scratchPtr s1' s2' s3 na outN
                            (hs1'L.trans hs1L) (hs2'L.trans hs2L)
                          have h0 : (BiPool.LimbsAt pool st' ⋆
                              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                               (array64 st.scratchPtr s1' ⋆
                                (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3 ⋆
                                 R)))) m' := by simpa only [sep_assoc] using hm'
                          rw [sep_swap12_bs (array64 _ s2') (array64 _ s1')] at h0
                          have h1 : (BiPool.LimbsAt pool st' ⋆
                              (array64 st.scratchPtr s1' ⋆
                               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
                               array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + outN))) s3) ⋆
                              R) m' := by simpa only [sep_assoc] using h0
                          rw [hjoin, ← hscr'Def, ← hExt.2.1] at h1
                          exact bipool_repack_bs (hscr'L.trans hExt.2.2.2.1.symm) h1

end

end LeanQbe.T.Std.BigNum.LeanNat.Proofs
