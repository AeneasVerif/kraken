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
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind

/-!
# WP Soundness Proofs for `LeanNat` Arithmetic & Limb Interop (`LeanNat/Proofs/ArithProofs.lean`)

Shared `LeanNat.Denotes` lemmas and `Γ`-parametric FrameCalc WP soundness (`framecalc.check true`,
`<= std3`) for `14` core `LeanNat` operations:
`ln_from_u64`, `ln_to_u64_sat`, `ln_beq`, `ln_ble`, `ln_add`, `ln_sub`, `ln_mul`, `ln_div`,
`ln_mod`, `ln_gcd`, `ln_pow_u64`, `ln_pow`, `ln_from_le_limbs`, `ln_to_le_limbs`.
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
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## 1. Shared `LeanNat.Denotes` & Limb Helpers -/

public section

theorem lnLimbs_eq_biLimbs (n : Nat) : lnLimbs n = biLimbs (n : Int) := by
  unfold lnLimbs biLimbs; rfl

private theorem lnDenotes_zero (st : PoolState) : LeanNat.Denotes st 1#64 0 :=
  Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩

theorem lnDenotes_one (st : PoolState) : LeanNat.Denotes st 3#64 1 :=
  Or.inl ⟨isInlineInt_one, encodeInline_one.symm⟩

private theorem lnDenotes_inline_iff {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : (h &&& 1#64) ≠ 0#64 ↔ n < 2 ^ 62 := by
  rw [BigInt.Denotes.inline_iff hd]
  unfold isInlineInt
  omega

private theorem lnDenotes_inline_shr1 {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) (hodd : (h &&& 1#64) ≠ 0#64) :
    n < 2 ^ 62 ∧ h >>> (1 : Nat) = BitVec.ofNat 64 n ∧ (h >>> (1 : Nat)).toNat = n := by
  have hn : n < 2 ^ 62 := (lnDenotes_inline_iff hd).mp hodd
  have hi : isInlineInt (n : Int) := by unfold isInlineInt; omega
  rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
  · have htn := encodeInline_toNat hi
    simp only [show (0 : Int) ≤ (n : Int) by omega, ↓reduceIte, Int.natAbs_natCast] at htn
    have hshNat : (encodeInline (n : Int) >>> (1 : Nat)).toNat = n := by
      rw [BitVec.toNat_ushiftRight, htn, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      omega
    have hshBv : encodeInline (n : Int) >>> (1 : Nat) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [hshNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hn, hshBv, hshNat⟩
  · exact absurd hi hni

private theorem lnDenotes_eq_one_iff {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h = 1#64 ↔ n = 0 := by
  rw [BigInt.Denotes.eq_one_iff hd]
  omega

private theorem lnDenotes_eq_three_iff {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h = 3#64 ↔ n = 1 := by
  rw [BigInt.Denotes.eq_three_iff hd]
  omega

theorem lnDenotes_ne_zero {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h ≠ 0#64 :=
  BigInt.Denotes.ne_zero hd

theorem lnDenotes_limbs_lt_max {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : lnLimbs n < biMaxLimbs := by
  rw [lnLimbs_eq_biLimbs]
  exact BigInt.Denotes.biLimbs_lt_max hd

private theorem lnDenotes_promoted {st : PoolState} {h : BitVec 64} {n : Nat}
    (hwf : st.Wf) (hd : LeanNat.Denotes st h n) (hev : (h &&& 1#64) = 0#64) :
    let idx := (h >>> (1 : Nat)).toNat - 1
    let nl := lnLimbs n
    ∃ (hbound : idx < st.limbs.length) (htopBound : idx + nl < st.limbs.length),
      2 ^ 62 ≤ n ∧
      idx = h.toNat / 2 - 1 ∧
      idx + 1 + nl ≤ st.len ∧
      1 ≤ nl ∧ nl < biMaxLimbs ∧
      ((h >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
      st.limbs[idx]'hbound = BitVec.ofNat 64 (2 * nl) ∧
      (BitVec.ofNat 64 (2 * nl) >>> (1 : Nat)) = BitVec.ofNat 64 nl ∧
      limbsVal ((st.limbs.drop (idx + 1)).take nl) = n ∧
      st.limbs[idx + nl]'htopBound ≠ 0#64 := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  have hni : ¬ isInlineInt (n : Int) := fun hi => by
    have := BigInt.Denotes.and1_eq_one_of_inline hd hi
    rw [hev] at this; exact absurd this (by decide)
  have hge62 : 2 ^ 62 ≤ n := by unfold isInlineInt at hni; omega
  rcases hd with ⟨hi, _⟩ | ⟨_, _, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
  · exact absurd hi hni
  · let idx := (h >>> (1 : Nat)).toNat - 1
    let nl := lnLimbs n
    have hnlEq : nl = biLimbs (n : Int) := lnLimbs_eq_biLimbs n
    have hnotNeg : ¬ ((n : Int) < 0) := by omega
    simp only [hnotNeg, ↓reduceIte, Nat.add_zero, ← hnlEq] at hhdr hlen hn1 hnm hval htop
    have hidxEq : idx = h.toNat / 2 - 1 := by
      simp only [idx, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have ⟨hidxBv, _⟩ := bv64_idx_of_handle (idx := idx) (by omega) hbv
    have hbound : idx < st.limbs.length := by omega
    have htopBound : idx + nl < st.limbs.length := by omega
    have hget : st.limbs[idx]'hbound = BitVec.ofNat 64 (2 * nl) := by
      rw [← C0Grind.list_getD_eq_getElem hbound (d := 0#64)]
      exact hhdr
    have htopNe : st.limbs[idx + nl]'htopBound ≠ 0#64 := by
      rw [← C0Grind.list_getD_eq_getElem htopBound (d := 0#64)]
      exact htop
    have hdecN : (BitVec.ofNat 64 (2 * nl) >>> (1 : Nat)) = BitVec.ofNat 64 nl := by
      simpa using (bv64_hdr_decode (n := nl) (neg := 0) hnm (Or.inl rfl)).2
    have hvalN : limbsVal ((st.limbs.drop (idx + 1)).take nl) = n := by
      simpa only [idx, Int.natAbs_natCast] using hval
    exact ⟨hbound, htopBound, hge62, hidxEq, hlen, hn1, hnm, hidxBv, hget, hdecN, hvalN, htopNe⟩

theorem lnLimbs_pos_of_ne_zero {n : Nat} (hn : n ≠ 0) : 0 < lnLimbs n := by
  unfold lnLimbs limbLenNat
  simp only [hn, ↓reduceIte]; omega

private theorem lnLimbs_le_of_le {a b : Nat} (h : a ≤ b) : lnLimbs a ≤ lnLimbs b :=
  limbLenNat_mono h

theorem lnLimbs_le_one_iff {n : Nat} : lnLimbs n ≤ 1 ↔ n < 2 ^ 64 := by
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

private theorem lnLimbs_pow_exp_lt {aVal bVal : Nat} (ha : 2 ≤ aVal) (hb : 0 < bVal)
    (hlim : lnLimbs (aVal ^ bVal) ≤ lnPowLimbLimit) :
    bVal < 2 ^ 64 ∧ lnLimbs bVal = 1 := by
  have h1 : 2 ^ bVal ≤ aVal ^ bVal := Nat.pow_le_pow_left ha bVal
  have h2 : aVal ^ bVal < 2 ^ (64 * lnLimbs (aVal ^ bVal)) := limbLenNat_lt_pow
  have h3 : 2 ^ (64 * lnLimbs (aVal ^ bVal)) ≤ 2 ^ (64 * lnPowLimbLimit) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 hlim)
  have h4 : 2 ^ bVal < 2 ^ (64 * lnPowLimbLimit) :=
    Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  have h5 : bVal < 64 * lnPowLimbLimit := (Nat.pow_lt_pow_iff_right (by decide)).mp h4
  have hlt64 : bVal < 2 ^ 64 := by unfold lnPowLimbLimit at h5; omega
  exact ⟨hlt64, limbLenNat_eq_one_of_pos_lt hb hlt64⟩

private theorem ln_pow_log2_step {e : Nat} (hge : 2 ≤ e) : (e / 2).log2 + 1 = e.log2 := by
  have hne2 : e / 2 ≠ 0 := by omega
  have hne : e ≠ 0 := by omega
  have hlo : 2 ^ (e / 2).log2 ≤ e / 2 := (Nat.le_log2 hne2).mp (Nat.le_refl _)
  have hhi : e / 2 < 2 ^ ((e / 2).log2 + 1) := (Nat.log2_lt hne2).mp (Nat.lt_succ_self _)
  have hpow1 : 2 ^ ((e / 2).log2 + 1) = 2 * 2 ^ (e / 2).log2 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ ((e / 2).log2 + 1 + 1) = 2 * 2 ^ ((e / 2).log2 + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  exact ((Nat.log2_eq_iff hne).mpr ⟨by omega, by omega⟩).symm

private theorem ln_array64_split5 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 : Nat)
    (hk : k1 + k2 + k3 + k4 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         (xs.drop (k1 + k2 + k3 + k4))) := by
  rw [array64_split4 a xs k1 k2 k3 (by omega)]
  have hk4 : k4 ≤ (xs.drop (k1 + k2 + k3)).length := by simp only [List.length_drop]; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)))
    (xs.drop (k1 + k2 + k3)) k4 hk4,
    ptr_add_nat_bn, List.drop_drop,
    show 8 * (k1 + k2 + k3) + 8 * k4 = 8 * (k1 + k2 + k3 + k4) by omega]
  simp only [← sep_assoc]

private theorem ln_array64_join5 (a : BitVec 64) (s1 s2 s3 s4 s5 : List (BitVec 64))
    (k1 k2 k3 k4 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) (h4 : s4.length = k4) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5) := by
  have h1234 := array64_join4 a s1 s2 s3 s4 k1 k2 k3 h1 h2 h3
  have hlen : (s1 ++ s2 ++ s3 ++ s4).length = k1 + k2 + k3 + k4 := by
    simp only [List.length_append, h1, h2, h3, h4]
  rw [array64_append, hlen, ← h1234]

private theorem ln_scratch_split5_exists (a : BitVec 64) (xs : List (BitVec 64)) (na nb : Nat)
    (h : 2 * na + 2 * nb ≤ xs.length) :
    ∃ s1 s2 s3 s4 s5,
      s1.length = na ∧ s2.length = nb ∧ s3.length = na ∧ s4.length = nb ∧
      na + nb + na + nb + s5.length = xs.length ∧
      array64 a xs =
        (array64 a s1 ⋆
         array64 (a + BitVec.ofNat 64 (8 * na)) s2 ⋆
         array64 (a + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
         array64 (a + BitVec.ofNat 64 (8 * (na + nb + na))) s4 ⋆
         array64 (a + BitVec.ofNat 64 (8 * (na + nb + na + nb))) s5) :=
  ⟨xs.take na, (xs.drop na).take nb, (xs.drop (na + nb)).take na,
   (xs.drop (na + nb + na)).take nb, xs.drop (na + nb + na + nb),
   List.length_take_of_le (by omega),
   by simp only [List.length_take, List.length_drop]; omega,
   by simp only [List.length_take, List.length_drop]; omega,
   by simp only [List.length_take, List.length_drop]; omega,
   by simp only [List.length_drop]; omega,
   ln_array64_split5 a xs na nb na nb (by omega)⟩

private theorem sep_swap12_ar (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem ar_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rwa [sep_assoc] at h

private theorem ar_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by rwa [← sep_assoc] at h

private theorem ar_box0L {C0 C1 C2 C3 C4 Limbs Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Scr) ⋆ R) m) :
    (C0 ⋆ Limbs ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Scr ⋆ R)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (Scr ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_ar C4 Limbs, sep_swap12_ar C3 Limbs, sep_swap12_ar C2 Limbs,
    sep_swap12_ar C1 Limbs] at h0
  simpa only [sep_assoc] using h0

private theorem ar_box34 {C0 C1 C2 C3 C4 Limbs Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Scr) ⋆ R) m) :
    (C3 ⋆ C4 ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ Limbs ⋆ Scr ⋆ R)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (Scr ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_ar C2 C3, sep_swap12_ar C1 C3, sep_swap12_ar C0 C3,
    sep_swap12_ar C2 C4, sep_swap12_ar C1 C4, sep_swap12_ar C0 C4] at h0
  simpa only [sep_assoc] using h0

private theorem ar_mod_unpack1 {C0 C1 C2 C3 C4 Limbs S1 S2 S3 S4 S5 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5)) ⋆ R) m) :
    (C0 ⋆ Limbs ⋆ S1 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ R)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (S1 ⋆ (S2 ⋆ (S3 ⋆ (S4 ⋆ (S5 ⋆ R))))))))))) m :=
    by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar C4 Limbs, sep_swap12_ar C3 Limbs, sep_swap12_ar C2 Limbs,
    sep_swap12_ar C1 Limbs, sep_swap12_ar C4 S1, sep_swap12_ar C3 S1,
    sep_swap12_ar C2 S1, sep_swap12_ar C1 S1] at h0
  simpa only [sep_assoc] using h0

private theorem ar_mod_unpack2 {C0 Limbs S1 C1 C2 C3 C4 S2 S3 S4 S5 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ S1 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ R)) m) :
    (C0 ⋆ Limbs ⋆ S2 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ S1 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ R)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (S1 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (S2 ⋆ (S3 ⋆ (S4 ⋆ (S5 ⋆ R))))))))))) m :=
    by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar C4 S2, sep_swap12_ar C3 S2, sep_swap12_ar C2 S2, sep_swap12_ar C1 S2,
    sep_swap12_ar S1 S2, sep_swap12_ar S1 C1, sep_swap12_ar S1 C2, sep_swap12_ar S1 C3,
    sep_swap12_ar S1 C4] at h0
  simpa only [sep_assoc] using h0

private theorem ar_mod_to_div4 {C0 Limbs S2 C1 C2 C3 C4 S1 S3 S4 S5 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ S2 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ S1 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ R)) m) :
    (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ S5 ⋆ R)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (S2 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (S1 ⋆ (S3 ⋆ (S4 ⋆ (S5 ⋆ R))))))))))) m :=
    by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar C4 S1, sep_swap12_ar C3 S1, sep_swap12_ar C2 S1, sep_swap12_ar C1 S1,
    sep_swap12_ar S2 S1, sep_swap12_ar Limbs S1, sep_swap12_ar C0 S1,
    sep_swap12_ar Limbs S2, sep_swap12_ar C0 S2,
    sep_swap12_ar C4 S3, sep_swap12_ar C3 S3, sep_swap12_ar C2 S3, sep_swap12_ar C1 S3,
    sep_swap12_ar Limbs S3, sep_swap12_ar C0 S3,
    sep_swap12_ar C4 S4, sep_swap12_ar C3 S4, sep_swap12_ar C2 S4, sep_swap12_ar C1 S4,
    sep_swap12_ar Limbs S4, sep_swap12_ar C0 S4,
    sep_swap12_ar Limbs C1, sep_swap12_ar Limbs C2, sep_swap12_ar Limbs C3,
    sep_swap12_ar Limbs C4] at h0
  simpa only [sep_assoc] using h0

private theorem ar_mod_to_pack4 {S1 S2 S3 S4 PL S5 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ (PL ⋆ S5 ⋆ R)) m) :
    (PL ⋆ S4 ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S5 ⋆ R)) m := by
  have h0 : (S1 ⋆ (S2 ⋆ (S3 ⋆ (S4 ⋆ (PL ⋆ (S5 ⋆ R)))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar S4 PL, sep_swap12_ar S3 PL, sep_swap12_ar S2 PL, sep_swap12_ar S1 PL,
    sep_swap12_ar S3 S4, sep_swap12_ar S2 S4, sep_swap12_ar S1 S4] at h0
  simpa only [sep_assoc] using h0

private theorem ar_mod_from_pack4 {PL S4 S1 S2 S3 S5 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PL ⋆ S4 ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S5 ⋆ R)) m) :
    ((PL ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5)) ⋆ R) m := by
  have h0 : (PL ⋆ (S4 ⋆ (S1 ⋆ (S2 ⋆ (S3 ⋆ (S5 ⋆ R)))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar S4 S1, sep_swap12_ar S4 S2, sep_swap12_ar S4 S3] at h0
  simpa only [sep_assoc] using h0

private theorem ar_from_le_in {PL Scr Src R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((PL ⋆ Scr) ⋆ Src ⋆ R) m) :
    (PL ⋆ Src ⋆ (Scr ⋆ R)) m := by
  have h0 : (PL ⋆ (Scr ⋆ (Src ⋆ R))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar Scr Src] at h0
  simpa only [sep_assoc] using h0

private theorem ar_from_le_out {PL Src Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PL ⋆ Src ⋆ (Scr ⋆ R)) m) :
    ((PL ⋆ Scr) ⋆ Src ⋆ R) m := by
  have h0 : (PL ⋆ (Src ⋆ (Scr ⋆ R))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12_ar Src Scr] at h0
  simpa only [sep_assoc] using h0

private theorem ar_to_le_in {C0 C1 C2 C3 C4 Limbs Scr Dst R : Mem 64 → Prop} {m : Mem 64}
    (hm : (((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Scr) ⋆ Dst ⋆ R) m) :
    (C0 ⋆ Limbs ⋆ Dst ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Scr ⋆ R)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (Scr ⋆ (Dst ⋆ R)))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_ar C4 Limbs, sep_swap12_ar C3 Limbs, sep_swap12_ar C2 Limbs,
    sep_swap12_ar C1 Limbs, sep_swap12_ar Scr Dst, sep_swap12_ar C4 Dst,
    sep_swap12_ar C3 Dst, sep_swap12_ar C2 Dst, sep_swap12_ar C1 Dst] at h0
  simpa only [sep_assoc] using h0

private theorem ar_to_le_out {C0 Limbs Dst C1 C2 C3 C4 Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ Dst ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Scr ⋆ R)) m) :
    (((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Scr) ⋆ Dst ⋆ R) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (Dst ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Scr ⋆ R)))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_ar Dst C1, sep_swap12_ar Dst C2, sep_swap12_ar Dst C3, sep_swap12_ar Dst C4,
    sep_swap12_ar Dst Scr, sep_swap12_ar Limbs C1, sep_swap12_ar Limbs C2,
    sep_swap12_ar Limbs C3, sep_swap12_ar Limbs C4] at h0
  simpa only [sep_assoc] using h0

/-! ## 2. `ln_from_u64_wp`, `ln_to_u64_sat_wp`, `ln_beq_wp`, `ln_ble_wp` -/

theorem ln_from_u64_wp (Γ : Env) (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec) :
    ∀ xs m Q X, lnFromU64Spec xs m Q X → Func.wp Γ ln_from_u64.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  dsimp only [Func.wp, ln_from_u64, ln_from_u64_body]
  unfold BiPool.At at hm
  refine wp_call_spec hMag1 ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl, hfree,
    ar_assoc_r hm, ?_⟩
  dsimp only
  intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
  dsimp only [wp]
  refine hQ res st' m' hwf' hExt hlen' hne' hden' ?_
  unfold BiPool.At; rw [hExt.2.1, hscr']; exact ar_assoc_l hm'

theorem ln_to_u64_sat_wp (Γ : Env) :
    ∀ xs m Q X, lnToU64SatSpec xs m Q X → Func.wp Γ ln_to_u64_sat.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, n, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, ln_to_u64_sat, ln_to_u64_sat_body]
  sym =>
    fsteps
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        obtain ⟨hn62, hshr, _⟩ := lnDenotes_inline_shr1 hden hodd
        have hsat : lnToU64Sat n = BitVec.ofNat 64 n := by
          unfold lnToU64Sat; simp [show n < 2 ^ 64 by omega]
        change Q (a >>> (1 : Nat), ()) m
        rw [hshr, ← hsat]
        exact hQ
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by c0_grind
        obtain ⟨hbound, htopBound, hge62, hidxEq, hlen, hn1, hnm, hidxBv, hget, hdecN, hval, _⟩ :=
          lnDenotes_promoted hwf hden hev
        have hwf2 := hwf.2.1
        have hidxPos : 0 < a.toNat / 2 := by
          have : (a >>> (1 : Nat)).toNat = a.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have hne0 : a ≠ 0#64 := lnDenotes_ne_zero hden
          have ha2 : 0 < a.toNat := bv64_toNat_pos_of_ne hne0
          have haEven : a.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat hev
            rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
            exact this
          omega
        have hbound' : a.toNat / 2 - 1 < st.limbs.length := hidxEq ▸ hbound
        have htopBound' : a.toNat / 2 < st.limbs.length := by omega
        have hget' : st.limbs[a.toNat / 2 - 1]'hbound' = BitVec.ofNat 64 (2 * lnLimbs n) := by
          simpa only [hidxEq] using hget
        have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          unfold BiPool.At BiPool.LimbsAt at hm
          exact ar_box0L hm
        clear hm
        generalize hRu64 : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Ru64 at hm0
        clear hRu64
        sym =>
          fsteps
          · ftactic =>
              have hnl1Bv : (st.limbs[a.toNat / 2 - 1]'hbound' >>> (1 : Nat)) = 1#64 := by
                c0_grind
              have hnl1 : lnLimbs n = 1 := by
                rw [hget', hdecN] at hnl1Bv
                have := congrArg BitVec.toNat hnl1Bv
                rw [BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)] at this
                exact this
              have hn64 : n < 2 ^ 64 := lnLimbs_le_one_iff.mp (by omega)
              have hdropIdx : (a >>> (1 : Nat)).toNat - 1 + 1 = a.toNat / 2 := by omega
              have hslice1 : (st.limbs.drop (a.toNat / 2)).take 1 =
                  [st.limbs[a.toNat / 2]'htopBound'] := by
                rw [List.drop_eq_getElem_cons htopBound']; rfl
              have hlimbVal : (st.limbs[a.toNat / 2]'htopBound').toNat = n := by
                rw [hdropIdx, hnl1, hslice1, limbsVal_singleton] at hval
                exact hval
              have hlimbEq : st.limbs[a.toNat / 2]'htopBound' = BitVec.ofNat 64 n := by
                apply BitVec.eq_of_toNat_eq
                rw [hlimbVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
              have hsat : lnToU64Sat n = BitVec.ofNat 64 n := by
                unfold lnToU64Sat; simp [hn64]
              rw [hlimbEq, ← hsat]
              exact hQ
          · ftactic =>
              have hnlNe1 : (st.limbs[a.toNat / 2 - 1]'hbound' >>> (1 : Nat)) ≠ 1#64 := by
                c0_grind
              have hnlGe2 : 2 ≤ lnLimbs n := by
                by_cases h1 : lnLimbs n = 1
                · exfalso
                  apply hnlNe1
                  rw [hget', hdecN, h1]
                · omega
              have hge64 : ¬ n < 2 ^ 64 := fun hlt => by
                have := lnLimbs_le_one_iff.mpr hlt; omega
              have hsat : lnToU64Sat n = 0xFFFFFFFFFFFFFFFF#64 := by
                unfold lnToU64Sat; simp [hge64]
              change Q (0xFFFFFFFFFFFFFFFF#64, ()) m
              rw [← hsat]
              exact hQ

theorem ln_beq_wp (Γ : Env) (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, lnBeqSpec xs m Q X → Func.wp Γ ln_beq.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, ln_beq, ln_beq_body]
  refine wp_join_group (fun r m' => Q r m') (fun _ _ _ h => h) fun J hJ => ?_
  refine wp_call_spec hCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb, hm, ?_⟩
  dsimp only
  sym =>
    fsteps
    · ftactic =>
        have hcmp0 : cmpInt64 (aVal : Int) (bVal : Int) = 0#64 := by assumption
        have heq : aVal = bVal := by
          unfold cmpInt64 at hcmp0
          by_cases h1 : (aVal : Int) < (bVal : Int)
          · simp only [h1, ↓reduceIte] at hcmp0; exact absurd hcmp0 (by decide)
          · by_cases h2 : (bVal : Int) < (aVal : Int)
            · simp only [h1, h2, ↓reduceIte] at hcmp0; exact absurd hcmp0 (by decide)
            · omega
        simpa [heq] using hQ
    · ftactic =>
        have hcmpNe : cmpInt64 (aVal : Int) (bVal : Int) ≠ 0#64 := by assumption
        have hne : aVal ≠ bVal := fun h => hcmpNe (by subst h; exact cmpInt64_self _)
        simpa [hne] using hQ

theorem ln_ble_wp (Γ : Env) (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, lnBleSpec xs m Q X → Func.wp Γ ln_ble.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, ln_ble, ln_ble_body]
  refine wp_join_group (fun r m' => Q r m') (fun _ _ _ h => h) fun J hJ => ?_
  refine wp_call_spec hCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb, hm, ?_⟩
  dsimp only
  by_cases hlt : aVal < bVal
  · have hcmp : cmpInt64 (aVal : Int) (bVal : Int) = -1#64 := by
      unfold cmpInt64; simp [show (aVal : Int) < (bVal : Int) by omega]
    rw [hcmp]
    sym =>
      fsteps
      ftactic => simpa [show aVal ≤ bVal by omega] using hQ
  · by_cases hgt : bVal < aVal
    · have hcmp : cmpInt64 (aVal : Int) (bVal : Int) = 1#64 := by
        unfold cmpInt64
        simp [show ¬ (aVal : Int) < (bVal : Int) by omega,
              show (bVal : Int) < (aVal : Int) by omega]
      rw [hcmp]
      sym =>
        fsteps
        ftactic => simpa [show ¬ aVal ≤ bVal by omega] using hQ
    · have heq : aVal = bVal := by omega
      subst heq
      rw [cmpInt64_self]
      sym =>
        fsteps
        ftactic => simpa using hQ

/-! ## 3. `ln_add_wp`, `ln_sub_wp`, `ln_mul_wp`, `ln_div_wp`, `ln_mod_wp`, `ln_gcd_wp` -/

theorem ln_add_wp (Γ : Env) (hAdd : Γ.Has "bi_add" biAddSpec) :
    ∀ xs m Q X, lnAddSpec xs m Q X → Func.wp Γ ln_add.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_add, ln_add_body]
  refine wp_call_spec hAdd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb,
    by rwa [← lnLimbs_eq_biLimbs], by rwa [← lnLimbs_eq_biLimbs],
    by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs],
    by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs], hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  dsimp only [wp]
  have hcast : (aVal : Int) + (bVal : Int) = ((aVal + bVal : Nat) : Int) := by omega
  rw [hcast] at hden'
  rw [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs] at hlen'
  exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

theorem ln_sub_wp (Γ : Env) (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hSub : Γ.Has "bi_sub" biSubSpec) :
    ∀ xs m Q X, lnSubSpec xs m Q X → Func.wp Γ ln_sub.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_sub, ln_sub_body]
  refine wp_call_spec hCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb, hm, ?_⟩
  dsimp only
  by_cases hgt : bVal < aVal
  · have hcmp : cmpInt64 (aVal : Int) (bVal : Int) = 1#64 := by
      unfold cmpInt64
      simp [show ¬ (aVal : Int) < (bVal : Int) by omega,
            show (bVal : Int) < (aVal : Int) by omega]
    rw [hcmp]
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hSub ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb,
          by rwa [← lnLimbs_eq_biLimbs], by rwa [← lnLimbs_eq_biLimbs],
          by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs],
          by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs], hm, ?_⟩
        intro res st' m' hwf' hExt hlen' hne' hden' hm'
        dsimp only [wp]
        have hcast : (aVal : Int) - (bVal : Int) = ((aVal - bVal : Nat) : Int) := by omega
        rw [hcast] at hden'
        rw [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs] at hlen'
        exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'
  · have hle : aVal ≤ bVal := by omega
    have hsub0 : aVal - bVal = 0 := Nat.sub_eq_zero_of_le hle
    by_cases hlt : aVal < bVal
    · have hcmp : cmpInt64 (aVal : Int) (bVal : Int) = -1#64 := by
        unfold cmpInt64; simp [show (aVal : Int) < (bVal : Int) by omega]
      rw [hcmp]
      sym =>
        fsteps
        ftactic =>
          exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
            (hsub0 ▸ lnDenotes_zero st) hm
    · have heq : aVal = bVal := by omega
      subst heq
      rw [cmpInt64_self]
      sym =>
        fsteps
        ftactic =>
          exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
            (by rw [Nat.sub_self]; exact lnDenotes_zero st) hm

theorem ln_mul_wp (Γ : Env) (hMul : Γ.Has "bi_mul" biMulSpec) :
    ∀ xs m Q X, lnMulSpec xs m Q X → Func.wp Γ ln_mul.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_mul, ln_mul_body]
  refine wp_call_spec hMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb,
    by rwa [← lnLimbs_eq_biLimbs], by rwa [← lnLimbs_eq_biLimbs],
    by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs],
    by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs], hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  dsimp only [wp]
  have hcast : (aVal : Int) * (bVal : Int) = ((aVal * bVal : Nat) : Int) :=
    (Int.natCast_mul aVal bVal).symm
  rw [hcast] at hden'
  rw [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs] at hlen'
  exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

theorem ln_div_wp (Γ : Env) (hDiv : Γ.Has "bi_divmod" biDivModSpec) :
    ∀ xs m Q X, lnDivSpec xs m Q X → Func.wp Γ ln_div.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_div, ln_div_body]
  sym =>
    fsteps
    · ftactic =>
        have hb0 : bVal = 0 := (lnDenotes_eq_one_iff hdb).mp (by assumption)
        have hdiv0 : aVal / bVal = 0 := by rw [hb0, Nat.div_zero]
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hdiv0 ▸ lnDenotes_zero st) hm
    · ftactic =>
        have hbNe0 : bVal ≠ 0 := fun h0 => by
          have := (lnDenotes_eq_one_iff hdb).mpr h0; contradiction
        have hOpt : (BiPool.At pool st ⋆ optCell64 0#64 0#64 ⋆ R) m := by
          unfold optCell64; rw [ite_eq_left rfl, sep_emp]; exact hm
        refine wp_call_spec hDiv ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, (aVal : Int), (bVal : Int), 0#64, R, hwf, hda, hdb,
          by rwa [← lnLimbs_eq_biLimbs], by rwa [← lnLimbs_eq_biLimbs],
          by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs],
          by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs], hOpt,
          fun hz => absurd (by omega : bVal = 0) hbNe0, fun _ qh rh st' m' hwf' hExt hlen'
            hqNe hqDen _ hm' => ?_⟩
        dsimp only [wp]
        have hm'' : (BiPool.At pool st' ⋆ R) m' := by
          unfold optCell64 at hm'
          rw [ite_eq_left (show (0 : BitVec 64) = 0#64 by decide), sep_emp] at hm'
          exact hm'
        simp only [← lnLimbs_eq_biLimbs] at hlen'
        have hcast : (aVal : Int).ediv (bVal : Int) = ((aVal / bVal : Nat) : Int) := rfl
        rw [hcast] at hqDen
        exact hQ qh st' m' hwf' hExt hlen' hqNe hqDen hm''

private theorem ln_mod_div_pack_bounds
    {na nb s1L s2L s3L s4L remLim freeLimbs stLen st'Len : Nat}
    (hnbLim : nb ≤ biOpLimbLimit)
    (hs1 : s1L = na) (hs2 : s2L = nb) (hs3 : s3L = na) (hs4 : s4L = nb)
    (hrem : remLim ≤ nb) (hfree : nb + 1 ≤ freeLimbs)
    (hlen' : st'Len ≤ stLen + remLim + 1) :
    na ≤ s1L ∧ nb ≤ s2L ∧ na ≤ s3L ∧ nb ≤ s4L ∧
    remLim < biMaxLimbs ∧ remLim + 1 ≤ freeLimbs ∧ st'Len ≤ stLen + nb + 1 := by
  unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private c0_subexpr! ln_mod_general_sub from ln_mod_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private theorem ln_mod_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b : BitVec 64} {st : PoolState} {aVal bVal : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : LeanNat.Denotes st a aVal) (hdb : LeanNat.Denotes st b bVal)
    (haNe0 : aVal ≠ 0) (hbNe0 : bVal ≠ 0)
    (hnaLim : lnLimbs aVal ≤ biOpLimbLimit) (hnbLim : lnLimbs bVal ≤ biOpLimbLimit)
    (hfree : lnLimbs bVal + 1 ≤ st.freeLimbs)
    (hscr : 2 * lnLimbs aVal + 2 * lnLimbs bVal ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + lnLimbs bVal + 1 →
      res ≠ 0#64 → LeanNat.Denotes st' res (aVal % bVal) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (ln_mod_general_sub pool a b) m := by
  obtain ⟨na, hnaDef⟩ : ∃ k, k = lnLimbs aVal := ⟨_, rfl⟩
  obtain ⟨nb, hnbDef⟩ : ∃ k, k = lnLimbs bVal := ⟨_, rfl⟩
  have hwf3 := hwf.2.2
  have hnaPos : 0 < na := hnaDef ▸ lnLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := hnbDef ▸ lnLimbs_pos_of_ne_zero hbNe0
  rw [← hnaDef] at hnaLim hscr
  rw [← hnbDef] at hnbLim hfree hscr hQ
  dsimp only [ln_mod_general_sub]
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), R, hwf, hda, hm, ?_⟩
  dsimp only
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (bVal : Int), R, hwf, hdb, hm, ?_⟩
  dsimp only
  rw [← lnLimbs_eq_biLimbs aVal, ← lnLimbs_eq_biLimbs bVal, ← hnaDef, ← hnbDef]
  have hnaMax : na ≤ biMaxLimbs := by unfold biOpLimbLimit at hnaLim; unfold biMaxLimbs; omega
  have hnbMax : nb ≤ biMaxLimbs := by unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs; omega
  have hneedEq : 2#64 * BitVec.ofNat 64 na + 2#64 * BitVec.ofNat 64 nb =
      BitVec.ofNat 64 (2 * na + 2 * nb) := by
    apply BitVec.eq_of_toNat_eq; unfold biOpLimbLimit at hnaLim hnbLim; c0_grind
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
    unfold BiPool.At BiPool.LimbsAt at hm
    exact ar_box34 hm
  generalize hRmd0 : (cell64 pool st.limbsPtr ⋆
    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Rmd0 at hmBox
  clear hRmd0
  sym =>
    fsteps
    · ftactic =>
        exfalso; unfold biOpLimbLimit at hnaLim; unfold biMaxLimbs at hnaMax; c0_grind
    · ftactic =>
        exfalso; unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs at hnbMax; c0_grind
    · ftactic =>
        clear hmBox Rmd0
        unfold BiPool.At BiPool.LimbsAt at hm
        obtain ⟨s1, s2, s3, s4, s5, hs1L, hs2L, hs3L, hs4L, hs5L, hsp⟩ :=
          ln_scratch_split5_exists st.scratchPtr st.scratch na nb hscr
        have hp1 : st.scratchPtr + BitVec.ofNat 64 na * 8 =
            st.scratchPtr + BitVec.ofNat 64 (8 * na) :=
          bv64_ptr_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim; omega)
        have hp2 : st.scratchPtr + BitVec.ofNat 64 (8 * na) +
            BitVec.ofNat 64 nb * 8 =
            st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) :=
          bv64_ptr_add_mul8 st.scratchPtr (by unfold biOpLimbLimit at hnaLim; omega)
            (by unfold biOpLimbLimit at hnbLim; omega)
        have hp3 : st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) +
            BitVec.ofNat 64 na * 8 =
            st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na)) :=
          bv64_ptr_add_mul8 st.scratchPtr
            (by unfold biOpLimbLimit at hnaLim hnbLim; omega)
            (by unfold biOpLimbLimit at hnaLim; omega)
        refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (aVal : Int), s1,
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na))) s4 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na + nb))) s5 ⋆ R,
          hwf, hda, by rw [← lnLimbs_eq_biLimbs, ← hnaDef, hs1L]; exact Nat.le_refl _,
          by rw [hsp] at hm; exact ar_mod_unpack1 hm, ?_⟩
        intro s1' m1 hs1'L hs1'Val _ hm1
        clear hm hsp
        dsimp only
        rw [← lnLimbs_eq_biLimbs, ← hnaDef] at hs1'Val
        refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
        rw [hp1]
        refine ⟨st, (bVal : Int), s2,
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr s1' ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na))) s4 ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na + nb))) s5 ⋆ R,
          hwf, hdb, by rw [← lnLimbs_eq_biLimbs, ← hnbDef, hs2L]; exact Nat.le_refl _,
          ar_mod_unpack2 hm1, ?_⟩
        intro s2' m2 hs2'L hs2'Val hs2'Top hm2
        clear hm1
        dsimp only
        rw [← lnLimbs_eq_biLimbs, ← hnbDef] at hs2'Val hs2'Top
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        rw [hp2, hp3]
        have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
        have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
        have hbnd0 := ln_mod_div_pack_bounds hnbLim
          (hs1'L.trans hs1L) (hs2'L.trans hs2L) hs3L hs4L
          (Nat.zero_le nb) hfree (Nat.le_add_right st.len 1)
        refine ⟨s1', s2', s3, s4,
          BiPool.LimbsAt pool st ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na + nb))) s5 ⋆ R,
          hnaToNat.symm ▸ hnaPos, hnbToNat.symm ▸ hnbPos,
          hnaToNat.symm ▸ hbnd0.1, hnbToNat.symm ▸ hbnd0.2.1,
          hnaToNat.symm ▸ hbnd0.2.2.1, hnbToNat.symm ▸ hbnd0.2.2.2.1,
          by rw [hnbToNat]; exact hs2'Top hnbPos,
          by unfold BiPool.LimbsAt; exact ar_mod_to_div4 hm2, ?_⟩
        intro s3' s4' m3 hs3'L hs4'L _ hs4'Val hm3
        clear hm2 hbnd0
        rw [hnaToNat, hnbToNat] at hs4'Val
        simp only [Int.natAbs_natCast] at hs1'Val hs2'Val
        rw [hs1'Val, hs2'Val] at hs4'Val
        have hremLim : lnLimbs (aVal % bVal) ≤ nb := by
          have hlt : aVal % bVal < bVal := Nat.mod_lt aVal (Nat.pos_of_ne_zero hbNe0)
          exact hnbDef ▸ lnLimbs_le_of_le (Nat.le_of_lt hlt)
        have hbnd1 := ln_mod_div_pack_bounds hnbLim
          (hs1'L.trans hs1L) (hs2'L.trans hs2L) (hs3'L.trans hs3L) (hs4'L.trans hs4L)
          hremLim hfree (Nat.le_add_right st.len (lnLimbs (aVal % bVal) + 1))
        refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
        refine ⟨st, s4',
          array64 st.scratchPtr s1' ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2' ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3' ⋆
          array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb + na + nb))) s5 ⋆ R,
          hwf, Or.inl rfl, hnbToNat.symm ▸ hbnd1.2.2.2.1,
          by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, hnbToNat, hs4'Val,
               ← lnLimbs_eq_biLimbs]
             exact hbnd1.2.2.2.2.1,
          by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, hnbToNat, hs4'Val,
               ← lnLimbs_eq_biLimbs]
             exact hbnd1.2.2.2.2.2.1,
          ar_mod_to_pack4 hm3, ?_⟩
        intro res st' m' hwf' hExt hlen' _ hne' hden' hm'
        clear hm3 hbnd1
        dsimp only [wp]
        simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, hnbToNat, hs4'Val,
          ← lnLimbs_eq_biLimbs] at hlen' hden'
        obtain ⟨scr', hscr'Def⟩ : ∃ l, l = s1' ++ s2' ++ s3' ++ s4' ++ s5 := ⟨_, rfl⟩
        have hscr'L : scr'.length = st.scratch.length := by
          rw [hscr'Def]
          simp only [List.length_append, hs1'L, hs2'L, hs3'L, hs4'L, hs1L, hs2L, hs3L, hs4L]
          exact hs5L
        have hwfOut : PoolState.Wf { st' with scratch := scr' } :=
          ⟨hwf'.1, hwf'.2.1, by dsimp only; rw [hscr'L]; exact hwf3⟩
        have hExtOut : st.Extends { st' with scratch := scr' } :=
          ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'L, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
        have hdenOut : LeanNat.Denotes { st' with scratch := scr' } res (aVal % bVal) := hden'
        have hlenOut : st'.len ≤ st.len + nb + 1 :=
          (ln_mod_div_pack_bounds hnbLim
            (hs1'L.trans hs1L) (hs2'L.trans hs2L) (hs3'L.trans hs3L) (hs4'L.trans hs4L)
            hremLim hfree hlen').2.2.2.2.2.2
        refine hQ res { st' with scratch := scr' } m' hwfOut hExtOut
          hlenOut hne' hdenOut ?_
        have hjoin := ln_array64_join5 st.scratchPtr s1' s2' s3' s4' s5 na nb na nb
          (hs1'L.trans hs1L) (hs2'L.trans hs2L) (hs3'L.trans hs3L) (hs4'L.trans hs4L)
        have h1 := ar_mod_from_pack4 hm'
        rw [hjoin, ← hscr'Def, ← hExt.2.1] at h1
        have heq : BiPool.LimbsAt pool { st' with scratch := scr' } =
            BiPool.LimbsAt pool st' := by
          unfold BiPool.LimbsAt; dsimp only; rw [hscr'L, ← hExt.2.2.2.1]
        unfold BiPool.At; dsimp only; rw [heq]; exact h1

theorem ln_mod_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnModSpec xs m Q X → Func.wp Γ ln_mod.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm,
    hQ⟩
  let na := lnLimbs aVal; let nb := lnLimbs bVal
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  dsimp only [Func.wp, ln_mod, ln_mod_body]
  sym =>
    fsteps
    · ftactic =>
        have hb0 : bVal = 0 := (lnDenotes_eq_one_iff hdb).mp (by assumption)
        have hmod0 : aVal % bVal = aVal := by rw [hb0, Nat.mod_zero]
        exact hQ a st m hwf (PoolState.Extends.refl st) (by omega)
          (lnDenotes_ne_zero hda) (hmod0.symm ▸ hda) hm
    · ftactic =>
        have ha0 : aVal = 0 := (lnDenotes_eq_one_iff hda).mp (by assumption)
        have hmod0 : aVal % bVal = 0 := by rw [ha0, Nat.zero_mod]
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hmod0.symm ▸ lnDenotes_zero st) hm
    · ftactic =>
        have hbNe0 : bVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hdb).mpr h; contradiction
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by c0_grind
        have hbOdd : (b &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
        obtain ⟨_, _, hbShN⟩ := lnDenotes_inline_shr1 hdb hbOdd
        intro h0; exact hbNe0 (by have := congrArg BitVec.toNat h0; rw [hbShN] at this; exact this)
    · ftactic =>
        have haNe0 : aVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hda).mpr h; contradiction
        have hbNe0 : bVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hdb).mpr h; contradiction
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by c0_grind
        have haOdd : (a &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
        have hbOdd : (b &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
        obtain ⟨ha62, haSh, haShN⟩ := lnDenotes_inline_shr1 hda haOdd
        obtain ⟨hb62, hbSh, hbShN⟩ := lnDenotes_inline_shr1 hdb hbOdd
        have hnbPos : 1 ≤ nb := lnLimbs_pos_of_ne_zero hbNe0
        unfold BiPool.At at hm
        refine wp_call_spec hMag1 ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
          by unfold PoolState.freeLimbs at hfree ⊢; omega,
          ar_assoc_r hm, ?_⟩
        dsimp only
        intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
        dsimp only [wp]
        have hremEq : ((a >>> (1 : Nat)) % (b >>> (1 : Nat))).toNat = aVal % bVal := by
          rw [BitVec.toNat_umod, haShN, hbShN]
        simp only [hremEq] at hden'
        refine hQ res st' m' hwf' hExt (by omega) hne' hden' ?_
        unfold BiPool.At; rw [hExt.2.1, hscr']; exact ar_assoc_l hm'
    · ftactic =>
        have haNe0 : aVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hda).mpr h; contradiction
        have hbNe0 : bVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hdb).mpr h; contradiction
        exact ln_mod_general_wp hLen hUnpack hDiv hPack hwf hda hdb haNe0 hbNe0
          hnaLim hnbLim hfree hscr hm hQ

theorem ln_gcd_wp (Γ : Env) (hGcd : Γ.Has "bi_gcd" biGcdSpec) :
    ∀ xs m Q X, lnGcdSpec xs m Q X → Func.wp Γ ln_gcd.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hna, hnb, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_gcd, ln_gcd_body]
  refine wp_call_spec hGcd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), (bVal : Int), R, hwf, hda, hdb,
    by rwa [← lnLimbs_eq_biLimbs], by rwa [← lnLimbs_eq_biLimbs],
    by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs],
    by rwa [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs], hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  dsimp only [wp]
  simp only [Int.natAbs_natCast, ← lnLimbs_eq_biLimbs] at hlen' hden'
  exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

/-! ## 4. `ln_pow_u64_wp` & `ln_pow_wp` -/

private abbrev PowLoopTup := BitVec 64 × BitVec 64 × BitVec 64 × Nat × Nat × PoolState

private theorem nat_pow_split_step (acc base e : Nat) :
    (if e % 2 = 1 then acc * base else acc) * (base * base) ^ (e / 2) = acc * base ^ e := by
  have hsq : (base * base) ^ (e / 2) = base ^ (2 * (e / 2)) := by
    rw [← Nat.pow_two, ← Nat.pow_mul]
  rw [hsq]
  by_cases hodd : e % 2 = 1
  · simp only [hodd, ↓reduceIte, Nat.mul_assoc]
    rw [← Nat.pow_succ', show (2 * (e / 2)).succ = e by omega]
  · simp only [hodd, ↓reduceIte]
    rw [show 2 * (e / 2) = e by omega]

private theorem ln_pow_odd_of_and {eRem : BitVec 64} (h : (eRem &&& 1#64) ≠ 0#64) :
    eRem.toNat % 2 = 1 := by
  have h1 : (eRem &&& 1#64).toNat = eRem.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have h2 : (eRem &&& 1#64).toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
  omega

private theorem ln_pow_even_of_and {eRem : BitVec 64} (h : (eRem &&& 1#64) = 0#64) :
    eRem.toNat % 2 ≠ 1 := by
  have h1 : (eRem &&& 1#64).toNat = eRem.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  rw [h] at h1; simp at h1; omega

private theorem ln_pow_cur_bounds {st stCur : PoolState} {s poolNeed eN accL baseL : Nat}
    (hwf : st.Wf) (hExtC : st.Extends stCur) (hfree : poolNeed ≤ st.freeLimbs)
    (hscr : 4 * s ≤ st.scratch.length) (hsOp : s ≤ biOpLimbLimit)
    (hBudget : stCur.len + (4 * s + 2) * (eN.log2 + 1) ≤ st.len + poolNeed)
    (haccL : accL ≤ s) (hbaseL : baseL ≤ s) :
    (4 * s + 2) * (eN.log2 + 1) ≤ stCur.freeLimbs ∧
    accL ≤ biOpLimbLimit ∧ baseL ≤ biOpLimbLimit ∧
    accL + baseL + 1 ≤ stCur.freeLimbs ∧
    2 * (accL + baseL) ≤ stCur.scratch.length := by
  have hlenEq := hExtC.2.2.1; have hscrEq := hExtC.2.2.2.1; have hleSt := hwf.1
  have h1 : 1 ≤ eN.log2 + 1 := Nat.le_add_left 1 _
  have h2 : 4 * s + 2 ≤ (4 * s + 2) * (eN.log2 + 1) := by
    simpa using Nat.mul_le_mul_left (4 * s + 2) h1
  unfold PoolState.freeLimbs at hfree ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem ln_pow_sq_bounds {st stCur st1 st2 : PoolState}
    {s poolNeed baseL : Nat} {eRem : BitVec 64}
    (hExt1 : stCur.Extends st1) (hsOp : s ≤ biOpLimbLimit) (hbaseL : baseL ≤ s)
    (hePos : 0 < eRem.toNat) (heShPos : 0 < (eRem >>> (1 : Nat)).toNat)
    (heShN : (eRem >>> (1 : Nat)).toNat = eRem.toNat / 2)
    (hfreeC : (4 * s + 2) * (eRem.toNat.log2 + 1) ≤ stCur.freeLimbs)
    (hscrC : 4 * s ≤ stCur.scratch.length)
    (hBudget : stCur.len + (4 * s + 2) * (eRem.toNat.log2 + 1) ≤ st.len + poolNeed)
    (hlen1 : st1.len ≤ stCur.len + 2 * s + 1)
    (hlen2 : st2.len ≤ st1.len + baseL + baseL + 1) :
    baseL ≤ biOpLimbLimit ∧
    baseL + baseL + 1 ≤ st1.freeLimbs ∧
    2 * (baseL + baseL) ≤ st1.scratch.length ∧
    (eRem >>> (1 : Nat)).toNat < eRem.toNat ∧
    st2.len + (4 * s + 2) * ((eRem >>> (1 : Nat)).toNat.log2 + 1) ≤ st.len + poolNeed := by
  have heGe2 : 2 ≤ eRem.toNat := by omega
  have hlog : (eRem >>> (1 : Nat)).toNat.log2 + 1 + 1 = eRem.toNat.log2 + 1 := by
    rw [heShN, ln_pow_log2_step heGe2]
  have hmul : (4 * s + 2) * (eRem.toNat.log2 + 1) =
      (4 * s + 2) * ((eRem >>> (1 : Nat)).toNat.log2 + 1) + (4 * s + 2) := by
    rw [← hlog, Nat.mul_succ]
  have hlenEq := hExt1.2.2.1; have hscrEq := hExt1.2.2.2.1
  unfold PoolState.freeLimbs at hfreeC ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem ln_pow_u64_wp (Γ : Env) (hMul : Γ.Has "bi_mul" biMulSpec) :
    ∀ xs m Q X, lnPowU64Spec xs m Q X → Func.wp Γ ln_pow_u64.body xs m Q X := by
  rintro ⟨pool, a, e, ⟨⟩⟩ m Q X ⟨st, aVal, R, hwf, hda, hlim, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_pow_u64, ln_pow_u64_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have he0 : e.toNat = 0 := by
          have : e = 0#64 := by assumption
          rw [this]; rfl
        have hpow : aVal ^ e.toNat = 1 := by rw [he0, Nat.pow_zero]
        exact hQ 3#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hpow ▸ lnDenotes_one st) hm
    · ftactic =>
        have ha0 : aVal = 0 := (lnDenotes_eq_one_iff hda).mp (by assumption)
        have heNe0 : e.toNat ≠ 0 := fun h0 => by
          have : e = 0#64 := BitVec.eq_of_toNat_eq h0; contradiction
        have hpow : aVal ^ e.toNat = 0 := by rw [ha0, Nat.zero_pow (Nat.pos_of_ne_zero heNe0)]
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hpow ▸ lnDenotes_zero st) hm
    · ftactic =>
        have ha1 : aVal = 1 := (lnDenotes_eq_three_iff hda).mp (by assumption)
        have hpow : aVal ^ e.toNat = 1 := by rw [ha1, Nat.one_pow]
        exact hQ 3#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hpow ▸ lnDenotes_one st) hm
    · ftactic =>
        have heNe0 : e ≠ 0#64 := by assumption
        have haNe0 : aVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hda).mpr h; contradiction
        have haNe1 : aVal ≠ 1 := fun h => by
          have := (lnDenotes_eq_three_iff hda).mpr h; contradiction
        have hePos : 0 < e.toNat := bv64_toNat_pos_of_ne heNe0
        have haGe2 : 2 ≤ aVal := by omega
        obtain ⟨resVal, hresDef⟩ : ∃ v, v = aVal ^ e.toNat := ⟨_, rfl⟩
        obtain ⟨s, hsDef⟩ : ∃ k, k = lnLimbs resVal := ⟨_, rfl⟩
        have hpoolNeed : lnPowPoolNeed aVal e.toNat = (4 * s + 2) * (e.toNat.log2 + 1) := by
          unfold lnPowPoolNeed
          simp only [show ¬ (e.toNat = 0 ∨ aVal ≤ 1) by omega, ↓reduceIte, ← hresDef, ← hsDef]
        have hscrNeed : lnPowScratchNeed aVal e.toNat = 4 * s := by
          unfold lnPowScratchNeed
          simp only [show ¬ (e.toNat = 0 ∨ aVal ≤ 1) by omega, ↓reduceIte, ← hresDef, ← hsDef]
        have hsOpLim : s ≤ biOpLimbLimit := by
          rw [hsDef, hresDef]; unfold lnPowLimbLimit at hlim; unfold biOpLimbLimit; omega
        obtain ⟨poolNeed, hpnDef⟩ : ∃ k, k = (4 * s + 2) * (e.toNat.log2 + 1) := ⟨_, rfl⟩
        rw [← hpnDef] at hpoolNeed
        rw [hpoolNeed] at hfree hQ
        rw [hscrNeed] at hscr
        rw [← hresDef] at hQ
        clear hlim hpoolNeed hscrNeed
        refine wp_while_record_mem (ts := [i64, i64, i64]) (α := PowLoopTup)
          (fun ps => (ps.1, ps.2.1, ps.2.2.1, ()))
          (fun ps => ps.1.toNat)
          (fun ps ml =>
            ps.2.2.2.2.2.Wf ∧ st.Extends ps.2.2.2.2.2 ∧
            0 < ps.1.toNat ∧ 1 ≤ ps.2.2.2.1 ∧ 2 ≤ ps.2.2.2.2.1 ∧
            ps.2.2.2.1 * ps.2.2.2.2.1 ^ ps.1.toNat = resVal ∧
            LeanNat.Denotes ps.2.2.2.2.2 ps.2.1 ps.2.2.2.1 ∧
            LeanNat.Denotes ps.2.2.2.2.2 ps.2.2.1 ps.2.2.2.2.1 ∧
            ps.2.2.2.2.2.len + (4 * s + 2) * (ps.1.toNat.log2 + 1) ≤
              st.len + poolNeed ∧
            (BiPool.At pool ps.2.2.2.2.2 ⋆ R) ml)
          (fun L hL => by
            dsimp only [wp, vals, Arg.val]
            refine hL (e, 3#64, a, 1, aVal, st) m ?_
            refine ⟨hwf, PoolState.Extends.refl st, hePos, Nat.le_refl 1, haGe2,
              by rw [hresDef, Nat.one_mul], lnDenotes_one st, hda,
              by dsimp only; rw [hpnDef]; exact Nat.le_refl _, hm⟩)
          (fun L ps ml hInv ih => by
            rcases ps with ⟨eRem, accH, baseH, accVal, baseVal, stCur⟩
            dsimp only at hInv ih
            rcases hInv with ⟨hwfC, hExtC, heCPos, haccGe1, hbaseGe2, hProd, hAccDen, hBaseDen,
              hBudget, hml⟩
            dsimp only [Blocks.get] at hml ⊢
            have hscrC : 4 * s ≤ stCur.scratch.length := hExtC.2.2.2.1.symm ▸ hscr
            have haccLe : accVal ≤ resVal := by
              have h1 : 1 ≤ baseVal ^ eRem.toNat := Nat.one_le_pow _ _ (by omega)
              calc accVal = accVal * 1 := (Nat.mul_one accVal).symm
                _ ≤ accVal * baseVal ^ eRem.toNat := Nat.mul_le_mul_left accVal h1
                _ = resVal := hProd
            have hbaseLe : baseVal ≤ resVal := by
              have h1 : baseVal ≤ baseVal ^ eRem.toNat := Nat.le_self_pow (by omega) baseVal
              calc baseVal ≤ baseVal ^ eRem.toNat := h1
                _ = 1 * baseVal ^ eRem.toNat := (Nat.one_mul _).symm
                _ ≤ accVal * baseVal ^ eRem.toNat := Nat.mul_le_mul_right _ haccGe1
                _ = resVal := hProd
            have haccLim : lnLimbs accVal ≤ s := hsDef ▸ lnLimbs_le_of_le haccLe
            have hbaseLim : lnLimbs baseVal ≤ s := hsDef ▸ lnLimbs_le_of_le hbaseLe
            obtain ⟨hfreeC, haccOp, hbaseOp, hfreeA, hscrA⟩ :=
              ln_pow_cur_bounds hwf hExtC hfree hscr hsOpLim hBudget haccLim hbaseLim
            have hgt0 : (0#64 : BitVec 64) < eRem := BitVec.lt_def.mpr heCPos
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun r m1 => ∃ accVal1 st1,
                    st1.Wf ∧ stCur.Extends st1 ∧
                    st1.len ≤ stCur.len + 2 * s + 1 ∧
                    accVal1 = (if eRem.toNat % 2 = 1 then accVal * baseVal else accVal) ∧
                    r.1 ≠ 0#64 ∧ LeanNat.Denotes st1 r.1 accVal1 ∧
                    LeanNat.Denotes st1 baseH baseVal ∧
                    (BiPool.At pool st1 ⋆ R) m1) ?_ ?_
                · rintro _ ⟨accH1, ⟨⟩⟩ m1 ⟨accVal1, st1, hwf1, hExt1, hlen1, hacc1Eq,
                    hacc1Ne, hAcc1Den, hBase1Den, hm1⟩
                  dsimp only [Blocks.get]
                  have hExt01 := PoolState.Extends.trans hExtC hExt1
                  have heShN : (eRem >>> (1 : Nat)).toNat = eRem.toNat / 2 := by
                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have heNext0 : (eRem >>> (1 : Nat)).toNat = 0 := by
                          have : eRem >>> (1 : Nat) = 0#64 := by assumption
                          rw [this]; rfl
                        have heEq1 : eRem.toNat = 1 := by omega
                        have haccFin : accVal1 = resVal := by
                          rw [hacc1Eq, heEq1]; simp only [Nat.one_mod, ↓reduceIte]
                          simpa [heEq1] using hProd
                        have hlenFin : st1.len ≤ st.len + poolNeed := by
                          have h1 : 1 ≤ eRem.toNat.log2 + 1 := Nat.le_add_left 1 _
                          have h2 : 4 * s + 2 ≤ (4 * s + 2) * (eRem.toNat.log2 + 1) := by
                            simpa using Nat.mul_le_mul_left (4 * s + 2) h1
                          omega
                        exact hQ accH1 st1 m1 hwf1 hExt01 hlenFin hacc1Ne
                          (haccFin ▸ hAcc1Den) hm1
                    · ftactic =>
                        have heNextNe0 : eRem >>> (1 : Nat) ≠ 0#64 := by assumption
                        have heNextPos : 0 < (eRem >>> (1 : Nat)).toNat :=
                          bv64_toNat_pos_of_ne heNextNe0
                        have hsq0 := ln_pow_sq_bounds hExt1 hsOpLim hbaseLim heCPos heNextPos
                          heShN hfreeC hscrC hBudget hlen1
                          (Nat.add_assoc (st1.len + lnLimbs baseVal) (lnLimbs baseVal) 1 ▸
                            Nat.add_assoc st1.len (lnLimbs baseVal) (lnLimbs baseVal + 1) ▸
                            Nat.le_add_right st1.len (lnLimbs baseVal + (lnLimbs baseVal + 1)))
                        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                        refine ⟨st1, (baseVal : Int), (baseVal : Int), R, hwf1,
                          hBase1Den, hBase1Den,
                          lnLimbs_eq_biLimbs baseVal ▸ hbaseOp,
                          lnLimbs_eq_biLimbs baseVal ▸ hbaseOp,
                          by rw [← lnLimbs_eq_biLimbs]; exact hsq0.2.1,
                          by rw [← lnLimbs_eq_biLimbs]; exact hsq0.2.2.1, hm1, ?_⟩
                        intro baseH2 st2 m2 hwf2 hExt12 hlen2 hbase2Ne hBase2Den hm2
                        clear hsq0
                        have hcast : (baseVal : Int) * (baseVal : Int) =
                            ((baseVal * baseVal : Nat) : Int) :=
                          (Int.natCast_mul baseVal baseVal).symm
                        rw [hcast] at hBase2Den
                        rw [← lnLimbs_eq_biLimbs] at hlen2
                        have hsq1 := ln_pow_sq_bounds hExt1 hsOpLim hbaseLim heCPos heNextPos
                          heShN hfreeC hscrC hBudget hlen1 hlen2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ih (eRem >>> (1 : Nat), accH1, baseH2, accVal1,
                              baseVal * baseVal, st2) m2 hsq1.2.2.2.1 ?_
                            refine ⟨hwf2, PoolState.Extends.trans hExt01 hExt12, heNextPos,
                              by dsimp only; rw [hacc1Eq]; split
                                 · exact Nat.mul_pos haccGe1
                                     (Nat.lt_of_lt_of_le (by decide) hbaseGe2)
                                 · exact haccGe1,
                              by dsimp only
                                 exact Nat.le_trans hbaseGe2
                                   (Nat.le_mul_of_pos_right _
                                     (Nat.lt_of_lt_of_le (by decide) hbaseGe2)),
                              by dsimp only; rw [hacc1Eq, heShN, nat_pow_split_step, hProd],
                              LeanNat.Denotes.mono hExt12 hAcc1Den, hBase2Den,
                              hsq1.2.2.2.2, hm2⟩
                · intro J hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hodd : eRem.toNat % 2 = 1 :=
                          ln_pow_odd_of_and (by c0_grind)
                        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                        refine ⟨stCur, (accVal : Int), (baseVal : Int), R, hwfC,
                          hAccDen, hBaseDen,
                          lnLimbs_eq_biLimbs accVal ▸ haccOp,
                          lnLimbs_eq_biLimbs baseVal ▸ hbaseOp,
                          by rw [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs]; exact hfreeA,
                          by rw [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs]; exact hscrA,
                          hml, ?_⟩
                        intro accH1 st1 m1 hwf1 hExt1 hlen1 hacc1Ne hAcc1Den hm1
                        have hcast : (accVal : Int) * (baseVal : Int) =
                            ((accVal * baseVal : Nat) : Int) :=
                          (Int.natCast_mul accVal baseVal).symm
                        rw [hcast] at hAcc1Den
                        rw [← lnLimbs_eq_biLimbs, ← lnLimbs_eq_biLimbs] at hlen1
                        have hlen1' : st1.len ≤ stCur.len + 2 * s + 1 :=
                          Nat.le_trans hlen1 (by omega)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨accVal * baseVal, st1, hwf1, hExt1,
                              hlen1', (ite_eq_left hodd).symm, hacc1Ne, hAcc1Den,
                              LeanNat.Denotes.mono hExt1 hBaseDen, hm1⟩
                    · ftactic =>
                        have heven : eRem.toNat % 2 ≠ 1 :=
                          ln_pow_even_of_and (by c0_grind)
                        exact ⟨accVal, stCur, hwfC, PoolState.Extends.refl stCur,
                          Nat.add_assoc stCur.len (2 * s) 1 ▸
                            Nat.le_add_right stCur.len (2 * s + 1),
                          (ite_eq_right heven).symm,
                          lnDenotes_ne_zero hAccDen, hAccDen, hBaseDen, hml⟩)

theorem ln_pow_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hPowU64 : Γ.Has "ln_pow_u64" lnPowU64Spec) :
    ∀ xs m Q X, lnPowSpec xs m Q X → Func.wp Γ ln_pow.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, aVal, bVal, R, hwf, hda, hdb, hlim, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, ln_pow, ln_pow_body]
  sym =>
    fsteps
    · ftactic =>
        have hb0 : bVal = 0 := (lnDenotes_eq_one_iff hdb).mp (by assumption)
        have hpow : aVal ^ bVal = 1 := by rw [hb0, Nat.pow_zero]
        exact hQ 3#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hpow ▸ lnDenotes_one st) hm
    · ftactic =>
        have hbNe0 : bVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hdb).mpr h; contradiction
        have ha0 : aVal = 0 := (lnDenotes_eq_one_iff hda).mp (by assumption)
        have hpow : aVal ^ bVal = 0 := by rw [ha0, Nat.zero_pow (Nat.pos_of_ne_zero hbNe0)]
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hpow ▸ lnDenotes_zero st) hm
    · ftactic =>
        have ha1 : aVal = 1 := (lnDenotes_eq_three_iff hda).mp (by assumption)
        have hpow : aVal ^ bVal = 1 := by rw [ha1, Nat.one_pow]
        exact hQ 3#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide)
          (hpow ▸ lnDenotes_one st) hm
    · ftactic =>
        have hbNe0 : bVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hdb).mpr h; contradiction
        have haNe0 : aVal ≠ 0 := fun h => by
          have := (lnDenotes_eq_one_iff hda).mpr h; contradiction
        have haNe1 : aVal ≠ 1 := fun h => by
          have := (lnDenotes_eq_three_iff hda).mpr h; contradiction
        obtain ⟨hb64, hbl1⟩ := lnLimbs_pow_exp_lt (by omega) (Nat.pos_of_ne_zero hbNe0) hlim
        refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (bVal : Int), R, hwf, hdb, hm, ?_⟩
        dsimp only
        rw [← lnLimbs_eq_biLimbs bVal, hbl1]
        sym =>
          fsteps
          ftactic =>
            refine wp_call_spec hToU64 ?_; dsimp only [vals, Arg.val]
            refine ⟨st, bVal, R, hwf, hdb, hm, ?_⟩
            dsimp only
            have hsat : lnToU64Sat bVal = BitVec.ofNat 64 bVal := by
              unfold lnToU64Sat; simp [hb64]
            rw [hsat]
            have hbvN : (BitVec.ofNat 64 bVal).toNat = bVal := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
            refine wp_call_spec hPowU64 ?_; dsimp only [vals, Arg.val]
            refine ⟨st, aVal, R, hwf, hda, by rwa [hbvN], by rwa [hbvN], by rwa [hbvN], hm, ?_⟩
            intro res st' m' hwf' hExt hlen' hne' hden' hm'
            dsimp only [wp]
            rw [hbvN] at hlen' hden'
            exact hQ res st' m' hwf' hExt hlen' hne' hden' hm'

/-! ## 5. `ln_from_le_limbs_wp` & `ln_to_le_limbs_wp` (`LeanMPZ` Interop) -/

theorem ln_from_le_limbs_wp (Γ : Env) (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnFromLeLimbsSpec xs m Q X → Func.wp Γ ln_from_le_limbs.body xs m Q X := by
  rintro ⟨pool, src, nlimbs, ⟨⟩⟩ m Q X
    ⟨st, srcXs, R, hwf, hlen, hmax, hlim, hfree, hm, hQ⟩
  dsimp only [Func.wp, ln_from_le_limbs, ln_from_le_limbs_body]
  sym =>
    fsteps
    · ftactic => exfalso; unfold biMaxLimbs at hmax; c0_grind
    · ftactic =>
        unfold BiPool.At at hm
        refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
        refine ⟨st, srcXs, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl, hlen,
          by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, ← lnLimbs_eq_biLimbs]
             exact hlim,
          by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte, ← lnLimbs_eq_biLimbs]
             exact hfree,
          ar_from_le_in hm, ?_⟩
        intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
        dsimp only [wp]
        simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
          ← lnLimbs_eq_biLimbs] at hlen' hden'
        refine hQ res st' m' hwf' hExt hlen' hne' hden' ?_
        unfold BiPool.At; rw [hExt.2.1, hscr']
        exact ar_from_le_out hm'

theorem ln_to_le_limbs_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec) :
    ∀ xs m Q X, lnToLeLimbsSpec xs m Q X → Func.wp Γ ln_to_le_limbs.body xs m Q X := by
  rintro ⟨pool, a, dst, dstCap, ⟨⟩⟩ m Q X
    ⟨st, aVal, dstXs, R, hwf, hda, hcapLe, hm, hOk, hTooSmall⟩
  obtain ⟨n, hnDef⟩ : ∃ k, k = lnLimbs aVal := ⟨_, rfl⟩
  have hnMax : n < biMaxLimbs := hnDef ▸ lnDenotes_limbs_lt_max hda
  have hnToNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnMax; omega)]
  rw [← hnDef] at hOk hTooSmall
  dsimp only [Func.wp, ln_to_le_limbs, ln_to_le_limbs_body]
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (aVal : Int), array64 dst dstXs ⋆ R, hwf, hda, ar_assoc_r hm, ?_⟩
  dsimp only
  rw [← lnLimbs_eq_biLimbs aVal, ← hnDef]
  sym =>
    fsteps
    · ftactic =>
        have hgt : dstCap.toNat < n := by
          have : dstCap.toNat < (BitVec.ofNat 64 n).toNat := by c0_grind
          omega
        exact hTooSmall hgt
    · ftactic =>
        have hle : n ≤ dstCap.toNat := by
          have : (BitVec.ofNat 64 n).toNat ≤ dstCap.toNat := by c0_grind
          omega
        have hn0 : n = 0 := by
          have h0 : BitVec.ofNat 64 n = 0#64 := by assumption
          have h1 := congrArg BitVec.toNat h0
          rw [hnToNat] at h1; exact h1
        have ha0 : aVal = 0 := by
          by_cases h0 : aVal = 0
          · exact h0
          · exfalso; have := lnLimbs_pos_of_ne_zero h0; omega
        have hret := hOk hle dstXs m rfl (by rw [hn0, ha0]; rfl)
          (fun hp => absurd hp (by omega)) hm
        change Q (0#64, ()) m
        simpa [hn0] using hret
    · ftactic =>
        have hle : n ≤ dstCap.toNat := by
          have : (BitVec.ofNat 64 n).toNat ≤ dstCap.toNat := by c0_grind
          omega
        unfold BiPool.At BiPool.LimbsAt at hm
        refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (aVal : Int), dstXs,
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R,
          hwf, hda, by rw [← lnLimbs_eq_biLimbs, ← hnDef]; omega,
          ar_to_le_in hm, ?_⟩
        intro dstXs' m' hlen' hval' htop' hm'
        dsimp only [wp]
        simp only [← lnLimbs_eq_biLimbs, ← hnDef, Int.natAbs_natCast] at hval' htop'
        refine hOk hle dstXs' m' hlen' hval' htop' ?_
        unfold BiPool.At BiPool.LimbsAt
        exact ar_to_le_out hm'

end

end LeanQbe.T.Std.BigNum.LeanNat.Proofs
