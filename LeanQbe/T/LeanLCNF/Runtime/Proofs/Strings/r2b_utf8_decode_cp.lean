/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_cp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.C0Step

/-!
# WP Soundness Proof for `r2b_utf8_decode_cp` (`Runtime.Proofs.Strings.r2b_utf8_decode_cp`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_steps))

@[local c0_load] private theorem r2b_c0_load_bytes_bv {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m) (hi : i.toNat < bs.length)
    (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i) = some (BitVec.ofNat 8 bs[i.toNat].toNat) :=
  r2_load_bytes_bv h hi hlen

private theorem bv8_decode2_eq (b0 b1 : UInt8) {sh6 m0 m1 : BitVec 64}
    (hm0 : m0.toNat = 31) (hm1 : m1.toNat = 63) (hsh6 : sh6.toNat = 6) :
    (((BitVec.setWidth 64 (BitVec.ofNat 8 b0.toNat) &&& m0) <<< sh6) |||
      (BitVec.setWidth 64 (BitVec.ofNat 8 b1.toNat) &&& m1)) =
      BitVec.ofNat 64 (((b0.toNat &&& 0x1f) <<< 6) ||| (b1.toNat &&& 0x3f)) := by
  apply BitVec.eq_of_toNat_eq
  have hm0' : m0 = BitVec.ofNat 64 31 := BitVec.eq_of_toNat_eq hm0
  have hm1' : m1 = BitVec.ofNat 64 63 := BitVec.eq_of_toNat_eq hm1
  rw [hm0', hm1', BitVec.shiftLeft_eq']
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, hsh6, bv8_zext_mask_eq]
  have ha1 : (b0.toNat &&& 31) <<< 6 < 2 ^ 64 := by
    have : b0.toNat &&& 31 ≤ 31 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  have ha2 : b1.toNat &&& 63 < 2 ^ 64 := by
    have : b1.toNat &&& 63 ≤ 63 := Nat.and_le_right; omega
  have hor := Nat.or_lt_two_pow (n := 64) ha1 ha2
  rw [Nat.mod_eq_of_lt ha1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hor]

private theorem bv8_decode3_eq (b0 b1 b2 : UInt8) {sh12 sh6 m0 m1 m2 : BitVec 64}
    (hm0 : m0.toNat = 15) (hm1 : m1.toNat = 63) (hm2 : m2.toNat = 63)
    (hsh12 : sh12.toNat = 12) (hsh6 : sh6.toNat = 6) :
    (((BitVec.setWidth 64 (BitVec.ofNat 8 b0.toNat) &&& m0) <<< sh12) |||
      ((BitVec.setWidth 64 (BitVec.ofNat 8 b1.toNat) &&& m1) <<< sh6) |||
      (BitVec.setWidth 64 (BitVec.ofNat 8 b2.toNat) &&& m2)) =
      BitVec.ofNat 64
        (((b0.toNat &&& 0x0f) <<< 12) ||| ((b1.toNat &&& 0x3f) <<< 6) |||
          (b2.toNat &&& 0x3f)) := by
  apply BitVec.eq_of_toNat_eq
  have hm0' : m0 = BitVec.ofNat 64 15 := BitVec.eq_of_toNat_eq hm0
  have hm1' : m1 = BitVec.ofNat 64 63 := BitVec.eq_of_toNat_eq hm1
  have hm2' : m2 = BitVec.ofNat 64 63 := BitVec.eq_of_toNat_eq hm2
  rw [hm0', hm1', hm2', BitVec.shiftLeft_eq', BitVec.shiftLeft_eq']
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, hsh12, hsh6, bv8_zext_mask_eq]
  have ha1 : (b0.toNat &&& 15) <<< 12 < 2 ^ 64 := by
    have : b0.toNat &&& 15 ≤ 15 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  have ha2 : (b1.toNat &&& 63) <<< 6 < 2 ^ 64 := by
    have : b1.toNat &&& 63 ≤ 63 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  have ha3 : b2.toNat &&& 63 < 2 ^ 64 := by
    have : b2.toNat &&& 63 ≤ 63 := Nat.and_le_right; omega
  have hor1 := Nat.or_lt_two_pow (n := 64) ha1 ha2
  have hor2 := Nat.or_lt_two_pow (n := 64) hor1 ha3
  rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hor2]

private theorem bv8_decode4_eq (b0 b1 b2 b3 : UInt8) {sh18 sh12 sh6 m0 m1 m2 m3 : BitVec 64}
    (hm0 : m0.toNat = 7) (hm1 : m1.toNat = 63) (hm2 : m2.toNat = 63) (hm3 : m3.toNat = 63)
    (hsh18 : sh18.toNat = 18) (hsh12 : sh12.toNat = 12) (hsh6 : sh6.toNat = 6) :
    ((((BitVec.setWidth 64 (BitVec.ofNat 8 b0.toNat) &&& m0) <<< sh18) |||
        ((BitVec.setWidth 64 (BitVec.ofNat 8 b1.toNat) &&& m1) <<< sh12)) |||
      (((BitVec.setWidth 64 (BitVec.ofNat 8 b2.toNat) &&& m2) <<< sh6) |||
        (BitVec.setWidth 64 (BitVec.ofNat 8 b3.toNat) &&& m3))) =
      BitVec.ofNat 64
        (((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3f) <<< 12) |||
         ((b2.toNat &&& 0x3f) <<< 6) ||| (b3.toNat &&& 0x3f)) := by
  apply BitVec.eq_of_toNat_eq
  have hm0' : m0 = BitVec.ofNat 64 7 := BitVec.eq_of_toNat_eq hm0
  have hm1' : m1 = BitVec.ofNat 64 63 := BitVec.eq_of_toNat_eq hm1
  have hm2' : m2 = BitVec.ofNat 64 63 := BitVec.eq_of_toNat_eq hm2
  have hm3' : m3 = BitVec.ofNat 64 63 := BitVec.eq_of_toNat_eq hm3
  rw [hm0', hm1', hm2', hm3', BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', BitVec.shiftLeft_eq']
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, hsh18, hsh12, hsh6, bv8_zext_mask_eq]
  have ha1 : (b0.toNat &&& 7) <<< 18 < 2 ^ 64 := by
    have : b0.toNat &&& 7 ≤ 7 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  have ha2 : (b1.toNat &&& 63) <<< 12 < 2 ^ 64 := by
    have : b1.toNat &&& 63 ≤ 63 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  have ha3 : (b2.toNat &&& 63) <<< 6 < 2 ^ 64 := by
    have : b2.toNat &&& 63 ≤ 63 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]; omega
  have ha4 : b3.toNat &&& 63 < 2 ^ 64 := by
    have : b3.toNat &&& 63 ≤ 63 := Nat.and_le_right; omega
  have hor1 := Nat.or_lt_two_pow (n := 64) ha1 ha2
  have hor' : ((b0.toNat &&& 7) <<< 18 ||| (b1.toNat &&& 63) <<< 12 |||
      (b2.toNat &&& 63) <<< 6 ||| b3.toNat &&& 63) < 2 ^ 64 :=
    Nat.or_lt_two_pow (n := 64) (Nat.or_lt_two_pow (n := 64) hor1 ha3) ha4
  rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt ha3,
    BitVec.toNat_ofNat, ← Nat.or_assoc, Nat.mod_eq_of_lt hor']

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_decode_cp`. -/
public theorem r2b_utf8_decode_cp_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8DecodeCpSpec xs m Q X →
      Func.wp Γ r2b_utf8_decode_cp_body xs m Q X := by
  intro ⟨data, sz, idx, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_decode_cp_body, r2bUtf8DecodeCpSpec] at hPre ⊢
  rcases hPre with ⟨bs, R, hLen, hm, hQ⟩
  unfold utf8DecodeCpAt at hQ
  by_cases hge : sz.toNat ≤ idx.toNat
  · rw [ite_eq_left (by omega)] at hQ
    r2b_steps
    exact hQ
  · rw [ite_eq_right (by omega)] at hQ
    have hlt : idx.toNat < bs.length := by omega
    rw [getElem!_pos bs idx.toNat hlt] at hQ
    have _ := r2_load_bytes_bv hm hlt (by omega)
    have hsub : (sz - idx).toNat = sz.toNat - idx.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
    have hsubRaw : (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 = sz.toNat - idx.toNat := by
      have := sz.isLt; omega
    by_cases h1 : (bs[idx.toNat].toNat &&& 0x80) = 0
    · have hc1 :
          (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [bv8_zext_mask_eq]; exact h1)
      simp only [h1, ↓reduceIte] at hQ
      have hres : BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) =
          BitVec.ofNat 64 bs[idx.toNat].toNat := by
        have hblt : bs[idx.toNat].toNat < 256 := bs[idx.toNat].toBitVec.isLt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt (by omega)]
      r2b_steps
      rw [hres]; exact hQ
    · have hc1 :
          (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 :=
        fun heq => h1 (by simpa [bv8_zext_mask_eq] using congrArg BitVec.toNat heq)
      by_cases hb0 : (bs[idx.toNat].toNat &&& 0xe0) = 0xc0
      · have hc2 :
            (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) = 192#64 :=
          BitVec.eq_of_toNat_eq (by rw [bv8_zext_mask_eq]; exact hb0)
        by_cases hlt1 : idx.toNat + 1 < bs.length
        · have hi1 : (idx + 1#64).toNat = idx.toNat + 1 := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hi1' : (idx + 1).toNat = idx.toNat + 1 := hi1
          have _ := r2b_c0_load_bytes_bv_addk hm (i := idx) (k := 1#64)
            (by rw [hi1]; exact hlt1) (by omega)
          rw [getElem!_pos bs (idx.toNat + 1) hlt1] at hQ
          simp only [h1, hb0, hlt1, ↓reduceIte] at hQ
          r2b_steps
          all_goals first
            | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
            | (exfalso; exact (by assumption : ¬ BitVec.setWidth 64 _ &&& 224#64 = 192#64) hc2)
            | (exfalso; first
                | (have hc : ¬ (1#64).toNat < (sz - idx).toNat := by assumption
                   rw [hsub] at hc; change ¬ 1 < sz.toNat - idx.toNat at hc; omega)
                | (have hc : ¬ BitVec.toNat (1 : BitVec 64) <
                       (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 := by assumption
                   rw [hsubRaw] at hc; change ¬ 1 < sz.toNat - idx.toNat at hc; omega))
            | (refine Eq.mp (congrArg (fun v => Q (v, ()) _) ?_) hQ
               simp only [hi1']
               have hdec := bv8_decode2_eq bs[idx.toNat] bs[idx.toNat + 1]
                 (sh6 := BitVec.signExtend 64 6#32) (m0 := 31#64) (m1 := 63#64)
                 (by decide) (by decide) (by decide)
               exact hdec.symm)
        · simp only [h1, hb0, hlt1, ↓reduceIte] at hQ
          r2b_steps
          all_goals first
            | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
            | (exfalso; exact (by assumption : ¬ BitVec.setWidth 64 _ &&& 224#64 = 192#64) hc2)
            | (exfalso; first
                | (have hc : (1#64).toNat < (sz - idx).toNat := by assumption
                   rw [hsub] at hc; change 1 < sz.toNat - idx.toNat at hc; omega)
                | (have hc : BitVec.toNat (1 : BitVec 64) <
                       (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 := by assumption
                   rw [hsubRaw] at hc; change 1 < sz.toNat - idx.toNat at hc; omega))
            | exact hQ
      · have hc2 :
            (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) ≠ 192#64 :=
          fun heq => hb0 (by simpa [bv8_zext_mask_eq] using congrArg BitVec.toNat heq)
        by_cases hb3 : (bs[idx.toNat].toNat &&& 0xf0) = 0xe0
        · have hc3 :
              (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) = 224#64 :=
            BitVec.eq_of_toNat_eq (by rw [bv8_zext_mask_eq]; exact hb3)
          by_cases hlt2 : idx.toNat + 2 < bs.length
          · have hi1 : (idx + 1#64).toNat = idx.toNat + 1 := by
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hi2 : (idx + 2#64).toNat = idx.toNat + 2 := by
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hi1' : (idx + 1).toNat = idx.toNat + 1 := hi1
            have hi2' : (idx + 2).toNat = idx.toNat + 2 := hi2
            have _ := r2b_c0_load_bytes_bv_addk hm (i := idx) (k := 1#64)
              (by rw [hi1]; omega) (by omega)
            have _ := r2b_c0_load_bytes_bv_addk hm (i := idx) (k := 2#64)
              (by rw [hi2]; exact hlt2) (by omega)
            rw [getElem!_pos bs (idx.toNat + 1) (by omega),
              getElem!_pos bs (idx.toNat + 2) hlt2] at hQ
            simp only [h1, hb0, hb3, hlt2, ↓reduceIte] at hQ
            r2b_steps
            all_goals first
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 224#64 = 192#64) |> hc2)
              | (exfalso; exact (by assumption : ¬ BitVec.setWidth 64 _ &&& 240#64 = 224#64) hc3)
              | (exfalso; first
                  | (have hc : ¬ (2#64).toNat < (sz - idx).toNat := by assumption
                     rw [hsub] at hc; change ¬ 2 < sz.toNat - idx.toNat at hc; omega)
                  | (have hc : ¬ BitVec.toNat (2 : BitVec 64) <
                         (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 := by assumption
                     rw [hsubRaw] at hc; change ¬ 2 < sz.toNat - idx.toNat at hc; omega))
              | (refine Eq.mp (congrArg (fun v => Q (v, ()) _) ?_) hQ
                 simp only [hi1', hi2']
                 have hdec := bv8_decode3_eq bs[idx.toNat] bs[idx.toNat + 1] bs[idx.toNat + 2]
                   (sh12 := BitVec.signExtend 64 12#32) (sh6 := BitVec.signExtend 64 6#32)
                   (m0 := 15#64) (m1 := 63#64) (m2 := 63#64)
                   (by decide) (by decide) (by decide) (by decide) (by decide)
                 first
                   | exact hdec.symm
                   | (rw [← BitVec.or_assoc]; exact hdec.symm)
                   | (rw [BitVec.or_assoc]; exact hdec.symm))
          · simp only [h1, hb0, hb3, hlt2, ↓reduceIte] at hQ
            r2b_steps
            all_goals first
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 224#64 = 192#64) |> hc2)
              | (exfalso; exact (by assumption : ¬ BitVec.setWidth 64 _ &&& 240#64 = 224#64) hc3)
              | (exfalso; first
                  | (have hc : (2#64).toNat < (sz - idx).toNat := by assumption
                     rw [hsub] at hc; change 2 < sz.toNat - idx.toNat at hc; omega)
                  | (have hc : BitVec.toNat (2 : BitVec 64) <
                         (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 := by assumption
                     rw [hsubRaw] at hc; change 2 < sz.toNat - idx.toNat at hc; omega))
              | exact hQ
        · have hc3 :
              (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) ≠ 224#64 :=
            fun heq => hb3 (by simpa [bv8_zext_mask_eq] using congrArg BitVec.toNat heq)
          by_cases hb4 : (bs[idx.toNat].toNat &&& 0xf8) = 0xf0
          · have hc4 :
                (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 248#64) = 240#64 :=
              BitVec.eq_of_toNat_eq (by rw [bv8_zext_mask_eq]; exact hb4)
            by_cases hlt3 : idx.toNat + 3 < bs.length
            · have hi1 : (idx + 1#64).toNat = idx.toNat + 1 := by
                simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hi2 : (idx + 2#64).toNat = idx.toNat + 2 := by
                simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hi3 : (idx + 3#64).toNat = idx.toNat + 3 := by
                simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hi1' : (idx + 1).toNat = idx.toNat + 1 := hi1
              have hi2' : (idx + 2).toNat = idx.toNat + 2 := hi2
              have hi3' : (idx + 3).toNat = idx.toNat + 3 := hi3
              have _ := r2b_c0_load_bytes_bv_addk hm (i := idx) (k := 1#64)
                (by rw [hi1]; omega) (by omega)
              have _ := r2b_c0_load_bytes_bv_addk hm (i := idx) (k := 2#64)
                (by rw [hi2]; omega) (by omega)
              have _ := r2b_c0_load_bytes_bv_addk hm (i := idx) (k := 3#64)
                (by rw [hi3]; exact hlt3) (by omega)
              rw [getElem!_pos bs (idx.toNat + 1) (by omega),
                getElem!_pos bs (idx.toNat + 2) (by omega),
                getElem!_pos bs (idx.toNat + 3) hlt3] at hQ
              simp only [h1, hb0, hb3, hb4, hlt3, ↓reduceIte] at hQ
              r2b_steps
              all_goals first
                | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
                | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 224#64 = 192#64) |> hc2)
                | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 240#64 = 224#64) |> hc3)
                | (exfalso
                   exact (by assumption : ¬ BitVec.setWidth 64 _ &&& 248#64 = 240#64) hc4)
                | (exfalso; first
                    | (have hc : ¬ (3#64).toNat < (sz - idx).toNat := by assumption
                       rw [hsub] at hc; change ¬ 3 < sz.toNat - idx.toNat at hc; omega)
                    | (have hc : ¬ BitVec.toNat (3 : BitVec 64) <
                           (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 := by assumption
                       rw [hsubRaw] at hc; change ¬ 3 < sz.toNat - idx.toNat at hc; omega))
                | (refine Eq.mp (congrArg (fun v => Q (v, ()) _) ?_) hQ
                   simp only [hi1', hi2', hi3']
                   have hdec := bv8_decode4_eq bs[idx.toNat] bs[idx.toNat + 1]
                     bs[idx.toNat + 2] bs[idx.toNat + 3]
                     (sh18 := BitVec.signExtend 64 18#32) (sh12 := BitVec.signExtend 64 12#32)
                     (sh6 := BitVec.signExtend 64 6#32)
                     (m0 := 7#64) (m1 := 63#64) (m2 := 63#64) (m3 := 63#64)
                     (by decide) (by decide) (by decide) (by decide)
                     (by decide) (by decide) (by decide)
                   exact hdec.symm)
            · simp only [h1, hb0, hb3, hb4, hlt3, ↓reduceIte] at hQ
              r2b_steps
              all_goals first
                | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
                | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 224#64 = 192#64) |> hc2)
                | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 240#64 = 224#64) |> hc3)
                | (exfalso
                   exact (by assumption : ¬ BitVec.setWidth 64 _ &&& 248#64 = 240#64) hc4)
                | (exfalso; first
                    | (have hc : (3#64).toNat < (sz - idx).toNat := by assumption
                       rw [hsub] at hc; change 3 < sz.toNat - idx.toNat at hc; omega)
                    | (have hc : BitVec.toNat (3 : BitVec 64) <
                           (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 := by assumption
                       rw [hsubRaw] at hc; change 3 < sz.toNat - idx.toNat at hc; omega))
                | exact hQ
          · have hc4 :
                (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 248#64) ≠ 240#64 :=
              fun heq => hb4 (by simpa [bv8_zext_mask_eq] using congrArg BitVec.toNat heq)
            simp only [h1, hb0, hb3, hb4, ↓reduceIte] at hQ
            r2b_steps
            all_goals first
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 128#64 = 0#64) |> hc1)
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 224#64 = 192#64) |> hc2)
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 240#64 = 224#64) |> hc3)
              | (exfalso; exact (by assumption : BitVec.setWidth 64 _ &&& 248#64 = 240#64) |> hc4)
              | exact hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
