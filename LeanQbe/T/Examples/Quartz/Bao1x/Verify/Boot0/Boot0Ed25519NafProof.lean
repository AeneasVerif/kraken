/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveClosed

/-!
# Phase-2B Tier 3B: Ed25519 Width-5 NAF & Odd-Multiple Lookup Table
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`:

1. `bao1xBoot0_scalar_naf5_correct` & `bao1xBoot0_scalar_naf5_canonical`
   (`0x6001_1882..0x6001_19ba`, 95 insns, **100% ZERO ASSUMPTIONS**, re-exported from
   `Boot0Ed25519NafBase`): width-5 digit validity & exact signed scalar reconstruction.
2. `bao1xBoot0_naf_table5_from_correct` & `bao1xBoot0_naf_table5_from_zeroAssump`
   (`0x6001_19ba..0x6001_1ad8`, 77 insns, **100% ZERO ASSUMPTIONS**):
   directly composes `bao1xBoot0_ed_as_projective_niels_correct`,
   `bao1xBoot0_proj_double_correct`, `bao1xBoot0_ed_add_niels_correct`,
   `bao1xBoot0_completedPoint_as_extended_gen`, and `bao1xBoot0_memcpy_aligned_correct`, proving
   all 8 `ProjectiveNielsPoint` entries `Ai[0..7]` represent `[P, 3P, 5P, 7P, 9P, 11P, 13P, 15P]`
   (`extToProjNiels (edOddMul P j)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Table Entry Slice / Update Helpers & Verified Traces -/

/-- Entry-level specification predicate for entry `j < 8` of a flat 320-word `NafLookupTable5`. -/
@[expose] def NafTable5EntryOk (P : ExtPoint) (w : Nat → BitVec 32) (j : Nat) : Prop :=
  let N := extToProjNiels (edOddMul P j)
  feVal (nafEntryAt w j 0) % p25519 = N.YpX ∧
  feVal (nafEntryAt w j 1) % p25519 = N.YmX ∧
  feVal (nafEntryAt w j 2) % p25519 = N.Z ∧
  feVal (nafEntryAt w j 3) % p25519 = N.T2d ∧
  Fe2625Bnd (2 ^ 27) (nafEntryAt w j 0) ∧
  Fe2625Bnd (2 ^ 26) (nafEntryAt w j 1) ∧
  Fe2625Bnd (2 ^ 26) (nafEntryAt w j 2) ∧
  Fe2625Bnd (2 ^ 26) (nafEntryAt w j 3)

private def tblSetEntry (w : Nat → BitVec 32) (j : Nat) (eW : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun i => if 40 * j ≤ i ∧ i < 40 * (j + 1) then eW (i - 40 * j) else w i

/-- Split any entry `j < 8` out of a 320-word `NafLookupTable5` buffer as a 40-word
`ExtPointRegion` plus prefix/suffix remainders (for both table construction and `verify_raw`). -/
theorem nafTable5_split_entry (base : BitVec 32) (j : Nat) (hj : j < 8) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base 320 w).asSep =
      (CryptoRegionV2.word base (40 * j) w).asSep ⋆
      ExtPointRegion (base + BitVec.ofNat 32 (160 * j))
        (nafEntryAt w j 0) (nafEntryAt w j 1) (nafEntryAt w j 2) (nafEntryAt w j 3) ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
        (fun i => w (40 * (j + 1) + i))).asSep := by
  have h1 : 320 = 40 * j + (40 + 40 * (7 - j)) := by omega
  conv => lhs; rw [h1]
  rw [wordRegionV2_split_at base (40 * j) (40 + 40 * (7 - j)) w (by omega),
      wordRegionV2_split_at (base + BitVec.ofNat 32 (4 * (40 * j))) 40 (40 * (7 - j))
        (fun i => w (40 * j + i)) (by omega)]
  have hO1 : BitVec.ofNat 32 (4 * (40 * j)) = BitVec.ofNat 32 (160 * j) := by
    congr 1; omega
  have hO2 : base + BitVec.ofNat 32 (160 * j) + BitVec.ofNat 32 (4 * 40) =
      base + BitVec.ofNat 32 (160 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 160 * j + 4 * 40 = 160 * (j + 1) by omega]
  rw [hO1, hO2, word40_eq_extPointRegion]
  have hSfx : (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
      (fun i => w (40 * j + (40 + i)))).asSep =
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
        (fun i => w (40 * (j + 1) + i))).asSep :=
    wordRegionV2_congr _ _ _ _ (fun i _ => by congr 1; omega)
  rw [hSfx]
  have hExt : ExtPointRegion (base + BitVec.ofNat 32 (160 * j))
      (fun i => w (40 * j + i)) (fun i => w (40 * j + (10 + i)))
      (fun i => w (40 * j + (20 + i))) (fun i => w (40 * j + (30 + i))) =
      ExtPointRegion (base + BitVec.ofNat 32 (160 * j))
        (nafEntryAt w j 0) (nafEntryAt w j 1) (nafEntryAt w j 2) (nafEntryAt w j 3) := by
    unfold ExtPointRegion nafEntryAt
    rw [wordRegionV2_congr (base + BitVec.ofNat 32 (160 * j)) 10
          (fun i => w (40 * j + i)) (fun i => w (40 * j + 10 * 0 + i))
          (fun i _ => by simp only [Nat.mul_zero, Nat.add_zero]),
        wordRegionV2_congr (base + BitVec.ofNat 32 (160 * j) + 40#32) 10
          (fun i => w (40 * j + (10 + i))) (fun i => w (40 * j + 10 * 1 + i))
          (fun i _ => by congr 1; omega),
        wordRegionV2_congr (base + BitVec.ofNat 32 (160 * j) + 80#32) 10
          (fun i => w (40 * j + (20 + i))) (fun i => w (40 * j + 10 * 2 + i))
          (fun i _ => by congr 1; omega),
        wordRegionV2_congr (base + BitVec.ofNat 32 (160 * j) + 120#32) 10
          (fun i => w (40 * j + (30 + i))) (fun i => w (40 * j + 10 * 3 + i))
          (fun i _ => by congr 1; omega)]
  rw [hExt]; ac_rfl

private theorem tbl320_split_word (base : BitVec 32) (j : Nat) (hj : j < 8)
    (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base 320 w).asSep =
      (CryptoRegionV2.word base (40 * j) w).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * j)) 40 (fun i => w (40 * j + i))).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
        (fun i => w (40 * (j + 1) + i))).asSep := by
  have h1 : 320 = 40 * j + (40 + 40 * (7 - j)) := by omega
  conv => lhs; rw [h1]
  rw [wordRegionV2_split_at base (40 * j) (40 + 40 * (7 - j)) w (by omega),
      wordRegionV2_split_at (base + BitVec.ofNat 32 (4 * (40 * j))) 40 (40 * (7 - j))
        (fun i => w (40 * j + i)) (by omega)]
  have hO1 : BitVec.ofNat 32 (4 * (40 * j)) = BitVec.ofNat 32 (160 * j) := by congr 1; omega
  have hO2 : base + BitVec.ofNat 32 (160 * j) + BitVec.ofNat 32 (4 * 40) =
      base + BitVec.ofNat 32 (160 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 160 * j + 4 * 40 = 160 * (j + 1) by omega]
  rw [hO1, hO2, wordRegionV2_congr _ (40 * (7 - j)) _ (fun i => w (40 * (j + 1) + i))
        (fun i _ => by congr 1; omega)]
  ac_rfl

private theorem tbl320_glue_set (base : BitVec 32) (j : Nat) (hj : j < 8)
    (w eW : Nat → BitVec 32) :
    (CryptoRegionV2.word base (40 * j) w).asSep ⋆
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * j)) 40 eW).asSep ⋆
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
      (fun i => w (40 * (j + 1) + i))).asSep =
      (CryptoRegionV2.word base 320 (tblSetEntry w j eW)).asSep := by
  rw [tbl320_split_word base j hj (tblSetEntry w j eW)]
  rw [wordRegionV2_congr base (40 * j) w (tblSetEntry w j eW) (fun i hi => by
        dsimp only [tblSetEntry]; simp only [show ¬ (40 * j ≤ i ∧ i < 40 * (j + 1)) by omega,
          ↓reduceIte]),
      wordRegionV2_congr (base + BitVec.ofNat 32 (160 * j)) 40 eW
        (fun i => tblSetEntry w j eW (40 * j + i)) (fun i hi => by
        dsimp only [tblSetEntry]
        simp only [show 40 * j ≤ 40 * j + i by omega, show 40 * j + i < 40 * (j + 1) by omega,
          and_self, ↓reduceIte, show 40 * j + i - 40 * j = i by omega]),
      wordRegionV2_congr (base + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
        (fun i => w (40 * (j + 1) + i)) (fun i => tblSetEntry w j eW (40 * (j + 1) + i))
        (fun i hi => by
        dsimp only [tblSetEntry]; simp only [show ¬ (40 * j ≤ 40 * (j + 1) + i ∧
          40 * (j + 1) + i < 40 * (j + 1)) by omega, ↓reduceIte])]

private theorem nafEntryAt_tblSetEntry_same (w eW : Nat → BitVec 32) (j k i : Nat)
    (hk : k < 4) (hi : i < 10) :
    nafEntryAt (tblSetEntry w j eW) j k i = eW (10 * k + i) := by
  unfold nafEntryAt tblSetEntry
  simp only [show 40 * j ≤ 40 * j + 10 * k + i by omega,
    show 40 * j + 10 * k + i < 40 * (j + 1) by omega, and_self, ↓reduceIte,
    show 40 * j + 10 * k + i - 40 * j = 10 * k + i by omega]

private theorem nafEntryAt_tblSetEntry_ne (w eW : Nat → BitVec 32) (j j' k i : Nat)
    (hne : j' ≠ j) (hk : k < 4) (hi : i < 10) :
    nafEntryAt (tblSetEntry w j eW) j' k i = nafEntryAt w j' k i := by
  unfold nafEntryAt tblSetEntry
  simp only [show ¬ (40 * j ≤ 40 * j' + 10 * k + i ∧ 40 * j' + 10 * k + i < 40 * (j + 1))
    by omega, ↓reduceIte]

private theorem extPointRegion_eq_word40 (p : BitVec 32) (a b c d : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32, ExtPointRegion p a b c d = (CryptoRegionV2.word p 40 w).asSep ∧
      (∀ i < 10, w i = a i) ∧ (∀ i < 10, w (10 + i) = b i) ∧
      (∀ i < 10, w (20 + i) = c i) ∧ (∀ i < 10, w (30 + i) = d i) := by
  let w : Nat → BitVec 32 := fun i =>
    if i < 10 then a i else if i < 20 then b (i - 10)
    else if i < 30 then c (i - 20) else d (i - 30)
  refine ⟨w, ?_, fun i hi => by dsimp only [w]; simp [hi],
    fun i hi => by dsimp only [w]; simp [show ¬ 10 + i < 10 by omega, show 10 + i < 20 by omega],
    fun i hi => by dsimp only [w]; simp [show ¬ 20 + i < 10 by omega, show ¬ 20 + i < 20 by omega,
      show 20 + i < 30 by omega],
    fun i hi => by dsimp only [w]; simp [show ¬ 30 + i < 10 by omega, show ¬ 30 + i < 20 by omega,
      show ¬ 30 + i < 30 by omega]⟩
  rw [word40_eq_extPointRegion]; unfold ExtPointRegion
  rw [wordRegionV2_congr p 10 a w (fun i hi => by dsimp only [w]; simp [hi]),
      wordRegionV2_congr (p + 40#32) 10 b (fun i => w (10 + i)) (fun i hi => by
        dsimp only [w]; simp [show ¬ 10 + i < 10 by omega, show 10 + i < 20 by omega]),
      wordRegionV2_congr (p + 80#32) 10 c (fun i => w (20 + i)) (fun i hi => by
        dsimp only [w]; simp [show ¬ 20 + i < 10 by omega, show ¬ 20 + i < 20 by omega,
          show 20 + i < 30 by omega]),
      wordRegionV2_congr (p + 120#32) 10 d (fun i => w (30 + i)) (fun i hi => by
        dsimp only [w]; simp [show ¬ 30 + i < 10 by omega, show ¬ 30 + i < 20 by omega,
          show ¬ 30 + i < 30 by omega])]

private noncomputable def tr_tbl_0 : List (BitVec 32 × Nat × Operation) := [
  (0x600119ba#32, 4, .ADDI .sp .sp (.int64 (-1952))),
  (0x600119be#32, 4, .SW .ra ⟨.sp, (.int64 1948)⟩),
  (0x600119c2#32, 4, .SW .s0 ⟨.sp, (.int64 1944)⟩),
  (0x600119c6#32, 4, .SW .s1 ⟨.sp, (.int64 1940)⟩),
  (0x600119ca#32, 4, .SW .s2 ⟨.sp, (.int64 1936)⟩),
  (0x600119ce#32, 4, .SW .s3 ⟨.sp, (.int64 1932)⟩), (0x600119d2#32, 2, .ADD .s3 .x0 .a1),
  (0x600119d4#32, 2, .ADD .s2 .x0 .a0), (0x600119d6#32, 4, .ADDI .a0 .sp (.int64 1772)),
  (0x600119da#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x600119de#32, 4, .JALR .ra .ra (.int64 1958))
]
private noncomputable def tr_tbl_l1_init : List (BitVec 32 × Nat × Operation) := [
  (0x600119e2#32, 2, .ADDI .s0 .sp (.int64 12)), (0x600119e4#32, 4, .ADDI .s1 .sp (.int64 1292))
]
private noncomputable def tr_tbl_l1_call : List (BitVec 32 × Nat × Operation) := [
  (0x600119e8#32, 4, .ADDI .a1 .sp (.int64 1772)), (0x600119ec#32, 4, .ADDI .a2 .x0 (.int64 160)),
  (0x600119f0#32, 2, .ADD .a0 .x0 .s0), (0x600119f2#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x600119f6#32, 4, .JALR .ra .ra (.int64 1026))
]
private noncomputable def tr_tbl_l1_inc : List (BitVec 32 × Nat × Operation) := [
  (0x600119fa#32, 4, .ADDI .s0 .s0 (.int64 160))
]
private noncomputable def tr_tbl_cp1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011a02#32, 4, .ADDI .a1 .s3 (.int64 40)), (0x60011a06#32, 4, .ADDI .a0 .sp (.int64 1652)),
  (0x60011a0a#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x60011a0e#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011a12#32, 4, .JALR .ra .ra (.int64 998))
]
private noncomputable def tr_tbl_cp2 : List (BitVec 32 × Nat × Operation) := [
  (0x60011a16#32, 4, .ADDI .a1 .s3 (.int64 80)), (0x60011a1a#32, 4, .ADDI .a0 .sp (.int64 1692)),
  (0x60011a1e#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x60011a22#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011a26#32, 4, .JALR .ra .ra (.int64 978))
]
private noncomputable def tr_tbl_cp3 : List (BitVec 32 × Nat × Operation) := [
  (0x60011a2a#32, 4, .ADDI .a0 .sp (.int64 1612)), (0x60011a2e#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60011a32#32, 2, .ADD .a1 .x0 .s3), (0x60011a34#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011a38#32, 4, .JALR .ra .ra (.int64 960))
]
private noncomputable def tr_tbl_dbl : List (BitVec 32 × Nat × Operation) := [
  (0x60011a3c#32, 4, .ADDI .a0 .sp (.int64 1772)), (0x60011a40#32, 4, .ADDI .a1 .sp (.int64 1612)),
  (0x60011a44#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x60011a48#32, 4, .JALR .ra .ra (.int64 960))
]
private noncomputable def tr_tbl_ext1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011a4c#32, 4, .ADDI .a0 .sp (.int64 1292)), (0x60011a50#32, 4, .ADDI .a1 .sp (.int64 1772)),
  (0x60011a54#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x60011a58#32, 4, .JALR .ra .ra (.int64 1302))
]
private noncomputable def tr_tbl_l2_init : List (BitVec 32 × Nat × Operation) := [
  (0x60011a5c#32, 2, .ADDI .s1 .sp (.int64 12)), (0x60011a5e#32, 4, .ADDI .s0 .sp (.int64 1132))
]
private noncomputable def tr_tbl_l2_add : List (BitVec 32 × Nat × Operation) := [
  (0x60011a62#32, 4, .ADDI .a0 .sp (.int64 1772)), (0x60011a66#32, 4, .ADDI .a1 .sp (.int64 1292)),
  (0x60011a6a#32, 2, .ADD .a2 .x0 .s1), (0x60011a6c#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x60011a70#32, 4, .JALR .ra .ra (.int64 440))
]
private noncomputable def tr_tbl_l2_ext : List (BitVec 32 × Nat × Operation) := [
  (0x60011a74#32, 4, .ADDI .a0 .sp (.int64 1612)), (0x60011a78#32, 4, .ADDI .a1 .sp (.int64 1772)),
  (0x60011a7c#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x60011a80#32, 4, .JALR .ra .ra (.int64 1262))
]
private noncomputable def tr_tbl_l2_niels : List (BitVec 32 × Nat × Operation) := [
  (0x60011a84#32, 4, .ADDI .a0 .sp (.int64 1452)), (0x60011a88#32, 4, .ADDI .a1 .sp (.int64 1612)),
  (0x60011a8c#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x60011a90#32, 4, .JALR .ra .ra (.int64 1780))
]
private noncomputable def tr_tbl_l2_cp : List (BitVec 32 × Nat × Operation) := [
  (0x60011a94#32, 4, .ADDI .s1 .s1 (.int64 160)), (0x60011a98#32, 4, .ADDI .a1 .sp (.int64 1452)),
  (0x60011a9c#32, 4, .ADDI .a2 .x0 (.int64 160)), (0x60011aa0#32, 2, .ADD .a0 .x0 .s1),
  (0x60011aa2#32, 4, .AUIPC .ra (.int64 0x2)), (0x60011aa6#32, 4, .JALR .ra .ra (.int64 850))
]
private noncomputable def tr_tbl_out : List (BitVec 32 × Nat × Operation) := [
  (0x60011aae#32, 2, .ADDI .a1 .sp (.int64 12)), (0x60011ab0#32, 4, .ADDI .a2 .x0 (.int64 1280)),
  (0x60011ab4#32, 2, .ADD .a0 .x0 .s2), (0x60011ab6#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011aba#32, 4, .JALR .ra .ra (.int64 830))
]
private noncomputable def tr_tbl_epi : List (BitVec 32 × Nat × Operation) := [
  (0x60011abe#32, 4, .LW .ra ⟨.sp, (.int64 1948)⟩),
  (0x60011ac2#32, 4, .LW .s0 ⟨.sp, (.int64 1944)⟩),
  (0x60011ac6#32, 4, .LW .s1 ⟨.sp, (.int64 1940)⟩),
  (0x60011aca#32, 4, .LW .s2 ⟨.sp, (.int64 1936)⟩),
  (0x60011ace#32, 4, .LW .s3 ⟨.sp, (.int64 1932)⟩), (0x60011ad2#32, 4, .ADDI .sp .sp (.int64 1952))
]

private theorem chk_tbl_all :
    boot0CheckTrace tr_tbl_0 ∧ boot0CheckTrace tr_tbl_l1_init ∧
    boot0CheckTrace tr_tbl_l1_call ∧ boot0CheckTrace tr_tbl_l1_inc ∧
    boot0CheckTrace tr_tbl_cp1 ∧ boot0CheckTrace tr_tbl_cp2 ∧ boot0CheckTrace tr_tbl_cp3 ∧
    boot0CheckTrace tr_tbl_dbl ∧ boot0CheckTrace tr_tbl_ext1 ∧
    boot0CheckTrace tr_tbl_l2_init ∧ boot0CheckTrace tr_tbl_l2_add ∧
    boot0CheckTrace tr_tbl_l2_ext ∧ boot0CheckTrace tr_tbl_l2_niels ∧
    boot0CheckTrace tr_tbl_l2_cp ∧ boot0CheckTrace tr_tbl_out ∧ boot0CheckTrace tr_tbl_epi ∧
    boot0FetchDecode 0x600119fe#32 = some (4, ⟨.BNE .s0 .s1 (.int64 (-22))⟩) ∧
    boot0FetchDecode 0x60011aaa#32 = some (4, ⟨.BNE .s1 .s0 (.int64 (-72))⟩) ∧
    boot0FetchDecode 0x60011ad6#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 2. Compositional `CurveAt` Step Combinators for `NafLookupTable5::from` -/

private theorem curveCalleeRegs_of_rvCalleeSaved {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) :
    ∀ r ∈ curveCalleeRegs, rf1.get r = rf2.get r := by
  intro r hr; apply h r
  simp only [curveCalleeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]

/-- ZERO-ASSUMPTION aligned `memcpy` step combinator for any `nWords ≥ 4` (40B, 160B, 1280B). -/
private theorem stepMemcpyN {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pD pS pc0 : BitVec 32} {calWords nW : Nat}
    {cW dInit sW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hNGe : 4 ≤ nW) (hLe : 4 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hDAl : pD.toNat % 4 = 0) (hDNW : pD.toNat + 4 * nW < 2 ^ 32)
    (hSAl : pS.toNat % 4 = 0) (hSNW : pS.toNat + 4 * nW < 2 ^ 32)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pD nW dInit).asSep ⋆ (CryptoRegionV2.word pS nW sW).asSep ⋆ fr)
    (hA0e : a0e = pD) (hA1e : a1e = pS)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMCPY (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      (raC, a0e, a1e, BitVec.ofNat 32 (4 * nW))) :
    ∃ (s' : MmioState 32) (cW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pD nW sW).asSep ⋆ (CryptoRegionV2.word pS nW sW).asSep ⋆ fr) := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_MEMCPY _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw (by decide : 0 < 4) (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', hB2, hL2, hPc2, _, hSp2, hC2, hM2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 4) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) pD pS raC nW
      (fun i => cW (calWords - 4 + i)) dInit sW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hNGe hVT.1 hVT.2 hDAl hDNW hSAl hSNW hM1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 4 then cW i else tW' (i - (calWords - 4))
  refine ⟨s2, cW', ⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved hC2)).trans hC1, ?_⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (by have := hVC.2; omega), sep_rot3]
  exact hM2

/-- Direct `EdwardsPoint::as_projective_niels` (`0x6001_1180`) step combinator. -/
private theorem stepAsProjNiels {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 28 ≤ calWords ∧ cb.subStack + 28 ≤ calWords ∧ 252 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVI : ExtPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_ED_AS_PROJ_NIELS (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let N := extToProjNiels ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    ∃ (s' : MmioState 32) (cW' ypxW ymxW zOutW t2dW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO ypxW ymxW zOutW t2dW ⋆ ExtPointRegion pIn xW yW zW tW ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr) ∧
      feVal ypxW % p25519 = N.YpX ∧ feVal ymxW % p25519 = N.YmX ∧
      feVal zOutW % p25519 = N.Z ∧ feVal t2dW % p25519 = N.T2d ∧
      Fe2625Bnd (2 ^ 27) ypxW ∧ Fe2625Bnd (2 ^ 26) ymxW ∧
      Fe2625Bnd (2 ^ 26) zOutW ∧ Fe2625Bnd (2 ^ 26) t2dW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_ED_AS_PROJ_NIELS _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨hVL, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 28) (calW := cW) (by omega) hVC
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 28 + 28)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by congr 2; omega
  rw [hSpEq] at hM1
  have hM1' : s1.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal (calWords - 28) cW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 28))) 28
        (fun i => cW (calWords - 28 + i))).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr := by
    refine Eq.mp (congrFun ?_ _) hM1; ac_rfl
  obtain ⟨_, s2, loW', hiW', ypxW, ymxW, zOutW, t2dW, hB2, hL2, hPc2, hSp2, hC2, hM2,
          hYp, hYm, hZ, hT, hBYp, hBYm, hBZ', hBT'⟩ :=
    bao1xBoot0_ed_as_projective_niels_correct env cb (calWords - 28)
      ⟨by omega, by omega, by omega⟩ s1 fr spCal pO pIn cW (fun i => cW (calWords - 28 + i))
      o0 o1 o2 o3 xW yW zW tW raC hPc1 (hSp1.trans hSp'.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVI hBX hBY hBZ hBT hM1'
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 28 then loW' i else hiW' (i - (calWords - 28))
  refine ⟨s2, cW', ypxW, ymxW, zOutW, t2dW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2,
    hSp2.trans hSp', (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩,
    hYp, hYm, hZ, hT, hBYp, hBYm, hBZ', hBT'⟩
  rw [← glue_top_stack (spCal := spCal) loW' hiW' (by omega) (by have := hVC.2; omega)]
  refine Eq.mp (congrFun ?_ _) hM2; ac_rfl

/-- Direct `ProjectivePoint::double` (`0x6001_0e04`) step combinator exposing all 4 coordinates. -/
private theorem stepDouble4 {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 88 ≤ calWords ∧ cb.subStack + 88 ≤ calWords ∧ 156 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVI : ProjPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_PROJ_DOUBLE (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let D := edPointDouble ⟨feVal xW, feVal yW, feVal zW, 0⟩
    ∃ (s' : MmioState 32) (cW' cxW cyW czW ctW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO cxW cyW czW ctW ⋆ ProjPointRegion pIn xW yW zW ⋆ fr) ∧
      feMul (feVal cxW) (feVal ctW) = feMul (p25519 - 1) D.X ∧
      feMul (feVal cyW) (feVal czW) = feMul (p25519 - 1) D.Y ∧
      feMul (feVal czW) (feVal ctW) = feMul (p25519 - 1) D.Z ∧
      feMul (feVal cxW) (feVal cyW) = feMul (p25519 - 1) D.T ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_PROJ_DOUBLE _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨hVL, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 88) (calW := cW) (by omega) hVC
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 88 + 88)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by congr 2; omega
  rw [hSpEq] at hM1
  have hM1' : s1.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal (calWords - 88) cW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 88))) 88
        (fun i => cW (calWords - 88 + i))).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ fr := by
    refine Eq.mp (congrFun ?_ _) hM1; ac_rfl
  obtain ⟨_, s2, loW', hiW', cxW, cyW, czW, ctW, hB2, hL2, hPc2, hSp2, hC2, hM2,
          hX, hY, hZ, hT, _, hBX', hBY', hBZ', hBT'⟩ :=
    bao1xBoot0_proj_double_correct env cb (calWords - 88) ⟨by omega, by omega, by omega⟩ s1 fr
      spCal pO pIn cW (fun i => cW (calWords - 88 + i)) o0 o1 o2 o3 xW yW zW raC hPc1
      (hSp1.trans hSp'.symm) (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVI hBX hBY hBZ hM1'
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 88 then loW' i else hiW' (i - (calWords - 88))
  refine ⟨s2, cW', cxW, cyW, czW, ctW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2,
    hSp2.trans hSp', (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩,
    hX, hY, hZ, hT, hBX', hBY', hBZ', hBT'⟩
  rw [← glue_top_stack (spCal := spCal) loW' hiW' (by omega) (by have := hVC.2; omega)]
  refine Eq.mp (congrFun ?_ _) hM2; ac_rfl

/-- Direct `EdwardsPoint::add(ProjectiveNielsPoint)` (`0x6001_0c24`) step combinator. -/
private theorem stepAddNiels {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pP pQ pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32} {Q : ExtPoint}
    {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 96 ≤ calWords ∧ cb.subStack + 96 ≤ calWords ∧ 320 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hA0e : a0e = pO) (hA1e : a1e = pP) (hA2e : a2e = pQ)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_ED_ADD_NIELS (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, a2e)) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (s' : MmioState 32) (cW' cxW cyW czW ctW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
         ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr) ∧
      (⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩ : CurveCompletedPoint).toExtended =
        edPointAdd P Q ∧
      Fe2625Bnd (2 ^ 26) cxW ∧ Fe2625Bnd (2 ^ 27) cyW ∧
      Fe2625Bnd (3 * 2 ^ 26) czW ∧ Fe2625Bnd (2 ^ 26) ctW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_ED_ADD_NIELS _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨hVL, hVT, hSpT, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 96) (calW := cW) (by omega) hVC
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 96 + 96)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by congr 2; omega
  rw [hSpEq] at hM1
  have hM1' : s1.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal (calWords - 96) cW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 96))) 96
        (fun i => cW (calWords - 96 + i))).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr := by
    refine Eq.mp (congrFun ?_ _) hM1; ac_rfl
  obtain ⟨_, s2, loW', hiW', cxW, cyW, czW, ctW, hB2, hL2, hPc2, hSp2, hC2, hM2,
          hExt, hBX', hBY', hBZ', hBT'⟩ :=
    bao1xBoot0_ed_add_niels_correct env cb (calWords - 96) ⟨by omega, by omega, by omega⟩ s1 fr
      spCal pO pP pQ cW (fun i => cW (calWords - 96 + i)) o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3
      Q raC hPc1 (hSp1.trans hSp'.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVP hVQ
      hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3 hM1'
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 96 then loW' i else hiW' (i - (calWords - 96))
  refine ⟨s2, cW', cxW, cyW, czW, ctW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2,
    hSp2.trans hSp', (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩,
    hExt, hBX', hBY', hBZ', hBT'⟩
  rw [← glue_top_stack (spCal := spCal) loW' hiW' (by omega) (by have := hVC.2; omega)]
  refine Eq.mp (congrFun ?_ _) hM2; ac_rfl

/-- Wide-input `CompletedPoint::as_extended` (`0x6001_0f6a`) step combinator. -/
private theorem stepAsExtWide {env : MmioEnv 32} (asExt : CompletedAsExtWideContract env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32} {c0 : CurveCal12} {M : Mem 32 → Prop}
    (fr : Mem 32 → Prop) (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : asExt.stackWords ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVI : ExtPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 27) yW)
    (hBZ : Fe2625Bnd (3 * 2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_COMPLETED_AS_EXT (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' exW eyW ezW etW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO exW eyW ezW etW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr) ∧
      feVal exW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal eyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal ezW % p25519 = feMul (feVal zW) (feVal tW) ∧
      feVal etW % p25519 = feMul (feVal xW) (feVal yW) ∧
      Fe2625Bnd (2 ^ 26) exW ∧ Fe2625Bnd (2 ^ 26) eyW ∧
      Fe2625Bnd (2 ^ 26) ezW ∧ Fe2625Bnd (2 ^ 26) etW := by
  obtain ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩ :=
    aluStep_curveAt tr hChk _ PC_COMPLETED_AS_EXT _ c1 _ (hAt.reframe hMF) hRun
  obtain ⟨_, hVT, hSpT, hSpEq⟩ := carve_top_stack_nw asExt.hPos (calW := cW) hLe hVC
  rw [hSpEq, sep_rot3] at hM1
  obtain ⟨_, s2, tW', exW, eyW, ezW, etW, hB2, hL2, hPc2, hSp2, hC2, hM2,
          hX, hY, hZ, hT, hBX', hBY', hBZ', hBT'⟩ :=
    asExt.sound s1 ((CryptoRegionV2.word spCal (calWords - asExt.stackWords) cW).asSep ⋆ fr)
      _ pO pIn _ o0 o1 o2 o3 xW yW zW tW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT.toValid hVO hVI hBX hBY hBZ hBT hM1
  let cW' : Nat → BitVec 32 := fun i =>
    if i < calWords - asExt.stackWords then cW i else tW' (i - (calWords - asExt.stackWords))
  refine ⟨s2, cW', exW, eyW, ezW, etW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2,
    hSp2.trans hSpT, (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩,
    hX, hY, hZ, hT, hBX', hBY', hBZ', hBT'⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (by have := hVC.2; omega), sep_rot3]
  exact hM2

/-! ## 3. Loop 1 (Init) & Loop 2 (Odd Multiples `[1P..15P]`) of `NafLookupTable5::from` -/

/-- Init loop (`0x6001_19e8 → 0x6001_1a02`): copies `n0W` (`extToProjNiels P`) into all 8
slots `Ai[0..7]` via 8 iterations of `memcpy(spF + 12 + 160*j, spF + 1772, 160)`. -/
private theorem naf_tbl_init_loop (env : MmioEnv 32) {st0 : MmioState 32}
    {spCal : BitVec 32} {calWords : Nat} {cBase : CurveCal12}
    {n0W : Nat → BitVec 32} {fr : Mem 32 → Prop}
    (hCal : 4 ≤ calWords) (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 488) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∀ (rem j : Nat) (s : MmioState 32) (cW tblW : Nat → BitVec 32),
      j < 8 → 8 - j = rem →
      CurveAt env st0 s 0x6001_19e8#32 spF
        { cBase with s0 := spF + 12#32 + BitVec.ofNat 32 (160 * j), s1 := spF + 1292#32 }
        ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
         (CryptoRegionV2.word (spF + 12#32) 320 tblW).asSep ⋆
         (CryptoRegionV2.word (spF + 1772#32) 40 n0W).asSep ⋆ fr) →
      (∀ k < j, ∀ i < 40, tblW (40 * k + i) = n0W i) →
      ∃ (s' : MmioState 32) (cW' tblW' : Nat → BitVec 32),
        CurveAt env st0 s' 0x6001_1a02#32 spF
          { cBase with s0 := spF + 1292#32, s1 := spF + 1292#32 }
          ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
           (CryptoRegionV2.word (spF + 12#32) 320 tblW').asSep ⋆
           (CryptoRegionV2.word (spF + 1772#32) 40 n0W).asSep ⋆ fr) ∧
        (∀ k < 8, ∀ i < 40, tblW' (40 * k + i) = n0W i) := by
  intro spF
  obtain ⟨_, _, hcCall, hcInc, _, _, _, _, _, _, _, _, _, _, _, _, hDecBne, _, _⟩ := chk_tbl_all
  have hVSl : ∀ o m, 0 < m → o + m ≤ 488 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVN0 : WordNoWrap (spF + 1772#32) 40 := hVSl 443 40 (by decide) (by decide)
  intro rem
  induction rem with
  | zero => intro j _ _ _ hj hR; omega
  | succ rem ih =>
    intro j s cW tblW hj hRem hAt hInv
    let cCur : CurveCal12 :=
      { cBase with s0 := spF + 12#32 + BitVec.ofNat 32 (160 * j), s1 := spF + 1292#32 }
    have hEntEq : spF + BitVec.ofNat 32 (4 * (3 + 40 * j)) =
        spF + 12#32 + BitVec.ofNat 32 (160 * j) := by
      rw [BitVec.add_assoc spF 12#32, show (12#32 : BitVec 32) = BitVec.ofNat 32 12 from rfl,
          ← BitVec.ofNat_add, show 4 * (3 + 40 * j) = 12 + 160 * j by omega]
    have hVEnt : WordNoWrap (spF + 12#32 + BitVec.ofNat 32 (160 * j)) 40 := by
      rw [← hEntEq]; exact hVSl (3 + 40 * j) 40 (by decide) (by omega)
    let frStep := (CryptoRegionV2.word (spF + 12#32) (40 * j) tblW).asSep ⋆
      (CryptoRegionV2.word (spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
        (fun i => tblW (40 * (j + 1) + i))).asSep ⋆ fr
    obtain ⟨s1, cW1, hAt1⟩ := stepMemcpyN (nW := 40) frStep tr_tbl_l1_call hcCall
      0x6001_19fa#32 (0#32 + (spF + 12#32 + BitVec.ofNat 32 (160 * j))) (spF + 1772#32) cCur
      (by decide) hCal hVCal hVEnt.1 hVEnt.2 hVN0.1 hVN0.2 (by decide) hAt
      (by rw [tbl320_split_word (spF + 12#32) j hj tblW]; dsimp only [frStep]; ac_rfl)
      (by simp) rfl rfl
    let tblW1 := tblSetEntry tblW j n0W
    have hAt1' : CurveAt env st0 s1 0x6001_19fa#32 spF cCur
        ((CryptoRegionV2.word spCal calWords cW1).asSep ⋆
         (CryptoRegionV2.word (spF + 12#32) 320 tblW1).asSep ⋆
         (CryptoRegionV2.word (spF + 1772#32) 40 n0W).asSep ⋆ fr) :=
      hAt1.reframe (by
        dsimp only [frStep, tblW1]; rw [← tbl320_glue_set (spF + 12#32) j hj tblW n0W]; ac_rfl)
    let cNxt : CurveCal12 :=
      { cCur with s0 := spF + 12#32 + BitVec.ofNat 32 (160 * j) + 160#32 }
    obtain ⟨s2, _, hAt2, _, _⟩ := aluStep_curveAt tr_tbl_l1_inc hcInc (fun _ => ())
      0x6001_19fe#32 spF cNxt () hAt1' rfl
    have hS0Nxt : spF + 12#32 + BitVec.ofNat 32 (160 * j) + 160#32 =
        spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) := by
      rw [BitVec.add_assoc, show (160#32 : BitVec 32) = BitVec.ofNat 32 160 from rfl,
          ← BitVec.ofNat_add, show 160 * j + 160 = 160 * (j + 1) by omega]
    have hInv1 : ∀ k < j + 1, ∀ i < 40, tblW1 (40 * k + i) = n0W i := by
      intro k hk i hi; dsimp only [tblW1, tblSetEntry]
      by_cases hkj : k = j
      · subst hkj
        simp only [show 40 * k ≤ 40 * k + i by omega, show 40 * k + i < 40 * (k + 1) by omega,
          and_self, ↓reduceIte, show 40 * k + i - 40 * k = i by omega]
      · simp only [show ¬ (40 * j ≤ 40 * k + i ∧ 40 * k + i < 40 * (j + 1)) by omega,
          ↓reduceIte]
        exact hInv k (by omega) i hi
    obtain ⟨s3, hB3, hL3, hPc3, hR3, hD3⟩ := boot0Step_bne env hAt2.2.2.1 hDecBne (by decide)
    have hS0_2 : s2.mach.data.regs.get .s0 = spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) :=
      (congrArg CurveCal12.s0 hAt2.2.2.2.2.1).trans hS0Nxt
    have hS1_2 : s2.mach.data.regs.get .s1 = spF + 1292#32 :=
      congrArg CurveCal12.s1 hAt2.2.2.2.2.1
    have hAt3Of : ∀ pc3 c3, s3.mach.pc = pc64 pc3 → cNxt = c3 →
        CurveAt env st0 s3 pc3 spF c3
          ((CryptoRegionV2.word spCal calWords cW1).asSep ⋆
           (CryptoRegionV2.word (spF + 12#32) 320 tblW1).asSep ⋆
           (CryptoRegionV2.word (spF + 1772#32) 40 n0W).asSep ⋆ fr) := fun pc3 c3 hP hC => by
      rcases hAt2.1 with ⟨_, hB2⟩
      exact ⟨⟨_, hB2.trans (boot0Steps_one hB3)⟩, hL3.trans hAt2.2.1, hP,
        by rw [hR3]; exact hAt2.2.2.2.1, by rw [hR3, ← hC]; exact hAt2.2.2.2.2.1,
        by rw [hD3]; exact hAt2.2.2.2.2.2⟩
    by_cases hLt8 : j + 1 < 8
    · have hNe : (s2.mach.data.regs.get .s0 != s2.mach.data.regs.get .s1) = true := by
        rw [hS0_2, hS1_2]; simp only [bne_iff_ne, ne_eq]; intro hEq
        have h1 : spF + BitVec.ofNat 32 (12 + 160 * (j + 1)) = spF + BitVec.ofNat 32 1292 := by
          rw [BitVec.add_assoc, show (12#32 : BitVec 32) = BitVec.ofNat 32 12 from rfl,
              ← BitVec.ofNat_add] at hEq; exact hEq
        have h2 : BitVec.ofNat 32 (12 + 160 * (j + 1)) = BitVec.ofNat 32 1292 := by
          have := congrArg (-spF + ·) h1
          simpa [BitVec.add_assoc] using this
        have h3 := congrArg BitVec.toNat h2
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 12 + 160 * (j + 1) < 2 ^ 32),
            Nat.mod_eq_of_lt (by decide : 1292 < 2 ^ 32)] at h3
        omega
      simp only [hNe, ↓reduceIte] at hPc3
      rw [show (0x6001_19fe#32 : BitVec 32) + (-22 : Int64).toBitVec.setWidth 32 =
          0x6001_19e8#32 from rfl] at hPc3
      exact ih (j + 1) s3 cW1 tblW1 hLt8 (by omega)
        (hAt3Of 0x6001_19e8#32 _ hPc3
          (CurveCal12.ext hS0Nxt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
        hInv1
    · have hj7 : j = 7 := by omega
      have hS0End : spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) = spF + 1292#32 := by
        rw [hj7, BitVec.add_assoc]; rfl
      have hEq : (s2.mach.data.regs.get .s0 != s2.mach.data.regs.get .s1) = false := by
        rw [hS0_2, hS1_2, hS0End]; simp
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hPc3
      rw [show (0x6001_19fe#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_1a02#32 from rfl] at hPc3
      exact ⟨s3, cW1, tblW1,
        hAt3Of 0x6001_1a02#32 _ hPc3
          (CurveCal12.ext (hS0Nxt.trans hS0End) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl),
        by simpa [hj7] using hInv1⟩

/-- Main odd-multiple loop (`0x6001_1a62 → 0x6001_1aae`): 7 iterations computing
`Ai[j+1] = (P2 + Ai[j]).as_extended().as_projective_niels()` = `(2j + 3) * P`. -/
private theorem naf_tbl_main_loop (env : MmioEnv 32) (cb : CurveBaseContracts env)
    (asExt : CompletedAsExtWideContract env) {st0 : MmioState 32}
    {spCal : BitVec 32} {calWords : Nat} {cBase : CurveCal12} {P : ExtPoint}
    {p2x p2y p2z p2t : Nat → BitVec 32} {fr : Mem 32 → Prop}
    (hCal : cb.memcpyStack + 96 ≤ calWords ∧ cb.subStack + 96 ≤ calWords ∧
            320 ≤ calWords ∧ asExt.stackWords ≤ calWords)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 488)
    (hP2x : feVal p2x % p25519 = feMul (p25519 - 1) (edPointDouble P).X)
    (hP2y : feVal p2y % p25519 = feMul (p25519 - 1) (edPointDouble P).Y)
    (hP2z : feVal p2z % p25519 = feMul (p25519 - 1) (edPointDouble P).Z)
    (hP2t : feVal p2t % p25519 = feMul (p25519 - 1) (edPointDouble P).T)
    (hBP2x : Fe2625Bnd (2 ^ 26) p2x) (hBP2y : Fe2625Bnd (2 ^ 26) p2y)
    (hBP2z : Fe2625Bnd (2 ^ 26) p2z) (hBP2t : Fe2625Bnd (2 ^ 26) p2t) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∀ (rem j : Nat) (s : MmioState 32)
      (cW tblW tn0 tn1 tn2 tn3 te0 te1 te2 te3 tc0 tc1 tc2 tc3 : Nat → BitVec 32),
      j < 7 → 7 - j = rem →
      CurveAt env st0 s 0x6001_1a62#32 spF
        { cBase with s0 := spF + 1132#32, s1 := spF + 12#32 + BitVec.ofNat 32 (160 * j) }
        ((CryptoRegionV2.word spCal calWords cW).asSep ⋆
         (CryptoRegionV2.word (spF + 12#32) 320 tblW).asSep ⋆
         ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
         ExtPointRegion (spF + 1452#32) tn0 tn1 tn2 tn3 ⋆
         ExtPointRegion (spF + 1612#32) te0 te1 te2 te3 ⋆
         ExtPointRegion (spF + 1772#32) tc0 tc1 tc2 tc3 ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr) →
      (∀ k ≤ j, NafTable5EntryOk P tblW k) →
      ∃ (s' : MmioState 32)
        (cW' tblW' tn0' tn1' tn2' tn3' te0' te1' te2' te3' tc0' tc1' tc2' tc3' : Nat → BitVec 32),
        CurveAt env st0 s' 0x6001_1aae#32 spF
          { cBase with s0 := spF + 1132#32, s1 := spF + 1132#32 }
          ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
           (CryptoRegionV2.word (spF + 12#32) 320 tblW').asSep ⋆
           ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
           ExtPointRegion (spF + 1452#32) tn0' tn1' tn2' tn3' ⋆
           ExtPointRegion (spF + 1612#32) te0' te1' te2' te3' ⋆
           ExtPointRegion (spF + 1772#32) tc0' tc1' tc2' tc3' ⋆
           (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr) ∧
        (∀ k < 8, NafTable5EntryOk P tblW' k) := by
  intro spF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcAdd, hcExt, hcNiels, hcCp, _, _, _, hDecBne, _⟩ :=
    chk_tbl_all
  have hVSl : ∀ o m, 0 < m → o + m ≤ 488 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVP2 : ExtPointValid (spF + 1292#32) := hVSl 323 40 (by decide) (by decide)
  have hVTn : ExtPointValid (spF + 1452#32) := hVSl 363 40 (by decide) (by decide)
  have hVTe : ExtPointValid (spF + 1612#32) := hVSl 403 40 (by decide) (by decide)
  have hVTc : ExtPointValid (spF + 1772#32) := hVSl 443 40 (by decide) (by decide)
  intro rem
  induction rem with
  | zero => intro j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hR; omega
  | succ rem ih =>
    intro j s cW tblW tn0 tn1 tn2 tn3 te0 te1 te2 te3 tc0 tc1 tc2 tc3 hj hRem hAt hInv
    let cCur : CurveCal12 :=
      { cBase with s0 := spF + 1132#32, s1 := spF + 12#32 + BitVec.ofNat 32 (160 * j) }
    have hVEntJ : ExtPointValid (spF + 12#32 + BitVec.ofNat 32 (160 * j)) := by
      have hE : spF + BitVec.ofNat 32 (4 * (3 + 40 * j)) =
          spF + 12#32 + BitVec.ofNat 32 (160 * j) := by
        rw [BitVec.add_assoc spF 12#32, show (12#32 : BitVec 32) = BitVec.ofNat 32 12 from rfl,
            ← BitVec.ofNat_add, show 4 * (3 + 40 * j) = 12 + 160 * j by omega]
      rw [← hE]; exact hVSl (3 + 40 * j) 40 (by decide) (by omega)
    have hEj := hInv j (Nat.le_refl _)
    -- 1. add_niels(tmpComp, P2, Ai[j])
    let frAdd := (CryptoRegionV2.word (spF + 12#32) (40 * j) tblW).asSep ⋆
      (CryptoRegionV2.word (spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1))) (40 * (7 - j))
        (fun i => tblW (40 * (j + 1) + i))).asSep ⋆
      ExtPointRegion (spF + 1452#32) tn0 tn1 tn2 tn3 ⋆
      ExtPointRegion (spF + 1612#32) te0 te1 te2 te3 ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr
    obtain ⟨s1, cW1, cxW, cyW, czW, ctW, hAt1, hAddExt, hBCx, hBCy, hBCz, hBCt⟩ :=
      stepAddNiels cb (Q := edOddMul P j) frAdd tr_tbl_l2_add hcAdd
        0x6001_1a74#32 (spF + 1772#32) (spF + 1292#32)
        (0#32 + (spF + 12#32 + BitVec.ofNat 32 (160 * j))) cCur
        ⟨hCal.1, hCal.2.1, hCal.2.2.1⟩ hVCal hVTc hVP2 hVEntJ (by decide) hAt
        (by rw [nafTable5_split_entry (spF + 12#32) j (by omega) tblW]
            dsimp only [frAdd]; ac_rfl)
        hBP2x hBP2y hBP2z hBP2t hEj.2.2.2.2.1
        (fun i hi => Nat.lt_trans (hEj.2.2.2.2.2.1 i hi) (by decide))
        (fun i hi => Nat.lt_trans (hEj.2.2.2.2.2.2.1 i hi) (by decide))
        (fun i hi => Nat.lt_trans (hEj.2.2.2.2.2.2.2 i hi) (by decide))
        hEj.1 hEj.2.1 hEj.2.2.1 hEj.2.2.2.1 rfl rfl (by simp) rfl
    have hAddOdd : (⟨feVal cxW, feVal cyW, feVal czW, feVal ctW⟩ : CurveCompletedPoint).toExtended =
        edOddMul P (j + 1) := by
      rw [hAddExt, edOddMul_succ]
      exact edPointAdd_scale_pm1_left (edPointDouble P)
        ⟨feVal p2x, feVal p2y, feVal p2z, feVal p2t⟩ (edOddMul P j) hP2x hP2y hP2z hP2t
    -- 2. CompletedPoint::as_extended(tmpExt, tmpComp)
    let frExt := (CryptoRegionV2.word (spF + 12#32) 320 tblW).asSep ⋆
      ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
      ExtPointRegion (spF + 1452#32) tn0 tn1 tn2 tn3 ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr
    obtain ⟨s2, cW2, exW, eyW, ezW, etW, hAt2, hEx, hEy, hEz, hEt, hBEx, hBEy, hBEz, hBEt⟩ :=
      stepAsExtWide asExt frExt tr_tbl_l2_ext hcExt 0x6001_1a84#32
        (spF + 1612#32) (spF + 1772#32) cCur hCal.2.2.2 hVCal hVTe hVTc (by decide) hAt1
        (by dsimp only [frAdd, frExt]
            rw [nafTable5_split_entry (spF + 12#32) j (by omega) tblW]; ac_rfl)
        hBCx hBCy hBCz hBCt rfl rfl rfl
    -- 3. EdwardsPoint::as_projective_niels(tmpNiels, tmpExt)
    let frNiels := (CryptoRegionV2.word (spF + 12#32) 320 tblW).asSep ⋆
      ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
      ExtPointRegion (spF + 1772#32) cxW cyW czW ctW ⋆ fr
    obtain ⟨s3, cW3, nypx, nymx, nz, nt2d, hAt3, hNYp, hNYm, hNZ, hNT,
            hBNYp, hBNYm, hBNZ, hBNT⟩ :=
      stepAsProjNiels cb frNiels tr_tbl_l2_niels hcNiels 0x6001_1a94#32
        (spF + 1452#32) (spF + 1612#32) cCur
        ⟨by omega, by omega, by omega⟩ hVCal hVTn hVTe (by decide) hAt2
        (by dsimp only [frExt, frNiels]; ac_rfl)
        hBEx hBEy hBEz hBEt rfl rfl rfl
    -- Match N = extToProjNiels (edOddMul P (j + 1)) via hAddOdd
    have hExOdd : feVal exW % p25519 = (edOddMul P (j + 1)).X % p25519 := by
      rw [hEx, ← hAddOdd]; exact (feMul_mod_p _ _).symm
    have hEyOdd : feVal eyW % p25519 = (edOddMul P (j + 1)).Y % p25519 := by
      rw [hEy, ← hAddOdd]; exact (feMul_mod_p _ _).symm
    have hEzOdd : feVal ezW % p25519 = (edOddMul P (j + 1)).Z % p25519 := by
      rw [hEz, ← hAddOdd]; exact (feMul_mod_p _ _).symm
    have hEtOdd : feVal etW % p25519 = (edOddMul P (j + 1)).T % p25519 := by
      rw [hEt, ← hAddOdd]; exact (feMul_mod_p _ _).symm
    have hNYp' : feVal nypx % p25519 = (extToProjNiels (edOddMul P (j + 1))).YpX :=
      hNYp.trans (feAdd_mod_congr hEyOdd hExOdd)
    have hNYm' : feVal nymx % p25519 = (extToProjNiels (edOddMul P (j + 1))).YmX :=
      hNYm.trans (feSub_mod_congr hEyOdd hExOdd)
    have hNZ' : feVal nz % p25519 = (extToProjNiels (edOddMul P (j + 1))).Z := by
      change feVal nz % p25519 = (edOddMul P (j + 1)).Z % p25519
      exact hNZ.trans hEzOdd
    have hNT' : feVal nt2d % p25519 = (extToProjNiels (edOddMul P (j + 1))).T2d :=
      hNT.trans (feMul_mod_congr rfl hEtOdd)
    -- 4. ADDI s1, s1, 160 + memcpy(s1, tmpNiels, 160)
    obtain ⟨nW, hNW, hNW0, hNW1, hNW2, hNW3⟩ :=
      extPointRegion_eq_word40 (spF + 1452#32) nypx nymx nz nt2d
    have hS1Nxt : spF + 12#32 + BitVec.ofNat 32 (160 * j) + 160#32 =
        spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) := by
      rw [BitVec.add_assoc, show (160#32 : BitVec 32) = BitVec.ofNat 32 160 from rfl,
          ← BitVec.ofNat_add, show 160 * j + 160 = 160 * (j + 1) by omega]
    have hEntNxtEq : spF + BitVec.ofNat 32 (4 * (3 + 40 * (j + 1))) =
        spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) := by
      rw [BitVec.add_assoc spF 12#32, show (12#32 : BitVec 32) = BitVec.ofNat 32 12 from rfl,
          ← BitVec.ofNat_add, show 4 * (3 + 40 * (j + 1)) = 12 + 160 * (j + 1) by omega]
    have hVEntNxt : WordNoWrap (spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1))) 40 := by
      rw [← hEntNxtEq]; exact hVSl (3 + 40 * (j + 1)) 40 (by decide) (by omega)
    let cNxt : CurveCal12 :=
      { cCur with s1 := spF + 12#32 + BitVec.ofNat 32 (160 * j) + 160#32 }
    let frCp := (CryptoRegionV2.word (spF + 12#32) (40 * (j + 1)) tblW).asSep ⋆
      (CryptoRegionV2.word (spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1 + 1)))
        (40 * (7 - (j + 1))) (fun i => tblW (40 * (j + 1 + 1) + i))).asSep ⋆
      ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
      ExtPointRegion (spF + 1612#32) exW eyW ezW etW ⋆
      ExtPointRegion (spF + 1772#32) cxW cyW czW ctW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr
    obtain ⟨s4, cW4, hAt4⟩ := stepMemcpyN (nW := 40) frCp tr_tbl_l2_cp hcCp
      0x6001_1aaa#32 (0#32 + (spF + 12#32 + BitVec.ofNat 32 (160 * j) + 160#32))
      (spF + 1452#32) cNxt (by decide) (by omega) hVCal
      hVEntNxt.1 hVEntNxt.2 hVTn.1 hVTn.2 (by decide) hAt3
      (by rw [hNW]; dsimp only [frNiels, frCp]
          rw [tbl320_split_word (spF + 12#32) (j + 1) (by omega) tblW]; ac_rfl)
      (by rw [BitVec.zero_add, hS1Nxt]) rfl rfl
    let tblW1 := tblSetEntry tblW (j + 1) nW
    have hAt4' : CurveAt env st0 s4 0x6001_1aaa#32 spF cNxt
        ((CryptoRegionV2.word spCal calWords cW4).asSep ⋆
         (CryptoRegionV2.word (spF + 12#32) 320 tblW1).asSep ⋆
         ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
         ExtPointRegion (spF + 1452#32) nypx nymx nz nt2d ⋆
         ExtPointRegion (spF + 1612#32) exW eyW ezW etW ⋆
         ExtPointRegion (spF + 1772#32) cxW cyW czW ctW ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr) :=
      hAt4.reframe (by
        dsimp only [frCp, tblW1]
        rw [hNW, ← tbl320_glue_set (spF + 12#32) (j + 1) (by omega) tblW nW]; ac_rfl)
    have hInv1 : ∀ k ≤ j + 1, NafTable5EntryOk P tblW1 k := by
      intro k hk
      by_cases hkj : k = j + 1
      · rw [hkj]
        have hC0 : ∀ i < 10, nafEntryAt tblW1 (j + 1) 0 i = nypx i := fun i hi => by
          rw [nafEntryAt_tblSetEntry_same tblW nW (j + 1) 0 i (by decide) hi]
          simpa using hNW0 i hi
        have hC1 : ∀ i < 10, nafEntryAt tblW1 (j + 1) 1 i = nymx i := fun i hi => by
          rw [nafEntryAt_tblSetEntry_same tblW nW (j + 1) 1 i (by decide) hi]; exact hNW1 i hi
        have hC2 : ∀ i < 10, nafEntryAt tblW1 (j + 1) 2 i = nz i := fun i hi => by
          rw [nafEntryAt_tblSetEntry_same tblW nW (j + 1) 2 i (by decide) hi]; exact hNW2 i hi
        have hC3 : ∀ i < 10, nafEntryAt tblW1 (j + 1) 3 i = nt2d i := fun i hi => by
          rw [nafEntryAt_tblSetEntry_same tblW nW (j + 1) 3 i (by decide) hi]; exact hNW3 i hi
        exact ⟨by rw [feVal_congr _ _ hC0]; exact hNYp',
          by rw [feVal_congr _ _ hC1]; exact hNYm',
          by rw [feVal_congr _ _ hC2]; exact hNZ',
          by rw [feVal_congr _ _ hC3]; exact hNT',
          fun i hi => by rw [hC0 i hi]; exact hBNYp i hi,
          fun i hi => by rw [hC1 i hi]; exact hBNYm i hi,
          fun i hi => by rw [hC2 i hi]; exact hBNZ i hi,
          fun i hi => by rw [hC3 i hi]; exact hBNT i hi⟩
      · have hOld := hInv k (by omega)
        have hC : ∀ c < 4, ∀ i < 10, nafEntryAt tblW1 k c i = nafEntryAt tblW k c i :=
          fun c hc i hi => nafEntryAt_tblSetEntry_ne tblW nW (j + 1) k c i hkj hc hi
        exact ⟨by rw [feVal_congr _ _ (hC 0 (by decide))]; exact hOld.1,
          by rw [feVal_congr _ _ (hC 1 (by decide))]; exact hOld.2.1,
          by rw [feVal_congr _ _ (hC 2 (by decide))]; exact hOld.2.2.1,
          by rw [feVal_congr _ _ (hC 3 (by decide))]; exact hOld.2.2.2.1,
          fun i hi => by rw [hC 0 (by decide) i hi]; exact hOld.2.2.2.2.1 i hi,
          fun i hi => by rw [hC 1 (by decide) i hi]; exact hOld.2.2.2.2.2.1 i hi,
          fun i hi => by rw [hC 2 (by decide) i hi]; exact hOld.2.2.2.2.2.2.1 i hi,
          fun i hi => by rw [hC 3 (by decide) i hi]; exact hOld.2.2.2.2.2.2.2 i hi⟩
    -- 5. BNE s1, s0, -72 at 0x6001_1aaa
    obtain ⟨s5, hB5, hL5, hPc5, hR5, hD5⟩ := boot0Step_bne env hAt4'.2.2.1 hDecBne (by decide)
    have hS1_4 : s4.mach.data.regs.get .s1 = spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) :=
      (congrArg CurveCal12.s1 hAt4'.2.2.2.2.1).trans hS1Nxt
    have hS0_4 : s4.mach.data.regs.get .s0 = spF + 1132#32 :=
      congrArg CurveCal12.s0 hAt4'.2.2.2.2.1
    have hAt5Of : ∀ pc5 c5, s5.mach.pc = pc64 pc5 → cNxt = c5 →
        CurveAt env st0 s5 pc5 spF c5
          ((CryptoRegionV2.word spCal calWords cW4).asSep ⋆
           (CryptoRegionV2.word (spF + 12#32) 320 tblW1).asSep ⋆
           ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
           ExtPointRegion (spF + 1452#32) nypx nymx nz nt2d ⋆
           ExtPointRegion (spF + 1612#32) exW eyW ezW etW ⋆
           ExtPointRegion (spF + 1772#32) cxW cyW czW ctW ⋆
           (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ fr) := fun pc5 c5 hP hC => by
      rcases hAt4'.1 with ⟨_, hB4⟩
      exact ⟨⟨_, hB4.trans (boot0Steps_one hB5)⟩, hL5.trans hAt4'.2.1, hP,
        by rw [hR5]; exact hAt4'.2.2.2.1, by rw [hR5, ← hC]; exact hAt4'.2.2.2.2.1,
        by rw [hD5]; exact hAt4'.2.2.2.2.2⟩
    by_cases hLt7 : j + 1 < 7
    · have hNe : (s4.mach.data.regs.get .s1 != s4.mach.data.regs.get .s0) = true := by
        rw [hS1_4, hS0_4]; simp only [bne_iff_ne, ne_eq]; intro hEq
        have h1 : spF + BitVec.ofNat 32 (12 + 160 * (j + 1)) = spF + BitVec.ofNat 32 1132 := by
          rw [BitVec.add_assoc, show (12#32 : BitVec 32) = BitVec.ofNat 32 12 from rfl,
              ← BitVec.ofNat_add] at hEq; exact hEq
        have h2 : BitVec.ofNat 32 (12 + 160 * (j + 1)) = BitVec.ofNat 32 1132 := by
          have := congrArg (-spF + ·) h1
          simpa [BitVec.add_assoc] using this
        have h3 := congrArg BitVec.toNat h2
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 12 + 160 * (j + 1) < 2 ^ 32),
            Nat.mod_eq_of_lt (by decide : 1132 < 2 ^ 32)] at h3
        omega
      simp only [hNe, ↓reduceIte] at hPc5
      rw [show (0x6001_1aaa#32 : BitVec 32) + (-72 : Int64).toBitVec.setWidth 32 =
          0x6001_1a62#32 from rfl] at hPc5
      exact ih (j + 1) s5 cW4 tblW1 nypx nymx nz nt2d exW eyW ezW etW cxW cyW czW ctW
        hLt7 (by omega)
        (hAt5Of 0x6001_1a62#32 _ hPc5
          (CurveCal12.ext rfl hS1Nxt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
        hInv1
    · have hj6 : j = 6 := by omega
      have hS1End : spF + 12#32 + BitVec.ofNat 32 (160 * (j + 1)) = spF + 1132#32 := by
        rw [hj6, BitVec.add_assoc]; rfl
      have hEq : (s4.mach.data.regs.get .s1 != s4.mach.data.regs.get .s0) = false := by
        rw [hS1_4, hS0_4, hS1End]; simp
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hPc5
      rw [show (0x6001_1aaa#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_1aae#32 from rfl] at hPc5
      exact ⟨s5, cW4, tblW1, nypx, nymx, nz, nt2d, exW, eyW, ezW, etW, cxW, cyW, czW, ctW,
        hAt5Of 0x6001_1aae#32 _ hPc5
          (CurveCal12.ext rfl (hS1Nxt.trans hS1End) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl),
        fun k hk => hInv1 k (by omega)⟩

/-! ## 4. Headline Theorem: `NafLookupTable5::<ProjectiveNielsPoint>::from` (`0x6001_19ba`) -/

private theorem splitStk488 (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 488 w).asSep =
      (CryptoRegionV2.word spF 3 w).asSep ⋆
      (CryptoRegionV2.word (spF + 12#32) 320 (fun i => w (3 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1292#32) 40 (fun i => w (323 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1452#32) 40 (fun i => w (363 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1612#32) 40 (fun i => w (403 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1772#32) 40 (fun i => w (443 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1932#32) 5 (fun i => w (483 + i))).asSep := by
  have hS : ∀ (b : BitVec 32) (a n1 n2 : Nat), 4 * (n1 + n2) ≤ 2 ^ 32 →
      (CryptoRegionV2.word b (n1 + n2) (fun i => w (a + i))).asSep =
      (CryptoRegionV2.word b n1 (fun i => w (a + i))).asSep ⋆
      (CryptoRegionV2.word (b + BitVec.ofNat 32 (4 * n1)) n2
        (fun i => w ((a + n1) + i))).asSep := fun b a n1 n2 hSz => by
    rw [wordRegionV2_split_at b n1 n2 (fun i => w (a + i)) hSz]
    congr 1; exact wordRegionV2_congr _ _ _ _ (fun i _ => by congr 1; omega)
  have h0 := hS spF 0 3 485 (by decide); simp only [Nat.zero_add] at h0
  have h1 := hS (spF + 12#32) 3 320 165 (by decide)
  have h2 := hS (spF + 1292#32) 323 40 125 (by decide)
  have h3 := hS (spF + 1452#32) 363 40 85 (by decide)
  have h4 := hS (spF + 1612#32) 403 40 45 (by decide)
  have h5 := hS (spF + 1772#32) 443 40 5 (by decide)
  rw [show (spF + 12#32) + BitVec.ofNat 32 (4 * 320) = spF + 1292#32 by
    rw [BitVec.add_assoc]; rfl] at h1
  rw [show (spF + 1292#32) + BitVec.ofNat 32 (4 * 40) = spF + 1452#32 by
    rw [BitVec.add_assoc]; rfl] at h2
  rw [show (spF + 1452#32) + BitVec.ofNat 32 (4 * 40) = spF + 1612#32 by
    rw [BitVec.add_assoc]; rfl] at h3
  rw [show (spF + 1612#32) + BitVec.ofNat 32 (4 * 40) = spF + 1772#32 by
    rw [BitVec.add_assoc]; rfl] at h4
  rw [show (spF + 1772#32) + BitVec.ofNat 32 (4 * 40) = spF + 1932#32 by
    rw [BitVec.add_assoc]; rfl] at h5
  rw [show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl] at h0
  rw [h0, h1, h2, h3, h4, h5]; ac_rfl

private theorem glueStk488 (spF : BitVec 32)
    (pad tblW p2W tnW teW tcW svW : Nat → BitVec 32) :
    ∃ stkW',
      (CryptoRegionV2.word spF 3 pad).asSep ⋆
      (CryptoRegionV2.word (spF + 12#32) 320 tblW).asSep ⋆
      (CryptoRegionV2.word (spF + 1292#32) 40 p2W).asSep ⋆
      (CryptoRegionV2.word (spF + 1452#32) 40 tnW).asSep ⋆
      (CryptoRegionV2.word (spF + 1612#32) 40 teW).asSep ⋆
      (CryptoRegionV2.word (spF + 1772#32) 40 tcW).asSep ⋆
      (CryptoRegionV2.word (spF + 1932#32) 5 svW).asSep =
      (CryptoRegionV2.word spF 488 stkW').asSep := by
  obtain ⟨g1, hg1⟩ := glue2 (b := spF) (n1 := 3) (n2 := 320) pad tblW (by decide)
  obtain ⟨g2, hg2⟩ := glue2 (b := spF) (n1 := 323) (n2 := 40) g1 p2W (by decide)
  obtain ⟨g3, hg3⟩ := glue2 (b := spF) (n1 := 363) (n2 := 40) g2 tnW (by decide)
  obtain ⟨g4, hg4⟩ := glue2 (b := spF) (n1 := 403) (n2 := 40) g3 teW (by decide)
  obtain ⟨g5, hg5⟩ := glue2 (b := spF) (n1 := 443) (n2 := 40) g4 tcW (by decide)
  obtain ⟨stkW', hg6⟩ := glue2 (b := spF) (n1 := 483) (n2 := 5) g5 svW (by decide)
  refine ⟨stkW', ?_⟩
  rw [← hg6, ← hg5, ← hg4, ← hg3, ← hg2, ← hg1]

/-- Universal RV32IMAC machine-code proof of `NafLookupTable5::<ProjectiveNielsPoint>::from`
(`0x6001_19ba..0x6001_1ad8`, 77 insns) directly over `Boot0Steps` on `bao1x-boot0.img`.
Directly composes `bao1xBoot0_ed_as_projective_niels_correct`, `bao1xBoot0_proj_double_correct`,
`bao1xBoot0_ed_add_niels_correct`, and `bao1xBoot0_memcpy_aligned_correct`, proving all 8 table
entries `Ai[0..7]` represent `[P, 3P, 5P, 7P, 9P, 11P, 13P, 15P]`
(`extToProjNiels (edOddMul P j)` with limb bounds `(2^27, 2^26, 2^26, 2^26)`). -/
theorem bao1xBoot0_naf_table5_from_correct (env : MmioEnv 32)
    (cb : CurveBaseContracts env) (asExt : CompletedAsExtWideContract env)
    (calWords : Nat)
    (hCal : cb.memcpyStack + 96 ≤ calWords ∧ cb.subStack + 96 ≤ calWords ∧
            320 ≤ calWords ∧ asExt.stackWords ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pP : BitVec 32) (calW stkW outInit xW yW zW tW : Nat → BitVec 32)
    (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_NAF_TABLE5_FROM)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 488)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : WordNoWrap spCal calWords)
    (hVStk : WordNoWrap (spCal + BitVec.ofNat 32 (4 * calWords)) 488)
    (hVOut : WordNoWrap pOut 320)
    (hVP : ExtPointValid pP)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 488 stkW).asSep ⋆
      (CryptoRegionV2.word pOut 320 outInit).asSep ⋆
      ExtPointRegion pP xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 488)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 488 stkW').asSep ⋆
        (CryptoRegionV2.word pOut 320 outW).asSep ⋆
        ExtPointRegion pP xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) ∧
      (∀ j < 8, NafTable5EntryOk P outW j) := by
  intro P
  obtain ⟨hc0, hcL1Init, _, _, hcCp1, hcCp2, hcCp3, hcDbl, hcExt1, hcL2Init, _, _, _, _,
          hcOut, hcEpi, _, _, hDecRet⟩ := chk_tbl_all
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  let c0 := cal12OfRf st.mach.data.regs
  have hSpF : (spF + 1932#32) + 20#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 488)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (1932#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 (4 * 488) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  have hVSl : ∀ o m, 0 < m → o + m ≤ 488 →
      WordNoWrap (spF + BitVec.ofNat 32 (4 * o)) m := fun o m hm ho =>
    wordNoWrap_offset (off := o) (m := m) hVStk hm ho
  have hVP' : ∀ o, o + 10 ≤ 40 →
      WordNoWrap (pP + BitVec.ofNat 32 (4 * o)) 10 := fun o h =>
    wordNoWrap_offset (n := 40) (off := o) (m := 10) hVP (by decide) h
  have hVP2 : ExtPointValid (spF + 1292#32) := hVSl 323 40 (by decide) (by decide)
  have hVTe : ExtPointValid (spF + 1612#32) := hVSl 403 40 (by decide) (by decide)
  have hVTc : ExtPointValid (spF + 1772#32) := hVSl 443 40 (by decide) (by decide)
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad := (CryptoRegionV2.word spF 3 stkW).asSep
  let rOut w := (CryptoRegionV2.word pOut 320 w).asSep
  let rP := ExtPointRegion pP xW yW zW tW
  let rD2 := (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep
  -- 1. Prologue (`enterSave5`) + `EdwardsPoint::as_projective_niels(spF + 1772, pP)`
  let fr0 := rC calW ⋆ rPad ⋆
    (CryptoRegionV2.word (spF + 12#32) 320 (fun i => stkW (3 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1292#32) 40 (fun i => stkW (323 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1452#32) 40 (fun i => stkW (363 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1612#32) 40 (fun i => stkW (403 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1772#32) 40 (fun i => stkW (443 + i))).asSep ⋆
    rOut outInit ⋆ rP ⋆ rD2 ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + 1932#32) 5 (fun i => stkW (483 + i))).asSep ⋆ fr0 := by
    rw [splitStk488] at hMem; dsimp only [spF, fr0, rC, rPad, rOut, rP, rD2]
    refine Eq.mp (congrFun ?_ _) hMem; ac_rfl
  let c0P : CurveCal12 := { c0 with s2 := 0#32 + pOut, s3 := 0#32 + pP }
  obtain ⟨st1, _, svW, hAt1, hR1, hO1, hsv0, hsv1, hsv2, hsv3, hsv4⟩ :=
    enterSave5 fr0 tr_tbl_0 hc0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_ED_AS_PROJ_NIELS ((spF + 1932#32) + (-1932 : Int64).toBitVec.setWidth 32) c0P
      (0x6001_19e2#32, (spF + 1932#32) + ((-1932 : Int64).toBitVec.setWidth 32 + 1772#32), pP)
      hPc (hSp.trans hSpF.symm) hA0 hA1 hRa
      (hVSl 483 5 (by decide) (by decide)) hM0 (by rw [BitVec.add_assoc]; simp) rfl
  let rSv := (CryptoRegionV2.word (spF + 1932#32) 5 svW).asSep
  let c1 : CurveCal12 := { c0 with s2 := pOut, s3 := pP }
  have hAt1' : CurveAt env st st1 PC_ED_AS_PROJ_NIELS spF c1 (rSv ⋆ fr0) :=
    hAt1.updCal (by
      dsimp only [c0P, c1, c0]
      exact CurveCal12.ext rfl rfl (BitVec.zero_add pOut) (BitVec.zero_add pP)
        rfl rfl rfl rfl rfl rfl rfl rfl)
  -- Call 1: P.as_projective_niels() -> tmpComp
  obtain ⟨hVL1, hVT1, hSpT1, hSpEq1⟩ :=
    carve_top_stack_nw (by decide : 0 < 28) (calW := calW) (by omega) hVCal
  have hSp1' : spCal + BitVec.ofNat 32 (4 * (calWords - 28 + 28)) = spF := by
    dsimp only [spF]; congr 2; omega
  let frN0 := rPad ⋆
    (CryptoRegionV2.word (spF + 12#32) 320 (fun i => stkW (3 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1292#32) 40 (fun i => stkW (323 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1452#32) 40 (fun i => stkW (363 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1612#32) 40 (fun i => stkW (403 + i))).asSep ⋆
    rSv ⋆ rOut outInit ⋆ frame
  have hM1' : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal (calWords - 28) calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 28))) 28
        (fun i => calW (calWords - 28 + i))).asSep ⋆
      ExtPointRegion (spF + 1772#32) (fun i => stkW (443 + i)) (fun i => stkW (443 + (10 + i)))
        (fun i => stkW (443 + (20 + i))) (fun i => stkW (443 + (30 + i))) ⋆
      rP ⋆ rD2 ⋆ frN0 := by
    have hM := hAt1'.2.2.2.2.2; dsimp only [fr0, rC] at hM
    rw [hSpEq1, word40_eq_extPointRegion (spF + 1772#32)] at hM
    dsimp only [frN0]; refine Eq.mp (congrFun ?_ _) hM; ac_rfl
  obtain ⟨_, st2, loW1, hiW1, n0x, n0y, n0z, n0t, hB2, hL2, hPc2, hSp2, hC2, hM2,
          hN0x, hN0y, hN0z, hN0t, hBN0x, hBN0y, hBN0z, hBN0t⟩ :=
    bao1xBoot0_ed_as_projective_niels_correct env cb (calWords - 28)
      ⟨by omega, by omega, by omega⟩ st1 frN0 spCal (spF + 1772#32) pP calW
      (fun i => calW (calWords - 28 + i)) _ _ _ _ xW yW zW tW 0x6001_19e2#32
      hAt1'.2.2.1 (hAt1'.2.2.2.1.trans hSp1'.symm)
      (by rw [(hR1 .a0).trans (congrArg (fun x => x.2.1) hO1), BitVec.add_assoc]; simp)
      ((hR1 .a1).trans (congrArg (fun x => x.2.2) hO1))
      ((hR1 .ra).trans (congrArg Prod.fst hO1)) (by decide) hVL1 hVT1 hVTc hVP
      hBX hBY hBZ hBT hM1'
  let cW1 : Nat → BitVec 32 :=
    fun i => if i < calWords - 28 then loW1 i else hiW1 (i - (calWords - 28))
  obtain ⟨n0W, hN0W, hN0W0, hN0W1, hN0W2, hN0W3⟩ :=
    extPointRegion_eq_word40 (spF + 1772#32) n0x n0y n0z n0t
  have hAt2 : CurveAt env st st2 0x6001_19e2#32 spF c1
      (rC cW1 ⋆ (CryptoRegionV2.word (spF + 12#32) 320 (fun i => stkW (3 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1772#32) 40 n0W).asSep ⋆
       (rPad ⋆ (CryptoRegionV2.word (spF + 1292#32) 40 (fun i => stkW (323 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 1452#32) 40 (fun i => stkW (363 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 1612#32) 40 (fun i => stkW (403 + i))).asSep ⋆
        rSv ⋆ rOut outInit ⋆ rP ⋆ rD2 ⋆ frame)) := by
    rcases hAt1'.1 with ⟨_, hB0⟩
    refine ⟨⟨_, hB0.trans hB2⟩, hL2.trans hAt1'.2.1, hPc2, hSp2.trans hSp1',
      (cal12_eq_of_curveCalleeRegs hC2).trans hAt1'.2.2.2.2.1, ?_⟩
    dsimp only [rC, rP, rD2]; rw [← glue_top_stack (spCal := spCal) loW1 hiW1 (by omega)
      (by have := hVCal.2; omega), ← hN0W]
    dsimp only [frN0, rP, rD2] at hM2; refine Eq.mp (congrFun ?_ _) hM2; ac_rfl
  -- 2. Init loop (0x6001_19e2 -> 0x6001_1a02): fill Ai[0..7] with n0W
  let c2 : CurveCal12 := { c1 with s0 := spF + 12#32, s1 := spF + 1292#32 }
  obtain ⟨st3, _, hAt3, _, _⟩ := aluStep_curveAt tr_tbl_l1_init hcL1Init (fun _ => ())
    0x6001_19e8#32 spF c2 () hAt2 rfl
  let c2' : CurveCal12 :=
    { c1 with s0 := spF + 12#32 + BitVec.ofNat 32 (160 * 0), s1 := spF + 1292#32 }
  have hAt3' : CurveAt env st st3 0x6001_19e8#32 spF c2' _ :=
    hAt3.updCal (c2 := c2')
      (CurveCal12.ext (by dsimp only [c2, c2']; simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  obtain ⟨st4, cW2, tblW0, hAt4, hTblInit⟩ := naf_tbl_init_loop env (by omega) hVCal hVStk
    8 0 st3 cW1 (fun i => stkW (3 + i)) (by decide) rfl hAt3' (fun _ hk => by omega)
  let c3 : CurveCal12 := { c1 with s0 := spF + 1292#32, s1 := spF + 1292#32 }
  -- 3. Copy P.(Y, Z, X) -> ProjPoint at spF + 1612, double -> tmpComp, as_extended -> P2
  have hSplitTe : (CryptoRegionV2.word (spF + 1612#32) 40 (fun i => stkW (403 + i))).asSep =
      (CryptoRegionV2.word (spF + 1612#32) 10 (fun i => stkW (403 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1652#32) 10 (fun i => stkW (413 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1692#32) 10 (fun i => stkW (423 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1732#32) 10 (fun i => stkW (433 + i))).asSep := by
    rw [word40_eq_extPointRegion (spF + 1612#32)]; unfold ExtPointRegion
    rw [show (spF + 1612#32) + 40#32 = spF + 1652#32 by rw [BitVec.add_assoc]; rfl,
        show (spF + 1612#32) + 80#32 = spF + 1692#32 by rw [BitVec.add_assoc]; rfl,
        show (spF + 1612#32) + 120#32 = spF + 1732#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (spF + 1652#32) 10 (fun i => stkW (403 + (10 + i)))
          (fun i => stkW (413 + i)) (fun i _ => by congr 1; omega),
        wordRegionV2_congr (spF + 1692#32) 10 (fun i => stkW (403 + (20 + i)))
          (fun i => stkW (423 + i)) (fun i _ => by congr 1; omega),
        wordRegionV2_congr (spF + 1732#32) 10 (fun i => stkW (403 + (30 + i)))
          (fun i => stkW (433 + i)) (fun i _ => by congr 1; omega)]
  have hVP0 : WordNoWrap pP 10 := ⟨hVP.1, by have := hVP.2; omega⟩
  have hVP1 : WordNoWrap (pP + 40#32) 10 := hVP' 10 (by decide)
  have hVP2p : WordNoWrap (pP + 80#32) 10 := hVP' 20 (by decide)
  have hVTe0 : WordNoWrap (spF + 1612#32) 10 := hVSl 403 10 (by decide) (by decide)
  have hVTe1 : WordNoWrap (spF + 1652#32) 10 := hVSl 413 10 (by decide) (by decide)
  have hVTe2 : WordNoWrap (spF + 1692#32) 10 := hVSl 423 10 (by decide) (by decide)
  let rFixed := (CryptoRegionV2.word (spF + 12#32) 320 tblW0).asSep ⋆
    (CryptoRegionV2.word (spF + 1292#32) 40 (fun i => stkW (323 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1452#32) 40 (fun i => stkW (363 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1732#32) 10 (fun i => stkW (433 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1772#32) 40 n0W).asSep ⋆
    rPad ⋆ rSv ⋆ rOut outInit ⋆ rD2 ⋆ frame
  obtain ⟨st5, cW3, hAt5⟩ := stepMemcpyN (nW := 10)
      ((CryptoRegionV2.word (spF + 1612#32) 10 (fun i => stkW (403 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1692#32) 10 (fun i => stkW (423 + i))).asSep ⋆
       (CryptoRegionV2.word pP 10 xW).asSep ⋆ (CryptoRegionV2.word (pP + 80#32) 10 zW).asSep ⋆
       (CryptoRegionV2.word (pP + 120#32) 10 tW).asSep ⋆ rFixed)
      tr_tbl_cp1 hcCp1 0x6001_1a16#32 (spF + 1652#32) (pP + 40#32) c3
      (by decide) (by omega) hVCal hVTe1.1 hVTe1.2 hVP1.1 hVP1.2 (by decide) hAt4
      (by rw [hSplitTe]; dsimp only [spF, rP, rFixed]; unfold ExtPointRegion; ac_rfl) rfl rfl rfl
  obtain ⟨st6, cW4, hAt6⟩ := stepMemcpyN (nW := 10)
      ((CryptoRegionV2.word (spF + 1612#32) 10 (fun i => stkW (403 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1652#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word pP 10 xW).asSep ⋆ (CryptoRegionV2.word (pP + 40#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (pP + 120#32) 10 tW).asSep ⋆ rFixed)
      tr_tbl_cp2 hcCp2 0x6001_1a2a#32 (spF + 1692#32) (pP + 80#32) c3
      (by decide) (by omega) hVCal hVTe2.1 hVTe2.2 hVP2p.1 hVP2p.2 (by decide) hAt5
      (by ac_rfl) rfl rfl rfl
  obtain ⟨st7, cW5, hAt7⟩ := stepMemcpyN (nW := 10)
      ((CryptoRegionV2.word (spF + 1652#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (spF + 1692#32) 10 zW).asSep ⋆
       (CryptoRegionV2.word (pP + 40#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (pP + 80#32) 10 zW).asSep ⋆
       (CryptoRegionV2.word (pP + 120#32) 10 tW).asSep ⋆ rFixed)
      tr_tbl_cp3 hcCp3 0x6001_1a3c#32 (spF + 1612#32) (0#32 + pP) c3
      (by decide) (by omega) hVCal hVTe0.1 hVTe0.2 hVP0.1 hVP0.2 (by decide) hAt6
      (by ac_rfl) rfl (by simp) rfl
  have hProjTe : (CryptoRegionV2.word (spF + 1612#32) 10 xW).asSep ⋆
      (CryptoRegionV2.word (spF + 1652#32) 10 yW).asSep ⋆
      (CryptoRegionV2.word (spF + 1692#32) 10 zW).asSep =
      ProjPointRegion (spF + 1612#32) xW yW zW := by
    unfold ProjPointRegion
    rw [show (spF + 1612#32) + 40#32 = spF + 1652#32 by rw [BitVec.add_assoc]; rfl,
        show (spF + 1612#32) + 80#32 = spF + 1692#32 by rw [BitVec.add_assoc]; rfl]
  let rFixed2 := (CryptoRegionV2.word (spF + 12#32) 320 tblW0).asSep ⋆
    (CryptoRegionV2.word (spF + 1452#32) 40 (fun i => stkW (363 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1732#32) 10 (fun i => stkW (433 + i))).asSep ⋆
    rPad ⋆ rSv ⋆ rOut outInit ⋆ rP ⋆ rD2 ⋆ frame
  obtain ⟨st8, cW6, dcx, dcy, dcz, dct, hAt8, hDX, hDY, hDZ, hDT, hBDx, hBDy, hBDz, hBDt⟩ :=
    stepDouble4 cb
      ((CryptoRegionV2.word (spF + 1292#32) 40 (fun i => stkW (323 + i))).asSep ⋆ rFixed2)
      tr_tbl_dbl hcDbl 0x6001_1a4c#32 (spF + 1772#32) (spF + 1612#32) c3
      ⟨by omega, by omega, by omega⟩ hVCal hVTc
      (hVSl 403 30 (by decide) (by decide)) (by decide) hAt7
      (by have hExtP : rP = (CryptoRegionV2.word pP 10 xW).asSep ⋆
            (CryptoRegionV2.word (pP + 40#32) 10 yW).asSep ⋆
            (CryptoRegionV2.word (pP + 80#32) 10 zW).asSep ⋆
            (CryptoRegionV2.word (pP + 120#32) 10 tW).asSep := rfl
          dsimp only [rFixed, rFixed2]; rw [hExtP, ← hProjTe, ← hN0W]; ac_rfl)
      hBX hBY hBZ rfl rfl rfl
  obtain ⟨st9, cW7, p2x, p2y, p2z, p2t, hAt9, hP2x', hP2y', hP2z', hP2t',
          hBP2x, hBP2y, hBP2z, hBP2t⟩ :=
    stepAsExtWide asExt (ProjPointRegion (spF + 1612#32) xW yW zW ⋆ rFixed2)
      tr_tbl_ext1 hcExt1 0x6001_1a5c#32 (spF + 1292#32) (spF + 1772#32) c3
      hCal.2.2.2 hVCal hVP2 hVTc (by decide) hAt8
      (by rw [word40_eq_extPointRegion (spF + 1292#32)]; ac_rfl)
      hBDx hBDy (fun i hi => Nat.lt_trans (hBDz i hi) (by decide)) hBDt rfl rfl rfl
  have hDblEq : edPointDouble ⟨feVal xW, feVal yW, feVal zW, 0⟩ = edPointDouble P := by
    unfold edPointDouble; rfl
  -- 4. Main loop (0x6001_1a5c -> 0x6001_1aae): compute Ai[1..7] = [3P..15P]
  let c4 : CurveCal12 := { c1 with s0 := spF + 1132#32, s1 := spF + 12#32 }
  obtain ⟨st10, _, hAt10, _, _⟩ := aluStep_curveAt tr_tbl_l2_init hcL2Init (fun _ => ())
    0x6001_1a62#32 spF c4 () hAt9 rfl
  let c4' : CurveCal12 :=
    { c1 with s0 := spF + 1132#32, s1 := spF + 12#32 + BitVec.ofNat 32 (160 * 0) }
  have hAt10' : CurveAt env st st10 0x6001_1a62#32 spF c4'
      ((CryptoRegionV2.word spCal calWords cW7).asSep ⋆
       (CryptoRegionV2.word (spF + 12#32) 320 tblW0).asSep ⋆
       ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
       ExtPointRegion (spF + 1452#32) (fun i => stkW (363 + i)) (fun i => stkW (363 + (10 + i)))
         (fun i => stkW (363 + (20 + i))) (fun i => stkW (363 + (30 + i))) ⋆
       ExtPointRegion (spF + 1612#32) xW yW zW (fun i => stkW (433 + i)) ⋆
       ExtPointRegion (spF + 1772#32) dcx dcy dcz dct ⋆
       rD2 ⋆ (rPad ⋆ rSv ⋆ rOut outInit ⋆ rP ⋆ frame)) :=
    (hAt10.updCal (c2 := c4')
      (CurveCal12.ext rfl (by dsimp only [c4, c4']; simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl)).reframe
      (by dsimp only [rFixed2]
          rw [word40_eq_extPointRegion (spF + 1452#32)]
          have hTe40 : ExtPointRegion (spF + 1612#32) xW yW zW (fun i => stkW (433 + i)) =
              ProjPointRegion (spF + 1612#32) xW yW zW ⋆
              (CryptoRegionV2.word (spF + 1732#32) 10 (fun i => stkW (433 + i))).asSep := by
            unfold ExtPointRegion ProjPointRegion
            rw [show (spF + 1612#32) + 120#32 = spF + 1732#32 by rw [BitVec.add_assoc]; rfl]
          rw [hTe40]; ac_rfl)
  have hInv0 : ∀ k ≤ 0, NafTable5EntryOk P tblW0 k := by
    intro k hk; have hk0 : k = 0 := by omega
    subst hk0
    have hC0 : ∀ i < 10, nafEntryAt tblW0 0 0 i = n0x i := fun i hi => by
      have h0 : tblW0 i = n0W i := by simpa using hTblInit 0 (by decide) i (by omega)
      unfold nafEntryAt; simp only [Nat.mul_zero, Nat.zero_add]; exact h0.trans (hN0W0 i hi)
    have hC1 : ∀ i < 10, nafEntryAt tblW0 0 1 i = n0y i := fun i hi => by
      have h0 : tblW0 (10 + i) = n0W (10 + i) := by
        simpa using hTblInit 0 (by decide) (10 + i) (by omega)
      unfold nafEntryAt; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      exact h0.trans (hN0W1 i hi)
    have hC2 : ∀ i < 10, nafEntryAt tblW0 0 2 i = n0z i := fun i hi => by
      have h0 : tblW0 (20 + i) = n0W (20 + i) := by
        simpa using hTblInit 0 (by decide) (20 + i) (by omega)
      unfold nafEntryAt; simp only [Nat.mul_zero, Nat.zero_add]; exact h0.trans (hN0W2 i hi)
    have hC3 : ∀ i < 10, nafEntryAt tblW0 0 3 i = n0t i := fun i hi => by
      have h0 : tblW0 (30 + i) = n0W (30 + i) := by
        simpa using hTblInit 0 (by decide) (30 + i) (by omega)
      unfold nafEntryAt; simp only [Nat.mul_zero, Nat.zero_add]; exact h0.trans (hN0W3 i hi)
    exact ⟨by rw [feVal_congr _ _ hC0]; exact hN0x,
      by rw [feVal_congr _ _ hC1]; exact hN0y,
      by rw [feVal_congr _ _ hC2]; exact hN0z,
      by rw [feVal_congr _ _ hC3]; exact hN0t,
      fun i hi => by rw [hC0 i hi]; exact hBN0x i hi,
      fun i hi => by rw [hC1 i hi]; exact hBN0y i hi,
      fun i hi => by rw [hC2 i hi]; exact hBN0z i hi,
      fun i hi => by rw [hC3 i hi]; exact hBN0t i hi⟩
  obtain ⟨st11, cW8, tblWF, tn0', tn1', tn2', tn3', te0', te1', te2', te3', tc0', tc1', tc2', tc3',
          hAt11, hTblFinal⟩ :=
    naf_tbl_main_loop env cb asExt hCal hVCal hVStk
      (hP2x'.trans (hDX.trans (by rw [hDblEq]))) (hP2y'.trans (hDY.trans (by rw [hDblEq])))
      (hP2z'.trans (hDZ.trans (by rw [hDblEq]))) (hP2t'.trans (hDT.trans (by rw [hDblEq])))
      hBP2x hBP2y hBP2z hBP2t 7 0 st10 cW7 tblW0 _ _ _ _ _ _ _ _ _ _ _ _
      (by decide) rfl hAt10' hInv0
  -- 5. Final memcpy(pOut, spF + 12, 1280) + epilogue (`exitSave5`)
  have hVTbl : WordNoWrap (spF + 12#32) 320 := hVSl 3 320 (by decide) (by decide)
  let c5 : CurveCal12 := { c1 with s0 := spF + 1132#32, s1 := spF + 1132#32 }
  let frOut := ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
    ExtPointRegion (spF + 1452#32) tn0' tn1' tn2' tn3' ⋆
    ExtPointRegion (spF + 1612#32) te0' te1' te2' te3' ⋆
    ExtPointRegion (spF + 1772#32) tc0' tc1' tc2' tc3' ⋆
    rPad ⋆ rSv ⋆ rP ⋆ rD2 ⋆ frame
  obtain ⟨st12, cW9, hAt12⟩ := stepMemcpyN (nW := 320) (dInit := outInit) (sW := tblWF)
    frOut tr_tbl_out hcOut 0x6001_1abe#32 (0#32 + pOut) (spF + 12#32) c5
    (by decide) (by omega) hVCal hVOut.1 hVOut.2 hVTbl.1 hVTbl.2 (by decide) hAt11
    (by dsimp only [spF, frOut, rOut, rD2]; ac_rfl) (by simp) rfl rfl
  let frEpi := rC cW9 ⋆ (CryptoRegionV2.word (spF + 12#32) 320 tblWF).asSep ⋆
    ExtPointRegion (spF + 1292#32) p2x p2y p2z p2t ⋆
    ExtPointRegion (spF + 1452#32) tn0' tn1' tn2' tn3' ⋆
    ExtPointRegion (spF + 1612#32) te0' te1' te2' te3' ⋆
    ExtPointRegion (spF + 1772#32) tc0' tc1' tc2' tc3' ⋆
    rPad ⋆ rOut tblWF ⋆ rP ⋆ rD2 ⋆ frame
  obtain ⟨kF, stF, hBF, hLF, hPcF, hSpOut, _, hCalF, hMemF⟩ :=
    exitSave5 frEpi tr_tbl_epi hcEpi 0x6001_1ad6#32 st12.mach.data.regs.X10 hDecRet hRaAl
      (hVSl 483 5 (by decide) (by decide)) hAt12
      (by dsimp only [frOut, frEpi, rC, rOut, rSv]; ac_rfl)
      hsv0 hsv1 hsv2 hsv3 hsv4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [BitVec.add_assoc]; simp) rfl
  obtain ⟨p2W, hP2W, _⟩ := extPointRegion_eq_word40 (spF + 1292#32) p2x p2y p2z p2t
  obtain ⟨tnW, hTnW, _⟩ := extPointRegion_eq_word40 (spF + 1452#32) tn0' tn1' tn2' tn3'
  obtain ⟨teW, hTeW, _⟩ := extPointRegion_eq_word40 (spF + 1612#32) te0' te1' te2' te3'
  obtain ⟨tcW, hTcW, _⟩ := extPointRegion_eq_word40 (spF + 1772#32) tc0' tc1' tc2' tc3'
  obtain ⟨stkW', hGlue⟩ := glueStk488 spF stkW tblWF p2W tnW teW tcW svW
  refine ⟨kF, stF, cW9, stkW', tblWF, hBF, hLF, hPcF, hSpOut.trans hSpF, hCalF, ?_, hTblFinal⟩
  rw [← hGlue]; dsimp only [frEpi, rC, rPad, rOut, rP, rD2] at hMemF
  rw [hP2W, hTnW, hTeW, hTcW] at hMemF
  refine Eq.mp (congrFun ?_ _) hMemF; ac_rfl

/-- Zero-assumption instantiation of `CompletedAsExtWideContract` (`stackWords = 232`) via
`bao1xBoot0_completedPoint_as_extended_gen` with `(Bx, By, Bz, Bt) = (2^26, 2^27, 3 * 2^26, 2^26)`.
-/
noncomputable def completedAsExtWide_concrete (env : MmioEnv 32) :
    CompletedAsExtWideContract env where
  stackWords := 232
  hPos := by decide
  sound := fun st frame spBase pOut pIn stackW o0 o1 o2 o3 xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVSp hVO hVI hBX hBY hBZ hBT hMem => by
    have hOX : WordNoWrap pOut 10 := ⟨hVO.1, by have := hVO.2; omega⟩
    have hOY : WordNoWrap (pOut + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVO (by decide) (by decide)
    have hOZ : WordNoWrap (pOut + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVO (by decide) (by decide)
    have hOT : WordNoWrap (pOut + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVO (by decide) (by decide)
    have hIX : WordNoWrap pIn 10 := ⟨hVI.1, by have := hVI.2; omega⟩
    have hIY : WordNoWrap (pIn + 40#32) 10 :=
      wordNoWrap_offset (off := 10) (m := 10) hVI (by decide) (by decide)
    have hIZ : WordNoWrap (pIn + 80#32) 10 :=
      wordNoWrap_offset (off := 20) (m := 10) hVI (by decide) (by decide)
    have hIT : WordNoWrap (pIn + 120#32) 10 :=
      wordNoWrap_offset (off := 30) (m := 10) hVI (by decide) (by decide)
    obtain ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal, hM',
            hx, hy, hz, ht, htx, hty, htz, htt⟩ :=
      bao1xBoot0_completedPoint_as_extended_gen env st frame spBase pOut pIn ra stackW
        o0 o1 o2 o3 xW yW zW tW
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
        hPc hSp hA0 hA1 hRa hRaAl hVSp
        hOX.toValid hOY.toValid hOZ.toValid hOT.toValid
        hIX.toValid hIY.toValid hIZ.toValid hIT.toValid
        hBX hBY hBZ hBT (sep_ac (by unfold ExtPointRegion; ac_rfl) hMem)
    exact ⟨k, st', stackW', exW, eyW, ezW, etW, hB, hL, hPc', hSp', hCal,
      sep_ac (by unfold ExtPointRegion; ac_rfl) hM', hx, hy, hz, ht,
      fe2625TightBound_to_bnd26 htx, fe2625TightBound_to_bnd26 hty,
      fe2625TightBound_to_bnd26 htz, fe2625TightBound_to_bnd26 htt⟩

theorem completedAsExtWide_concrete_stackWords (env : MmioEnv 32) :
    (completedAsExtWide_concrete env).stackWords = 232 := by rfl

/-- **ZERO-ASSUMPTION RV32IMAC Machine-Code Proof of
`NafLookupTable5::<ProjectiveNielsPoint>::from` (`0x6001_19ba..0x6001_1ad8`):**
Directly over `Boot0Steps` on `bao1x-boot0.img` with single `808`-word (`3,232`-byte) stack and
**ZERO unproved callees**, proving all 8 `ProjectiveNielsPoint` entries `Ai[0..7]` represent
`[P, 3P, 5P, 7P, 9P, 11P, 13P, 15P]` (`extToProjNiels (edOddMul P j)`). -/
theorem bao1xBoot0_naf_table5_from_zeroAssump (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pP : BitVec 32) (stackW outInit xW yW zW tW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_NAF_TABLE5_FROM)
    (hSp : st.mach.data.regs.get .sp = spBase + 3232#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pP)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVSp : WordNoWrap spBase 808) (hVOut : WordNoWrap pOut 320) (hVP : ExtPointValid pP)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 808 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 320 outInit).asSep ⋆
      ExtPointRegion pP xW yW zW tW ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) :
    let P : ExtPoint := ⟨feVal xW, feVal yW, feVal zW, feVal tW⟩
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 3232#32 ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 808 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 320 outW).asSep ⋆
        ExtPointRegion pP xW yW zW tW ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D2_OFF 40).asSep ⋆ frame) ∧
      (∀ j < 8, NafTable5EntryOk P outW j) := by
  obtain ⟨hVL, hVT, _, hSpEq⟩ :=
    carve_top_stack_nw (by decide : 0 < 488) (by decide : 488 ≤ 808) (calW := stackW) hVSp
  rw [hSpEq] at hMem
  obtain ⟨k, st', calW', stkW', outW, hB, hL, hPc', hSp', hCal, hM', hTbl⟩ :=
    bao1xBoot0_naf_table5_from_correct env (curveBaseContracts_concrete env)
      (completedAsExtWide_concrete env) 320
      (by rw [curveBaseContracts_concrete_memcpyStack, curveBaseContracts_concrete_subStack]
          dsimp only [completedAsExtWide_concrete]; decide)
      st frame spBase pOut pP stackW _ outInit xW yW zW tW ra
      hPc hSp hA0 hA1 hRa hRaAl hVL hVT hVOut hVP hBX hBY hBZ hBT
      (sep_ac (by ac_rfl) hMem)
  refine ⟨k, st', fun i => if i < 320 then calW' i else stkW' (i - 320), outW,
    hB, hL, hPc', hSp', hCal, ?_, hTbl⟩
  rw [← glue_top_stack (N := 808) (k := 488) calW' stkW' (by decide) (by decide)]
  exact sep_ac (by ac_rfl) hM'

end

/-! ## 5. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar_naf5_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar_naf5_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar_naf5_canonical'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar_naf5_canonical

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_naf_table5_from_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_naf_table5_from_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_naf_table5_from_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_naf_table5_from_zeroAssump

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
