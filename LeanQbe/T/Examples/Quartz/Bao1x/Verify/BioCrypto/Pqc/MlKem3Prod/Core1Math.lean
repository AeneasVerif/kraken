/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core1Lift
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure Firmware-to-FIPS-203 Math Bridge (`MlKem3Prod.Core1Math`)

Zero-Kraken-TCB mathematical equivalence between the exact RV32IMC+Zmmul bitvector formulas
executed by `k4_mlkem3_768_prod_c{1,2}` and `BoringSsl.Ref.MlKem768` / `Pqc.Math.*`:

1. Exact `.rodata` constant & `ZETAS_UP[0..127]` certificates (`mlkemConstsWords`).
2. 32-bit BitVec Unsigned Plantard (`bvPlantardU`, `bvSwarPl`), BaseMul-MAC (`bvBmPairProd`),
   `Z_UNSCALE` (`1976`), and `Z_SCALE1888` / `Z_Z0_SCALE1888` exact modular identities.
3. SWAR `CBD_2` word-to-nibble equivalence with `samplePolyCBD2` + branchless mod-`q` add.
4. `Compress_{4,10}`, `Decompress_10`, `Enc12`, `Dec12Check`, and 7-layer NTT/INTT bridge.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Exact `.rodata` Constants & `ZETAS_UP[0..127]` Table -/

/-- Exact 16-bit `ZETAS_UP[idx]` halfword read from `.rodata` (`48 + 2 * idx` bytes from `s0`). -/
def roZetaUp (idx : Nat) : BitVec 16 :=
  let w := mlkemConstsWords.getD (12 + idx / 2) 0#32
  if idx % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

/-- Expected 64 packed 32-bit words of `ZETAS_UP[0..127]` computed directly from `nttRoot`. -/
def expectedZetaWords : List (BitVec 32) :=
  (List.range 64).map fun i =>
    let lo := (mlkemQ - (nttRoot (2 * i) * 2 ^ 32) % mlkemQ) % mlkemQ
    let hi := (mlkemQ - (nttRoot (2 * i + 1) * 2 ^ 32) % mlkemQ) % mlkemQ
    BitVec.ofNat 16 hi ++ BitVec.ofNat 16 lo

/-- Exact `.L_consts` scalar constants verified directly on `mlkemConstsWords` (`c1` & `c2`). -/
theorem mlkemConstsWords_scalars :
    mlkemConstsWords.getD 0 0#32 = 3329#32 ∧
    mlkemConstsWords.getD 1 0#32 = 0x6ba8f301#32 ∧
    mlkemConstsWords.getD 2 0#32 = 0x0013afb8#32 ∧
    mlkemConstsWords.getD 3 0#32 = 0x97f44fac#32 ∧
    mlkemConstsWords.getD 4 0#32 = 0x912fe8a0#32 ∧
    mlkemConstsWords.getD 6 0#32 = 0x94921c26#32 ∧
    mlkemConstsWords.getD 7 0#32 = 0x5b075b07#32 ∧
    mlkemConstsWords.getD 8 0#32 = 0x0013afb8#32 ∧
    mlkemConstsWords.getD 9 0#32 = 0x0013afb8#32 ∧
    mlkemConstsWords.getD 10 0#32 = 0x55555555#32 ∧
    mlkemConstsWords.getD 11 0#32 = 0x0d010d01#32 := by decide

theorem mlkemConstsWords_zetas_eq : mlkemConstsWords.drop 12 = expectedZetaWords := by
  decide +kernel

theorem roZetaUp_spec (i : Nat) (hi : i < 128) :
    (roZetaUp i).toNat = (mlkemQ - (nttRoot i * 2 ^ 32) % mlkemQ) % mlkemQ := by
  have hw : mlkemConstsWords.getD (12 + i / 2) 0#32 = expectedZetaWords.getD (i / 2) 0#32 := by
    rw [← mlkemConstsWords_zetas_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold roZetaUp
  rw [hw]
  have hlt : i / 2 < 64 := by omega
  have hget : expectedZetaWords.getD (i / 2) 0#32 =
      BitVec.ofNat 16 ((mlkemQ - (nttRoot (2 * (i / 2) + 1) * 2 ^ 32) % mlkemQ) % mlkemQ) ++
      BitVec.ofNat 16 ((mlkemQ - (nttRoot (2 * (i / 2)) * 2 ^ 32) % mlkemQ) % mlkemQ) := by
    unfold expectedZetaWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    rfl
  rw [hget]
  have hmodLt : ∀ n, n % mlkemQ < 2 ^ 16 := fun n =>
    Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide)
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h0 | h1
  · simp only [h0, ↓reduceIte, show 2 * (i / 2) = i by omega]
    have hlo : ∀ a b : BitVec 16, ((a ++ b).extractLsb' 0 16).toNat = b.toNat := fun a b => by
      wnf_omega
    rw [hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hmodLt _)]
  · simp only [h1, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte, show 2 * (i / 2) + 1 = i by omega]
    have hhi : ∀ a b : BitVec 16, ((a ++ b).extractLsb' 16 16).toNat = a.toNat := fun a b => by
      wnf_omega
    rw [hhi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hmodLt _)]

theorem roZetaUp_mul_qinv_eq_makePlantardZu (i : Nat) (hi : i < 128) :
    ((roZetaUp i).zeroExtend 32 * mlkemQInv32Bv).toNat =
      makePlantardZu mlkemQ mlkemQInv32 (nttRoot i) := by
  have hz := roZetaUp_spec i hi
  unfold makePlantardZu
  rw [BitVec.toNat_mul, show ((roZetaUp i).zeroExtend 32).toNat = (roZetaUp i).toNat by
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : (roZetaUp i).toNat < 2 ^ 32)],
    show mlkemQInv32Bv.toNat = mlkemQInv32 by decide, hz]

/-- Exact BaseMul gamma constant computed by `.L_bm_pair` for pair index `k < 128`:
even `k` uses `ZETAS_UP[64 + k/2] * QINV32_POS`, odd `k` uses `-zu + 1`. -/
def bmGammaZu (k : Nat) : BitVec 32 :=
  let raw := (roZetaUp (64 + k / 2)).zeroExtend 32 * mlkemQInv32Bv
  if k % 2 = 0 then raw else (0#32 - raw) + 1#32

private theorem bitRev7_half_id :
    ∀ k : Fin 128,
      2 * bitRev7 k.val + 1 = bitRev7 (64 + k.val / 2) + 128 * (k.val % 2) := by
  decide +kernel

private theorem nttRoot_half_modRoot (k : Nat) (hk : k < 128) :
    modRoot k =
      if k % 2 = 0 then nttRoot (64 + k / 2)
      else (mlkemQ - nttRoot (64 + k / 2)) % mlkemQ := by
  have h128 : powMod mlkemZeta 128 mlkemQ = mlkemQ - 1 := by decide +kernel
  have hbr := bitRev7_half_id ⟨k, hk⟩
  unfold modRoot nttRoot
  rw [hbr]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · simp [h0]
  · simp only [h1, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte, Nat.mul_one]
    rw [powMod_add mlkemZeta _ 128 mlkemQ (by decide), h128]
    have hlt : powMod mlkemZeta (bitRev7 (64 + k / 2)) mlkemQ < mlkemQ := by
      unfold powMod; cases bitRev7 (64 + k / 2) <;> exact Nat.mod_lt _ (by decide)
    generalize powMod mlkemZeta (bitRev7 (64 + k / 2)) mlkemQ = x at hlt ⊢
    unfold mlkemQ at hlt ⊢
    by_cases hx0 : x = 0
    · subst hx0; decide
    · rw [Nat.mod_eq_of_lt (by omega : 3329 - x < 3329)]
      have hre : x * 3328 = (3329 - x) + (x - 1) * 3329 := by omega
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem bmGammaZu_spec (k : Nat) (hk : k < 128) :
    (bmGammaZu k).toNat = makePlantardZu mlkemQ mlkemQInv32 (modRoot k) := by
  have hmod := nttRoot_half_modRoot k hk
  have hraw := roZetaUp_mul_qinv_eq_makePlantardZu (64 + k / 2) (by omega)
  unfold bmGammaZu
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · simp only [h0, ↓reduceIte] at hmod ⊢
    rw [hmod, hraw]
  · simp only [h1, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte] at hmod ⊢
    rw [hmod]
    have hinv : (mlkemQ * mlkemQInv32) % 2 ^ 32 = 1 := mlkemQInv32_spec
    have hneg : ∀ z : Nat, 0 < z → z < mlkemQ →
        ((0#32 - BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)) + 1#32).toNat =
          makePlantardZu mlkemQ mlkemQInv32 ((mlkemQ - z) % mlkemQ) := by
      intro z hzPos hz
      have hnegB : (mlkemQ - ((mlkemQ - z) % mlkemQ * 2 ^ 32) % mlkemQ) % mlkemQ =
          (mlkemQ - (mlkemQ - (z * 2 ^ 32) % mlkemQ) % mlkemQ) % mlkemQ := by
        unfold mlkemQ at hzPos hz ⊢
        have hsub : (3329 - z) % 3329 = 3329 - z := Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        generalize (2 ^ 32 : Nat) = R
        have hsum : ((3329 - z) * R + z * R) % 3329 = 0 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_mod_right]
        have hlt1 := Nat.mod_lt (z * R) (by decide : 0 < 3329)
        have hlt2 := Nat.mod_lt ((3329 - z) * R) (by decide : 0 < 3329)
        rw [Nat.add_mod] at hsum
        omega
      have hbPos : 0 < (mlkemQ - (z * 2 ^ 32) % mlkemQ) % mlkemQ := by
        have hnz : (z * 2 ^ 32) % mlkemQ ≠ 0 := by
          intro h0
          have h1 : (z * (2 ^ 32 * mlkemInvPow32)) % mlkemQ = z % mlkemQ := by
            rw [Nat.mul_mod, mlkemInvPow32_spec, Nat.mul_one, Nat.mod_mod]
          rw [← Nat.mul_assoc, Nat.mul_mod (z * 2 ^ 32), h0, Nat.zero_mul, Nat.zero_mod,
            Nat.mod_eq_of_lt hz] at h1
          omega
        have hlt := Nat.mod_lt (z * 2 ^ 32) (by decide : 0 < mlkemQ)
        rw [Nat.mod_eq_of_lt (by omega : mlkemQ - (z * 2 ^ 32) % mlkemQ < mlkemQ)]
        omega
      unfold makePlantardZu
      rw [hnegB]
      have hblt : (mlkemQ - (z * 2 ^ 32) % mlkemQ) % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
      generalize (mlkemQ - (z * 2 ^ 32) % mlkemQ) % mlkemQ = b at hbPos hblt ⊢
      have hsub1 : ∀ u : Nat, u < 2 ^ 32 →
          (0#32 - BitVec.ofNat 32 u + 1#32).toNat = (2 ^ 32 - u + 1) % 2 ^ 32 := fun u hu => by
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
        omega
      have hmb : (mlkemQ - b) % mlkemQ = mlkemQ - b := Nat.mod_eq_of_lt (by omega)
      rw [hmb]
      have hsum : ((mlkemQ - b) * mlkemQInv32 + b * mlkemQInv32) % 2 ^ 32 = 1 := by
        have hadd : (mlkemQ - b) * mlkemQInv32 + b * mlkemQInv32 = mlkemQ * mlkemQInv32 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [hadd]
        exact hinv
      rw [Nat.add_mod] at hsum
      have hm1 := Nat.mod_lt ((mlkemQ - b) * mlkemQInv32) (by decide : 0 < 2 ^ 32)
      have hm2 := Nat.mod_lt (b * mlkemQInv32) (by decide : 0 < 2 ^ 32)
      rw [hsub1 (b * mlkemQInv32 % 2 ^ 32) hm2]
      omega
    have hrawEq : (roZetaUp (64 + k / 2)).zeroExtend 32 * mlkemQInv32Bv =
        BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (nttRoot (64 + k / 2))) :=
      BitVec.eq_of_toNat_eq (by
        rw [hraw, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hraw ▸ BitVec.isLt _)])
    rw [hrawEq]
    have hnttPos : 0 < nttRoot (64 + k / 2) ∧ nttRoot (64 + k / 2) < mlkemQ := by
      have hfin : ∀ j : Fin 64, 0 < nttRoot (64 + j.val) ∧ nttRoot (64 + j.val) < mlkemQ := by
        decide +kernel
      exact hfin ⟨k / 2, by omega⟩
    exact hneg _ hnttPos.1 hnttPos.2

private theorem intt_bitRev7_sum :
    ∀ (s : Fin 7) (blk : Fin 64), blk.val < 2 ^ s.val →
      bitRev7 (2 * 2 ^ s.val - 1 - blk.val) + 128 = 256 - bitRev7 (2 ^ s.val + blk.val) := by
  decide +kernel

theorem intt_zeta_neg_invNttRoot (s : Nat) (hs : s < 7) (blk : Nat) (hblk : blk < 2 ^ s) :
    nttRoot (2 * 2 ^ s - 1 - blk) = (mlkemQ - invNttRoot (2 ^ s + blk)) % mlkemQ := by
  have h128 : powMod mlkemZeta 128 mlkemQ = mlkemQ - 1 := by decide +kernel
  have hblk64 : blk < 64 := by
    have : 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hbr : 256 - bitRev7 (2 ^ s + blk) = bitRev7 (2 * 2 ^ s - 1 - blk) + 128 :=
    (intt_bitRev7_sum ⟨s, hs⟩ ⟨blk, hblk64⟩ hblk).symm
  unfold nttRoot invNttRoot
  rw [hbr, powMod_add mlkemZeta _ 128 mlkemQ (by decide), h128]
  have hlt : powMod mlkemZeta (bitRev7 (2 * 2 ^ s - 1 - blk)) mlkemQ < mlkemQ := by
    unfold powMod; cases bitRev7 (2 * 2 ^ s - 1 - blk) <;> exact Nat.mod_lt _ (by decide)
  generalize powMod mlkemZeta (bitRev7 (2 * 2 ^ s - 1 - blk)) mlkemQ = x at hlt ⊢
  unfold mlkemQ at hlt ⊢
  by_cases hx0 : x = 0
  · subst hx0; decide
  · have hre : x * 3328 = (3329 - x) + (x - 1) * 3329 := by omega
    rw [show 3329 - 1 = 3328 from rfl, hre, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 3329 - x < 3329),
      show 3329 - (3329 - x) = x by omega, Nat.mod_eq_of_lt hlt]

theorem invNttRoot_one : invNttRoot 1 = 1600 := by decide +kernel
theorem nttRoot_one : nttRoot 1 = 1729 := by decide +kernel

theorem zOne_eq_makePlantardZu :
    (0x0013afb8#32).toNat = makePlantardZu mlkemQ mlkemQInv32 1 := by decide

theorem zUnscale_eq_makePlantardZu :
    (0x97f44fac#32).toNat = makePlantardZu mlkemQ mlkemQInv32 mlkemPlantardUnscale := by decide

theorem zScale1888_eq_makePlantardZu :
    (0x912fe8a0#32).toNat = makePlantardZu mlkemQ mlkemQInv32 mlkemPlantardScale1888 := by decide

/-- Note: `.L_i1_p2` computes `(b + 16*q - a) * Z_Z0_SCALE1888 = (a - b) * inv128 * invNttRoot 1`,
since `nttRoot 1 = 1729 ≡ -invNttRoot 1 (mod 3329)`! -/
theorem zZ0Scale1888_eq_makePlantardZu :
    (0x94921c26#32).toNat =
      makePlantardZu mlkemQ mlkemQInv32 ((mlkemPlantardScale1888 * nttRoot 1) % mlkemQ) := by
  rw [nttRoot_one]; decide

theorem mlkemNegInvPow32_mul_unscale :
    (mlkemNegInvPow32 * mlkemPlantardUnscale) % mlkemQ = 1 := by decide

theorem mlkemNegInvPow32_mul_scale1888 :
    (mlkemNegInvPow32 * mlkemPlantardScale1888) % mlkemQ = mlkemInv128 := by decide

theorem mlkemNegInvPow32_mul_z0Scale1888 :
    (mlkemNegInvPow32 * ((mlkemPlantardScale1888 * nttRoot 1) % mlkemQ)) % mlkemQ =
      (mlkemInv128 * (mlkemQ - invNttRoot 1)) % mlkemQ := by
  rw [nttRoot_one, invNttRoot_one]; decide

/-! ## 2. RV32IM+Zmmul BitVec Unsigned Plantard, SWAR & BaseMul Identities -/

/-- Exact 2-instruction RV32M Unsigned Plantard (`mul t, a, zu; mulhu t, t, gp`). -/
def bvPlantardU (a zu : BitVec 32) : BitVec 32 :=
  (((a * zu).zeroExtend 64 * (BitVec.ofNat 32 mlkemQ).zeroExtend 64) >>> 32).setWidth 32

theorem bvPlantardU_toNat (a zu : BitVec 32) :
    (bvPlantardU a zu).toNat = plantardU mlkemQ a.toNat zu.toNat := by
  unfold bvPlantardU plantardU
  have h1 : ((a * zu).zeroExtend 64).toNat = (a.toNat * zu.toNat) % 2 ^ 32 := by
    simp [BitVec.zeroExtend, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (by omega : (a.toNat * zu.toNat) % 2 ^ 32 < 2 ^ 64)]
  have h2 : ((BitVec.ofNat 32 mlkemQ).zeroExtend 64).toNat = mlkemQ := by decide
  have hprod : (a.toNat * zu.toNat) % 2 ^ 32 * mlkemQ < 2 ^ 64 := by
    have hlt := Nat.mod_lt (a.toNat * zu.toNat) (by decide : 0 < 2 ^ 32)
    unfold mlkemQ; omega
  have hqLt : (a.toNat * zu.toNat) % 2 ^ 32 * mlkemQ / 2 ^ 32 < 2 ^ 32 := by
    have hlt := Nat.mod_lt (a.toNat * zu.toNat) (by decide : 0 < 2 ^ 32)
    unfold mlkemQ; omega
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, h1, h2,
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hqLt]

theorem bvPlantardU_lt_q (a zu : BitVec 32) : (bvPlantardU a zu).toNat < mlkemQ := by
  rw [bvPlantardU_toNat]
  exact plantardU_lt mlkemQ a.toNat zu.toNat (by decide)

theorem bvPlantardU_exact (a zu : BitVec 32) (z : Nat)
    (ha : a.toNat ≤ 1290167) (hzu : zu.toNat = makePlantardZu mlkemQ mlkemQInv32 z) :
    (bvPlantardU a zu).toNat = (a.toNat * z) % mlkemQ := by
  rw [bvPlantardU_toNat, hzu]
  exact (mlkem_plantardU_exact a.toNat z ha).1

theorem bvPlantardU_raw_qinv (a : BitVec 32) :
    (bvPlantardU a mlkemQInv32Bv).toNat = (a.toNat * mlkemNegInvPow32) % mlkemQ := by
  rw [bvPlantardU_toNat]
  have hzu : mlkemQInv32Bv.toNat = makeRawZu mlkemQInv32 1 := by decide
  rw [hzu]
  have hfit : a.toNat * 1 < 2 ^ 32 := by have := a.isLt; omega
  simpa using mlkem_plantardU_raw a.toNat 1 hfit

/-- Exact 2-lane SWAR Plantard helper (`.L_swar_pl`). -/
def bvSwarPl (w zu : BitVec 32) : BitVec 32 :=
  let hi := bvPlantardU (w >>> 16) zu
  let lo := bvPlantardU (w &&& 0x0000ffff#32) zu
  (hi <<< 16) ||| lo

theorem bvSwarPl_lanes (w zu : BitVec 32) (z : Nat)
    (hzu : zu.toNat = makePlantardZu mlkemQ mlkemQInv32 z) :
    ((bvSwarPl w zu).extractLsb' 0 16).toNat = ((w.extractLsb' 0 16).toNat * z) % mlkemQ ∧
    ((bvSwarPl w zu).extractLsb' 16 16).toNat = ((w.extractLsb' 16 16).toNat * z) % mlkemQ ∧
    ((bvSwarPl w zu).extractLsb' 0 16).toNat < mlkemQ ∧
    ((bvSwarPl w zu).extractLsb' 16 16).toNat < mlkemQ := by
  have hloEq : (w &&& 0x0000ffff#32).toNat = (w.extractLsb' 0 16).toNat := by wnf_omega
  have hhiEq : (w >>> 16).toNat = (w.extractLsb' 16 16).toNat := by wnf_omega
  have hloLt : (w &&& 0x0000ffff#32).toNat ≤ 1290167 := by
    rw [hloEq]; have := (w.extractLsb' 0 16).isLt; omega
  have hhiLt : (w >>> 16).toNat ≤ 1290167 := by
    rw [hhiEq]; have := (w.extractLsb' 16 16).isLt; omega
  have hPLo := bvPlantardU_exact (w &&& 0x0000ffff#32) zu z hloLt hzu
  have hPHi := bvPlantardU_exact (w >>> 16) zu z hhiLt hzu
  have hltLo : (bvPlantardU (w &&& 0x0000ffff#32) zu).toNat < 3329 := bvPlantardU_lt_q _ _
  have hltHi : (bvPlantardU (w >>> 16) zu).toNat < 3329 := bvPlantardU_lt_q _ _
  have hExtLo : ((bvSwarPl w zu).extractLsb' 0 16).toNat =
      (bvPlantardU (w &&& 0x0000ffff#32) zu).toNat := by
    unfold bvSwarPl; dsimp only
    generalize bvPlantardU (w >>> 16) zu = a at hltHi ⊢
    generalize bvPlantardU (w &&& 0x0000ffff#32) zu = b at hltLo ⊢
    wnf_omega
  have hExtHi : ((bvSwarPl w zu).extractLsb' 16 16).toNat =
      (bvPlantardU (w >>> 16) zu).toNat := by
    unfold bvSwarPl; dsimp only
    generalize bvPlantardU (w >>> 16) zu = a at hltHi ⊢
    generalize bvPlantardU (w &&& 0x0000ffff#32) zu = b at hltLo ⊢
    wnf_omega
  rw [hExtLo, hExtHi, hPLo, hPHi, hloEq, hhiEq]
  exact ⟨rfl, rfl, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- Exact `.L_bm_pair` SWAR output word (without accumulation) for pair `k < 128`. -/
def bvBmPairProd (k : Nat) (a0 a1 b0 b1 : BitVec 32) : BitVec 32 :=
  let t1 := bvPlantardU b1 (bmGammaZu k)
  let c0 := bvPlantardU (a1 * t1 + a0 * b0) mlkemQInv32Bv
  let c1 := bvPlantardU (a0 * b1 + a1 * b0) mlkemQInv32Bv
  c0 ||| (c1 <<< 16)

/-- Exact equivalence of `.L_bm_pair` with `(-2^-32) · baseCaseMultiply` mod `q = 3329`! -/
theorem bvBmPairProd_spec (k : Nat) (hk : k < 128) (a0 a1 b0 b1 : BitVec 32)
    (ha0 : a0.toNat < 4096) (ha1 : a1.toNat < 4096)
    (hb0 : b0.toNat < 65536) (hb1 : b1.toNat < 65536) :
    let (r0, r1) := baseCaseMultiply a0.toNat a1.toNat b0.toNat b1.toNat (modRoot k)
    ((bvBmPairProd k a0 a1 b0 b1).extractLsb' 0 16).toNat = (r0 * mlkemNegInvPow32) % mlkemQ ∧
    ((bvBmPairProd k a0 a1 b0 b1).extractLsb' 16 16).toNat = (r1 * mlkemNegInvPow32) % mlkemQ ∧
    ((bvBmPairProd k a0 a1 b0 b1).extractLsb' 0 16).toNat < mlkemQ ∧
    ((bvBmPairProd k a0 a1 b0 b1).extractLsb' 16 16).toNat < mlkemQ := by
  dsimp only [baseCaseMultiply]
  have ht1 : (bvPlantardU b1 (bmGammaZu k)).toNat = (b1.toNat * modRoot k) % mlkemQ :=
    bvPlantardU_exact b1 (bmGammaZu k) (modRoot k) (by omega) (bmGammaZu_spec k hk)
  have hmul0 : (a1 * bvPlantardU b1 (bmGammaZu k) + a0 * b0).toNat =
      a1.toNat * ((b1.toNat * modRoot k) % mlkemQ) + a0.toNat * b0.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, ht1]
    have hq : (b1.toNat * modRoot k) % mlkemQ < 3329 := Nat.mod_lt _ (by decide)
    have h1 : a1.toNat * ((b1.toNat * modRoot k) % mlkemQ) < 4096 * 3329 :=
      Nat.mul_lt_mul'' ha1 hq
    have h2 : a0.toNat * b0.toNat < 4096 * 65536 := Nat.mul_lt_mul'' ha0 hb0
    have hm1 : a1.toNat * ((b1.toNat * modRoot k) % mlkemQ) % 2 ^ 32 =
        a1.toNat * ((b1.toNat * modRoot k) % mlkemQ) := Nat.mod_eq_of_lt (by omega)
    have hm2 : a0.toNat * b0.toNat % 2 ^ 32 = a0.toNat * b0.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2, Nat.mod_eq_of_lt (by omega)]
  have hmul1 : (a0 * b1 + a1 * b0).toNat = a0.toNat * b1.toNat + a1.toNat * b0.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
    have h1 : a0.toNat * b1.toNat < 4096 * 65536 := Nat.mul_lt_mul'' ha0 hb1
    have h2 : a1.toNat * b0.toNat < 4096 * 65536 := Nat.mul_lt_mul'' ha1 hb0
    have hm1 : a0.toNat * b1.toNat % 2 ^ 32 = a0.toNat * b1.toNat := Nat.mod_eq_of_lt (by omega)
    have hm2 : a1.toNat * b0.toNat % 2 ^ 32 = a1.toNat * b0.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2, Nat.mod_eq_of_lt (by omega)]
  have hc0Lt :
      (bvPlantardU (a1 * bvPlantardU b1 (bmGammaZu k) + a0 * b0) mlkemQInv32Bv).toNat < 3329 :=
    bvPlantardU_lt_q _ _
  have hc1Lt : (bvPlantardU (a0 * b1 + a1 * b0) mlkemQInv32Bv).toNat < 3329 :=
    bvPlantardU_lt_q _ _
  have hExt0 : ((bvBmPairProd k a0 a1 b0 b1).extractLsb' 0 16).toNat =
      (bvPlantardU (a1 * bvPlantardU b1 (bmGammaZu k) + a0 * b0) mlkemQInv32Bv).toNat := by
    unfold bvBmPairProd
    dsimp only
    generalize
      bvPlantardU (a1 * bvPlantardU b1 (bmGammaZu k) + a0 * b0) mlkemQInv32Bv = x at hc0Lt ⊢
    generalize bvPlantardU (a0 * b1 + a1 * b0) mlkemQInv32Bv = y at hc1Lt ⊢
    wnf_omega
  have hExt1 : ((bvBmPairProd k a0 a1 b0 b1).extractLsb' 16 16).toNat =
      (bvPlantardU (a0 * b1 + a1 * b0) mlkemQInv32Bv).toNat := by
    unfold bvBmPairProd
    dsimp only
    generalize
      bvPlantardU (a1 * bvPlantardU b1 (bmGammaZu k) + a0 * b0) mlkemQInv32Bv = x at hc0Lt ⊢
    generalize bvPlantardU (a0 * b1 + a1 * b0) mlkemQInv32Bv = y at hc1Lt ⊢
    wnf_omega
  rw [hExt0, hExt1, bvPlantardU_raw_qinv, bvPlantardU_raw_qinv, hmul0, hmul1]
  refine ⟨?_, ?_, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · rw [Nat.mul_mod ((a0.toNat * b0.toNat + _) % _), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod (_ + a0.toNat * b0.toNat)]
    have hsum : (a1.toNat * ((b1.toNat * modRoot k) % mlkemQ) + a0.toNat * b0.toNat) % mlkemQ =
        (a0.toNat * b0.toNat + a1.toNat * b1.toNat * modRoot k) % mlkemQ := by
      rw [Nat.add_comm, Nat.add_mod, Nat.mul_mod a1.toNat, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.mul_assoc, ← Nat.add_mod]
    rw [hsum, ← Nat.mul_mod]
  · rw [Nat.mul_mod ((a0.toNat * b1.toNat + _) % _), Nat.mod_mod, ← Nat.mul_mod]

/-! ## 3. Firmware SWAR `CBD_2` (`.L_cbd2_poly_a`) & Branchless Mod-`q` Add -/

/-- Exact firmware word transform in `.L_cbd2_poly_a`:
`t := (w &&& 0x55555555) + ((w >>> 1) &&& 0x55555555)`. -/
def fwCbd2Word (w : BitVec 32) : BitVec 32 :=
  (w &&& 0x55555555#32) + ((w >>> 1) &&& 0x55555555#32)

/-- Extract nibble `j < 8` (`(a₀+a₁) - (b₀+b₁) ∈ [-2, 2]` as 32-bit two's complement). -/
def fwCbd2Diff (w : BitVec 32) (j : Nat) : BitVec 32 :=
  let t := fwCbd2Word w >>> (4 * j)
  (t &&& 3#32) - ((t >>> 2) &&& 3#32)

/-- Branchless mod-`q` add in `.L_c2_add` (`mode = 1`). -/
def fwBranchlessModQ (x : BitVec 32) : BitVec 32 :=
  let s1 := x + ((BitVec.sshiftRight x 31) &&& 3329#32)
  let s2 := s1 - 3329#32
  s2 + ((BitVec.sshiftRight s2 31) &&& 3329#32)

private theorem cbd2_pair_add_exact (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hpa : ∀ m < 16, (a / 2 ^ (2 * m)) % 4 ≤ 1)
    (hpb : ∀ m < 16, (b / 2 ^ (2 * m)) % 4 ≤ 1) :
    a + b < 2 ^ 32 ∧ ∀ m < 16,
      ((a + b) / 2 ^ (2 * m)) % 4 = (a / 2 ^ (2 * m)) % 4 + (b / 2 ^ (2 * m)) % 4 := by
  have hnoc : ∀ k ≤ 16, a % 2 ^ (2 * k) + b % 2 ^ (2 * k) < 2 ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hlo := ih (by omega)
      have ha1 := hpa k (by omega)
      have hb1 := hpb k (by omega)
      have hmul : 2 ^ (2 * k) * ((a / 2 ^ (2 * k)) % 4 + (b / 2 ^ (2 * k)) % 4) ≤
          2 ^ (2 * k) * 2 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at hmul
      rw [show 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add],
        Nat.mod_mul, Nat.mod_mul]
      omega
  refine ⟨by
    have h16 := hnoc 16 (Nat.le_refl 16)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h16,
    fun m hm => ?_⟩
  have hlo := hnoc m (by omega)
  have hpos := Nat.two_pow_pos (2 * m)
  have hdm_a := Nat.div_add_mod a (2 ^ (2 * m))
  have hdm_b := Nat.div_add_mod b (2 ^ (2 * m))
  have hdiv : (a + b) / 2 ^ (2 * m) = a / 2 ^ (2 * m) + b / 2 ^ (2 * m) := by
    have hre : a + b = (a % 2 ^ (2 * m) + b % 2 ^ (2 * m)) +
        (a / 2 ^ (2 * m) + b / 2 ^ (2 * m)) * 2 ^ (2 * m) := by
      rw [Nat.add_mul, Nat.mul_comm (a / _), Nat.mul_comm (b / _)]; omega
    rw [hre, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
  have ha1 := hpa m hm; have hb1 := hpb m hm
  rw [hdiv]; omega

private theorem mask55_pair (x : BitVec 32) (m : Nat) (hm : m < 16) :
    ((x &&& 0x55555555#32).toNat / 2 ^ (2 * m)) % 4 = (x.toNat / 2 ^ (2 * m)) % 2 := by
  have hm55 : ∀ m : Fin 16, ((0x55555555#32).toNat / 2 ^ (2 * m.val)) % 4 = 1 := by decide +kernel
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  have hand3 : ∀ a b c : Nat, (a &&& b) &&& c = (a &&& c) &&& (b &&& c) := fun a b c =>
    Nat.eq_of_testBit_eq fun i => by simp [Bool.and_assoc, Bool.and_left_comm]
  rw [BitVec.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, h4,
    ← Nat.and_two_pow_sub_one_eq_mod, hand3, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show (2 ^ 2 : Nat) = 4 from rfl, hm55 ⟨m, hm⟩]
  have h1 : (1 : Nat) = 2 ^ 1 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]

theorem fwCbd2Diff_nibble_exact (w : BitVec 32) (j : Nat) (hj : j < 8) :
    let nib := BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)
    (fwCbd2Diff w j + 3329#32).toNat % mlkemQ = cbd2RefNibble nib ∧
    mlkemQ - 2 ≤ (fwCbd2Diff w j + 3329#32).toNat ∧
    (fwCbd2Diff w j + 3329#32).toNat ≤ mlkemQ + 2 := by
  let a := w &&& 0x55555555#32
  let b := (w >>> 1) &&& 0x55555555#32
  have hpa : ∀ m < 16, (a.toNat / 2 ^ (2 * m)) % 4 ≤ 1 := fun m hm => by
    rw [mask55_pair w m hm]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hpb : ∀ m < 16, (b.toNat / 2 ^ (2 * m)) % 4 ≤ 1 := fun m hm => by
    rw [mask55_pair (w >>> 1) m hm]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have ⟨hsumLt, hpair⟩ := cbd2_pair_add_exact a.toNat b.toNat a.isLt b.isLt hpa hpb
  have hfwNat : (fwCbd2Word w).toNat = a.toNat + b.toNat := by
    unfold fwCbd2Word; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
  have hpairW : ∀ m < 16, ((fwCbd2Word w).toNat / 2 ^ (2 * m)) % 4 =
      (w.toNat / 2 ^ (2 * m)) % 2 + (w.toNat / 2 ^ (2 * m + 1)) % 2 := fun m hm => by
    rw [hfwNat, hpair m hm, mask55_pair w m hm, mask55_pair (w >>> 1) m hm,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      show 2 ^ 1 * 2 ^ (2 * m) = 2 ^ (2 * m + 1) by rw [Nat.pow_one, Nat.pow_succ, Nat.mul_comm]]
  have hx : ((fwCbd2Word w >>> (4 * j)) &&& 3#32).toNat =
      (w.toNat / 2 ^ (4 * j)) % 2 + (w.toNat / 2 ^ (4 * j + 1)) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      show 3 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, show 4 * j = 2 * (2 * j) by omega]
    exact hpairW (2 * j) (by omega)
  have hy : (((fwCbd2Word w >>> (4 * j)) >>> 2) &&& 3#32).toNat =
      (w.toNat / 2 ^ (4 * j + 2)) % 2 + (w.toNat / 2 ^ (4 * j + 3)) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      show 3 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 2 ^ 2 = 4 from rfl, show 4 * j + 2 = 2 * (2 * j + 1) by omega]
    simpa [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega] using hpairW (2 * j + 1) (by omega)
  have hdiv : ∀ k < 4, (w.toNat / 2 ^ (4 * j + k)) % 2 =
      (((w.toNat / 2 ^ (4 * j)) % 16) / 2 ^ k) % 2 := fun k hk => by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    generalize w.toNat / 2 ^ (4 * j) = u
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> omega
  dsimp only
  unfold fwCbd2Diff cbd2RefNibble
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_sub, hx, hy,
    show (3329#32).toNat = 3329 from rfl,
    show (BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)).toNat = (w.toNat / 2 ^ (4 * j)) % 16 by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 16))]]
  have h0 := hdiv 0 (by decide)
  have h1 := hdiv 1 (by decide)
  have h2 := hdiv 2 (by decide)
  have h3 := hdiv 3 (by decide)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h0 h1
  rw [h0, h1, h2, h3]
  have hu : (w.toNat / 2 ^ (4 * j)) % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize (w.toNat / 2 ^ (4 * j)) % 16 = u at hu ⊢
  have hfin : ∀ v : Fin 16,
      let x := v.val % 2 + v.val / 2 % 2
      let y := v.val / 4 % 2 + v.val / 8 % 2
      ((2 ^ 32 - y + x) % 2 ^ 32 + 3329) % 2 ^ 32 % 3329 = (x + 3329 - y) % 3329 ∧
      3329 - 2 ≤ ((2 ^ 32 - y + x) % 2 ^ 32 + 3329) % 2 ^ 32 ∧
      ((2 ^ 32 - y + x) % 2 ^ 32 + 3329) % 2 ^ 32 ≤ 3329 + 2 := by
    decide +kernel
  exact hfin ⟨u, hu⟩

private theorem sshift31_and_q (x : BitVec 32) :
    (BitVec.sshiftRight x 31 &&& 3329#32) = if 2 ^ 31 ≤ x.toNat then 3329#32 else 0#32 := by
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := by
    have h1 : x.msb = x.getLsbD 31 := BitVec.msb_eq_getLsbD_last x
    rw [h1, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hx := x.isLt
    by_cases h : 2 ^ 31 ≤ x.toNat
    · simp only [h, decide_true, show (x.toNat / 2 ^ 31) % 2 = 1 by omega]
    · simp only [h, decide_false, show (x.toNat / 2 ^ 31) % 2 = 0 by omega]; rfl
  have hbit31 : x.getLsbD 31 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
  by_cases h0 : i = 0
  · subst h0
    simp only [Nat.add_zero, show (31 : Nat) < 32 by decide, ↓reduceIte, hbit31, hmsb]
    by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h]
  · simp only [show ¬ (31 + i < 32) by omega, ↓reduceIte, hmsb]
    by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h, hi]

private theorem fwBranchlessModQ_spec (x : BitVec 32)
    (hx : x.toNat < 2 * mlkemQ ∨ 2 ^ 32 - mlkemQ ≤ x.toNat) :
    (fwBranchlessModQ x).toNat =
      if x.toNat < mlkemQ then x.toNat
      else if x.toNat < 2 * mlkemQ then x.toNat - mlkemQ
      else x.toNat + mlkemQ - 2 ^ 32 := by
  unfold mlkemQ at hx ⊢
  unfold fwBranchlessModQ
  let s1 := x + ((BitVec.sshiftRight x 31) &&& 3329#32)
  have hs1 : s1.toNat = if x.toNat < 2 * 3329 then x.toNat else x.toNat + 3329 - 2 ^ 32 := by
    dsimp only [s1]; rw [sshift31_and_q]
    have hxLt := x.isLt
    by_cases h : 2 ^ 31 ≤ x.toNat
    · simp only [h, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]; split <;> omega
    · simp only [h, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]; split <;> omega
  change (s1 - 3329#32 + ((BitVec.sshiftRight (s1 - 3329#32) 31) &&& 3329#32)).toNat = _
  rw [sshift31_and_q]
  have hs1Lt := s1.isLt
  have hxLt := x.isLt
  have hq32 : (3329#32).toNat = 3329 := rfl
  have h032 : (0#32).toNat = 0 := rfl
  by_cases h2 : 2 ^ 31 ≤ (s1 - 3329#32).toNat
  · rw [ite_eq_left h2]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, hq32] at h2 ⊢
    split at hs1 <;> split <;> first | omega | (split <;> omega)
  · rw [ite_eq_right h2]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, hq32, h032] at h2 ⊢
    split at hs1 <;> split <;> first | omega | (split <;> omega)

theorem fwBranchlessModQ_add_cbd2 (old : BitVec 32) (w : BitVec 32) (j : Nat)
    (hold : old.toNat < mlkemQ) (hj : j < 8) :
    let nib := BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)
    (fwBranchlessModQ (fwCbd2Diff w j + old)).toNat =
      (old.toNat + cbd2RefNibble nib) % mlkemQ ∧
    (fwBranchlessModQ (fwCbd2Diff w j + old)).toNat < mlkemQ := by
  have h := fwCbd2Diff_nibble_exact w j hj
  dsimp only at h ⊢
  generalize fwCbd2Diff w j = d at h ⊢
  have hmod : (old.toNat + cbd2RefNibble (BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16))) % mlkemQ =
      (old.toNat + (d + 3329#32).toNat) % mlkemQ := by
    rw [← h.1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod]
  have hlo := h.2.1; have hhi := h.2.2
  have hdn : d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨
      d.toNat = 2 ^ 32 - 1 ∨ d.toNat = 2 ^ 32 - 2 := by
    have := d.isLt
    unfold mlkemQ at hlo hhi
    rw [BitVec.toNat_add] at hlo hhi
    simp at hlo hhi
    omega
  have hsum : (d + old).toNat < 2 * mlkemQ ∨ 2 ^ 32 - mlkemQ ≤ (d + old).toNat := by
    rw [BitVec.toNat_add]; unfold mlkemQ at hold ⊢; rcases hdn with h0 | h0 | h0 | h0 | h0 <;> omega
  rw [fwBranchlessModQ_spec (d + old) hsum]
  rw [BitVec.toNat_add, BitVec.toNat_add, show (3329#32).toNat = 3329 from rfl]
  unfold mlkemQ at hold ⊢
  rcases hdn with h0 | h0 | h0 | h0 | h0 <;> (
    rw [h0]
    refine ⟨?_, ?_⟩ <;> (split <;> first | omega | (split <;> omega)))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
