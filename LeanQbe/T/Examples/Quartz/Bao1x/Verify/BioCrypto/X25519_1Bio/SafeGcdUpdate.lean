/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.SafeGcdDivsteps
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# SafeGCD Multi-Limb Updates `sg_update_fg` & `sg_update_de` (`X25519_1Bio.SafeGcdUpdate`)

Kernel-verified machine-code specifications over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for:
- `sg_update_fg` (`0x0e52`): on-the-fly right-shift-by-30 9-word signed linear combination
  `limbs9Signed out = (u * limbs9Signed f + v * limbs9Signed g).fdiv (2^30)` (both out-of-place
  `out = sp + 36` and in-place `out = sp`).
- `sg_update_de` (`0x0ea8`): single-pass b30-centered 8-word update modulo `p25519`
  `out ≡ u * d + v * e (mod p25519)` preserving the inductive bound `limbs32Val out < 7 * 2^253`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec & Shift-by-30 Arithmetic Lemmas -/

private theorem bv32_sub1_nat {n : Nat} (h1 : 0 < n := by omega) (h2 : n < 2 ^ 32 := by omega) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  have := bv32_sub_one (n := n - 1) (by omega)
  rwa [show n - 1 + 1 = n by omega] at this

private theorem bv32_m32_p32 (a : BitVec 32) : a + 32#32 + 0xffffffe0#32 = a := by grind

private theorem bv32_add_4_mul (x : BitVec 32) (k : Nat) (_hk : 4 * (k + 1) < 2 ^ 32) :
    x + 4#32 + BitVec.ofNat 32 (4 * k) = x + BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [bv32_add_assoc_const]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem i64_72_w32 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := rfl
private theorem i64_112_w32 : (112 : Int64).toBitVec.setWidth 32 = 112#32 := rfl
private theorem i64_144_w32 : (144 : Int64).toBitVec.setWidth 32 = 144#32 := rfl
private theorem i64_2_nat : (2 : Int64).toBitVec.toNat = 2 := rfl
private theorem i64_30_nat : (30 : Int64).toBitVec.toNat = 30 := rfl

private theorem bv32_srli30_toNat (x : BitVec 32) :
    (x.ushiftRight 30).toNat = x.toNat / 2 ^ 30 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_srli30_lt4 (x : BitVec 32) : (x.ushiftRight 30).toNat < 4 := by
  rw [bv32_srli30_toNat]
  have := x.isLt
  omega

private theorem bv32_splice30_toNat (hi lo2 : BitVec 32) (hlo : lo2.toNat < 4) :
    (((hi <<< 2) ||| lo2).toNat : Int) + 2 ^ 32 * ((hi.ushiftRight 30).toNat : Int) =
      4 * (hi.toNat : Int) + (lo2.toNat : Int) := by
  have hhi := hi.isLt
  have hsh : (hi <<< 2).toNat = (hi.toNat % 2 ^ 30) * 4 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hsr := bv32_srli30_toNat hi
  have hor : ((hi <<< 2) ||| lo2).toNat = (hi <<< 2).toNat + lo2.toNat := by
    rw [BitVec.toNat_or, hsh, Nat.mul_comm _ 4]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 2) (b := lo2.toNat) hlo (hi.toNat % 2 ^ 30)).symm
  omega

private theorem bv32_splice30_top_toInt (lo hi : BitVec 32)
    (hhi : -2 ^ 29 ≤ hi.toInt ∧ hi.toInt < 2 ^ 29) :
    (lo.ushiftRight 30 ||| (hi <<< 2)).toInt = 4 * hi.toInt + (lo.ushiftRight 30).toNat := by
  have hlo4 := bv32_srli30_lt4 lo
  have hhiSh : (hi <<< 2).toInt = 4 * hi.toInt := by
    have h2 : (hi + hi).toInt = 2 * hi.toInt := by
      rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    rw [show hi <<< 2 = (hi + hi) + (hi + hi) by grind, BitVec.toInt_add, h2,
      Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  have hdisj : (lo.ushiftRight 30 ||| (hi <<< 2)) = (hi <<< 2) + lo.ushiftRight 30 := by
    apply BitVec.eq_of_toNat_eq
    have hsh0 : (hi <<< 2).toNat % 4 = 0 := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    have hshLt := (hi <<< 2).isLt
    rw [BitVec.toNat_or, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.or_comm,
      show (hi <<< 2).toNat = 2 ^ 2 * ((hi <<< 2).toNat / 4) by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 2) (b := (lo.ushiftRight 30).toNat) hlo4 _).symm
  rw [hdisj, BitVec.toInt_add, hhiSh]
  have hloI : (lo.ushiftRight 30).toInt = (lo.ushiftRight 30).toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  rw [hloI, Int.bmod_eq_of_le (by omega) (by omega)]

/-- `sg_update_de` b30-centering signed top-limb identity. -/
private theorem sg_de_b30_center (raw7 t0 : BitVec 32)
    (ht0 : -7 * 2 ^ 27 - 1 ≤ t0.toInt ∧ t0.toInt ≤ 7 * 2 ^ 27) :
    let q0 := (t0 <<< 1) + raw7.ushiftRight 31
    let a5s := raw7 <<< 1
    let negAddP := a5s.ushiftRight 31 + 0xffffffff#32
    let q := q0 + negAddP
    let rem7 := a5s.ushiftRight 1 ||| (negAddP <<< 31);
    -2 ^ 31 + 2 ≤ q.toInt ∧ q.toInt ≤ 2 ^ 31 - 2 ∧
    2 ^ 30 ≤ rem7.toNat ∧ rem7.toNat < 3 * 2 ^ 30 ∧
    (rem7.toNat : Int) + 2 ^ 31 * q.toInt = (raw7.toNat : Int) + 2 ^ 32 * t0.toInt := by
  dsimp only
  have hr7 := raw7.isLt
  have hsr31 := bv32_srli31_toNat raw7
  have hstrip := bv32_strip_top_toNat raw7
  have hb30 := bv32_bit30_toNat raw7
  have ht0Sh : (t0 <<< 1).toInt = 2 * t0.toInt := by
    have hlt := t0.isLt
    have h1 : (t0 <<< 1).toNat = (t0.toNat * 2) % 2 ^ 32 := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [BitVec.toInt_eq_toNat_cond, h1]
    rw [BitVec.toInt_eq_toNat_cond] at ht0 ⊢
    split at ht0 <;> split <;> omega
  have hq0I : ((t0 <<< 1) + raw7.ushiftRight 31).toInt =
      2 * t0.toInt + (raw7.toNat / 2 ^ 31 : Nat) := by
    have h1 : ((t0 <<< 1) + raw7.ushiftRight 31).toNat =
        ((t0 <<< 1).toNat + raw7.toNat / 2 ^ 31) % 2 ^ 32 := by
      rw [BitVec.toNat_add, hsr31]
    have ht0ShLt := (t0 <<< 1).isLt
    rw [BitVec.toInt_eq_toNat_cond] at ht0Sh ⊢
    rw [h1]
    split at ht0Sh <;> split <;> omega
  have hb30Cases : (raw7 <<< 1).ushiftRight 31 = 0#32 ∨ (raw7 <<< 1).ushiftRight 31 = 1#32 := by
    by_cases h0 : (raw7.toNat % 2 ^ 31) / 2 ^ 30 = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [hb30, h0]; rfl))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [hb30]; change _ = 1; omega))
  clear hsr31 ht0Sh
  rcases hb30Cases with hb0 | hb1
  · have hloLt : raw7.toNat % 2 ^ 31 < 2 ^ 30 := by
      have : ((raw7 <<< 1).ushiftRight 31).toNat = 0 := by
        rw [hb0]
        rfl
      omega
    rw [hb0, show (0#32 : BitVec 32) + 0xffffffff#32 = 0xffffffff#32 from rfl,
      show (0xffffffff#32 : BitVec 32) <<< 31 = 0x80000000#32 from rfl]
    have hor : ((raw7 <<< 1).ushiftRight 1 ||| 0x80000000#32).toNat =
        2 ^ 31 + raw7.toNat % 2 ^ 31 := by
      rw [BitVec.or_comm, bv32_or_hi31_toNat, hstrip, Nat.mod_eq_of_lt (by omega)]
    have hqI : (((t0 <<< 1) + raw7.ushiftRight 31) + 0xffffffff#32).toInt =
        2 * t0.toInt + (raw7.toNat / 2 ^ 31 : Nat) - 1 := by
      have h1 : (((t0 <<< 1) + raw7.ushiftRight 31) + 0xffffffff#32).toNat =
          (((t0 <<< 1) + raw7.ushiftRight 31).toNat + (2 ^ 32 - 1)) % 2 ^ 32 := by
        rw [BitVec.toNat_add]
        rfl
      have hlt := ((t0 <<< 1) + raw7.ushiftRight 31).isLt
      rw [BitVec.toInt_eq_toNat_cond] at hq0I ⊢
      rw [h1]
      split at hq0I <;> split <;> omega
    rw [hor, hqI]
    clear hb0 hb30 hstrip hq0I hor hqI
    omega
  · have hloGe : 2 ^ 30 ≤ raw7.toNat % 2 ^ 31 := by
      have : ((raw7 <<< 1).ushiftRight 31).toNat = 1 := by
        rw [hb1]
        rfl
      omega
    rw [hb1, show (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 from rfl,
      show (0#32 : BitVec 32) <<< 31 = 0#32 from rfl, BitVec.add_zero, BitVec.or_zero, hstrip, hq0I]
    clear hb1 hb30 hstrip hq0I
    omega

/-! ## Decoded Straight-Line Blocks for `sg_update_fg` & `sg_update_de` -/

private noncomputable def sgFgProOps : List (Nat × MiniOp × Nat) :=
  [(3666, .bin .add .x26 .x0 .x1, 2), (3668, .imm .addi .x11 .x2 72, 2),
   (3670, .bin .add .x12 .x0 .x2, 2), (3672, .imm .addi .x5 .x0 0, 2),
   (3674, .imm .addi .x6 .x0 8, 2), (3676, .imm .addi .x7 .x0 (-1), 2)]

private noncomputable def sgFgStoreOps : List (Nat × MiniOp × Nat) :=
  [(3684, .imm .slli .x13 .x15 2, 4), (3688, .bin .or .x13 .x13 .x7, 4),
   (3692, .sw .x13 .x10 0, 2), (3694, .imm .addi .x10 .x10 4, 2)]

private noncomputable def sgFgStepOps : List (Nat × MiniOp × Nat) :=
  [(3696, .imm .srli .x7 .x15 30, 4), (3700, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def sgFgTopHeadOps : List (Nat × MiniOp × Nat) :=
  [(3706, .lw .x13 .x11 0, 2), (3708, .lw .x14 .x12 0, 2),
   (3710, .bin .mul .x15 .x8 .x13, 4), (3714, .bin .mulh .x3 .x8 .x13, 4),
   (3718, .bin .mul .x13 .x9 .x14, 4), (3722, .bin .mulh .x4 .x9 .x14, 4)]

private noncomputable def sgFgEpiOps : List (Nat × MiniOp × Nat) :=
  [(3728, .imm .slli .x13 .x15 2, 4), (3732, .bin .or .x13 .x13 .x7, 4),
   (3736, .sw .x13 .x10 0, 2), (3738, .imm .srli .x15 .x15 30, 2),
   (3740, .imm .slli .x5 .x5 2, 2), (3742, .bin .or .x15 .x15 .x5, 4),
   (3746, .sw .x15 .x10 4, 2), (3748, .bin .add .x1 .x0 .x26, 2)]

private noncomputable def sgDeProOps : List (Nat × MiniOp × Nat) :=
  [(3752, .bin .add .x26 .x0 .x1, 2), (3754, .imm .addi .x11 .x2 112, 2),
   (3756, .imm .addi .x12 .x2 144, 2), (3758, .imm .addi .x5 .x0 0, 2),
   (3760, .imm .addi .x6 .x0 8, 2)]

private noncomputable def sgDeStoreOps : List (Nat × MiniOp × Nat) :=
  [(3764, .sw .x15 .x10 0, 2), (3766, .imm .addi .x10 .x10 4, 2),
   (3768, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def sgDeCenter1Ops : List (Nat × MiniOp × Nat) :=
  [(3774, .imm .addi .x10 .x10 (-32), 2), (3776, .imm .srli .x13 .x15 31, 4),
   (3780, .imm .slli .x5 .x5 1, 2), (3782, .bin .add .x5 .x5 .x13, 2),
   (3784, .imm .slli .x15 .x15 1, 2), (3786, .imm .srli .x13 .x15 31, 4),
   (3790, .imm .addi .x13 .x13 (-1), 2)]

private noncomputable def sgDeCenter2Ops : List (Nat × MiniOp × Nat) :=
  [(3792, .bin .add .x5 .x5 .x13, 2), (3794, .imm .srli .x15 .x15 1, 2),
   (3796, .imm .slli .x13 .x13 31, 2), (3798, .bin .or .x15 .x15 .x13, 2),
   (3800, .sw .x15 .x10 28, 2), (3802, .imm .addi .x13 .x0 19, 2)]

private noncomputable def sgDeMul19Ops : List (Nat × MiniOp × Nat) :=
  [(3804, .bin .mul .x14 .x5 .x13, 4), (3808, .bin .mulh .x15 .x5 .x13, 4),
   (3812, .imm .srai .x3 .x15 31, 4), (3816, .bin .add .x11 .x0 .x10, 2),
   (3818, .imm .addi .x5 .x0 0, 2), (3820, .imm .addi .x12 .x0 8, 2)]

private noncomputable def sgDeAdd1Ops : List (Nat × MiniOp × Nat) :=
  [(3822, .lw .x13 .x11 0, 2), (3824, .bin .add .x13 .x13 .x14, 2),
   (3826, .bin .sltu .x4 .x13 .x14, 4), (3830, .bin .add .x13 .x13 .x5, 2),
   (3832, .sw .x13 .x11 0, 2), (3834, .bin .sltu .x6 .x13 .x5, 4)]

private noncomputable def sgDeAdd2Ops : List (Nat × MiniOp × Nat) :=
  [(3838, .bin .add .x5 .x4 .x6, 4), (3842, .bin .add .x14 .x0 .x15, 2),
   (3844, .bin .add .x15 .x0 .x3, 2), (3846, .imm .addi .x11 .x11 4, 2),
   (3848, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def sgDeEpiOps : List (Nat × MiniOp × Nat) :=
  [(3852, .bin .add .x1 .x0 .x26, 2)]

private theorem sgFgPro_dec : decodeSLBlock 0x0e52 6 = some sgFgProOps := by decide
private theorem sgFgStore_dec : decodeSLBlock 0x0e64 4 = some sgFgStoreOps := by decide
private theorem sgFgStep_dec : decodeSLBlock 0x0e70 2 = some sgFgStepOps := by decide
private theorem sgFgTopHead_dec : decodeSLBlock 0x0e7a 6 = some sgFgTopHeadOps := by decide
private theorem sgFgEpi_dec : decodeSLBlock 0x0e90 8 = some sgFgEpiOps := by decide
private theorem sgDePro_dec : decodeSLBlock 0x0ea8 5 = some sgDeProOps := by decide
private theorem sgDeStore_dec : decodeSLBlock 0x0eb4 3 = some sgDeStoreOps := by decide
private theorem sgDeCenter1_dec : decodeSLBlock 0x0ebe 7 = some sgDeCenter1Ops := by decide
private theorem sgDeCenter2_dec : decodeSLBlock 0x0ed0 6 = some sgDeCenter2Ops := by decide
private theorem sgDeMul19_dec : decodeSLBlock 0x0edc 6 = some sgDeMul19Ops := by decide
private theorem sgDeAdd1_dec : decodeSLBlock 0x0eee 6 = some sgDeAdd1Ops := by decide
private theorem sgDeAdd2_dec : decodeSLBlock 0x0efe 5 = some sgDeAdd2Ops := by decide
private theorem sgDeEpi_dec : decodeSLBlock 0x0f0c 1 = some sgDeEpiOps := by decide

@[expose] public section

def sgFgIterPCs (skipStore : Bool) : List (BitVec 32) :=
  [0x0e5e#32] ++ sgMacUPCs ++ [0x0e60#32] ++
  (if skipStore then [] else [0x0e64#32, 0x0e68#32, 0x0e6c#32, 0x0e6e#32]) ++
  [0x0e70#32, 0x0e74#32, 0x0e76#32]

def sgFgLoopRestPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => sgFgIterPCs false ++ sgFgLoopRestPCs k

def sgUpdateFgPCs : List (BitVec 32) :=
  [0x0e52#32, 0x0e54#32, 0x0e56#32, 0x0e58#32, 0x0e5a#32, 0x0e5c#32] ++
  sgFgIterPCs true ++ sgFgLoopRestPCs 7 ++
  [0x0e7a#32, 0x0e7c#32, 0x0e7e#32, 0x0e82#32, 0x0e86#32, 0x0e8a#32, 0x0e8e#32] ++
  sgMacTailPCs ++
  [0x0e90#32, 0x0e94#32, 0x0e98#32, 0x0e9a#32, 0x0e9c#32, 0x0e9e#32, 0x0ea2#32, 0x0ea4#32,
   0x0ea6#32]

def sgDeMacLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => ([0x0eb2#32] ++ sgMacUPCs ++ [0x0eb4#32, 0x0eb6#32, 0x0eb8#32, 0x0eba#32]) ++
      sgDeMacLoopPCs k

def sgDeAddLoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x0eee#32, 0x0ef0#32, 0x0ef2#32, 0x0ef6#32, 0x0ef8#32, 0x0efa#32,
      0x0efe#32, 0x0f02#32, 0x0f04#32, 0x0f06#32, 0x0f08#32, 0x0f0a#32] ++ sgDeAddLoopPCs k

def sgUpdateDePCs : List (BitVec 32) :=
  [0x0ea8#32, 0x0eaa#32, 0x0eac#32, 0x0eae#32, 0x0eb0#32] ++
  sgDeMacLoopPCs 8 ++
  [0x0ebe#32, 0x0ec0#32, 0x0ec4#32, 0x0ec6#32, 0x0ec8#32, 0x0eca#32, 0x0ece#32,
   0x0ed0#32, 0x0ed2#32, 0x0ed4#32, 0x0ed6#32, 0x0ed8#32, 0x0eda#32,
   0x0edc#32, 0x0ee0#32, 0x0ee4#32, 0x0ee8#32, 0x0eea#32, 0x0eec#32] ++
  sgDeAddLoopPCs 8 ++
  [0x0f0c#32, 0x0f0e#32]

end

/-! ## Private Loop & Arithmetic Helpers for `sg_update_fg` (`0x0e52`) -/

private theorem limbs9Signed_eq (im : Imem) (p : BitVec 32) (hp : p.toNat + 36 ≤ 0x1000) :
    limbs9Signed (readWords im p 9) =
      (limbs32Val (readWords im p 8) : Int) +
      2 ^ 256 * (im.readWord ((p + 32#32).extractLsb' 2 10)).toInt := by
  have h1 : readWords im p 9 =
      readWords im p 8 ++ [im.readWord ((p + 32#32).extractLsb' 2 10)] := by
    rw [show (9 : Nat) = 8 + 1 from rfl, readWords_append im p 8 1 (by omega)]
    simp only [readWords, show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl]
  rw [h1]
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem sg_fg_iter (skipStore : Bool) {c : BioCoreState} {sh : BioSharedState} {k : Nat}
    (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e5e#32) (hcnt : c.regs.X6 = BitVec.ofNat 32 k)
    (hprev : if skipStore then c.regs.X7 = 0xffffffff#32 else c.regs.X7.toNat < 4)
    (ho : skipStore = true ∨ (0x0F10 ≤ c.regs.X10.toNat ∧ c.regs.X10.toNat < 0x1000 ∧
      c.regs.X10.toNat % 4 = 0))
    (ha1Hi : c.regs.X11.toNat < 0x1000) (ha1Al : c.regs.X11.toNat % 4 = 0)
    (ha2Hi : c.regs.X12.toNat < 0x1000) (ha2Al : c.regs.X12.toNat % 4 = 0)
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ 30)
    (ht0B : c.regs.X5.toInt.natAbs ≤ 2 ^ 30) :
    let w1 := (sh.imems.get 0).readWord (c.regs.X11.extractLsb' 2 10)
    let w2 := (sh.imems.get 0).readWord (c.regs.X12.extractLsb' 2 10)
    ∃ (c' : BioCoreState) (st wOut : BitVec 32),
      let sh' := if skipStore then sh else
        { sh with imems :=
          sh.imems.set 0 ((sh.imems.get 0).writeWord (c.regs.X10.extractLsb' 2 10) st) }
      BioExecPCs (sgFgIterPCs skipStore) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if k = 1 then 0x0e7a#32 else 0x0e5e#32) ∧
      c'.regs.X2 = c.regs.X2 ∧ c'.regs.X6 = BitVec.ofNat 32 (k - 1) ∧
      c'.regs.X7 = wOut.ushiftRight 30 ∧
      c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧
      c'.regs.X10 = (if skipStore then c.regs.X10 else c.regs.X10 + 4#32) ∧
      c'.regs.X11 = c.regs.X11 + 4#32 ∧ c'.regs.X12 = c.regs.X12 + 4#32 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      c'.regs.X5.toInt.natAbs ≤ 2 ^ 30 ∧
      (wOut.toNat : Int) + 2 ^ 32 * c'.regs.X5.toInt =
        c.regs.X8.toInt * (w1.toNat : Int) + c.regs.X9.toInt * (w2.toNat : Int) +
        c.regs.X5.toInt ∧
      (skipStore = true ∨ (st.toNat : Int) + 2 ^ 32 * ((wOut.ushiftRight 30).toNat : Int) =
        4 * (wOut.toNat : Int) + (c.regs.X7.toNat : Int)) := by
  have hjal := bioExecPCs_jal0 0x0e5e .x1 (-62) 2 0x0e60#32 0x0e20#32 hload hnt hnp hpc
  let cM : BioCoreState := { setSReg c .x1 0x0e60#32 with pc := 0x0e20#32 }
  obtain ⟨c1, hex1, hnt1, hnp1, hpc1, hx11, hx21, hx61, hx71, hx81, hx91, hx101, hx111, hx121,
    hgm1, hem1, hc1B, hEq1⟩ := sg_mac_u_spec (c := cM) (sh := sh) hload
    (by dsimp only [cM, setSReg]; exact hnt) (by dsimp only [cM, setSReg]; exact hnp) rfl
    ha1Hi ha1Al ha2Hi ha2Al huvB ht0B
  dsimp only [cM, setSReg, BioRegs.set] at hpc1 hx11 hx21 hx61 hx71 hx81 hx91 hx101 hx111 hx121
  dsimp only [cM, setSReg, BioRegs.set] at hgm1 hem1 hEq1
  rw [show ((0x0e60#32 : BitVec 32) &&& ~~~1#32) = 0x0e60#32 from rfl] at hpc1
  have hbr1 : BioExecPCs [0x0e60#32] c1 sh
      { c1 with pc := if c1.regs.X7.slt 0#32 then 0x0e70#32 else 0x0e64#32 } sh :=
    bioExecPCs_br 0x0e60 2 .x7 .x0 16 4 0x0e70#32 0x0e64#32 hload hnt1 hnp1 hpc1
  rcases c1 with ⟨p1, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g1, e1, tr1, pw1⟩
  dsimp only [getSReg, BioRegs.get] at hnt1 hnp1 hpc1 hx11 hx21 hx61 hx71 hx81 hx91 hx101 hx111
  dsimp only [getSReg, BioRegs.get] at hx121 hgm1 hem1 hc1B hEq1 hbr1
  subst tr1 pw1
  have hsub : y6 + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
    rw [hx61, hcnt]
    exact bv32_sub1_nat
  have hpcEnd : (if (BitVec.ofNat 32 (k - 1) != 0#32) = true then 0x0e5e#32 else 0x0e7a#32) =
      if k = 1 then 0x0e7a#32 else 0x0e5e#32 := by
    by_cases hk : k = 1
    · subst hk
      rfl
    · simp only [hk, bv32_bne_z (n := k - 1), ↓reduceIte]
  have hstepTail : ∀ (x10' x13' : BitVec 32) (sh' : BioSharedState), x25519Loaded sh' →
      BioExecPCs [0x0e70#32, 0x0e74#32, 0x0e76#32]
        ⟨0x0e70#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, x10', y11, y12, x13', y14, y15⟩,
          g1, e1, false, none⟩ sh'
        ⟨if k = 1 then 0x0e7a#32 else 0x0e5e#32,
          ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 (k - 1), y15.ushiftRight 30, y8, y9, x10', y11,
            y12, x13', y14, y15⟩, g1, e1, false, none⟩ sh' := fun x10' x13' sh' hld' => by
    obtain ⟨hexSt, hldSt, _, _, _⟩ := bioExecPCs_of_slBlock 2 0x0e70 sgFgStepOps
      ⟨0x0e70#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, x10', y11, y12, x13', y14, y15⟩,
        g1, e1, false, none⟩ sh' sgFgStep_dec hld' rfl rfl rfl ⟨trivial, trivial, trivial⟩
    sl_dsimp [sgFgStepOps] at hexSt hldSt
    simp only [i64_30_nat, i64_m1_w32, hsub] at hexSt hldSt
    rw [show ((0x0e70#32 : BitVec 32) + 4#32 + 2#32) = 0x0e76#32 from rfl] at hexSt
    have hex2 :=
      hexSt.trans (bioExecPCs_br 0x0e76 1 .x6 .x0 (-24) 4 0x0e5e#32 0x0e7a#32 hldSt rfl rfl rfl)
    simp only [getSReg, BioRegs.get, List.cons_append, List.nil_append] at hex2
    rwa [hpcEnd] at hex2
  cases skipStore
  · simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hprev ho ⊢
    have hslt : y7.slt 0#32 = false := by
      rw [hx71, BitVec.slt_eq_decide, show (0#32 : BitVec 32).toInt = 0 from rfl,
        decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
      split <;> omega
    simp only [hslt, Bool.false_eq_true, ↓reduceIte] at hbr1
    obtain ⟨hexSto, hldSto, hfrSto, _, _⟩ := bioExecPCs_of_slBlock 4 0x0e64 sgFgStoreOps
      ⟨0x0e64#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
        g1, e1, false, none⟩ sh sgFgStore_dec hload rfl rfl rfl (by
        sl_dsimp [sgFgStoreOps]
        simp only [i64_0_w32, BitVec.add_zero, hx101]
        exact ⟨trivial, trivial, ho, trivial, trivial⟩)
    sl_dsimp [sgFgStoreOps] at hexSto hldSto hfrSto
    simp only [i64_0_w32, i64_2_nat, i64_4_w32, BitVec.add_zero] at hexSto hldSto hfrSto
    rw [show ((0x0e64#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32) = 0x0e70#32 from rfl] at hexSto
    let st := (y15 <<< 2) ||| y7
    let sh' := { sh with
      imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (y10.extractLsb' 2 10) st) }
    have hexAll := (((hjal.trans hex1).trans hbr1).trans hexSto).trans
      (hstepTail (y10 + 4#32) st sh' hldSto)
    rw [show ((([0x0e5e#32] ++ sgMacUPCs) ++ [0x0e60#32]) ++
        [0x0e64#32, 0x0e68#32, 0x0e6c#32, 0x0e6e#32]) ++ [0x0e70#32, 0x0e74#32, 0x0e76#32] =
        sgFgIterPCs false by
      simp only [sgFgIterPCs, List.append_assoc, List.cons_append, List.nil_append,
        Bool.false_eq_true, ↓reduceIte]] at hexAll
    dsimp only [sh'] at hexAll hldSto
    rw [hx101] at hexAll hldSto hfrSto
    exact ⟨_, st, y15, hexAll, hldSto, ⟨rfl, hfrSto⟩, rfl, rfl, rfl, hx21, rfl, rfl,
      hx81, hx91, rfl, hx111, hx121, hgm1, hem1, hc1B, hEq1,
      by dsimp only [st]
         rw [hx71]
         exact bv32_splice30_toNat y15 c.regs.X7 hprev⟩
  · simp only [↓reduceIte, true_or] at hprev ⊢
    have hslt : y7.slt 0#32 = true := by
      rw [hx71, hprev]
      rfl
    simp only [hslt, ↓reduceIte] at hbr1
    have hexAll := ((hjal.trans hex1).trans hbr1).trans (hstepTail y10 y13 sh hload)
    rw [show (([0x0e5e#32] ++ sgMacUPCs) ++ [0x0e60#32]) ++ [0x0e70#32, 0x0e74#32, 0x0e76#32] =
        sgFgIterPCs true by
      simp only [sgFgIterPCs, List.append_assoc, List.cons_append, List.nil_append, ↓reduceIte]]
      at hexAll
    exact ⟨_, 0#32, y15, hexAll, hload, BioFullFrame.refl _, rfl, rfl, rfl, hx21, rfl, rfl,
      hx81, hx91, hx101, hx111, hx121, hgm1, hem1, hc1B, hEq1, trivial⟩

private theorem sg_fg_loop_aux (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (c : BioCoreState) (sh : BioSharedState)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e5e#32) (hcnt : c.regs.X6 = BitVec.ofNat 32 k)
    (hprevLt : c.regs.X7.toNat < 4)
    (hoLo : 0x0F10 ≤ c.regs.X10.toNat) (hoHi : c.regs.X10.toNat + 4 * k ≤ 0x1000)
    (hoAl : c.regs.X10.toNat % 4 = 0)
    (hfHi : c.regs.X11.toNat + 4 * k ≤ 0x1000) (hfAl : c.regs.X11.toNat % 4 = 0)
    (hgHi : c.regs.X12.toNat + 4 * k ≤ 0x1000) (hgAl : c.regs.X12.toNat % 4 = 0)
    (hdisjF : c.regs.X10.toNat + 4 * k ≤ c.regs.X11.toNat ∨
              c.regs.X11.toNat + 4 * k ≤ c.regs.X10.toNat)
    (hdisjG : c.regs.X10.toNat + 4 ≤ c.regs.X12.toNat ∨
              c.regs.X12.toNat + 4 * k ≤ c.regs.X10.toNat)
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ 30)
    (ht0B : c.regs.X5.toInt.natAbs ≤ 2 ^ 30) :
    ∃ c' sh',
      BioExecPCs (sgFgLoopRestPCs k) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0e7a#32 ∧
      c'.regs.X2 = c.regs.X2 ∧ c'.regs.X7.toNat < 4 ∧
      c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧
      c'.regs.X10 = c.regs.X10 + BitVec.ofNat 32 (4 * k) ∧
      c'.regs.X11 = c.regs.X11 + BitVec.ofNat 32 (4 * k) ∧
      c'.regs.X12 = c.regs.X12 + BitVec.ofNat 32 (4 * k) ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      c'.regs.X5.toInt.natAbs ≤ 2 ^ 30 ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0)
        (c.regs.X10.toNat / 4) (c.regs.X10.toNat / 4 + k) ∧
      (limbs32Val (readWords (sh'.imems.get 0) c.regs.X10 k) : Int) +
        (2 ^ (32 * k) : Int) * (c'.regs.X7.toNat : Int) +
        (4 * 2 ^ (32 * k) : Int) * c'.regs.X5.toInt =
      4 * (c.regs.X8.toInt * (limbs32Val (readWords (sh.imems.get 0) c.regs.X11 k) : Int) +
           c.regs.X9.toInt * (limbs32Val (readWords (sh.imems.get 0) c.regs.X12 k) : Int) +
           c.regs.X5.toInt) + (c.regs.X7.toNat : Int) := by
  induction k generalizing c sh with
  | zero => omega
  | succ m ih =>
    obtain ⟨c1, st, wOut, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hx21, hx61, hx71, hx81, hx91,
      hx101, hx111, hx121, hgm1, hem1, hc1B, hEq1, hsp1⟩ :=
      sg_fg_iter false hk1 (by omega) hload hnt hnp hpc hcnt hprevLt
        (Or.inr ⟨hoLo, by omega, hoAl⟩) (by omega) hfAl (by omega) hgAl huvB ht0B
    simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hex1 hld1 hfr1 hx101 hsp1
    let sh1 : BioSharedState :=
      { sh with imems :=
        sh.imems.set 0 ((sh.imems.get 0).writeWord (c.regs.X10.extractLsb' 2 10) st) }
    have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0)
        (c.regs.X10.toNat / 4) (c.regs.X10.toNat / 4 + 1) := by
      dsimp only [sh1]
      rw [Vec4.get_set_same]
      exact imemAgree_write_at (by omega) (by omega) (by omega)
    cases m with
    | zero =>
      simp only [↓reduceIte] at hpc1
      rw [show sgFgIterPCs false = sgFgLoopRestPCs 1 by simp [sgFgLoopRestPCs]] at hex1
      refine ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hx21,
        by rw [hx71]
           exact bv32_srli30_lt4 wOut, hx81, hx91, hx101, hx111, hx121,
        hgm1, hem1, hc1B, hag1, ?_⟩
      dsimp only [sh1, readWords]
      rw [Vec4.get_set_same, WordMem.readWord_writeWord_same, hx71]
      simp only [limbs32Val, Nat.mul_zero, Nat.add_zero,
        show (2 ^ (32 * 1) : Int) = 2 ^ 32 from rfl]
      grind
    | succ m' =>
      simp only [show m' + 1 + 1 ≠ 1 by omega, ↓reduceIte] at hpc1
      have ho4 := addr_add_toNat (a := c.regs.X10) (k := 4) (by omega)
      have hf4 := addr_add_toNat (a := c.regs.X11) (k := 4) (by omega)
      have hg4 := addr_add_toNat (a := c.regs.X12) (k := 4) (by omega)
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, hx22, hx72, hx82, hx92,
        hx102, hx112, hx122, hgm2, hem2, hc2B, hag2, hAr2⟩ :=
        ih (by omega) (by omega) c1 sh1 hld1 hnt1 hnp1 hpc1 (by rw [hx61]; rfl)
          (by rw [hx71]; exact bv32_srli30_lt4 wOut)
          (by rw [hx101, ho4]; omega) (by rw [hx101, ho4]; omega) (by rw [hx101, ho4]; omega)
          (by rw [hx111, hf4]; omega) (by rw [hx111, hf4]; omega)
          (by rw [hx121, hg4]; omega) (by rw [hx121, hg4]; omega)
          (by rw [hx101, hx111, ho4, hf4]; omega) (by rw [hx101, hx121, ho4, hg4]; omega)
          (by rw [hx81, hx91]; exact huvB) hc1B
      have hw0Eq : (sh2.imems.get 0).readWord (c.regs.X10.extractLsb' 2 10) = st := by
        rw [hag2 _ (Or.inl (by rw [hx101, ho4, addr_wordIdx_toNat (by omega)]; omega))]
        dsimp only [sh1]
        rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]
      have hfRest : readWords (sh1.imems.get 0) (c.regs.X11 + 4#32) (m' + 1) =
          readWords (sh.imems.get 0) (c.regs.X11 + 4#32) (m' + 1) :=
        readWords_eq_agree hag1
      have hgRest : readWords (sh1.imems.get 0) (c.regs.X12 + 4#32) (m' + 1) =
          readWords (sh.imems.get 0) (c.regs.X12 + 4#32) (m' + 1) :=
        readWords_eq_agree hag1
      rw [hx101, hx111, hx121, hx81, hx91, hx71, hfRest, hgRest] at hAr2
      refine ⟨c2, sh2, hex1.trans hex2, hld2, hfr1.trans hfr2, hnt2, hnp2, hpc2,
        hx22.trans hx21, hx72, hx82.trans hx81, hx92.trans hx91,
        by rw [hx102, hx101, bv32_add_4_mul _ _ (by omega)],
        by rw [hx112, hx111, bv32_add_4_mul _ _ (by omega)],
        by rw [hx122, hx121, bv32_add_4_mul _ _ (by omega)],
        hgm2.trans hgm1, hem2.trans hem1, hc2B,
        hag1.widen.trans
          (hag2.mono (by rw [hx101, ho4]; omega) (by rw [hx101, ho4]; omega)), ?_⟩
      rw [show readWords (sh2.imems.get 0) c.regs.X10 (m' + 2) =
          (sh2.imems.get 0).readWord (c.regs.X10.extractLsb' 2 10) ::
            readWords (sh2.imems.get 0) (c.regs.X10 + 4#32) (m' + 1) from rfl,
        show readWords (sh.imems.get 0) c.regs.X11 (m' + 2) =
          (sh.imems.get 0).readWord (c.regs.X11.extractLsb' 2 10) ::
            readWords (sh.imems.get 0) (c.regs.X11 + 4#32) (m' + 1) from rfl,
        show readWords (sh.imems.get 0) c.regs.X12 (m' + 2) =
          (sh.imems.get 0).readWord (c.regs.X12.extractLsb' 2 10) ::
            readWords (sh.imems.get 0) (c.regs.X12 + 4#32) (m' + 1) from rfl,
        hw0Eq, show (2 ^ (32 * (m' + 1 + 1)) : Int) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) by
        rw [← Int.pow_add]; congr 1; omega]
      simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      grind

private theorem sg_fg_top_bounds (u v f8 g8 c8 : Int)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30)
    (hf8 : f8.natAbs ≤ 2 ^ 28) (hg8 : g8.natAbs ≤ 2 ^ 28) (hc8 : c8.natAbs ≤ 2 ^ 30) :
    -2 ^ 58 ≤ u * f8 ∧ u * f8 ≤ 2 ^ 58 ∧
    -2 ^ 58 ≤ v * g8 ∧ v * g8 ≤ 2 ^ 58 ∧
    -2 ^ 59 ≤ u * f8 + v * g8 + c8 ∧ u * f8 + v * g8 + c8 ≤ 2 ^ 59 := by
  have huf : u.natAbs * f8.natAbs ≤ u.natAbs * 2 ^ 28 := Nat.mul_le_mul_left _ hf8
  have hvg : v.natAbs * g8.natAbs ≤ v.natAbs * 2 ^ 28 := Nat.mul_le_mul_left _ hg8
  have hsum : (u.natAbs + v.natAbs) * 2 ^ 28 ≤ 2 ^ 30 * 2 ^ 28 := Nat.mul_le_mul_right _ huv
  rw [Nat.add_mul, show (2 ^ 30 : Nat) * 2 ^ 28 = 2 ^ 58 from by rw [← Nat.pow_add]] at hsum
  have h1 := Int.natAbs_mul u f8
  have h2 := Int.natAbs_mul v g8
  omega

private theorem sg_fg_recombine
    (w0 s0 c1 lo7 s7 c8 w8 c9 o7 o8 q8 u v f0 g0 f17 g17 f8 g8 : Int)
    (hw0 : w0 = 2 ^ 30 * s0 + w0 % 2 ^ 30)
    (h0 : w0 + 2 ^ 32 * c1 = u * f0 + v * g0)
    (hloop : lo7 + 2 ^ 224 * s7 + 4 * 2 ^ 224 * c8 = 4 * (u * f17 + v * g17 + c1) + s0)
    (h8 : w8 + 2 ^ 32 * c9 = u * f8 + v * g8 + c8)
    (ho7 : o7 + 2 ^ 32 * q8 = 4 * w8 + s7)
    (ho8 : o8 = 4 * c9 + q8) :
    2 ^ 30 * (lo7 + 2 ^ 224 * o7 + 2 ^ 256 * o8) + w0 % 2 ^ 30 =
      u * (f0 + 2 ^ 32 * f17 + 2 ^ 256 * f8) + v * (g0 + 2 ^ 32 * g17 + 2 ^ 256 * g8) := by
  grind

@[expose] public section

/--
Machine-code specification of `sg_update_fg` (`0x0e52`):
computes the 9-word signed linear combination shifted right by 30 bits,
`2^30 * limbs9Signed out + rem = u * limbs9Signed f + v * limbs9Signed g` (`0 ≤ rem < 2^30`),
for `out = sp + 36` (disjoint) or `out = sp` (in-place overwriting `g`).
-/
theorem sg_update_fg_spec {c : BioCoreState} {sh : BioSharedState} {sp out : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0e52#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F10 ≤ sp.toNat) (hspHi : sp.toNat + 108 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hout : out = sp + 36#32 ∨ out = sp)
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ 30)
    (hf8B : ((sh.imems.get 0).readWord ((sp + 104#32).extractLsb' 2 10)).toInt.natAbs ≤ 2 ^ 28)
    (hg8B : ((sh.imems.get 0).readWord ((sp + 32#32).extractLsb' 2 10)).toInt.natAbs ≤ 2 ^ 28) :
    ∃ c' sh', ∃ rem : Nat,
      BioExecPCs sgUpdateFgPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧
      c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0)
        (out.toNat / 4) (out.toNat / 4 + 9) ∧
      rem < 2 ^ 30 ∧
      2 ^ 30 * limbs9Signed (readWords (sh'.imems.get 0) out 9) + (rem : Int) =
        c.regs.X8.toInt * limbs9Signed (readWords (sh.imems.get 0) (sp + 72#32) 9) +
        c.regs.X9.toInt * limbs9Signed (readWords (sh.imems.get 0) sp 9) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 huvB
  subst tr pw pc0 x2 x10
  have hsp32 := addr_add_toNat (a := sp) (k := 32) (by omega)
  have hsp36 := addr_add_toNat (a := sp) (k := 36) (by omega)
  have hsp72 := addr_add_toNat (a := sp) (k := 72) (by omega)
  have hsp76 : (sp + 72#32 + 4#32).toNat = sp.toNat + 76 := by
    rw [show sp + 72#32 + 4#32 = sp + 76#32 by grind]
    exact addr_add_toNat (by omega)
  have hsp104 := addr_add_toNat (a := sp) (k := 104) (by omega)
  have hoLo : 0x0F10 ≤ out.toNat := by rcases hout with rfl | rfl <;> omega
  have hoHi : out.toNat + 36 ≤ 0x1000 := by rcases hout with rfl | rfl <;> omega
  have hoAl : out.toNat % 4 = 0 := by rcases hout with rfl | rfl <;> omega
  have ho28 := addr_add_toNat (a := out) (k := 28) (by omega)
  have ho32 := addr_add_toNat (a := out) (k := 32) (by omega)
  have ho32Eq : out + 28#32 + 4#32 = out + 32#32 := by grind
  obtain ⟨hexPro, hldPro, _, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0e52 sgFgProOps
      ⟨0x0e52#32, ⟨x1, sp, x3, x4, x5, x6, x7, u, v, out, x11, x12, x13, x14, x15⟩,
        gm, em, false, none⟩ sh sgFgPro_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  sl_dsimp [sgFgProOps] at hexPro hldPro
  simp only [i64_0_w32, i64_8_w32, i64_72_w32, i64_m1_w32, BitVec.zero_add] at hexPro hldPro
  rw [show ((0x0e52#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0e5e#32 from rfl] at hexPro
  let cI0 : BioCoreState :=
    ⟨0x0e5e#32, ⟨x1, sp, x3, x4, 0#32, 8#32, 0xffffffff#32, u, v, out, sp + 72#32, sp,
      x13, x14, x15⟩, x1, em, false, none⟩
  obtain ⟨c1, _, w0, hex0, _, _, hnt1, hnp1, hpc1, hx21, hx61, hx71, hx81, hx91, hx101, hx111,
    hx121, hgm1, hem1, hc1B, hEq0, _⟩ :=
    sg_fg_iter true (c := cI0) (sh := sh) (k := 8) (by decide) (by decide) hldPro rfl rfl rfl rfl
      rfl (Or.inl rfl) (by dsimp only [cI0]; omega) (by dsimp only [cI0]; omega)
      (by dsimp only [cI0]; omega) (by dsimp only [cI0]; omega) huvB (by dsimp only [cI0]; decide)
  dsimp only [cI0] at hx21 hx71 hx81 hx91 hx101 hx111 hx121 hgm1 hem1 hEq0
  simp only [↓reduceIte, show (8 : Nat) = 1 ↔ False by decide, show (8 : Nat) - 1 = 7 from rfl,
    show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hex0 hpc1 hx61 hx101 hEq0
  obtain ⟨c2, sh2, hexL, hld2, hfr2, hnt2, hnp2, hpc2, hx22, hx72, hx82, hx92,
    hx102, hx112, hx122, hgm2, hem2, hc2B, hag2, hArL⟩ :=
    sg_fg_loop_aux 7 (by decide) (by decide) c1 sh hldPro hnt1 hnp1 hpc1 hx61
      (by rw [hx71]; exact bv32_srli30_lt4 w0)
      (by rw [hx101]; exact hoLo) (by rw [hx101]; omega) (by rw [hx101]; exact hoAl)
      (by rw [hx111]; omega) (by rw [hx111]; omega)
      (by rw [hx121, addr_add_toNat (by omega)]; omega)
      (by rw [hx121, addr_add_toNat (by omega)]; omega)
      (by rw [hx101, hx111]; rcases hout with rfl | rfl <;> omega)
      (by rw [hx101, hx121, addr_add_toNat (by omega)]; rcases hout with rfl | rfl <;> omega)
      (by rw [hx81, hx91]; exact huvB) hc1B
  rw [hx101, hx111, hx121, hx81, hx91, hx71] at hArL
  rw [hx101] at hx102 hag2
  rw [hx111, show sp + 72#32 + 4#32 + BitVec.ofNat 32 (4 * 7) = sp + 104#32 by grind] at hx112
  rw [hx121, show sp + 4#32 + BitVec.ofNat 32 (4 * 7) = sp + 32#32 by grind] at hx122
  rw [hx81] at hx82
  rw [hx91] at hx92
  rw [hx21] at hx22
  rw [hgm1] at hgm2
  rw [hem1] at hem2
  rcases c2 with ⟨p2, ⟨y1, y2, y3, y4, c8, y6, s7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    g2, e2, tr2, pw2⟩
  dsimp only at hnt2 hnp2 hpc2 hx22 hx72 hx82 hx92 hx102 hx112 hx122 hgm2 hem2 hc2B hArL
  subst tr2 pw2 p2 y2 y8 y9 y10 y11 y12 g2 e2
  obtain ⟨hexTop, hldTop, _, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0e7a sgFgTopHeadOps
      ⟨0x0e7a#32, ⟨y1, sp, y3, y4, c8, y6, s7, u, v, out + 28#32, sp + 104#32, sp + 32#32,
        y13, y14, y15⟩, x1, em, false, none⟩ sh2 sgFgTopHead_dec hld2 rfl rfl rfl (by
      sl_dsimp [sgFgTopHeadOps]
      simp only [i64_0_w32, BitVec.add_zero]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
        trivial⟩)
  sl_dsimp [sgFgTopHeadOps] at hexTop hldTop
  simp only [i64_0_w32, BitVec.add_zero] at hexTop hldTop
  rw [show ((0x0e7a#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 4#32) =
    0x0e8e#32 from rfl] at hexTop
  have hf8Unch : (sh2.imems.get 0).readWord ((sp + 104#32).extractLsb' 2 10) =
      (sh.imems.get 0).readWord ((sp + 104#32).extractLsb' 2 10) :=
    hag2 _ (Or.inr (by
      rw [addr_wordIdx_toNat (by omega), hsp104]
      rcases hout with rfl | rfl <;> omega))
  have hg8Unch : (sh2.imems.get 0).readWord ((sp + 32#32).extractLsb' 2 10) =
      (sh.imems.get 0).readWord ((sp + 32#32).extractLsb' 2 10) :=
    hag2 _ (by
      rw [addr_wordIdx_toNat (by omega), hsp32]
      rcases hout with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
  let f8w := (sh.imems.get 0).readWord ((sp + 104#32).extractLsb' 2 10)
  let g8w := (sh.imems.get 0).readWord ((sp + 32#32).extractLsb' 2 10)
  rw [hf8Unch, hg8Unch] at hexTop
  let cJalT : BioCoreState :=
    ⟨0x0e8e#32, ⟨y1, sp, Kraken.RISCV.rvMulh u f8w, Kraken.RISCV.rvMulh v g8w, c8, y6, s7, u, v,
      out + 28#32, sp + 104#32, sp + 32#32, v * g8w, g8w, u * f8w⟩, x1, em, false, none⟩
  have hjalT :=
    bioExecPCs_jal0 (c := cJalT) (sh :=
      sh2) 0x0e8e .x1 (-90) 2 0x0e90#32 0x0e34#32 hldTop rfl rfl rfl
  have hmF8 := bv32_mul_mulh_eq u f8w
  have hmG8 := bv32_mul_mulh_eq v g8w
  have hBnd := sg_fg_top_bounds u.toInt v.toInt f8w.toInt g8w.toInt c8.toInt huvB hf8B hg8B hc2B
  obtain ⟨c3, hexT, hnt3, hnp3, hpc3, _, hx23, _, hx73, hx83, hx93, hx103, _, _,
    hgm3, hem3, hEqT⟩ :=
    sg_mac_tail_spec (c := { setSReg cJalT .x1 0x0e90#32 with pc := 0x0e34#32 }) (sh := sh2)
      hldTop rfl rfl rfl (by
        dsimp only [cJalT, setSReg, BioRegs.set]
        have := (u * f8w).isLt
        have := (v * g8w).isLt
        by_cases h : c8.toInt < 0 <;> simp only [h, ↓reduceIte] <;> omega)
  dsimp only [cJalT, setSReg, BioRegs.set] at hpc3 hx23 hx73 hx83 hx93 hx103 hgm3 hem3 hEqT
  rw [show ((0x0e90#32 : BitVec 32) &&& ~~~1#32) = 0x0e90#32 from rfl] at hpc3
  rw [hmF8, hmG8] at hEqT
  rcases c3 with ⟨p3, ⟨z1, z2, z3, z4, c9, z6, z7, z8, z9, z10, z11, z12, z13, z14, w8⟩,
    g3, e3, tr3, pw3⟩
  dsimp only at hnt3 hnp3 hpc3 hx23 hx73 hx83 hx93 hx103 hgm3 hem3 hEqT
  subst tr3 pw3 p3 z2 z7 z8 z9 z10 g3 e3
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0e90 sgFgEpiOps
      ⟨0x0e90#32, ⟨z1, sp, z3, z4, c9, z6, s7, u, v, out + 28#32, z11, z12, z13, z14, w8⟩,
        x1, em, false, none⟩ sh2 sgFgEpi_dec hldTop rfl rfl rfl (by
      sl_dsimp [sgFgEpiOps]
      simp only [i64_0_w32, i64_4_w32, BitVec.add_zero, ho32Eq]
      exact ⟨trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial, trivial, trivial,
        ⟨by omega, by omega, by omega⟩, trivial, trivial⟩)
  sl_dsimp [sgFgEpiOps] at hexEpi hldEpi hfrEpi
  simp only [i64_0_w32, i64_2_nat, i64_4_w32, i64_30_nat, BitVec.add_zero,
    BitVec.zero_add] at hexEpi hldEpi hfrEpi
  rw [show ((0x0e90#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) =
    0x0ea6#32 from rfl] at hexEpi
  let o7 := (w8 <<< 2) ||| s7
  let o8 := w8.ushiftRight 30 ||| (c9 <<< 2)
  let im2 := sh2.imems.get 0
  let im3 := (im2.writeWord ((out + 28#32).extractLsb' 2 10) o7).writeWord
    ((out + 32#32).extractLsb' 2 10) o8
  have hshFEq : ({ sh2 with imems := ((sh2.imems.set 0
      (im2.writeWord ((out + 28#32).extractLsb' 2 10) o7)).set 0
      (((sh2.imems.set 0 (im2.writeWord ((out + 28#32).extractLsb' 2 10) o7)).get 0).writeWord
        ((out + 28#32 + 4#32).extractLsb' 2 10) o8)) } : BioSharedState) =
      { sh2 with imems := sh2.imems.set 0 im3 } := by
    rw [Vec4.get_set_same, ho32Eq]
    cases sh2.imems
    rfl
  rw [hshFEq] at hexEpi hldEpi hfrEpi
  let cRet : BioCoreState :=
    ⟨0x0ea6#32, ⟨x1, sp, z3, z4, c9 <<< 2, z6, s7, u, v, out + 28#32, z11, z12, o7, z14, o8⟩,
      x1, em, false, none⟩
  have hexAll := (((((hexPro.trans hex0).trans hexL).trans hexTop).trans hjalT).trans hexT).trans
    (hexEpi.trans (bioExecPCs_ret0 (c := cRet) 0x0ea6 hldEpi rfl rfl rfl))
  rw [show ((((([0x0e52#32, 0x0e54#32, 0x0e56#32, 0x0e58#32, 0x0e5a#32, 0x0e5c#32] ++
      sgFgIterPCs true) ++ sgFgLoopRestPCs 7) ++
      [0x0e7a#32, 0x0e7c#32, 0x0e7e#32, 0x0e82#32, 0x0e86#32, 0x0e8a#32]) ++ [0x0e8e#32]) ++
      sgMacTailPCs) ++
      ([0x0e90#32, 0x0e94#32, 0x0e98#32, 0x0e9a#32, 0x0e9c#32, 0x0e9e#32, 0x0ea2#32, 0x0ea4#32] ++
      [0x0ea6#32]) = sgUpdateFgPCs by
    unfold sgUpdateFgPCs
    simp only [List.append_assoc, List.cons_append, List.nil_append]] at hexAll
  have hagEpi : imemAgreeOutside im2 im3 (out.toNat / 4 + 7) (out.toNat / 4 + 9) :=
    (imemAgree_write_at (by omega) (by rw [ho28]; omega) (by rw [ho28]; omega)).trans
      (imemAgree_write_at (by omega) (by rw [ho32]; omega) (by rw [ho32]; omega))
  have hagAll : imemAgreeOutside (sh.imems.get 0) im3 (out.toNat / 4) (out.toNat / 4 + 9) :=
    hag2.widen.trans hagEpi.widen
  refine ⟨{ cRet with pc := x1 &&& ~~~1#32 }, { sh2 with imems := sh2.imems.set 0 im3 },
    w0.toNat % 2 ^ 30, hexAll, hldEpi, hfr2.trans ⟨rfl, hfrEpi⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa only [Vec4.get_set_same] using hagAll,
    Nat.mod_lt w0.toNat (by decide : 0 < 2 ^ 30), ?_⟩
  dsimp only
  rw [Vec4.get_set_same]
  have hc9B : -2 ^ 29 ≤ c9.toInt ∧ c9.toInt < 2 ^ 29 := by
    have := w8.isLt
    omega
  have ho7Eq := bv32_splice30_toNat w8 s7 hx72
  have ho8Eq := bv32_splice30_top_toInt w8 c9 hc9B
  have hlo7Eq : readWords im3 out 7 = readWords im2 out 7 :=
    readWords_eq_agree hagEpi
  have ho7Rd : im3.readWord ((out + 28#32).extractLsb' 2 10) = o7 := by
    rw [WordMem.readWord_writeWord_ne _ (fun h => by
      have := congrArg BitVec.toNat h
      rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), ho32, ho28] at this
      omega), WordMem.readWord_writeWord_same]
  have houtVal : limbs9Signed (readWords im3 out 9) =
      (limbs32Val (readWords im2 out 7) : Int) + 2 ^ 224 * (o7.toNat : Int) + 2 ^ 256 * o8.toInt :=
        by
    rw [limbs9Signed_eq im3 out hoHi, WordMem.readWord_writeWord_same,
      show (8 : Nat) = 7 + 1 from rfl, readWords_append im3 out 7 1 (by omega),
      limbs32Val_append, readWords_length, hlo7Eq]
    simp only [readWords, show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl, ho7Rd, limbs32Val,
      Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show 32 * 7 = 224 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
  have hfVal : limbs9Signed (readWords (sh.imems.get 0) (sp + 72#32) 9) =
      (((sh.imems.get 0).readWord ((sp + 72#32).extractLsb' 2 10)).toNat : Int) +
      2 ^ 32 * (limbs32Val (readWords (sh.imems.get 0) (sp + 72#32 + 4#32) 7) : Int) +
      2 ^ 256 * f8w.toInt := by
    rw [limbs9Signed_eq (sh.imems.get 0) (sp + 72#32) (by omega),
      show sp + 72#32 + 32#32 = sp + 104#32 by grind]
    change (limbs32Val (_ :: readWords _ _ 7) : Int) + _ = _
    simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    rfl
  have hgVal : limbs9Signed (readWords (sh.imems.get 0) sp 9) =
      (((sh.imems.get 0).readWord (sp.extractLsb' 2 10)).toNat : Int) +
      2 ^ 32 * (limbs32Val (readWords (sh.imems.get 0) (sp + 4#32) 7) : Int) +
      2 ^ 256 * g8w.toInt := by
    rw [limbs9Signed_eq (sh.imems.get 0) sp (by omega)]
    change (limbs32Val (_ :: readWords _ _ 7) : Int) + _ = _
    simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    rfl
  have hw0Split : (w0.toNat : Int) =
      2 ^ 30 * ((w0.ushiftRight 30).toNat : Int) + (w0.toNat : Int) % 2 ^ 30 := by
    rw [bv32_srli30_toNat]
    omega
  rw [houtVal, hfVal, hgVal, Int.natCast_emod, show ((2 ^ 30 : Nat) : Int) = 2 ^ 30 from rfl]
  rw [show (32 * 7 : Nat) = 224 from rfl] at hArL
  exact sg_fg_recombine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hw0Split hEq0 hArL hEqT ho7Eq ho8Eq

end

/-! ## Private Loop & Arithmetic Helpers for `sg_update_de` (`0x0ea8`) -/

private def sgDeStream : Nat → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 32)
  | 0, _, _, _ => []
  | k + 1, w0, w1, sgn => w0 :: sgDeStream k w1 sgn sgn

private theorem sg_de_mac_loop_aux (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c : BioCoreState) (sh : BioSharedState)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0eb2#32) (hcnt : c.regs.X6 = BitVec.ofNat 32 k)
    (hoLo : 0x0F10 ≤ c.regs.X10.toNat) (hoHi : c.regs.X10.toNat + 4 * k ≤ 0x1000)
    (hoAl : c.regs.X10.toNat % 4 = 0)
    (hdHi : c.regs.X11.toNat + 4 * k ≤ 0x1000) (hdAl : c.regs.X11.toNat % 4 = 0)
    (heHi : c.regs.X12.toNat + 4 * k ≤ 0x1000) (heAl : c.regs.X12.toNat % 4 = 0)
    (hdisjD : c.regs.X10.toNat + 4 * k ≤ c.regs.X11.toNat ∨
              c.regs.X11.toNat + 4 * k ≤ c.regs.X10.toNat)
    (hdisjE : c.regs.X10 = c.regs.X12 ∨ c.regs.X12.toNat + 4 * k ≤ c.regs.X10.toNat)
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ 30)
    (ht0B : c.regs.X5.toInt.natAbs ≤ 2 ^ 30) :
    ∃ c' sh',
      BioExecPCs (sgDeMacLoopPCs k) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0ebe#32 ∧
      c'.regs.X2 = c.regs.X2 ∧ c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧
      c'.regs.X10 = c.regs.X10 + BitVec.ofNat 32 (4 * k) ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      c'.regs.X15 = (sh'.imems.get 0).readWord
        ((c.regs.X10 + BitVec.ofNat 32 (4 * (k - 1))).extractLsb' 2 10) ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0)
        (c.regs.X10.toNat / 4) (c.regs.X10.toNat / 4 + k) ∧
      (limbs32Val (readWords (sh'.imems.get 0) c.regs.X10 k) : Int) +
        (2 ^ (32 * k) : Int) * c'.regs.X5.toInt =
      c.regs.X8.toInt * (limbs32Val (readWords (sh.imems.get 0) c.regs.X11 k) : Int) +
      c.regs.X9.toInt * (limbs32Val (readWords (sh.imems.get 0) c.regs.X12 k) : Int) +
      c.regs.X5.toInt := by
  induction k generalizing c sh with
  | zero => omega
  | succ m ih =>
    have hjal := bioExecPCs_jal0 0x0eb2 .x1 (-146) 2 0x0eb4#32 0x0e20#32 hload hnt hnp hpc
    let cM : BioCoreState := { setSReg c .x1 0x0eb4#32 with pc := 0x0e20#32 }
    obtain ⟨c1, hex1, hnt1, hnp1, hpc1, _, hx21, hx61, _, hx81, hx91, hx101, hx111, hx121,
      hgm1, hem1, hc1B, hEq1⟩ := sg_mac_u_spec (c := cM) (sh := sh) hload
      (by dsimp only [cM, setSReg]; exact hnt) (by dsimp only [cM, setSReg]; exact hnp) rfl
      (by dsimp only [cM, setSReg, BioRegs.set]; omega) hdAl
      (by dsimp only [cM, setSReg, BioRegs.set]; omega) heAl huvB ht0B
    dsimp only [cM, setSReg,
      BioRegs.set] at hpc1 hx21 hx61 hx81 hx91 hx101 hx111 hx121 hgm1 hem1 hEq1
    rw [show ((0x0eb4#32 : BitVec 32) &&& ~~~1#32) = 0x0eb4#32 from rfl] at hpc1
    rcases c1 with ⟨p1, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
      g1, e1, tr1, pw1⟩
    dsimp only at hnt1 hnp1 hpc1 hx21 hx61 hx81 hx91 hx101 hx111 hx121 hgm1 hem1 hc1B hEq1
    subst tr1 pw1 p1
    obtain ⟨hexSto, hldSto, hfrSto, _, _⟩ :=
      bioExecPCs_of_slBlock 3 0x0eb4 sgDeStoreOps
        ⟨0x0eb4#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
          g1, e1, false, none⟩ sh sgDeStore_dec hload rfl rfl rfl (by
        sl_dsimp [sgDeStoreOps]
        simp only [i64_0_w32, BitVec.add_zero, hx101]
        exact ⟨⟨hoLo, by omega, hoAl⟩, trivial, trivial, trivial⟩)
    sl_dsimp [sgDeStoreOps] at hexSto hldSto hfrSto
    simp only [i64_0_w32, i64_4_w32, i64_m1_w32, BitVec.add_zero] at hexSto hldSto hfrSto
    have hsub : y6 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [hx61, hcnt]
      exact bv32_sub1_nat
    rw [show ((0x0eb4#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x0eba#32 from rfl, hsub] at hexSto
    let sh1 : BioSharedState :=
      { sh with imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (y10.extractLsb' 2 10) y15) }
    let cBr : BioCoreState :=
      ⟨0x0eba#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 m, y7, y8, y9,
        y10 + 4#32, y11, y12, y13, y14, y15⟩, g1, e1, false, none⟩
    have hbr := bioExecPCs_br (c := cBr) (sh := sh1) 0x0eba 1 .x6 .x0 (-8) 4
      0x0eb2#32 0x0ebe#32 hldSto rfl rfl rfl
    dsimp only [cBr, getSReg, BioRegs.get] at hbr
    have hexStep := ((hjal.trans hex1).trans hexSto).trans hbr
    rw [show (([0x0eb2#32] ++ sgMacUPCs) ++ [0x0eb4#32, 0x0eb6#32, 0x0eb8#32]) ++ [0x0eba#32] =
        [0x0eb2#32] ++ sgMacUPCs ++ [0x0eb4#32, 0x0eb6#32, 0x0eb8#32, 0x0eba#32] by
      simp only [List.append_assoc, List.cons_append, List.nil_append]] at hexStep
    have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0)
        (c.regs.X10.toNat / 4) (c.regs.X10.toNat / 4 + 1) := by
      dsimp only [sh1]
      rw [Vec4.get_set_same, hx101]
      exact imemAgree_write_at (by omega) (by omega) (by omega)
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      rw [show ([0x0eb2#32] ++ sgMacUPCs ++ [0x0eb4#32, 0x0eb6#32, 0x0eb8#32, 0x0eba#32]) =
          sgDeMacLoopPCs 1 by simp [sgDeMacLoopPCs]] at hexStep
      refine ⟨_, sh1, hexStep, hldSto, ⟨rfl, hfrSto⟩, rfl, rfl, rfl, hx21, hx81,
        hx91, by dsimp only [cBr]; rw [hx101], hgm1, hem1, ?_, hag1, ?_⟩
      · dsimp only [sh1]
        rw [Vec4.get_set_same, hx101, BitVec.add_zero, WordMem.readWord_writeWord_same]
      · dsimp only [sh1]
        rw [Vec4.get_set_same, hx101]
        simp only [readWords, WordMem.readWord_writeWord_same, limbs32Val, Nat.mul_zero,
          Nat.add_zero, show (2 ^ (32 * 1) : Int) = 2 ^ 32 from rfl]
        exact hEq1
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexStep
      have ho4 := addr_add_toNat (a := c.regs.X10) (k := 4) (by omega)
      have hd4 := addr_add_toNat (a := c.regs.X11) (k := 4) (by omega)
      have he4 := addr_add_toNat (a := c.regs.X12) (k := 4) (by omega)
      let cNext : BioCoreState :=
        ⟨0x0eb2#32, ⟨y1, y2, y3, y4, y5, BitVec.ofNat 32 (m' + 1), y7, y8, y9,
          y10 + 4#32, y11, y12, y13, y14, y15⟩, g1, e1, false, none⟩
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, hx22, hx82, hx92, hx102, hgm2, hem2,
        hx152, hag2, hAr2⟩ :=
        ih (by omega) (by omega) cNext sh1 hldSto rfl rfl rfl rfl
          (by dsimp only [cNext]; rw [hx101, ho4]; omega)
          (by dsimp only [cNext]; rw [hx101, ho4]; omega)
          (by dsimp only [cNext]; rw [hx101, ho4]; omega)
          (by dsimp only [cNext]; rw [hx111, hd4]; omega)
          (by dsimp only [cNext]; rw [hx111, hd4]; omega)
          (by dsimp only [cNext]; rw [hx121, he4]; omega)
          (by dsimp only [cNext]; rw [hx121, he4]; omega)
          (by dsimp only [cNext]; rw [hx101, hx111, ho4, hd4]; omega)
          (by dsimp only [cNext]; rw [hx101, hx121]
              rcases hdisjE with hEqE | hLtE
              · exact Or.inl (by rw [hEqE])
              · exact Or.inr (by rw [ho4, he4]; omega))
          (by dsimp only [cNext]; rw [hx81, hx91]; exact huvB) hc1B
      dsimp only [cNext] at hx22 hx82 hx92 hx102 hgm2 hem2 hx152 hag2 hAr2
      rw [hx101, hx111, hx121, hx81, hx91] at hAr2
      rw [hx101] at hx102 hx152 hag2
      rw [hx81] at hx82
      rw [hx91] at hx92
      have hw0Eq : (sh2.imems.get 0).readWord (c.regs.X10.extractLsb' 2 10) = y15 := by
        rw [hag2 _ (Or.inl (by rw [ho4, addr_wordIdx_toNat (by omega)]; omega))]
        dsimp only [sh1]
        rw [Vec4.get_set_same, hx101, WordMem.readWord_writeWord_same]
      have hdRest : readWords (sh1.imems.get 0) (c.regs.X11 + 4#32) (m' + 1) =
          readWords (sh.imems.get 0) (c.regs.X11 + 4#32) (m' + 1) :=
        readWords_eq_agree hag1
      have heRest : readWords (sh1.imems.get 0) (c.regs.X12 + 4#32) (m' + 1) =
          readWords (sh.imems.get 0) (c.regs.X12 + 4#32) (m' + 1) :=
        readWords_eq_of_agreeOutside hag1 (by omega) (by omega)
          (by rcases hdisjE with hEqE | hLtE
              · exact Or.inr (by rw [hEqE]; omega)
              · exact Or.inl (by omega))
      rw [hdRest, heRest] at hAr2
      refine ⟨c2, sh2, hexStep.trans hex2, hld2, (BioFullFrame.ofNf hfrSto).trans hfr2,
        hnt2, hnp2, hpc2, hx22.trans hx21, hx82, hx92,
        by rw [hx102, bv32_add_4_mul _ _ (by omega)], hgm2.trans hgm1, hem2.trans hem1,
        by rw [hx152, show m' + 1 - 1 = m' from rfl, show m' + 1 + 1 - 1 = m' + 1 from rfl,
          bv32_add_4_mul _ _ (by omega)],
        hag1.widen.trans
          (hag2.mono (by rw [ho4]; omega) (by rw [ho4]; omega)), ?_⟩
      change (limbs32Val ((sh2.imems.get 0).readWord (c.regs.X10.extractLsb' 2 10) ::
          readWords (sh2.imems.get 0) (c.regs.X10 + 4#32) (m' + 1)) : Int) + _ =
        c.regs.X8.toInt * (limbs32Val ((sh.imems.get 0).readWord (c.regs.X11.extractLsb' 2 10) ::
          readWords (sh.imems.get 0) (c.regs.X11 + 4#32) (m' + 1)) : Int) +
        c.regs.X9.toInt * (limbs32Val ((sh.imems.get 0).readWord (c.regs.X12.extractLsb' 2 10) ::
          readWords (sh.imems.get 0) (c.regs.X12 + 4#32) (m' + 1)) : Int) + c.regs.X5.toInt
      rw [hw0Eq, show (2 ^ (32 * (m' + 1 + 1)) : Int) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) by
        rw [← Int.pow_add]; congr 1; omega]
      simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      grind

private theorem sg_de_add_step_arith (a b cin : BitVec 32) :
    let s1 := a + b
    let c1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
    let out := s1 + cin
    let c2 : BitVec 32 := if out.ult cin then 1#32 else 0#32
    let cout := c1 + c2
    cout.toNat ≤ 2 ∧ out.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat := by
  intro s1 c1 out c2 cout
  have hc1 : s1.toNat + 2 ^ 32 * c1.toNat = a.toNat + b.toNat := by
    rw [show c1.toNat = if s1.ult b then 1 else 0 by dsimp [c1]; split <;> rfl]
    exact bv32_add_carry_eq a b
  have hc2 : out.toNat + 2 ^ 32 * c2.toNat = s1.toNat + cin.toNat := by
    rw [show c2.toNat = if out.ult cin then 1 else 0 by dsimp [c2]; split <;> rfl]
    exact bv32_add_carry_eq s1 cin
  have h1 : c1.toNat ≤ 1 := by
    dsimp [c1]
    split <;> decide
  have h2 : c2.toNat ≤ 1 := by
    dsimp [c2]
    split <;> decide
  have hcout : cout.toNat = c1.toNat + c2.toNat := by
    dsimp only [cout]
    rw [BitVec.toNat_add]
    omega
  omega

private theorem sg_de_add_loop_aux (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c : BioCoreState) (sh : BioSharedState)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0eee#32) (hcnt : c.regs.X12 = BitVec.ofNat 32 k)
    (hcin : c.regs.X5.toNat ≤ 2)
    (hpLo : 0x0F10 ≤ c.regs.X11.toNat) (hpHi : c.regs.X11.toNat + 4 * k ≤ 0x1000)
    (hpAl : c.regs.X11.toNat % 4 = 0) :
    ∃ c' sh',
      BioExecPCs (sgDeAddLoopPCs k) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0f0c#32 ∧
      c'.regs.X2 = c.regs.X2 ∧ c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      c'.regs.X5.toNat ≤ 2 ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0)
        (c.regs.X11.toNat / 4) (c.regs.X11.toNat / 4 + k) ∧
      limbs32Val (readWords (sh'.imems.get 0) c.regs.X11 k) + 2 ^ (32 * k) * c'.regs.X5.toNat =
        limbs32Val (readWords (sh.imems.get 0) c.regs.X11 k) +
        limbs32Val (sgDeStream k c.regs.X14 c.regs.X15 c.regs.X3) + c.regs.X5.toNat := by
  induction k generalizing c sh with
  | zero => omega
  | succ m ih =>
    rcases c with ⟨pc0, ⟨x1, x2, sgn, x4, cin, x6, x7, u, v, x10, p, cnt, x13, w0, w1⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc hcnt hcin hpLo hpHi hpAl
    subst tr pw pc0 cnt
    obtain ⟨hex1, hld1, hfr1, _, _⟩ :=
      bioExecPCs_of_slBlock 6 0x0eee sgDeAdd1Ops
        ⟨0x0eee#32, ⟨x1, x2, sgn, x4, cin, x6, x7, u, v, x10, p, BitVec.ofNat 32 (m + 1),
          x13, w0, w1⟩, gm, em, false, none⟩ sh sgDeAdd1_dec hload rfl rfl rfl (by
        sl_dsimp [sgDeAdd1Ops]
        simp only [i64_0_w32, BitVec.add_zero]
        exact ⟨⟨by omega, hpAl⟩, trivial, trivial, trivial, ⟨hpLo, by omega, hpAl⟩, trivial,
          trivial⟩)
    sl_dsimp [sgDeAdd1Ops] at hex1 hld1 hfr1
    simp only [i64_0_w32, BitVec.add_zero] at hex1 hld1 hfr1
    rw [show ((0x0eee#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32) =
      0x0efe#32 from rfl] at hex1
    let a0 := (sh.imems.get 0).readWord (p.extractLsb' 2 10)
    let out0 := a0 + w0 + cin
    let c1 : BitVec 32 := if (a0 + w0).ult w0 then 1#32 else 0#32
    let c2 : BitVec 32 := if out0.ult cin then 1#32 else 0#32
    let sh1 : BioSharedState :=
      { sh with imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (p.extractLsb' 2 10) out0) }
    obtain ⟨hex2, hld2, _, _, _⟩ :=
      bioExecPCs_of_slBlock 5 0x0efe sgDeAdd2Ops
        ⟨0x0efe#32, ⟨x1, x2, sgn, c1, cin, c2, x7, u, v, x10, p, BitVec.ofNat 32 (m + 1),
          out0, w0, w1⟩, gm, em, false, none⟩ sh1 sgDeAdd2_dec hld1 rfl rfl rfl
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    sl_dsimp [sgDeAdd2Ops] at hex2 hld2
    simp only [i64_4_w32, i64_m1_w32, BitVec.zero_add] at hex2 hld2
    rw [show ((0x0efe#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x0f0a#32 from rfl,
      bv32_sub1_nat] at hex2
    let cBr : BioCoreState :=
      ⟨0x0f0a#32, ⟨x1, x2, sgn, c1, c1 + c2, c2, x7, u, v, x10, p + 4#32,
        BitVec.ofNat 32 m, out0, w1, sgn⟩, gm, em, false, none⟩
    have hbr := bioExecPCs_br (c := cBr) (sh := sh1) 0x0f0a 1 .x12 .x0 (-28) 2
      0x0eee#32 0x0f0c#32 hld2 rfl rfl rfl
    dsimp only [cBr, getSReg, BioRegs.get] at hbr
    have hexStep := (hex1.trans hex2).trans hbr
    have ⟨hcoutB, harStep⟩ := sg_de_add_step_arith a0 w0 cin
    have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0)
        (p.toNat / 4) (p.toNat / 4 + 1) := by
      dsimp only [sh1]
      rw [Vec4.get_set_same]
      exact imemAgree_write_at (by omega) (by omega) (by omega)
    cases m with
    | zero =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      exact ⟨_, sh1, hexStep, hld2, ⟨rfl, hfr1⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, hcoutB, hag1, by
          dsimp only [sh1, sgDeStream, readWords]
          rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]
          simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
          exact harStep⟩
    | succ m' =>
      simp only [bv32_bne_z (n := m' + 1), ↓reduceIte] at hexStep
      have hp4 := addr_add_toNat (a := p) (k := 4) (by omega)
      let cNext : BioCoreState :=
        ⟨0x0eee#32, ⟨x1, x2, sgn, c1, c1 + c2, c2, x7, u, v, x10, p + 4#32,
          BitVec.ofNat 32 (m' + 1), out0, w1, sgn⟩, gm, em, false, none⟩
      obtain ⟨c2f, sh2, hexR, hldR, hfrR, hntR, hnpR, hpcR, hx2R, hx8R, hx9R, hgmR, hemR,
        hcR, hagR, hArR⟩ :=
        ih (by omega) (by omega) cNext sh1 hld2 rfl rfl rfl rfl hcoutB
          (by dsimp only [cNext]; rw [hp4]; omega) (by dsimp only [cNext]; rw [hp4]; omega)
          (by dsimp only [cNext]; rw [hp4]; omega)
      dsimp only [cNext] at hx2R hx8R hx9R hgmR hemR hagR hArR
      have hw0Eq : (sh2.imems.get 0).readWord (p.extractLsb' 2 10) = out0 := by
        rw [hagR _ (Or.inl (by rw [hp4, addr_wordIdx_toNat (by omega)]; omega))]
        dsimp only [sh1]
        rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]
      have hpRest : readWords (sh1.imems.get 0) (p + 4#32) (m' + 1) =
          readWords (sh.imems.get 0) (p + 4#32) (m' + 1) :=
        readWords_eq_agree hag1
      rw [hpRest] at hArR
      have hagAll : imemAgreeOutside (sh.imems.get 0) (sh2.imems.get 0)
          (p.toNat / 4) (p.toNat / 4 + (m' + 2)) :=
        hag1.widen.trans
          (hagR.mono (by rw [hp4]; omega) (by rw [hp4]; omega))
      refine ⟨c2f, sh2, hexStep.trans hexR, hldR, (BioFullFrame.ofNf hfr1).trans hfrR,
        hntR, hnpR, hpcR, hx2R, hx8R, hx9R, hgmR, hemR, hcR, hagAll, ?_⟩
      change limbs32Val ((sh2.imems.get 0).readWord (p.extractLsb' 2 10) ::
          readWords (sh2.imems.get 0) (p + 4#32) (m' + 1)) + _ =
        limbs32Val (a0 :: readWords (sh.imems.get 0) (p + 4#32) (m' + 1)) +
        limbs32Val (w0 :: sgDeStream (m' + 1) w1 sgn sgn) + cin.toNat
      rw [hw0Eq, show 2 ^ (32 * (m' + 1 + 1)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) by
        rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc]
      simp only [limbs32Val]
      have hm := congrArg (2 ^ 32 * ·) hArR
      simp only [Nat.mul_add] at hm
      change out0.toNat + 2 ^ 32 * (c1 + c2).toNat = a0.toNat + w0.toNat + cin.toNat at harStep
      rw [show 32 * m' + 32 * 1 = 32 * (m' + 1) by omega] at hm
      omega

private theorem sg_de_stream8_val (q : BitVec 32)
    (hq : -2 ^ 31 + 2 ≤ q.toInt ∧ q.toInt ≤ 2 ^ 31 - 2) :
    let lo := q * 19#32
    let hi := Kraken.RISCV.rvMulh q 19#32
    let sgn := hi.sshiftRight 31;
    (limbs32Val (sgDeStream 8 lo hi sgn) : Int) =
      19 * q.toInt + (if 19 * q.toInt < 0 then 2 ^ 256 else 0) := by
  dsimp only
  have hm := bv32_mul_mulh_eq q 19#32
  rw [show (19#32 : BitVec 32).toInt = 19 from rfl] at hm
  have hloLt := (q * 19#32).isLt
  have hhiLt := (Kraken.RISCV.rvMulh q 19#32).isLt
  have hsr : (Kraken.RISCV.rvMulh q 19#32).sshiftRight 31 =
      if 19 * q.toInt < 0 then 0xffffffff#32 else 0#32 := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    have := (Kraken.RISCV.rvMulh q 19#32).le_toInt
    have := (Kraken.RISCV.rvMulh q 19#32).toInt_lt
    split
    · rw [show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]
      omega
    · rw [show (0#32 : BitVec 32).toInt = 0 from rfl]
      omega
  rw [hsr]
  have hhiInt := BitVec.toInt_eq_toNat_cond (Kraken.RISCV.rvMulh q 19#32)
  by_cases hneg : 19 * q.toInt < 0
  · simp only [hneg, ↓reduceIte, sgDeStream, limbs32Val, show (0xffffffff#32 : BitVec 32).toNat =
      2 ^ 32 - 1 from rfl, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    split at hhiInt <;> omega
  · simp only [hneg, ↓reduceIte, sgDeStream, limbs32Val, show (0#32 : BitVec 32).toNat = 0 from rfl,
      Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    split at hhiInt <;> omega

private theorem sg_de_t0_bounds (u v : Int) (d e raw : Nat) (t0 : Int)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 30)
    (hd : d < 7 * 2 ^ 253) (he : e < 7 * 2 ^ 253) (hraw : raw < 2 ^ 256)
    (heq : (raw : Int) + 2 ^ 256 * t0 = u * (d : Int) + v * (e : Int)) :
    -7 * 2 ^ 27 - 1 ≤ t0 ∧ t0 ≤ 7 * 2 ^ 27 := by
  have ha : u.natAbs * d ≤ u.natAbs * (7 * 2 ^ 253) := Nat.mul_le_mul_left _ (by omega)
  have hb : v.natAbs * e ≤ v.natAbs * (7 * 2 ^ 253) := Nat.mul_le_mul_left _ (by omega)
  have hc : (u.natAbs + v.natAbs) * (7 * 2 ^ 253) ≤ 2 ^ 30 * (7 * 2 ^ 253) :=
    Nat.mul_le_mul_right _ huv
  rw [Nat.add_mul] at hc
  have h1 : (u * (d : Int)).natAbs = u.natAbs * d := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h2 : (v * (e : Int)).natAbs = v.natAbs * e := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  omega

private theorem sg_de_final_mod (outVal rawVal q u d v e : Int)
    (hout : outVal = rawVal + 19 * q) (hraw : rawVal + 2 ^ 255 * q = u * d + v * e) :
    outVal % (p25519 : Int) = (u * d + v * e) % (p25519 : Int) := by
  have hp : (p25519 : Int) = 2 ^ 255 - 19 := rfl
  have hdiff : u * d + v * e = outVal + (p25519 : Int) * q := by
    rw [hp]
    grind
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem sg_de_raw2_eq (lo7 raw7 rem7 t0 q udve : Int)
    (h1 : lo7 + 2 ^ 224 * raw7 + 2 ^ 256 * t0 = udve)
    (hc : rem7 + 2 ^ 31 * q = raw7 + 2 ^ 32 * t0) :
    lo7 + 2 ^ 224 * rem7 + 2 ^ 255 * q = udve := by
  grind

private theorem sg_de_out_exact (lo7 rem7 out3 z5 : Nat) (q : Int)
    (hlo7 : lo7 < 2 ^ 224) (hout : out3 < 2 ^ 256) (hz5 : z5 ≤ 2)
    (hremLo : 2 ^ 30 ≤ rem7) (hremHi : rem7 < 3 * 2 ^ 30)
    (hqLo : -2 ^ 31 + 2 ≤ q) (hqHi : q ≤ 2 ^ 31 - 2)
    (hAr : (out3 : Int) + 2 ^ 256 * (z5 : Int) =
      ((lo7 + 2 ^ 224 * rem7 : Nat) : Int) + 19 * q + (if 19 * q < 0 then 2 ^ 256 else 0)) :
    out3 < 7 * 2 ^ 253 ∧ (out3 : Int) = ((lo7 + 2 ^ 224 * rem7 : Nat) : Int) + 19 * q := by
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    show ((2 : Nat) : Int) = 2 from rfl] at hAr ⊢
  rcases (by omega : z5 = 0 ∨ z5 = 1 ∨ z5 = 2) with rfl | rfl | rfl <;> (split at hAr <;> omega)

@[expose] public section

/--
Machine-code specification of `sg_update_de` (`0x0ea8`):
single-pass b30-centered 8-word update modulo `p25519` computing
`out ≡ u * d + v * e (mod p25519)` while preserving the inductive bound
`limbs32Val out < 7 * 2^253`, for `out = sp + 176` (disjoint) or `out = sp + 144` (in-place).
-/
theorem sg_update_de_spec {c : BioCoreState} {sh : BioSharedState} {sp out : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0ea8#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F10 ≤ sp.toNat) (hspHi : sp.toNat + 208 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hout : out = sp + 176#32 ∨ out = sp + 144#32)
    (huvB : c.regs.X8.toInt.natAbs + c.regs.X9.toInt.natAbs ≤ 2 ^ 30)
    (hdB : limbs32Val (readWords (sh.imems.get 0) (sp + 112#32) 8) < 7 * 2 ^ 253)
    (heB : limbs32Val (readWords (sh.imems.get 0) (sp + 144#32) 8) < 7 * 2 ^ 253) :
    ∃ c' sh',
      BioExecPCs sgUpdateDePCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X8 = c.regs.X8 ∧ c'.regs.X9 = c.regs.X9 ∧
      c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0)
        (out.toNat / 4) (out.toNat / 4 + 8) ∧
      limbs32Val (readWords (sh'.imems.get 0) out 8) < 7 * 2 ^ 253 ∧
      (limbs32Val (readWords (sh'.imems.get 0) out 8) : Int) % (p25519 : Int) =
        (c.regs.X8.toInt * (limbs32Val (readWords (sh.imems.get 0) (sp + 112#32) 8) : Int) +
         c.regs.X9.toInt * (limbs32Val (readWords (sh.imems.get 0) (sp + 144#32) 8) : Int)) %
        (p25519 : Int) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, u, v, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0 huvB
  subst tr pw pc0 x2 x10
  have hsp112 := addr_add_toNat (a := sp) (k := 112) (by omega)
  have hsp144 := addr_add_toNat (a := sp) (k := 144) (by omega)
  have hsp176 := addr_add_toNat (a := sp) (k := 176) (by omega)
  have hoLo : 0x0F10 ≤ out.toNat := by rcases hout with rfl | rfl <;> omega
  have hoHi : out.toNat + 32 ≤ 0x1000 := by rcases hout with rfl | rfl <;> omega
  have hoAl : out.toNat % 4 = 0 := by rcases hout with rfl | rfl <;> omega
  have ho28 := addr_add_toNat (a := out) (k := 28) (by omega)
  obtain ⟨hexPro, hldPro, _, _, _⟩ :=
    bioExecPCs_of_slBlock 5 0x0ea8 sgDeProOps
      ⟨0x0ea8#32, ⟨x1, sp, x3, x4, x5, x6, x7, u, v, out, x11, x12, x13, x14, x15⟩,
        gm, em, false, none⟩ sh sgDePro_dec hload rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  sl_dsimp [sgDeProOps] at hexPro hldPro
  simp only [i64_0_w32, i64_8_w32, i64_112_w32, i64_144_w32, BitVec.zero_add] at hexPro hldPro
  rw [show ((0x0ea8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0eb2#32 from rfl] at hexPro
  let cL0 : BioCoreState :=
    ⟨0x0eb2#32, ⟨x1, sp, x3, x4, 0#32, 8#32, x7, u, v, out, sp + 112#32, sp + 144#32,
      x13, x14, x15⟩, x1, em, false, none⟩
  obtain ⟨c1, sh1, hexMac, hld1, hfr1, hnt1, hnp1, hpc1, hx21, hx81, hx91, hx101, hgm1, hem1,
    hx151, hag1, hAr1⟩ :=
    sg_de_mac_loop_aux 8 (by decide) (by decide) cL0 sh hldPro rfl rfl rfl rfl
      hoLo hoHi hoAl (by dsimp only [cL0]; omega) (by dsimp only [cL0]; omega)
      (by dsimp only [cL0]; omega) (by dsimp only [cL0]; omega)
      (by dsimp only [cL0]; rcases hout with rfl | rfl <;> omega)
      (by dsimp only [cL0]; rcases hout with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl)
      huvB (by dsimp only [cL0]; decide)
  dsimp only [cL0] at hx21 hx81 hx91 hx101 hgm1 hem1 hx151 hag1 hAr1
  rw [show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at hAr1
  rw [show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl] at hx101
  rw [show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl] at hx151
  rcases c1 with ⟨p1, ⟨y1, y2, y3, y4, t0, y6, y7, y8, y9, y10, y11, y12, y13, y14, raw7⟩,
    g1, e1, tr1, pw1⟩
  dsimp only at hnt1 hnp1 hpc1 hx21 hx81 hx91 hx101 hgm1 hem1 hx151 hAr1
  subst tr1 pw1 p1 y2 y8 y9 y10 g1 e1
  obtain ⟨hexC1, hldC1, _, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0ebe sgDeCenter1Ops
      ⟨0x0ebe#32, ⟨y1, sp, y3, y4, t0, y6, y7, u, v, out + 32#32, y11, y12, y13, y14, raw7⟩,
        x1, em, false, none⟩ sh1 sgDeCenter1_dec hld1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  sl_dsimp [sgDeCenter1Ops] at hexC1 hldC1
  simp only [i64_m32_w32, i64_m1_w32, i64_1_nat, i64_31_nat, bv32_m32_p32] at hexC1 hldC1
  rw [show ((0x0ebe#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32) =
    0x0ed0#32 from rfl] at hexC1
  let q0 := (t0 <<< 1) + raw7.ushiftRight 31
  let a5s := raw7 <<< 1
  let negAddP := a5s.ushiftRight 31 + 0xffffffff#32
  obtain ⟨hexC2, hldC2, hfrC2, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0ed0 sgDeCenter2Ops
      ⟨0x0ed0#32, ⟨y1, sp, y3, y4, q0, y6, y7, u, v, out, y11, y12, negAddP, y14, a5s⟩,
        x1, em, false, none⟩ sh1 sgDeCenter2_dec hldC1 rfl rfl rfl (by
      sl_dsimp [sgDeCenter2Ops]
      rw [i64_28_w32]
      exact ⟨trivial, trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial, trivial⟩)
  sl_dsimp [sgDeCenter2Ops] at hexC2 hldC2 hfrC2
  simp only [i64_1_nat, i64_31_nat, i64_28_w32, i64_19_w32, BitVec.zero_add] at hexC2 hldC2 hfrC2
  rw [show ((0x0ed0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0edc#32 from rfl] at hexC2
  let q := q0 + negAddP
  let rem7 := a5s.ushiftRight 1 ||| (negAddP <<< 31)
  let sh2 : BioSharedState :=
    { sh1 with imems :=
      sh1.imems.set 0 ((sh1.imems.get 0).writeWord ((out + 28#32).extractLsb' 2 10) rem7) }
  obtain ⟨hexM19, hldM19, _, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x0edc sgDeMul19Ops
      ⟨0x0edc#32, ⟨y1, sp, y3, y4, q, y6, y7, u, v, out, y11, y12, 19#32, y14, rem7⟩,
        x1, em, false, none⟩ sh2 sgDeMul19_dec hldC2 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  sl_dsimp [sgDeMul19Ops] at hexM19 hldM19
  simp only [i64_0_w32, i64_8_w32, i64_31_nat, BitVec.zero_add] at hexM19 hldM19
  rw [show ((0x0edc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x0eee#32 from rfl] at hexM19
  let cAdd0 : BioCoreState :=
    ⟨0x0eee#32, ⟨y1, sp, (Kraken.RISCV.rvMulh q 19#32).sshiftRight 31, y4, 0#32, y6, y7, u, v,
      out, out, 8#32, 19#32, q * 19#32, Kraken.RISCV.rvMulh q 19#32⟩, x1, em, false, none⟩
  obtain ⟨c2, sh3, hexAdd, hld3, hfr3, hnt3, hnp3, hpc3, hx23, hx83, hx93, hgm3, hem3,
    hc3, hag3, hAr3⟩ :=
    sg_de_add_loop_aux 8 (by decide) (by decide) cAdd0 sh2 hldM19 rfl rfl rfl rfl
      (by dsimp only [cAdd0]; decide) hoLo hoHi hoAl
  dsimp only [cAdd0] at hx23 hx83 hx93 hgm3 hem3 hag3 hAr3
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hAr3
  rcases c2 with ⟨p2, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩,
    g2, e2, tr2, pw2⟩
  dsimp only at hnt3 hnp3 hpc3 hx23 hx83 hx93 hgm3 hem3 hc3 hAr3
  subst tr2 pw2 p2 z2 z8 z9 g2 e2
  obtain ⟨hexEpi, hldEpi, _, _, _⟩ :=
    bioExecPCs_of_slBlock 1 0x0f0c sgDeEpiOps
      ⟨0x0f0c#32, ⟨z1, sp, z3, z4, z5, z6, z7, u, v, z10, z11, z12, z13, z14, z15⟩,
        x1, em, false, none⟩ sh3 sgDeEpi_dec hld3 rfl rfl rfl ⟨trivial, trivial⟩
  sl_dsimp [sgDeEpiOps] at hexEpi hldEpi
  simp only [BitVec.zero_add] at hexEpi hldEpi
  rw [show ((0x0f0c#32 : BitVec 32) + 2#32) = 0x0f0e#32 from rfl] at hexEpi
  let cRet : BioCoreState :=
    ⟨0x0f0e#32, ⟨x1, sp, z3, z4, z5, z6, z7, u, v, z10, z11, z12, z13, z14, z15⟩,
      x1, em, false, none⟩
  have hexAll := (((((hexPro.trans hexMac).trans hexC1).trans hexC2).trans hexM19).trans
    hexAdd).trans (hexEpi.trans (bioExecPCs_ret0 (c := cRet) 0x0f0e hldEpi rfl rfl rfl))
  rw [show ((((([0x0ea8#32, 0x0eaa#32, 0x0eac#32, 0x0eae#32, 0x0eb0#32] ++ sgDeMacLoopPCs 8) ++
      [0x0ebe#32, 0x0ec0#32, 0x0ec4#32, 0x0ec6#32, 0x0ec8#32, 0x0eca#32, 0x0ece#32]) ++
      [0x0ed0#32, 0x0ed2#32, 0x0ed4#32, 0x0ed6#32, 0x0ed8#32, 0x0eda#32]) ++
      [0x0edc#32, 0x0ee0#32, 0x0ee4#32, 0x0ee8#32, 0x0eea#32, 0x0eec#32]) ++
      sgDeAddLoopPCs 8) ++ ([0x0f0c#32] ++ [0x0f0e#32]) = sgUpdateDePCs by
    unfold sgUpdateDePCs
    simp only [List.append_assoc, List.cons_append, List.nil_append]] at hexAll
  have hag7 : imemAgreeOutside (sh1.imems.get 0) (sh2.imems.get 0)
      (out.toNat / 4 + 7) (out.toNat / 4 + 8) := by
    dsimp only [sh2]
    rw [Vec4.get_set_same]
    exact imemAgree_write_at (by omega) (by rw [ho28]; omega) (by rw [ho28]; omega)
  have hrawLt : limbs32Val (readWords (sh1.imems.get 0) out 8) < 2 ^ 256 := by
    simpa [readWords_length] using limbs32Val_lt_pow (readWords (sh1.imems.get 0) out 8)
  have hlo7Lt : limbs32Val (readWords (sh1.imems.get 0) out 7) < 2 ^ 224 := by
    simpa [readWords_length] using limbs32Val_lt_pow (readWords (sh1.imems.get 0) out 7)
  have houtLt : limbs32Val (readWords (sh3.imems.get 0) out 8) < 2 ^ 256 := by
    simpa [readWords_length] using limbs32Val_lt_pow (readWords (sh3.imems.get 0) out 8)
  have ht0B := sg_de_t0_bounds u.toInt v.toInt
    (limbs32Val (readWords (sh.imems.get 0) (sp + 112#32) 8))
    (limbs32Val (readWords (sh.imems.get 0) (sp + 144#32) 8))
    (limbs32Val (readWords (sh1.imems.get 0) out 8)) t0.toInt huvB hdB heB hrawLt hAr1
  have ⟨hqLo, hqHi, hrem7Lo, hrem7Hi, hcenEq⟩ := sg_de_b30_center raw7 t0 ht0B
  change -2 ^ 31 + 2 ≤ q.toInt at hqLo
  change q.toInt ≤ 2 ^ 31 - 2 at hqHi
  change 2 ^ 30 ≤ rem7.toNat at hrem7Lo
  change rem7.toNat < 3 * 2 ^ 30 at hrem7Hi
  change (rem7.toNat : Int) + 2 ^ 31 * q.toInt = (raw7.toNat : Int) + 2 ^ 32 * t0.toInt at hcenEq
  have hraw1Split : limbs32Val (readWords (sh1.imems.get 0) out 8) =
      limbs32Val (readWords (sh1.imems.get 0) out 7) + 2 ^ 224 * raw7.toNat := by
    rw [show (8 : Nat) = 7 + 1 from rfl, readWords_append (sh1.imems.get 0) out 7 1 (by omega),
      limbs32Val_append, readWords_length]
    simp only [readWords, show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl, ← hx151,
      limbs32Val, Nat.mul_zero, Nat.add_zero]
  have hraw2Split : limbs32Val (readWords (sh2.imems.get 0) out 8) =
      limbs32Val (readWords (sh1.imems.get 0) out 7) + 2 ^ 224 * rem7.toNat := by
    rw [show (8 : Nat) = 7 + 1 from rfl, readWords_append (sh2.imems.get 0) out 7 1 (by omega),
      limbs32Val_append, readWords_length,
      readWords_eq_of_agreeOutside (n := 7) hag7 (by omega) hoAl (Or.inl (by omega))]
    dsimp only [sh2]
    simp only [readWords, show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl,
      Vec4.get_set_same, WordMem.readWord_writeWord_same, limbs32Val, Nat.mul_zero, Nat.add_zero]
  have hstream := sg_de_stream8_val q ⟨hqLo, hqHi⟩
  have hAr3I : (limbs32Val (readWords (sh3.imems.get 0) out 8) : Int) + 2 ^ 256 * (z5.toNat : Int) =
      (limbs32Val (readWords (sh2.imems.get 0) out 8) : Int) +
      19 * q.toInt + (if 19 * q.toInt < 0 then 2 ^ 256 else 0) := by
    have h := congrArg Int.ofNat hAr3
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, show (32 * 8 : Nat) = 256 from rfl] at h
    dsimp only at hstream
    rw [hstream, ← Int.add_assoc] at h
    exact h
  have houtExact : limbs32Val (readWords (sh3.imems.get 0) out 8) < 7 * 2 ^ 253 ∧
      (limbs32Val (readWords (sh3.imems.get 0) out 8) : Int) =
        (limbs32Val (readWords (sh2.imems.get 0) out 8) : Int) + 19 * q.toInt := by
    rw [hraw2Split] at hAr3I ⊢
    exact sg_de_out_exact _ _ _ _ _ hlo7Lt houtLt hc3 hrem7Lo hrem7Hi hqLo hqHi hAr3I
  refine ⟨_, sh3, hexAll, hldEpi, (hfr1.trans (BioFullFrame.ofNf hfrC2)).trans hfr3,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (hag1.trans hag7.widen).trans hag3, houtExact.1, ?_⟩
  have hraw2Eq : (limbs32Val (readWords (sh2.imems.get 0) out 8) : Int) + 2 ^ 255 * q.toInt =
      u.toInt * (limbs32Val (readWords (sh.imems.get 0) (sp + 112#32) 8) : Int) +
      v.toInt * (limbs32Val (readWords (sh.imems.get 0) (sp + 144#32) 8) : Int) := by
    rw [hraw1Split] at hAr1
    rw [hraw2Split]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, show (32 * 8 : Nat) = 256 from rfl] at hAr1 ⊢
    exact sg_de_raw2_eq _ _ _ _ _ _ hAr1 hcenEq
  exact sg_de_final_mod _ _ _ _ _ _ _ houtExact.2 hraw2Eq

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
