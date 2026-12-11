/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulPhase1

/-!
# Phase-2B Tier 2B (Part 2): Formal Verification of `FieldElement2625::mul` (`0x6000_f630`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom universal RV32IMAC machine-code proof
directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **Generic 10-Term Right-Carry Recombination (`sum10_right_chain`):**
   Collapses all `10` limbs × `9` `SLTU` carries (`90` carries total) in Phase 2 (`0x6000_fc78..
   0x6001_03b4`) to `dalekMulRawSpec a b k` via `Boot0CryptoSymV2.u64_add_{lo,hi}_v2`.
2. **Phase 2 (`625` insns) + Unconditional `fe2625_reduce` (`178` insns) + Epilogue (`15` insns):**
   Composes with `Boot0Ed25519MulPhase1.fe2625_mul_phase1_correct` (`437` insns) for the exact
   `1,255`-step execution of `FieldElement2625::mul` (`0x6000_f630`, `47` callers in boot0!).
3. **Headline Theorems (`dalekMulSpec_mod_p25519`, `bao1xBoot0_fe2625_mul_mod_p25519`,
   `fe2625MulCallSpec`):**
   For ALL valid `224`-word (`896`-byte) stacks and inputs `< 2 ^ 27` per limb, proves exact
   `fe2625Val out % p25519 = (fe2625Val a * fe2625Val b) % p25519`, reduced `< 2 ^ 26` output
   limbs, zero MMIO, and full RV32I callee-saved (`s0..s11`) & `sp` preservation!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. 64-Bit Carry-Pair Recombination & `fe2625_reduce` BitVec Helpers -/

private theorem u64Lo_toNat_m2 (x : BitVec 64) : (u64Lo x).toNat = x.toNat % 2 ^ 32 := by
  unfold u64Lo; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem u64Hi_toNat_m2 (x : BitVec 64) : (u64Hi x).toNat = x.toNat / 2 ^ 32 := by
  unfold u64Hi; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

private theorem u64_add_lo_m2 (x y : BitVec 64) : u64Lo x + u64Lo y = u64Lo (x + y) :=
  u64_add_lo_v2 x y

private theorem u64_add_hi_l2 (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi x + u64Hi y) =
      u64Hi (x + y) :=
  u64_add_hi_v2 x y

private theorem u64_add_hi_r2 (x y : BitVec 64) :
    u64Hi x + u64Hi y + (if (u64Lo x + u64Lo y).ult (u64Lo y) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  have h := u64_add_hi_v2 y x
  change (if (u64Lo y + u64Lo x).ult (u64Lo y) then 1#32 else 0#32) +
    (u64Hi y + u64Hi x) = u64Hi (y + x) at h
  rw [BitVec.add_comm y x, BitVec.add_comm (u64Lo y) (u64Lo x),
      BitVec.add_comm (u64Hi y) (u64Hi x), BitVec.add_comm] at h
  exact h

private theorem sum10_right_chain (P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : BitVec 64) :
    let s8 := u64Lo P8 + u64Lo P9
    let s7 := u64Lo P7 + s8
    let s6 := u64Lo P6 + s7
    let s5 := u64Lo P5 + s6
    let s4 := u64Lo P4 + s5
    let s3 := u64Lo P3 + s4
    let s2 := u64Lo P2 + s3
    let s1 := u64Lo P1 + s2
    let s0 := u64Lo P0 + s1
    s0 = u64Lo (P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9) ∧
    (u64Hi P0 + u64Hi P1 + u64Hi P2 + u64Hi P3 + u64Hi P4 +
     u64Hi P5 + u64Hi P6 + u64Hi P7 + u64Hi P8 + u64Hi P9 +
     (if s8.ult (u64Lo P9) then 1#32 else 0#32) +
     (if s7.ult s8 then 1#32 else 0#32) + (if s6.ult s7 then 1#32 else 0#32) +
     (if s5.ult s6 then 1#32 else 0#32) + (if s4.ult s5 then 1#32 else 0#32) +
     (if s3.ult s4 then 1#32 else 0#32) + (if s2.ult s3 then 1#32 else 0#32) +
     (if s1.ult s2 then 1#32 else 0#32) + (if s0.ult s1 then 1#32 else 0#32)) =
      u64Hi (P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9) := by
  intro s8 s7 s6 s5 s4 s3 s2 s1 s0
  let Q8 := P8 + P9; let Q7 := P7 + Q8; let Q6 := P6 + Q7; let Q5 := P5 + Q6
  let Q4 := P4 + Q5; let Q3 := P3 + Q4; let Q2 := P2 + Q3; let Q1 := P1 + Q2; let Q0 := P0 + Q1
  have e8 : s8 = u64Lo Q8 := u64_add_lo_m2 P8 P9
  have e7 : s7 = u64Lo Q7 := by dsimp only [s7]; rw [e8]; exact u64_add_lo_m2 P7 Q8
  have e6 : s6 = u64Lo Q6 := by dsimp only [s6]; rw [e7]; exact u64_add_lo_m2 P6 Q7
  have e5 : s5 = u64Lo Q5 := by dsimp only [s5]; rw [e6]; exact u64_add_lo_m2 P5 Q6
  have e4 : s4 = u64Lo Q4 := by dsimp only [s4]; rw [e5]; exact u64_add_lo_m2 P4 Q5
  have e3 : s3 = u64Lo Q3 := by dsimp only [s3]; rw [e4]; exact u64_add_lo_m2 P3 Q4
  have e2 : s2 = u64Lo Q2 := by dsimp only [s2]; rw [e3]; exact u64_add_lo_m2 P2 Q3
  have e1 : s1 = u64Lo Q1 := by dsimp only [s1]; rw [e2]; exact u64_add_lo_m2 P1 Q2
  have e0 : s0 = u64Lo Q0 := by dsimp only [s0]; rw [e1]; exact u64_add_lo_m2 P0 Q1
  have hQ0 : Q0 = P0 + P1 + P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9 := by
    dsimp only [Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8]; ac_rfl
  refine ⟨e0.trans (congrArg u64Lo hQ0), ?_⟩
  have h8 : u64Hi P8 + u64Hi P9 + (if s8.ult (u64Lo P9) then 1#32 else 0#32) = u64Hi Q8 :=
    u64_add_hi_r2 P8 P9
  have h7 : u64Hi P7 + u64Hi Q8 + (if s7.ult s8 then 1#32 else 0#32) = u64Hi Q7 := by
    dsimp only [s7]; simp only [e8]; exact u64_add_hi_r2 P7 Q8
  have h6 : u64Hi P6 + u64Hi Q7 + (if s6.ult s7 then 1#32 else 0#32) = u64Hi Q6 := by
    dsimp only [s6]; simp only [e7]; exact u64_add_hi_r2 P6 Q7
  have h5 : u64Hi P5 + u64Hi Q6 + (if s5.ult s6 then 1#32 else 0#32) = u64Hi Q5 := by
    dsimp only [s5]; simp only [e6]; exact u64_add_hi_r2 P5 Q6
  have h4 : u64Hi P4 + u64Hi Q5 + (if s4.ult s5 then 1#32 else 0#32) = u64Hi Q4 := by
    dsimp only [s4]; simp only [e5]; exact u64_add_hi_r2 P4 Q5
  have h3 : u64Hi P3 + u64Hi Q4 + (if s3.ult s4 then 1#32 else 0#32) = u64Hi Q3 := by
    dsimp only [s3]; simp only [e4]; exact u64_add_hi_r2 P3 Q4
  have h2 : u64Hi P2 + u64Hi Q3 + (if s2.ult s3 then 1#32 else 0#32) = u64Hi Q2 := by
    dsimp only [s2]; simp only [e3]; exact u64_add_hi_r2 P2 Q3
  have h1 : u64Hi P1 + u64Hi Q2 + (if s1.ult s2 then 1#32 else 0#32) = u64Hi Q1 := by
    dsimp only [s1]; simp only [e2]; exact u64_add_hi_r2 P1 Q2
  have h0 : u64Hi P0 + u64Hi Q1 + (if s0.ult s1 then 1#32 else 0#32) = u64Hi Q0 := by
    dsimp only [s0]; simp only [e1]; exact u64_add_hi_r2 P0 Q1
  rw [← hQ0, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]; ac_rfl

private theorem u64_shr_lo_m2 (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Lo x).ushiftRight k ||| (u64Hi x <<< (32 - k)) = u64Lo (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((u64Lo x >>> k) ||| (u64Hi x <<< (32 - k))).getLsbD i = (u64Lo (x >>> k)).getLsbD i
  unfold u64Lo u64Hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases hlt : i < 32 - k
  · have h1 : k + i < 32 := by omega
    simp [hlt, h1, show k + i < 64 by omega]
  · have h1 : ¬(k + i < 32) := by omega
    have h2 : 32 - k ≤ i := by omega
    have h3 : i - (32 - k) < 32 := by omega
    have h4 : 32 + (i - (32 - k)) = k + i := by omega
    simp [h1, h2, h3, h4, show k + i < 64 by omega]

private theorem u64_shr_lo'_m2 (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Hi x <<< (32 - k)) ||| (u64Lo x).ushiftRight k = u64Lo (x.ushiftRight k) := by
  rw [BitVec.or_comm]; exact u64_shr_lo_m2 x k hk hk32

private theorem u64_shr_hi_m2 (x : BitVec 64) (k : Nat) (_hk32 : k < 32) :
    (u64Hi x).ushiftRight k = u64Hi (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (u64Hi x >>> k).getLsbD i = (u64Hi (x >>> k)).getLsbD i
  unfold u64Hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and]
  have heq : 32 + (k + i) = k + (32 + i) := by omega
  rw [heq]
  by_cases hlt : k + i < 32
  · simp [hlt, show k + (32 + i) < 64 by omega]
  · simp only [hlt, decide_false, Bool.false_and]
    rw [BitVec.getLsbD]
    exact (Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem u64_mul_lo_m2 (x : BitVec 64) (c : BitVec 32) :
    u64Lo x * c = u64Lo (x * c.zeroExtend 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, u64Lo_toNat_m2, u64Lo_toNat_m2, BitVec.toNat_mul]
  have hc : (c.zeroExtend 64).toNat = c.toNat := by
    change (c.setWidth 64).toNat = c.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [hc, Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem u64_mul_hi_m2 (x : BitVec 64) (c : BitVec 32) :
    u64Hi x * c + rvMulhu (u64Lo x) c = u64Hi (x * c.zeroExtend 64) := by
  apply BitVec.eq_of_toNat_eq
  have hc : (c.zeroExtend 64).toNat = c.toNat := by
    change (c.setWidth 64).toNat = c.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
  have hmulhu : (rvMulhu (u64Lo x) c).toNat = ((x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 := by
    have h0 : rvMulhu (u64Lo x) c = u64Hi ((u64Lo x).zeroExtend 64 * c.zeroExtend 64) := rfl
    rw [h0, u64Hi_toNat_m2, BitVec.toNat_mul, hc]
    have hlo : ((u64Lo x).zeroExtend 64).toNat = x.toNat % 2 ^ 32 := by
      change ((u64Lo x).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, u64Lo_toNat_m2]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [hlo, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) c.isLt) (by decide))]
  rw [BitVec.toNat_add, BitVec.toNat_mul, u64Hi_toNat_m2, u64Hi_toNat_m2,
      BitVec.toNat_mul, hc, hmulhu]
  have hx := Nat.div_add_mod x.toNat (2 ^ 32)
  have hprod : x.toNat * c.toNat =
      (x.toNat / 2 ^ 32 * c.toNat) * 2 ^ 32 + (x.toNat % 2 ^ 32) * c.toNat := by
    conv => lhs; rw [← hx]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 32) _, Nat.mul_assoc, Nat.mul_comm (2 ^ 32) c.toNat,
        ← Nat.mul_assoc]
  rw [hprod]
  have h264 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h264, Nat.mod_mul_left_div_self]
  have hdiv : ((x.toNat / 2 ^ 32 * c.toNat) * 2 ^ 32 + (x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 =
      x.toNat / 2 ^ 32 * c.toNat + ((x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  rw [hdiv]
  exact Nat.mod_add_mod _ _ _

private theorem u64_and_mask_m2 (x : BitVec 64) (m : BitVec 32) :
    u64Lo x &&& m = u64Lo (x &&& m.zeroExtend 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Lo
  change ((x.extractLsb' 0 32) &&& m).getLsbD i =
    ((x &&& m.setWidth 64).extractLsb' 0 32).getLsbD i
  simp [hi, show i < 64 by omega]

private theorem u64_and_mask_hi_m2 (x : BitVec 64) (m : BitVec 32) :
    u64Hi (x &&& m.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Hi
  change ((x &&& m.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

private theorem u64_and_m26_m2 (x : BitVec 64) :
    u64Lo x &&& 0x03ffffff#32 = u64Lo (x &&& 0x03ffffff#64) :=
  u64_and_mask_m2 x 0x03ffffff#32

private theorem u64_and_m25_m2 (x : BitVec 64) :
    u64Lo x &&& 0x01ffffff#32 = u64Lo (x &&& 0x01ffffff#64) :=
  u64_and_mask_m2 x 0x01ffffff#32

private theorem u64_and_m26_hi_m2 (x : BitVec 64) : u64Hi (x &&& 0x03ffffff#64) = 0#32 :=
  u64_and_mask_hi_m2 x 0x03ffffff#32

private theorem u64_mul_lo_19_m2 (x : BitVec 64) : u64Lo x * 19#32 = u64Lo (x * 19#64) :=
  u64_mul_lo_m2 x 19#32

private theorem u64_mul_hi_19_m2 (x : BitVec 64) :
    u64Hi x * 19#32 + rvMulhu (u64Lo x) 19#32 = u64Hi (x * 19#64) :=
  u64_mul_hi_m2 x 19#32

/-! ## 2. Phase 2 (`0x6000_fc78..0x6001_03b4`, 625 insns in 7 sub-traces) -/

private noncomputable def tr_mul_p2_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000fc78#32, 2, .LW .a0 ⟨.sp, (.int64 184)⟩), (0x6000fc7a#32, 2, .LW .a1 ⟨.sp, (.int64 152)⟩),
  (0x6000fc7c#32, 2, .ADD .a0 .a0 .a1), (0x6000fc7e#32, 4, .ADD .a3 .a7 .s7),
  (0x6000fc82#32, 2, .LW .s7 ⟨.sp, (.int64 80)⟩), (0x6000fc84#32, 2, .LW .a1 ⟨.sp, (.int64 40)⟩),
  (0x6000fc86#32, 2, .ADD .s7 .s7 .a1), (0x6000fc88#32, 2, .ADD .a4 .a4 .s9),
  (0x6000fc8a#32, 2, .LW .s1 ⟨.sp, (.int64 180)⟩), (0x6000fc8c#32, 2, .LW .a1 ⟨.sp, (.int64 36)⟩),
  (0x6000fc8e#32, 2, .ADD .s1 .s1 .a1), (0x6000fc90#32, 2, .ADD .a5 .a5 .s3),
  (0x6000fc92#32, 4, .LW .a1 ⟨.sp, (.int64 448)⟩), (0x6000fc96#32, 2, .ADD .ra .ra .a1),
  (0x6000fc98#32, 2, .ADD .a6 .a6 .s4), (0x6000fc9a#32, 4, .LW .s3 ⟨.sp, (.int64 388)⟩),
  (0x6000fc9e#32, 2, .LW .a1 ⟨.sp, (.int64 144)⟩), (0x6000fca0#32, 2, .ADD .s3 .s3 .a1),
  (0x6000fca2#32, 2, .LW .a1 ⟨.sp, (.int64 12)⟩), (0x6000fca4#32, 2, .ADD .s5 .s5 .a1),
  (0x6000fca6#32, 2, .LW .a1 ⟨.sp, (.int64 164)⟩), (0x6000fca8#32, 2, .ADD .a0 .a0 .a1),
  (0x6000fcaa#32, 2, .LW .a1 ⟨.sp, (.int64 48)⟩), (0x6000fcac#32, 2, .ADD .a3 .a3 .a1),
  (0x6000fcae#32, 2, .LW .a1 ⟨.sp, (.int64 64)⟩), (0x6000fcb0#32, 2, .ADD .s7 .s7 .a1),
  (0x6000fcb2#32, 2, .ADD .a4 .a4 .t2), (0x6000fcb4#32, 2, .LW .s4 ⟨.sp, (.int64 16)⟩),
  (0x6000fcb6#32, 2, .ADD .s4 .s4 .s1), (0x6000fcb8#32, 2, .ADD .t3 .t3 .a5),
  (0x6000fcba#32, 2, .LW .a5 ⟨.sp, (.int64 192)⟩), (0x6000fcbc#32, 2, .LW .a1 ⟨.sp, (.int64 168)⟩),
  (0x6000fcbe#32, 2, .ADD .a5 .a5 .a1), (0x6000fcc0#32, 4, .SLTU .a2 .a5 .a1),
  (0x6000fcc4#32, 2, .ADD .ra .ra .a2), (0x6000fcc6#32, 2, .ADD .a6 .a6 .s0),
  (0x6000fcc8#32, 2, .LW .s0 ⟨.sp, (.int64 204)⟩), (0x6000fcca#32, 2, .LW .a1 ⟨.sp, (.int64 188)⟩),
  (0x6000fccc#32, 2, .ADD .s0 .s0 .a1), (0x6000fcce#32, 4, .SLTU .a1 .s0 .a1),
  (0x6000fcd2#32, 2, .ADD .s3 .s3 .a1), (0x6000fcd4#32, 2, .LW .a1 ⟨.sp, (.int64 8)⟩),
  (0x6000fcd6#32, 2, .ADD .s5 .s5 .a1), (0x6000fcd8#32, 2, .LW .a1 ⟨.sp, (.int64 232)⟩),
  (0x6000fcda#32, 2, .LW .a2 ⟨.sp, (.int64 196)⟩), (0x6000fcdc#32, 2, .ADD .a1 .a1 .a2),
  (0x6000fcde#32, 4, .SLTU .a2 .a1 .a2), (0x6000fce2#32, 4, .ADD .t2 .a0 .a2),
  (0x6000fce6#32, 2, .LW .a2 ⟨.sp, (.int64 20)⟩), (0x6000fce8#32, 2, .ADD .a2 .a2 .t0),
  (0x6000fcea#32, 4, .SLTU .a0 .a2 .t0), (0x6000fcee#32, 4, .ADD .a7 .a3 .a0),
  (0x6000fcf2#32, 2, .LW .a3 ⟨.sp, (.int64 136)⟩), (0x6000fcf4#32, 2, .LW .a0 ⟨.sp, (.int64 84)⟩),
  (0x6000fcf6#32, 2, .ADD .a3 .a3 .a0), (0x6000fcf8#32, 4, .SLTU .a0 .a3 .a0),
  (0x6000fcfc#32, 2, .ADD .s7 .s7 .a0), (0x6000fcfe#32, 2, .LW .s10 ⟨.sp, (.int64 24)⟩),
  (0x6000fd00#32, 2, .ADD .s10 .s10 .t1), (0x6000fd02#32, 4, .SLTU .s1 .s10 .t1),
  (0x6000fd06#32, 4, .ADD .t0 .a4 .s1), (0x6000fd0a#32, 2, .LW .s1 ⟨.sp, (.int64 244)⟩),
  (0x6000fd0c#32, 2, .LW .a0 ⟨.sp, (.int64 108)⟩), (0x6000fd0e#32, 2, .ADD .s1 .s1 .a0),
  (0x6000fd10#32, 4, .SLTU .a4 .s1 .a0), (0x6000fd14#32, 2, .ADD .s4 .s4 .a4),
  (0x6000fd16#32, 2, .LW .a4 ⟨.sp, (.int64 28)⟩), (0x6000fd18#32, 2, .ADD .a4 .a4 .t4),
  (0x6000fd1a#32, 4, .SLTU .a0 .a4 .t4), (0x6000fd1e#32, 2, .ADD .t3 .t3 .a0),
  (0x6000fd20#32, 2, .LW .t1 ⟨.sp, (.int64 60)⟩), (0x6000fd22#32, 2, .ADD .t1 .t1 .a5),
  (0x6000fd24#32, 4, .SLTU .a5 .t1 .a5), (0x6000fd28#32, 2, .ADD .ra .ra .a5),
  (0x6000fd2a#32, 2, .LW .a5 ⟨.sp, (.int64 32)⟩), (0x6000fd2c#32, 2, .ADD .a5 .a5 .s8),
  (0x6000fd2e#32, 4, .SLTU .a0 .a5 .s8), (0x6000fd32#32, 2, .ADD .a6 .a6 .a0),
  (0x6000fd34#32, 2, .LW .t4 ⟨.sp, (.int64 220)⟩), (0x6000fd36#32, 2, .ADD .t4 .t4 .s0),
  (0x6000fd38#32, 4, .SLTU .s0 .t4 .s0), (0x6000fd3c#32, 2, .ADD .s3 .s3 .s0),
  (0x6000fd3e#32, 2, .LW .s0 ⟨.sp, (.int64 72)⟩), (0x6000fd40#32, 2, .ADD .s0 .s0 .s11),
  (0x6000fd42#32, 4, .SLTU .a0 .s0 .s11), (0x6000fd46#32, 2, .ADD .s5 .s5 .a0),
  (0x6000fd48#32, 2, .LW .a0 ⟨.sp, (.int64 240)⟩), (0x6000fd4a#32, 2, .ADD .a0 .a0 .a1),
  (0x6000fd4c#32, 4, .SLTU .a1 .a0 .a1), (0x6000fd50#32, 2, .ADD .t2 .t2 .a1)
] -- 90 insns

private noncomputable def tr_mul_p2_2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000fd52#32, 2, .LW .a1 ⟨.sp, (.int64 120)⟩), (0x6000fd54#32, 2, .ADD .a1 .a1 .a2),
  (0x6000fd56#32, 4, .SLTU .a2 .a1 .a2), (0x6000fd5a#32, 2, .ADD .a7 .a7 .a2),
  (0x6000fd5c#32, 2, .LW .a2 ⟨.sp, (.int64 132)⟩), (0x6000fd5e#32, 2, .ADD .a2 .a2 .a3),
  (0x6000fd60#32, 4, .SLTU .a3 .a2 .a3), (0x6000fd64#32, 2, .ADD .s7 .s7 .a3),
  (0x6000fd66#32, 2, .LW .s9 ⟨.sp, (.int64 44)⟩), (0x6000fd68#32, 2, .ADD .s9 .s9 .s10),
  (0x6000fd6a#32, 4, .SLTU .a3 .s9 .s10), (0x6000fd6e#32, 2, .ADD .t0 .t0 .a3),
  (0x6000fd70#32, 2, .LW .a3 ⟨.sp, (.int64 96)⟩), (0x6000fd72#32, 2, .ADD .a3 .a3 .s1),
  (0x6000fd74#32, 4, .SLTU .s1 .a3 .s1), (0x6000fd78#32, 2, .ADD .s4 .s4 .s1),
  (0x6000fd7a#32, 2, .LW .s1 ⟨.sp, (.int64 56)⟩), (0x6000fd7c#32, 2, .ADD .s1 .s1 .a4),
  (0x6000fd7e#32, 4, .SLTU .a4 .s1 .a4), (0x6000fd82#32, 2, .ADD .t3 .t3 .a4),
  (0x6000fd84#32, 2, .LW .a4 ⟨.sp, (.int64 88)⟩), (0x6000fd86#32, 2, .ADD .ra .ra .a4),
  (0x6000fd88#32, 2, .LW .s10 ⟨.sp, (.int64 100)⟩), (0x6000fd8a#32, 2, .ADD .s10 .s10 .t1),
  (0x6000fd8c#32, 4, .SLTU .a4 .s10 .t1), (0x6000fd90#32, 4, .LW .t1 ⟨.sp, (.int64 284)⟩),
  (0x6000fd94#32, 2, .ADD .t1 .t1 .a4), (0x6000fd96#32, 2, .LW .s6 ⟨.sp, (.int64 68)⟩),
  (0x6000fd98#32, 2, .ADD .s6 .s6 .a5), (0x6000fd9a#32, 4, .SLTU .a5 .s6 .a5),
  (0x6000fd9e#32, 4, .ADD .t5 .a6 .a5), (0x6000fda2#32, 2, .ADD .s3 .s3 .t6),
  (0x6000fda4#32, 2, .LW .t6 ⟨.sp, (.int64 52)⟩), (0x6000fda6#32, 2, .ADD .t6 .t6 .t4),
  (0x6000fda8#32, 4, .SLTU .a5 .t6 .t4), (0x6000fdac#32, 4, .LW .t4 ⟨.sp, (.int64 288)⟩),
  (0x6000fdb0#32, 2, .ADD .t4 .t4 .a5), (0x6000fdb2#32, 2, .LW .a5 ⟨.sp, (.int64 76)⟩),
  (0x6000fdb4#32, 2, .ADD .a5 .a5 .s0), (0x6000fdb6#32, 4, .SLTU .s0 .a5 .s0),
  (0x6000fdba#32, 2, .ADD .s5 .s5 .s0), (0x6000fdbc#32, 2, .LW .a4 ⟨.sp, (.int64 252)⟩),
  (0x6000fdbe#32, 2, .ADD .a4 .a4 .t2), (0x6000fdc0#32, 4, .SW .a4 ⟨.sp, (.int64 288)⟩),
  (0x6000fdc4#32, 4, .LW .s0 ⟨.sp, (.int64 256)⟩), (0x6000fdc8#32, 2, .ADD .s0 .s0 .a0),
  (0x6000fdca#32, 4, .SLTU .a0 .s0 .a0), (0x6000fdce#32, 4, .LW .t2 ⟨.sp, (.int64 328)⟩),
  (0x6000fdd2#32, 2, .ADD .t2 .t2 .a0), (0x6000fdd4#32, 2, .LW .s2 ⟨.sp, (.int64 200)⟩),
  (0x6000fdd6#32, 2, .ADD .s2 .s2 .a7), (0x6000fdd8#32, 2, .LW .a6 ⟨.sp, (.int64 212)⟩),
  (0x6000fdda#32, 2, .ADD .a6 .a6 .a1), (0x6000fddc#32, 4, .SLTU .a1 .a6 .a1),
  (0x6000fde0#32, 2, .LW .s8 ⟨.sp, (.int64 248)⟩), (0x6000fde2#32, 2, .ADD .s8 .s8 .a1),
  (0x6000fde4#32, 2, .LW .a0 ⟨.sp, (.int64 224)⟩), (0x6000fde6#32, 2, .ADD .s7 .s7 .a0),
  (0x6000fde8#32, 2, .LW .a1 ⟨.sp, (.int64 228)⟩), (0x6000fdea#32, 2, .ADD .a1 .a1 .a2),
  (0x6000fdec#32, 4, .SLTU .a2 .a1 .a2), (0x6000fdf0#32, 4, .LW .s11 ⟨.sp, (.int64 348)⟩),
  (0x6000fdf4#32, 2, .ADD .s11 .s11 .a2), (0x6000fdf6#32, 2, .LW .a0 ⟨.sp, (.int64 156)⟩),
  (0x6000fdf8#32, 2, .ADD .a0 .a0 .t0), (0x6000fdfa#32, 4, .SW .a0 ⟨.sp, (.int64 448)⟩),
  (0x6000fdfe#32, 2, .LW .a2 ⟨.sp, (.int64 160)⟩), (0x6000fe00#32, 2, .ADD .a2 .a2 .s9),
  (0x6000fe02#32, 4, .SLTU .a4 .a2 .s9), (0x6000fe06#32, 4, .LW .s9 ⟨.sp, (.int64 360)⟩),
  (0x6000fe0a#32, 2, .ADD .s9 .s9 .a4), (0x6000fe0c#32, 2, .LW .a0 ⟨.sp, (.int64 172)⟩),
  (0x6000fe0e#32, 2, .ADD .s4 .s4 .a0), (0x6000fe10#32, 2, .LW .a4 ⟨.sp, (.int64 176)⟩),
  (0x6000fe12#32, 2, .ADD .a4 .a4 .a3), (0x6000fe14#32, 4, .SLTU .a3 .a4 .a3),
  (0x6000fe18#32, 4, .LW .a7 ⟨.sp, (.int64 364)⟩), (0x6000fe1c#32, 2, .ADD .a7 .a7 .a3),
  (0x6000fe1e#32, 2, .LW .a0 ⟨.sp, (.int64 92)⟩), (0x6000fe20#32, 2, .ADD .t3 .t3 .a0),
  (0x6000fe22#32, 2, .LW .a3 ⟨.sp, (.int64 104)⟩), (0x6000fe24#32, 2, .ADD .a3 .a3 .s1),
  (0x6000fe26#32, 4, .SLTU .s1 .a3 .s1), (0x6000fe2a#32, 4, .LW .t0 ⟨.sp, (.int64 368)⟩),
  (0x6000fe2e#32, 2, .ADD .t0 .t0 .s1), (0x6000fe30#32, 2, .ADD .t1 .t1 .ra),
  (0x6000fe32#32, 4, .SW .t1 ⟨.sp, (.int64 388)⟩), (0x6000fe36#32, 4, .LW .ra ⟨.sp, (.int64 380)⟩),
  (0x6000fe3a#32, 2, .ADD .ra .ra .s10), (0x6000fe3c#32, 4, .SLTU .s1 .ra .s10)
] -- 90 insns

private noncomputable def tr_mul_p2_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6000fe40#32, 4, .LW .s10 ⟨.sp, (.int64 268)⟩), (0x6000fe44#32, 2, .ADD .s10 .s10 .s1),
  (0x6000fe46#32, 2, .LW .a0 ⟨.sp, (.int64 112)⟩), (0x6000fe48#32, 2, .ADD .a0 .a0 .t5),
  (0x6000fe4a#32, 4, .SW .a0 ⟨.sp, (.int64 380)⟩), (0x6000fe4e#32, 2, .LW .s1 ⟨.sp, (.int64 116)⟩),
  (0x6000fe50#32, 2, .ADD .s1 .s1 .s6), (0x6000fe52#32, 4, .SLTU .a0 .s1 .s6),
  (0x6000fe56#32, 4, .LW .s6 ⟨.sp, (.int64 392)⟩), (0x6000fe5a#32, 2, .ADD .s6 .s6 .a0),
  (0x6000fe5c#32, 2, .ADD .t4 .t4 .s3), (0x6000fe5e#32, 4, .SW .t4 ⟨.sp, (.int64 392)⟩),
  (0x6000fe62#32, 4, .LW .s3 ⟨.sp, (.int64 400)⟩), (0x6000fe66#32, 2, .ADD .s3 .s3 .t6),
  (0x6000fe68#32, 4, .SLTU .a0 .s3 .t6), (0x6000fe6c#32, 4, .LW .t6 ⟨.sp, (.int64 272)⟩),
  (0x6000fe70#32, 2, .ADD .t6 .t6 .a0), (0x6000fe72#32, 2, .LW .a0 ⟨.sp, (.int64 124)⟩),
  (0x6000fe74#32, 2, .ADD .s5 .s5 .a0), (0x6000fe76#32, 2, .LW .a0 ⟨.sp, (.int64 128)⟩),
  (0x6000fe78#32, 2, .ADD .a0 .a0 .a5), (0x6000fe7a#32, 4, .SLTU .a5 .a0 .a5),
  (0x6000fe7e#32, 4, .LW .t1 ⟨.sp, (.int64 412)⟩), (0x6000fe82#32, 2, .ADD .t1 .t1 .a5),
  (0x6000fe84#32, 4, .LW .a5 ⟨.sp, (.int64 288)⟩), (0x6000fe88#32, 2, .ADD .a5 .a5 .t2),
  (0x6000fe8a#32, 4, .SW .a5 ⟨.sp, (.int64 412)⟩), (0x6000fe8e#32, 4, .LW .a5 ⟨.sp, (.int64 492)⟩),
  (0x6000fe92#32, 2, .ADD .a5 .a5 .s0), (0x6000fe94#32, 4, .SLTU .s0 .a5 .s0),
  (0x6000fe98#32, 4, .LW .t2 ⟨.sp, (.int64 276)⟩), (0x6000fe9c#32, 2, .ADD .t2 .t2 .s0),
  (0x6000fe9e#32, 2, .ADD .s2 .s2 .s8), (0x6000fea0#32, 4, .SW .s2 ⟨.sp, (.int64 492)⟩),
  (0x6000fea4#32, 4, .LW .s8 ⟨.sp, (.int64 280)⟩), (0x6000fea8#32, 2, .ADD .s8 .s8 .a6),
  (0x6000feaa#32, 4, .SLTU .s0 .s8 .a6), (0x6000feae#32, 4, .LW .s2 ⟨.sp, (.int64 508)⟩),
  (0x6000feb2#32, 2, .ADD .s2 .s2 .s0), (0x6000feb4#32, 2, .ADD .s7 .s7 .s11),
  (0x6000feb6#32, 4, .LW .s0 ⟨.sp, (.int64 512)⟩), (0x6000feba#32, 2, .ADD .s0 .s0 .a1),
  (0x6000febc#32, 4, .SLTU .a1 .s0 .a1), (0x6000fec0#32, 4, .LW .s11 ⟨.sp, (.int64 432)⟩),
  (0x6000fec4#32, 2, .ADD .s11 .s11 .a1), (0x6000fec6#32, 4, .LW .a1 ⟨.sp, (.int64 448)⟩),
  (0x6000feca#32, 2, .ADD .s9 .s9 .a1), (0x6000fecc#32, 4, .LW .a1 ⟨.sp, (.int64 520)⟩),
  (0x6000fed0#32, 2, .ADD .a1 .a1 .a2), (0x6000fed2#32, 4, .SLTU .a2 .a1 .a2),
  (0x6000fed6#32, 4, .LW .t4 ⟨.sp, (.int64 260)⟩), (0x6000feda#32, 2, .ADD .t4 .t4 .a2),
  (0x6000fedc#32, 2, .ADD .a7 .a7 .s4), (0x6000fede#32, 4, .SW .a7 ⟨.sp, (.int64 520)⟩),
  (0x6000fee2#32, 4, .LW .s4 ⟨.sp, (.int64 524)⟩), (0x6000fee6#32, 2, .ADD .s4 .s4 .a4),
  (0x6000fee8#32, 4, .SLTU .a4 .s4 .a4), (0x6000feec#32, 4, .LW .t5 ⟨.sp, (.int64 320)⟩),
  (0x6000fef0#32, 2, .ADD .t5 .t5 .a4), (0x6000fef2#32, 2, .ADD .t0 .t0 .t3),
  (0x6000fef4#32, 4, .SW .t0 ⟨.sp, (.int64 524)⟩), (0x6000fef8#32, 4, .LW .t3 ⟨.sp, (.int64 528)⟩),
  (0x6000fefc#32, 2, .ADD .t3 .t3 .a3), (0x6000fefe#32, 4, .SLTU .a3 .t3 .a3),
  (0x6000ff02#32, 2, .LW .a7 ⟨.sp, (.int64 236)⟩), (0x6000ff04#32, 2, .ADD .a7 .a7 .a3),
  (0x6000ff06#32, 4, .LW .a2 ⟨.sp, (.int64 388)⟩), (0x6000ff0a#32, 2, .ADD .s10 .s10 .a2),
  (0x6000ff0c#32, 4, .LW .a2 ⟨.sp, (.int64 332)⟩), (0x6000ff10#32, 2, .ADD .a2 .a2 .ra),
  (0x6000ff12#32, 4, .SLTU .a3 .a2 .ra), (0x6000ff16#32, 4, .LW .ra ⟨.sp, (.int64 296)⟩),
  (0x6000ff1a#32, 2, .ADD .ra .ra .a3), (0x6000ff1c#32, 4, .LW .a3 ⟨.sp, (.int64 380)⟩),
  (0x6000ff20#32, 2, .ADD .a3 .a3 .s6), (0x6000ff22#32, 4, .SW .a3 ⟨.sp, (.int64 528)⟩),
  (0x6000ff26#32, 4, .LW .a3 ⟨.sp, (.int64 540)⟩), (0x6000ff2a#32, 2, .ADD .a3 .a3 .s1),
  (0x6000ff2c#32, 4, .SLTU .s1 .a3 .s1), (0x6000ff30#32, 2, .LW .s6 ⟨.sp, (.int64 140)⟩),
  (0x6000ff32#32, 2, .ADD .s6 .s6 .s1), (0x6000ff34#32, 4, .LW .a4 ⟨.sp, (.int64 392)⟩),
  (0x6000ff38#32, 2, .ADD .t6 .t6 .a4), (0x6000ff3a#32, 4, .LW .s1 ⟨.sp, (.int64 344)⟩),
  (0x6000ff3e#32, 2, .ADD .s1 .s1 .s3), (0x6000ff40#32, 4, .SLTU .a4 .s1 .s3),
  (0x6000ff44#32, 4, .LW .s3 ⟨.sp, (.int64 308)⟩), (0x6000ff48#32, 2, .ADD .s3 .s3 .a4),
  (0x6000ff4a#32, 2, .ADD .t1 .t1 .s5), (0x6000ff4c#32, 4, .SW .t1 ⟨.sp, (.int64 512)⟩)
] -- 90 insns

private noncomputable def tr_mul_p2_4 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ff50#32, 4, .LW .a4 ⟨.sp, (.int64 564)⟩), (0x6000ff54#32, 2, .ADD .a4 .a4 .a0),
  (0x6000ff56#32, 4, .SLTU .a0 .a4 .a0), (0x6000ff5a#32, 2, .LW .s5 ⟨.sp, (.int64 148)⟩),
  (0x6000ff5c#32, 2, .ADD .s5 .s5 .a0), (0x6000ff5e#32, 4, .LW .a0 ⟨.sp, (.int64 412)⟩),
  (0x6000ff62#32, 2, .ADD .t2 .t2 .a0), (0x6000ff64#32, 4, .LW .a6 ⟨.sp, (.int64 352)⟩),
  (0x6000ff68#32, 2, .ADD .a6 .a6 .a5), (0x6000ff6a#32, 4, .SLTU .a5 .a6 .a5),
  (0x6000ff6e#32, 4, .LW .t0 ⟨.sp, (.int64 316)⟩), (0x6000ff72#32, 2, .ADD .t0 .t0 .a5),
  (0x6000ff74#32, 4, .LW .a0 ⟨.sp, (.int64 492)⟩), (0x6000ff78#32, 2, .ADD .a0 .a0 .s2),
  (0x6000ff7a#32, 4, .SW .a0 ⟨.sp, (.int64 564)⟩), (0x6000ff7e#32, 4, .LW .s2 ⟨.sp, (.int64 624)⟩),
  (0x6000ff82#32, 2, .ADD .s2 .s2 .s8), (0x6000ff84#32, 4, .SLTU .a5 .s2 .s8),
  (0x6000ff88#32, 4, .LW .s8 ⟨.sp, (.int64 324)⟩), (0x6000ff8c#32, 2, .ADD .s8 .s8 .a5),
  (0x6000ff8e#32, 2, .ADD .s7 .s7 .s11), (0x6000ff90#32, 4, .LW .a5 ⟨.sp, (.int64 584)⟩),
  (0x6000ff94#32, 2, .ADD .a5 .a5 .s0), (0x6000ff96#32, 4, .SLTU .s0 .a5 .s0),
  (0x6000ff9a#32, 4, .LW .s11 ⟨.sp, (.int64 340)⟩), (0x6000ff9e#32, 2, .ADD .s11 .s11 .s0),
  (0x6000ffa0#32, 2, .ADD .t4 .t4 .s9), (0x6000ffa2#32, 4, .SW .t4 ⟨.sp, (.int64 624)⟩),
  (0x6000ffa6#32, 4, .LW .s0 ⟨.sp, (.int64 304)⟩), (0x6000ffaa#32, 2, .ADD .s0 .s0 .a1),
  (0x6000ffac#32, 4, .SLTU .a1 .s0 .a1), (0x6000ffb0#32, 4, .LW .s9 ⟨.sp, (.int64 468)⟩),
  (0x6000ffb4#32, 2, .ADD .s9 .s9 .a1), (0x6000ffb6#32, 4, .LW .a0 ⟨.sp, (.int64 520)⟩),
  (0x6000ffba#32, 2, .ADD .a0 .a0 .t5), (0x6000ffbc#32, 4, .SW .a0 ⟨.sp, (.int64 584)⟩),
  (0x6000ffc0#32, 4, .LW .a1 ⟨.sp, (.int64 476)⟩), (0x6000ffc4#32, 2, .ADD .a1 .a1 .s4),
  (0x6000ffc6#32, 4, .SLTU .a0 .a1 .s4), (0x6000ffca#32, 4, .LW .s4 ⟨.sp, (.int64 416)⟩),
  (0x6000ffce#32, 2, .ADD .s4 .s4 .a0), (0x6000ffd0#32, 4, .LW .a0 ⟨.sp, (.int64 524)⟩),
  (0x6000ffd4#32, 2, .ADD .a0 .a0 .a7), (0x6000ffd6#32, 4, .SW .a0 ⟨.sp, (.int64 540)⟩),
  (0x6000ffda#32, 4, .LW .a7 ⟨.sp, (.int64 264)⟩), (0x6000ffde#32, 2, .ADD .a7 .a7 .t3),
  (0x6000ffe0#32, 4, .SLTU .a0 .a7 .t3), (0x6000ffe4#32, 4, .LW .t3 ⟨.sp, (.int64 556)⟩),
  (0x6000ffe8#32, 2, .ADD .t3 .t3 .a0), (0x6000ffea#32, 2, .ADD .s10 .s10 .ra),
  (0x6000ffec#32, 4, .LW .a0 ⟨.sp, (.int64 428)⟩), (0x6000fff0#32, 2, .ADD .a0 .a0 .a2),
  (0x6000fff2#32, 4, .SLTU .a2 .a0 .a2), (0x6000fff6#32, 4, .LW .ra ⟨.sp, (.int64 336)⟩),
  (0x6000fffa#32, 2, .ADD .ra .ra .a2), (0x6000fffc#32, 4, .LW .a2 ⟨.sp, (.int64 528)⟩),
  (0x60010000#32, 2, .ADD .s6 .s6 .a2), (0x60010002#32, 2, .LW .a2 ⟨.sp, (.int64 208)⟩),
  (0x60010004#32, 2, .ADD .a2 .a2 .a3), (0x60010006#32, 4, .SLTU .a3 .a2 .a3),
  (0x6001000a#32, 4, .LW .t1 ⟨.sp, (.int64 600)⟩), (0x6001000e#32, 2, .ADD .t1 .t1 .a3),
  (0x60010010#32, 2, .ADD .t6 .t6 .s3), (0x60010012#32, 4, .SW .t6 ⟨.sp, (.int64 600)⟩),
  (0x60010016#32, 4, .LW .s3 ⟨.sp, (.int64 444)⟩), (0x6001001a#32, 2, .ADD .s3 .s3 .s1),
  (0x6001001c#32, 4, .SLTU .s1 .s3 .s1), (0x60010020#32, 4, .LW .a3 ⟨.sp, (.int64 356)⟩),
  (0x60010024#32, 2, .ADD .s1 .s1 .a3), (0x60010026#32, 4, .LW .a3 ⟨.sp, (.int64 512)⟩),
  (0x6001002a#32, 2, .ADD .a3 .a3 .s5), (0x6001002c#32, 4, .SW .a3 ⟨.sp, (.int64 556)⟩),
  (0x60010030#32, 2, .LW .s5 ⟨.sp, (.int64 216)⟩), (0x60010032#32, 2, .ADD .s5 .s5 .a4),
  (0x60010034#32, 4, .SLTU .a4 .s5 .a4), (0x60010038#32, 4, .LW .t4 ⟨.sp, (.int64 632)⟩),
  (0x6001003c#32, 2, .ADD .t4 .t4 .a4), (0x6001003e#32, 2, .ADD .t0 .t0 .t2),
  (0x60010040#32, 4, .LW .t2 ⟨.sp, (.int64 464)⟩), (0x60010044#32, 2, .ADD .t2 .t2 .a6),
  (0x60010046#32, 4, .SLTU .a3 .t2 .a6), (0x6001004a#32, 4, .LW .t6 ⟨.sp, (.int64 384)⟩),
  (0x6001004e#32, 2, .ADD .t6 .t6 .a3), (0x60010050#32, 4, .LW .a3 ⟨.sp, (.int64 564)⟩),
  (0x60010054#32, 2, .ADD .s8 .s8 .a3), (0x60010056#32, 4, .LW .a3 ⟨.sp, (.int64 488)⟩),
  (0x6001005a#32, 2, .ADD .a3 .a3 .s2), (0x6001005c#32, 4, .SLTU .a4 .a3 .s2),
  (0x60010060#32, 4, .LW .s2 ⟨.sp, (.int64 396)⟩), (0x60010064#32, 2, .ADD .s2 .s2 .a4)
] -- 90 insns

private noncomputable def tr_mul_p2_5 : List (BitVec 32 × Nat × Operation) := [
  (0x60010066#32, 2, .ADD .s7 .s7 .s11), (0x60010068#32, 4, .SW .s7 ⟨.sp, (.int64 632)⟩),
  (0x6001006c#32, 4, .LW .a4 ⟨.sp, (.int64 500)⟩), (0x60010070#32, 2, .ADD .a4 .a4 .a5),
  (0x60010072#32, 4, .SLTU .a5 .a4 .a5), (0x60010076#32, 4, .LW .s11 ⟨.sp, (.int64 404)⟩),
  (0x6001007a#32, 2, .ADD .s11 .s11 .a5), (0x6001007c#32, 4, .LW .a5 ⟨.sp, (.int64 624)⟩),
  (0x60010080#32, 2, .ADD .s9 .s9 .a5), (0x60010082#32, 4, .LW .a5 ⟨.sp, (.int64 604)⟩),
  (0x60010086#32, 2, .ADD .a5 .a5 .s0), (0x60010088#32, 4, .SLTU .s0 .a5 .s0),
  (0x6001008c#32, 4, .LW .t5 ⟨.sp, (.int64 420)⟩), (0x60010090#32, 2, .ADD .t5 .t5 .s0),
  (0x60010092#32, 4, .LW .s0 ⟨.sp, (.int64 584)⟩), (0x60010096#32, 2, .ADD .s0 .s0 .s4),
  (0x60010098#32, 4, .SW .s0 ⟨.sp, (.int64 624)⟩), (0x6001009c#32, 4, .LW .s4 ⟨.sp, (.int64 568)⟩),
  (0x600100a0#32, 2, .ADD .s4 .s4 .a1), (0x600100a2#32, 4, .SLTU .a1 .s4 .a1),
  (0x600100a6#32, 4, .LW .s7 ⟨.sp, (.int64 424)⟩), (0x600100aa#32, 2, .ADD .s7 .s7 .a1),
  (0x600100ac#32, 4, .LW .a1 ⟨.sp, (.int64 540)⟩), (0x600100b0#32, 2, .ADD .a1 .a1 .t3),
  (0x600100b2#32, 4, .SW .a1 ⟨.sp, (.int64 604)⟩), (0x600100b6#32, 4, .LW .a1 ⟨.sp, (.int64 636)⟩),
  (0x600100ba#32, 2, .ADD .a1 .a1 .a7), (0x600100bc#32, 4, .SLTU .s0 .a1 .a7),
  (0x600100c0#32, 4, .LW .t3 ⟨.sp, (.int64 612)⟩), (0x600100c4#32, 2, .ADD .t3 .t3 .s0),
  (0x600100c6#32, 2, .ADD .s10 .s10 .ra), (0x600100c8#32, 4, .SW .s10 ⟨.sp, (.int64 636)⟩),
  (0x600100cc#32, 4, .LW .s0 ⟨.sp, (.int64 496)⟩), (0x600100d0#32, 2, .ADD .s0 .s0 .a0),
  (0x600100d2#32, 4, .SLTU .a0 .s0 .a0), (0x600100d6#32, 4, .LW .ra ⟨.sp, (.int64 312)⟩),
  (0x600100da#32, 2, .ADD .ra .ra .a0), (0x600100dc#32, 2, .ADD .t1 .t1 .s6),
  (0x600100de#32, 4, .LW .a6 ⟨.sp, (.int64 656)⟩), (0x600100e2#32, 2, .ADD .a6 .a6 .a2),
  (0x600100e4#32, 4, .SLTU .a2 .a6 .a2), (0x600100e8#32, 4, .LW .s6 ⟨.sp, (.int64 640)⟩),
  (0x600100ec#32, 2, .ADD .s6 .s6 .a2), (0x600100ee#32, 4, .LW .a0 ⟨.sp, (.int64 600)⟩),
  (0x600100f2#32, 2, .ADD .a0 .a0 .s1), (0x600100f4#32, 4, .SW .a0 ⟨.sp, (.int64 612)⟩),
  (0x600100f8#32, 4, .LW .s1 ⟨.sp, (.int64 516)⟩), (0x600100fc#32, 2, .ADD .s1 .s1 .s3),
  (0x600100fe#32, 4, .SLTU .a2 .s1 .s3), (0x60010102#32, 4, .LW .s3 ⟨.sp, (.int64 376)⟩),
  (0x60010106#32, 2, .ADD .s3 .s3 .a2), (0x60010108#32, 4, .LW .a0 ⟨.sp, (.int64 556)⟩),
  (0x6001010c#32, 2, .ADD .t4 .t4 .a0), (0x6001010e#32, 4, .LW .a2 ⟨.sp, (.int64 676)⟩),
  (0x60010112#32, 2, .ADD .a2 .a2 .s5), (0x60010114#32, 4, .SLTU .a0 .a2 .s5),
  (0x60010118#32, 4, .LW .s5 ⟨.sp, (.int64 660)⟩), (0x6001011c#32, 2, .ADD .s5 .s5 .a0),
  (0x6001011e#32, 2, .ADD .t6 .t6 .t0), (0x60010120#32, 4, .LW .a7 ⟨.sp, (.int64 536)⟩),
  (0x60010124#32, 2, .ADD .a7 .a7 .t2), (0x60010126#32, 4, .SLTU .a0 .a7 .t2),
  (0x6001012a#32, 4, .LW .t2 ⟨.sp, (.int64 408)⟩), (0x6001012e#32, 2, .ADD .t2 .t2 .a0),
  (0x60010130#32, 2, .ADD .s2 .s2 .s8), (0x60010132#32, 4, .LW .t0 ⟨.sp, (.int64 544)⟩),
  (0x60010136#32, 2, .ADD .t0 .t0 .a3), (0x60010138#32, 4, .SLTU .a3 .t0 .a3),
  (0x6001013c#32, 4, .LW .s8 ⟨.sp, (.int64 504)⟩), (0x60010140#32, 2, .ADD .s8 .s8 .a3),
  (0x60010142#32, 4, .LW .a0 ⟨.sp, (.int64 632)⟩), (0x60010146#32, 2, .ADD .a0 .a0 .s11),
  (0x60010148#32, 4, .SW .a0 ⟨.sp, (.int64 676)⟩), (0x6001014c#32, 4, .LW .a3 ⟨.sp, (.int64 548)⟩),
  (0x60010150#32, 2, .ADD .a3 .a3 .a4), (0x60010152#32, 4, .SLTU .a4 .a3 .a4),
  (0x60010156#32, 4, .LW .s11 ⟨.sp, (.int64 472)⟩), (0x6001015a#32, 2, .ADD .s11 .s11 .a4),
  (0x6001015c#32, 2, .ADD .t5 .t5 .s9), (0x6001015e#32, 4, .SW .t5 ⟨.sp, (.int64 660)⟩),
  (0x60010162#32, 4, .LW .a4 ⟨.sp, (.int64 572)⟩), (0x60010166#32, 2, .ADD .a4 .a4 .a5),
  (0x60010168#32, 4, .SLTU .a5 .a4 .a5), (0x6001016c#32, 4, .LW .s9 ⟨.sp, (.int64 440)⟩),
  (0x60010170#32, 2, .ADD .s9 .s9 .a5), (0x60010172#32, 4, .LW .a0 ⟨.sp, (.int64 624)⟩),
  (0x60010176#32, 2, .ADD .a0 .a0 .s7), (0x60010178#32, 4, .SW .a0 ⟨.sp, (.int64 656)⟩),
  (0x6001017c#32, 4, .LW .a5 ⟨.sp, (.int64 576)⟩), (0x60010180#32, 2, .ADD .a5 .a5 .s4)
] -- 90 insns

private noncomputable def tr_mul_p2_6 : List (BitVec 32 × Nat × Operation) := [
  (0x60010182#32, 4, .SLTU .a0 .a5 .s4), (0x60010186#32, 4, .LW .s4 ⟨.sp, (.int64 452)⟩),
  (0x6001018a#32, 2, .ADD .s4 .s4 .a0), (0x6001018c#32, 4, .LW .a0 ⟨.sp, (.int64 604)⟩),
  (0x60010190#32, 2, .ADD .a0 .a0 .t3), (0x60010192#32, 4, .SW .a0 ⟨.sp, (.int64 640)⟩),
  (0x60010196#32, 4, .LW .a0 ⟨.sp, (.int64 664)⟩), (0x6001019a#32, 2, .ADD .a0 .a0 .a1),
  (0x6001019c#32, 4, .SLTU .a1 .a0 .a1), (0x600101a0#32, 4, .LW .s10 ⟨.sp, (.int64 456)⟩),
  (0x600101a4#32, 2, .ADD .s10 .s10 .a1), (0x600101a6#32, 4, .LW .a1 ⟨.sp, (.int64 636)⟩),
  (0x600101aa#32, 2, .ADD .a1 .a1 .ra), (0x600101ac#32, 4, .SW .a1 ⟨.sp, (.int64 664)⟩),
  (0x600101b0#32, 4, .LW .ra ⟨.sp, (.int64 460)⟩), (0x600101b4#32, 2, .ADD .ra .ra .s0),
  (0x600101b6#32, 4, .SLTU .s0 .ra .s0), (0x600101ba#32, 4, .LW .a1 ⟨.sp, (.int64 292)⟩),
  (0x600101be#32, 2, .ADD .a1 .a1 .s0), (0x600101c0#32, 4, .SW .a1 ⟨.sp, (.int64 636)⟩),
  (0x600101c4#32, 4, .ADD .s7 .t1 .s6), (0x600101c8#32, 4, .LW .s6 ⟨.sp, (.int64 684)⟩),
  (0x600101cc#32, 2, .ADD .s6 .s6 .a6), (0x600101ce#32, 4, .SLTU .a1 .s6 .a6),
  (0x600101d2#32, 4, .LW .t3 ⟨.sp, (.int64 672)⟩), (0x600101d6#32, 2, .ADD .t3 .t3 .a1),
  (0x600101d8#32, 4, .LW .a1 ⟨.sp, (.int64 612)⟩), (0x600101dc#32, 2, .ADD .a1 .a1 .s3),
  (0x600101de#32, 4, .SW .a1 ⟨.sp, (.int64 684)⟩), (0x600101e2#32, 4, .LW .a6 ⟨.sp, (.int64 532)⟩),
  (0x600101e6#32, 2, .ADD .a6 .a6 .s1), (0x600101e8#32, 4, .SLTU .s1 .a6 .s1),
  (0x600101ec#32, 4, .LW .t5 ⟨.sp, (.int64 300)⟩), (0x600101f0#32, 2, .ADD .t5 .t5 .s1),
  (0x600101f2#32, 2, .ADD .t4 .t4 .s5), (0x600101f4#32, 4, .SW .t4 ⟨.sp, (.int64 672)⟩),
  (0x600101f8#32, 4, .LW .s5 ⟨.sp, (.int64 696)⟩), (0x600101fc#32, 2, .ADD .s5 .s5 .a2),
  (0x600101fe#32, 4, .SLTU .a2 .s5 .a2), (0x60010202#32, 4, .LW .t4 ⟨.sp, (.int64 688)⟩),
  (0x60010206#32, 2, .ADD .t4 .t4 .a2), (0x60010208#32, 2, .ADD .t2 .t2 .t6),
  (0x6001020a#32, 4, .SW .t2 ⟨.sp, (.int64 696)⟩), (0x6001020e#32, 4, .LW .t6 ⟨.sp, (.int64 552)⟩),
  (0x60010212#32, 2, .ADD .t6 .t6 .a7), (0x60010214#32, 4, .SLTU .s0 .t6 .a7),
  (0x60010218#32, 4, .LW .s3 ⟨.sp, (.int64 372)⟩), (0x6001021c#32, 2, .ADD .s3 .s3 .s0),
  (0x6001021e#32, 2, .ADD .s2 .s2 .s8), (0x60010220#32, 4, .SW .s2 ⟨.sp, (.int64 688)⟩),
  (0x60010224#32, 4, .LW .s0 ⟨.sp, (.int64 620)⟩), (0x60010228#32, 2, .ADD .s0 .s0 .t0),
  (0x6001022a#32, 4, .SLTU .s1 .s0 .t0), (0x6001022e#32, 4, .LW .t2 ⟨.sp, (.int64 652)⟩),
  (0x60010232#32, 2, .ADD .t2 .t2 .s1), (0x60010234#32, 4, .LW .a1 ⟨.sp, (.int64 676)⟩),
  (0x60010238#32, 2, .ADD .s11 .s11 .a1), (0x6001023a#32, 4, .LW .s1 ⟨.sp, (.int64 608)⟩),
  (0x6001023e#32, 2, .ADD .s1 .s1 .a3), (0x60010240#32, 4, .SLTU .a3 .s1 .a3),
  (0x60010244#32, 4, .LW .s8 ⟨.sp, (.int64 648)⟩), (0x60010248#32, 2, .ADD .s8 .s8 .a3),
  (0x6001024a#32, 4, .LW .a1 ⟨.sp, (.int64 660)⟩), (0x6001024e#32, 2, .ADD .s9 .s9 .a1),
  (0x60010250#32, 4, .LW .a3 ⟨.sp, (.int64 588)⟩), (0x60010254#32, 2, .ADD .a3 .a3 .a4),
  (0x60010256#32, 4, .SLTU .a4 .a3 .a4), (0x6001025a#32, 4, .LW .s2 ⟨.sp, (.int64 628)⟩),
  (0x6001025e#32, 2, .ADD .s2 .s2 .a4), (0x60010260#32, 4, .LW .a1 ⟨.sp, (.int64 656)⟩),
  (0x60010264#32, 2, .ADD .s4 .s4 .a1), (0x60010266#32, 4, .LW .a2 ⟨.sp, (.int64 592)⟩),
  (0x6001026a#32, 2, .ADD .a2 .a2 .a5), (0x6001026c#32, 4, .SLTU .a5 .a2 .a5),
  (0x60010270#32, 4, .LW .t0 ⟨.sp, (.int64 616)⟩), (0x60010274#32, 2, .ADD .t0 .t0 .a5),
  (0x60010276#32, 4, .LW .t1 ⟨.sp, (.int64 640)⟩), (0x6001027a#32, 2, .ADD .t1 .t1 .s10),
  (0x6001027c#32, 4, .LW .a1 ⟨.sp, (.int64 596)⟩), (0x60010280#32, 2, .ADD .a1 .a1 .a0),
  (0x60010282#32, 4, .SLTU .a0 .a1 .a0), (0x60010286#32, 4, .LW .s10 ⟨.sp, (.int64 580)⟩),
  (0x6001028a#32, 2, .ADD .s10 .s10 .a0), (0x6001028c#32, 4, .LW .a7 ⟨.sp, (.int64 664)⟩),
  (0x60010290#32, 4, .LW .a0 ⟨.sp, (.int64 636)⟩), (0x60010294#32, 2, .ADD .a7 .a7 .a0),
  (0x60010296#32, 2, .ADD .t3 .t3 .s7), (0x60010298#32, 4, .LW .s7 ⟨.sp, (.int64 700)⟩),
  (0x6001029c#32, 2, .ADD .s7 .s7 .s6), (0x6001029e#32, 4, .SLTU .a5 .s7 .s6)
] -- 90 insns

private noncomputable def tr_mul_p2_7 : List (BitVec 32 × Nat × Operation) := [
  (0x600102a2#32, 4, .LW .s6 ⟨.sp, (.int64 436)⟩), (0x600102a6#32, 2, .ADD .s6 .s6 .a5),
  (0x600102a8#32, 4, .LW .a0 ⟨.sp, (.int64 684)⟩), (0x600102ac#32, 2, .ADD .t5 .t5 .a0),
  (0x600102ae#32, 4, .LW .a0 ⟨.sp, (.int64 672)⟩), (0x600102b2#32, 2, .ADD .t4 .t4 .a0),
  (0x600102b4#32, 4, .LW .a5 ⟨.sp, (.int64 708)⟩), (0x600102b8#32, 2, .ADD .a5 .a5 .s5),
  (0x600102ba#32, 4, .SLTU .a4 .a5 .s5), (0x600102be#32, 4, .LW .a0 ⟨.sp, (.int64 704)⟩),
  (0x600102c2#32, 2, .ADD .a4 .a4 .a0), (0x600102c4#32, 4, .LW .a0 ⟨.sp, (.int64 696)⟩),
  (0x600102c8#32, 2, .ADD .s3 .s3 .a0), (0x600102ca#32, 4, .LW .a0 ⟨.sp, (.int64 688)⟩),
  (0x600102ce#32, 2, .ADD .t2 .t2 .a0), (0x600102d0#32, 2, .ADD .s8 .s8 .s11),
  (0x600102d2#32, 2, .ADD .s9 .s9 .s2), (0x600102d4#32, 2, .ADD .t0 .t0 .s4),
  (0x600102d6#32, 2, .ADD .s10 .s10 .t1), (0x600102d8#32, 4, .LW .s2 ⟨.sp, (.int64 484)⟩),
  (0x600102dc#32, 2, .ADD .s2 .s2 .ra), (0x600102de#32, 4, .SLTU .a0 .s2 .ra),
  (0x600102e2#32, 2, .ADD .a7 .a7 .a0), (0x600102e4#32, 2, .ADD .t3 .t3 .s6),
  (0x600102e6#32, 4, .LW .s4 ⟨.sp, (.int64 480)⟩), (0x600102ea#32, 2, .ADD .s4 .s4 .a6),
  (0x600102ec#32, 4, .SLTU .a0 .s4 .a6), (0x600102f0#32, 2, .ADD .t5 .t5 .a0),
  (0x600102f2#32, 2, .ADD .t4 .t4 .a4), (0x600102f4#32, 4, .LW .a6 ⟨.sp, (.int64 560)⟩),
  (0x600102f8#32, 2, .ADD .a6 .a6 .t6), (0x600102fa#32, 4, .SLTU .a4 .a6 .t6),
  (0x600102fe#32, 2, .ADD .s3 .s3 .a4), (0x60010300#32, 4, .LW .a4 ⟨.sp, (.int64 720)⟩),
  (0x60010304#32, 2, .ADD .a4 .a4 .s0), (0x60010306#32, 4, .SLTU .s0 .a4 .s0),
  (0x6001030a#32, 2, .ADD .t2 .t2 .s0), (0x6001030c#32, 4, .LW .s0 ⟨.sp, (.int64 692)⟩),
  (0x60010310#32, 2, .ADD .s0 .s0 .s1), (0x60010312#32, 4, .SLTU .s1 .s0 .s1),
  (0x60010316#32, 2, .ADD .s8 .s8 .s1), (0x60010318#32, 4, .LW .a0 ⟨.sp, (.int64 680)⟩),
  (0x6001031c#32, 2, .ADD .a0 .a0 .a3), (0x6001031e#32, 4, .SLTU .a3 .a0 .a3),
  (0x60010322#32, 4, .ADD .t1 .s9 .a3), (0x60010326#32, 4, .LW .s1 ⟨.sp, (.int64 668)⟩),
  (0x6001032a#32, 2, .ADD .s1 .s1 .a2), (0x6001032c#32, 4, .SLTU .a2 .s1 .a2),
  (0x60010330#32, 2, .ADD .t0 .t0 .a2), (0x60010332#32, 4, .LW .a3 ⟨.sp, (.int64 644)⟩),
  (0x60010336#32, 2, .ADD .a3 .a3 .a1), (0x60010338#32, 4, .SLTU .a1 .a3 .a1),
  (0x6001033c#32, 2, .ADD .s10 .s10 .a1), (0x6001033e#32, 4, .LW .a2 ⟨.sp, (.int64 716)⟩),
  (0x60010342#32, 2, .ADD .a2 .a2 .s7), (0x60010344#32, 4, .SLTU .a1 .a2 .s7),
  (0x60010348#32, 2, .ADD .t3 .t3 .a1), (0x6001034a#32, 4, .LW .a1 ⟨.sp, (.int64 712)⟩),
  (0x6001034e#32, 2, .ADD .a1 .a1 .a5), (0x60010350#32, 4, .SLTU .a5 .a1 .a5),
  (0x60010354#32, 2, .ADD .a5 .a5 .t4), (0x60010356#32, 4, .SW .a4 ⟨.sp, (.int64 728)⟩),
  (0x6001035a#32, 4, .SW .t2 ⟨.sp, (.int64 732)⟩), (0x6001035e#32, 4, .SW .s0 ⟨.sp, (.int64 736)⟩),
  (0x60010362#32, 4, .SW .s8 ⟨.sp, (.int64 740)⟩), (0x60010366#32, 4, .SW .a0 ⟨.sp, (.int64 744)⟩),
  (0x6001036a#32, 4, .SW .t1 ⟨.sp, (.int64 748)⟩), (0x6001036e#32, 4, .SW .s1 ⟨.sp, (.int64 752)⟩),
  (0x60010372#32, 4, .SW .t0 ⟨.sp, (.int64 756)⟩), (0x60010376#32, 4, .SW .a3 ⟨.sp, (.int64 760)⟩),
  (0x6001037a#32, 4, .SW .s10 ⟨.sp, (.int64 764)⟩), (0x6001037e#32, 4, .SW .s2 ⟨.sp, (.int64 768)⟩),
  (0x60010382#32, 4, .SW .a7 ⟨.sp, (.int64 772)⟩), (0x60010386#32, 4, .SW .a2 ⟨.sp, (.int64 776)⟩),
  (0x6001038a#32, 4, .SW .t3 ⟨.sp, (.int64 780)⟩), (0x6001038e#32, 4, .SW .s4 ⟨.sp, (.int64 784)⟩),
  (0x60010392#32, 4, .SW .t5 ⟨.sp, (.int64 788)⟩), (0x60010396#32, 4, .SW .a1 ⟨.sp, (.int64 792)⟩),
  (0x6001039a#32, 4, .SW .a5 ⟨.sp, (.int64 796)⟩), (0x6001039e#32, 4, .SW .a6 ⟨.sp, (.int64 800)⟩),
  (0x600103a2#32, 4, .SW .s3 ⟨.sp, (.int64 804)⟩), (0x600103a6#32, 2, .ADDI .a1 .sp (.int64 728)),
  (0x600103a8#32, 4, .LW .a0 ⟨.sp, (.int64 724)⟩), (0x600103ac#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x600103b0#32, 4, .JALR .ra .ra (.int64 (-134)))
] -- 85 insns

private theorem chk_mul_p2_1 : boot0CheckTrace tr_mul_p2_1 := by decide
private theorem chk_mul_p2_2 : boot0CheckTrace tr_mul_p2_2 := by decide
private theorem chk_mul_p2_3 : boot0CheckTrace tr_mul_p2_3 := by decide
private theorem chk_mul_p2_4 : boot0CheckTrace tr_mul_p2_4 := by decide
private theorem chk_mul_p2_5 : boot0CheckTrace tr_mul_p2_5 := by decide
private theorem chk_mul_p2_6 : boot0CheckTrace tr_mul_p2_6 := by decide
private theorem chk_mul_p2_7 : boot0CheckTrace tr_mul_p2_7 := by decide

private noncomputable def runMulP2_7 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_mul_p2_1 cs0 with
  | none => none
  | some cs1 =>
    match cryptoSymTraceV2 tr_mul_p2_2 cs1 with
    | none => none
    | some cs2 =>
      match cryptoSymTraceV2 tr_mul_p2_3 cs2 with
      | none => none
      | some cs3 =>
        match cryptoSymTraceV2 tr_mul_p2_4 cs3 with
        | none => none
        | some cs4 =>
          match cryptoSymTraceV2 tr_mul_p2_5 cs4 with
          | none => none
          | some cs5 =>
            match cryptoSymTraceV2 tr_mul_p2_6 cs5 with
            | none => none
            | some cs6 => cryptoSymTraceV2 tr_mul_p2_7 cs6

private theorem runMulP2_7_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runMulP2_7 cs0).map summary = some exp) :
    ∃ (cs7 : CryptoSymStateV2) (st7 : MmioState 32),
      Boot0Steps env 625 st0 st7 ∧ st7.mmioLog = st0.mmioLog ∧
      cs7.Matches frame st7 ∧ summary cs7 = exp := by
  obtain ⟨cs7, hR, hEq⟩ := option_map_some_exists hRun
  unfold runMulP2_7 at hR
  cases h1 : cryptoSymTraceV2 tr_mul_p2_1 cs0 with
  | none => rw [h1] at hR; cases hR
  | some cs1 =>
    rw [h1] at hR; dsimp only at hR
    cases h2 : cryptoSymTraceV2 tr_mul_p2_2 cs1 with
    | none => rw [h2] at hR; cases hR
    | some cs2 =>
      rw [h2] at hR; dsimp only at hR
      cases h3 : cryptoSymTraceV2 tr_mul_p2_3 cs2 with
      | none => rw [h3] at hR; cases hR
      | some cs3 =>
        rw [h3] at hR; dsimp only at hR
        cases h4 : cryptoSymTraceV2 tr_mul_p2_4 cs3 with
        | none => rw [h4] at hR; cases hR
        | some cs4 =>
          rw [h4] at hR; dsimp only at hR
          cases h5 : cryptoSymTraceV2 tr_mul_p2_5 cs4 with
          | none => rw [h5] at hR; cases hR
          | some cs5 =>
            rw [h5] at hR; dsimp only at hR
            cases h6 : cryptoSymTraceV2 tr_mul_p2_6 cs5 with
            | none => rw [h6] at hR; cases hR
            | some cs6 =>
              rw [h6] at hR; dsimp only at hR
              obtain ⟨st1, hB1, hL1, hM1⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_1 chk_mul_p2_1 hMatch h1
              obtain ⟨st2, hB2, hL2, hM2⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_2 chk_mul_p2_2 hM1 h2
              obtain ⟨st3, hB3, hL3, hM3⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_3 chk_mul_p2_3 hM2 h3
              obtain ⟨st4, hB4, hL4, hM4⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_4 chk_mul_p2_4 hM3 h4
              obtain ⟨st5, hB5, hL5, hM5⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_5 chk_mul_p2_5 hM4 h5
              obtain ⟨st6, hB6, hL6, hM6⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_6 chk_mul_p2_6 hM5 h6
              obtain ⟨st7, hB7, hL7, hM7⟩ :=
                cryptoSymTraceV2_sound env tr_mul_p2_7 chk_mul_p2_7 hM6 hR
              exact ⟨cs7, st7,
                (((((hB1.trans hB2).trans hB3).trans hB4).trans hB5).trans hB6).trans hB7,
                by rw [hL7, hL6, hL5, hL4, hL3, hL2, hL1], hM7, hEq⟩

private structure MulLimbs10 where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  w8 : BitVec 32
  w9 : BitVec 32

private structure MulSaved13 where
  s11 : BitVec 32
  s10 : BitVec 32
  s9  : BitVec 32
  s8  : BitVec 32
  s7  : BitVec 32
  s6  : BitVec 32
  s5  : BitVec 32
  s4  : BitVec 32
  s3  : BitVec 32
  s2  : BitVec 32
  s1  : BitVec 32
  s0  : BitVec 32
  ra  : BitVec 32

private structure MulP2Ckpt where
  pc      : BitVec 32
  sp      : BitVec 32
  a0      : BitVec 32
  a1      : BitVec 32
  ra      : BitVec 32
  outLo   : MulLimbs10
  outHi   : MulLimbs10
  saved   : MulSaved13
  r0Base  : BitVec 32
  r0Sz    : Nat
  r0Depth : Nat
  r1      : CryptoRegionV2
  r2      : CryptoRegionV2
  r3      : CryptoRegionV2
  r4      : CryptoRegionV2
  r5      : CryptoRegionV2

private noncomputable def mulP2Limb0 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 9) + lo (f10 3) (f10 7)
  let s7 := lo (f10 5) (f10 5) + s8; let s6 := lo (f10 7) (f10 3) + s7
  let s5 := lo (f10 9) (f10 1) + s6; let s4 := lo (f10 0) (f10 0) + s5
  let s3 := lo (f10 2) (f10 8) + s4; let s2 := lo (f10 4) (f10 6) + s3
  let s1 := lo (f10 6) (f10 4) + s2; let s0 := lo (f10 8) (f10 2) + s1
  (s0,
   (((hi (f10 8) (f10 2) + (if (s1).ult (s2) then 1#32 else 0#32)) + (((hi (f10 4) (f10 6) + (if
   (s3).ult (s4) then 1#32 else 0#32)) + ((hi (f10 2) (f10 8) + (if (s4).ult (s5) then 1#32 else
   0#32)) + (((hi (f10 7) (f10 3) + ((((hi (f10 3) (f10 7) + hi (f10 1) (f10 9)) + hi (f10 5) (f10
   5)) + (if (s8).ult (lo (f10 3) (f10 7)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else
   0#32))) + (hi (f10 9) (f10 1) + (if (s6).ult (s7) then 1#32 else 0#32))) + (hi (f10 0) (f10 0) +
   (if (s5).ult (s6) then 1#32 else 0#32))))) + (hi (f10 6) (f10 4) + (if (s2).ult (s3) then 1#32
   else 0#32)))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb1 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 3) (f10 8) + lo (f10 5) (f10 6)
  let s7 := lo (f10 7) (f10 4) + s8; let s6 := lo (f10 9) (f10 2) + s7
  let s5 := lo (f10 0) (f10 1) + s6; let s4 := lo (f10 1) (f10 0) + s5
  let s3 := lo (f10 2) (f10 9) + s4; let s2 := lo (f10 4) (f10 7) + s3
  let s1 := lo (f10 6) (f10 5) + s2; let s0 := lo (f10 8) (f10 3) + s1
  (s0,
   (((hi (f10 8) (f10 3) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((hi (f10 6) (f10 5) + (if
   (s2).ult (s3) then 1#32 else 0#32)) + (((((((((hi (f10 3) (f10 8) + hi (f10 5) (f10 6)) + hi (f10
   7) (f10 4)) + (if (s8).ult (lo (f10 5) (f10 6)) then 1#32 else 0#32)) + (if (s7).ult (s8) then
   1#32 else 0#32)) + hi (f10 9) (f10 2)) + (hi (f10 0) (f10 1) + (if (s6).ult (s7) then 1#32 else
   0#32))) + (hi (f10 1) (f10 0) + (if (s5).ult (s6) then 1#32 else 0#32))) + (hi (f10 2) (f10 9) +
   (if (s4).ult (s5) then 1#32 else 0#32))) + (hi (f10 4) (f10 7) + (if (s3).ult (s4) then 1#32 else
   0#32))))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb2 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 1) + lo (f10 3) (f10 9)
  let s7 := lo (f10 5) (f10 7) + s8; let s6 := lo (f10 7) (f10 5) + s7
  let s5 := lo (f10 0) (f10 2) + s6; let s4 := lo (f10 9) (f10 3) + s5
  let s3 := lo (f10 2) (f10 0) + s4; let s2 := lo (f10 4) (f10 8) + s3
  let s1 := lo (f10 6) (f10 6) + s2; let s0 := lo (f10 8) (f10 4) + s1
  (s0,
   ((((hi (f10 6) (f10 6) + (if (s2).ult (s3) then 1#32 else 0#32)) + ((hi (f10 4) (f10 8) + (if
   (s3).ult (s4) then 1#32 else 0#32)) + ((hi (f10 2) (f10 0) + (if (s4).ult (s5) then 1#32 else
   0#32)) + ((hi (f10 9) (f10 3) + (if (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 0) (f10 2) +
   (if (s6).ult (s7) then 1#32 else 0#32)) + (hi (f10 7) (f10 5) + ((((hi (f10 3) (f10 9) + hi (f10
   1) (f10 1)) + hi (f10 5) (f10 7)) + (if (s8).ult (lo (f10 3) (f10 9)) then 1#32 else 0#32)) + (if
   (s7).ult (s8) then 1#32 else 0#32)))))))) + (hi (f10 8) (f10 4) + (if (s1).ult (s2) then 1#32
   else 0#32))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb3 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 2) + lo (f10 5) (f10 8)
  let s7 := lo (f10 7) (f10 6) + s8; let s6 := lo (f10 9) (f10 4) + s7
  let s5 := lo (f10 0) (f10 3) + s6; let s4 := lo (f10 3) (f10 0) + s5
  let s3 := lo (f10 2) (f10 1) + s4; let s2 := lo (f10 4) (f10 9) + s3
  let s1 := lo (f10 6) (f10 7) + s2; let s0 := lo (f10 8) (f10 5) + s1
  (s0,
   (((hi (f10 8) (f10 5) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((hi (f10 6) (f10 7) + (if
   (s2).ult (s3) then 1#32 else 0#32)) + (((((hi (f10 0) (f10 3) + (if (s6).ult (s7) then 1#32 else
   0#32)) + ((((hi (f10 7) (f10 6) + (hi (f10 1) (f10 2) + hi (f10 5) (f10 8))) + (if (s8).ult (lo
   (f10 5) (f10 8)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else 0#32)) + hi (f10 9)
   (f10 4))) + (hi (f10 3) (f10 0) + (if (s5).ult (s6) then 1#32 else 0#32))) + (hi (f10 2) (f10 1)
   + (if (s4).ult (s5) then 1#32 else 0#32))) + (hi (f10 4) (f10 9) + (if (s3).ult (s4) then 1#32
   else 0#32))))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb4 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 3) + lo (f10 3) (f10 1)
  let s7 := lo (f10 5) (f10 9) + s8; let s6 := lo (f10 7) (f10 7) + s7
  let s5 := lo (f10 0) (f10 4) + s6; let s4 := lo (f10 9) (f10 5) + s5
  let s3 := lo (f10 2) (f10 2) + s4; let s2 := lo (f10 4) (f10 0) + s3
  let s1 := lo (f10 6) (f10 8) + s2; let s0 := lo (f10 8) (f10 6) + s1
  (s0,
   (((hi (f10 8) (f10 6) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((((((hi (f10 0) (f10 4) + (if
   (s6).ult (s7) then 1#32 else 0#32)) + ((((hi (f10 5) (f10 9) + (hi (f10 3) (f10 1) + hi (f10 1)
   (f10 3))) + (if (s8).ult (lo (f10 3) (f10 1)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32
   else 0#32)) + hi (f10 7) (f10 7))) + (hi (f10 9) (f10 5) + (if (s5).ult (s6) then 1#32 else
   0#32))) + (hi (f10 2) (f10 2) + (if (s4).ult (s5) then 1#32 else 0#32))) + (hi (f10 4) (f10 0) +
   (if (s3).ult (s4) then 1#32 else 0#32))) + (hi (f10 6) (f10 8) + (if (s2).ult (s3) then 1#32 else
   0#32)))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb5 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 4) + lo (f10 3) (f10 2)
  let s7 := lo (f10 7) (f10 8) + s8; let s6 := lo (f10 9) (f10 6) + s7
  let s5 := lo (f10 0) (f10 5) + s6; let s4 := lo (f10 5) (f10 0) + s5
  let s3 := lo (f10 2) (f10 3) + s4; let s2 := lo (f10 4) (f10 1) + s3
  let s1 := lo (f10 6) (f10 9) + s2; let s0 := lo (f10 8) (f10 7) + s1
  (s0,
   (((((((hi (f10 5) (f10 0) + (if (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 0) (f10 5) + (if
   (s6).ult (s7) then 1#32 else 0#32)) + ((((hi (f10 7) (f10 8) + (hi (f10 1) (f10 4) + hi (f10 3)
   (f10 2))) + (if (s8).ult (lo (f10 3) (f10 2)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32
   else 0#32)) + hi (f10 9) (f10 6)))) + (hi (f10 2) (f10 3) + (if (s4).ult (s5) then 1#32 else
   0#32))) + (hi (f10 4) (f10 1) + (if (s3).ult (s4) then 1#32 else 0#32))) + (hi (f10 6) (f10 9) +
   (if (s2).ult (s3) then 1#32 else 0#32))) + (hi (f10 8) (f10 7) + (if (s1).ult (s2) then 1#32 else
   0#32))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb6 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 5) + lo (f10 3) (f10 3)
  let s7 := lo (f10 5) (f10 1) + s8; let s6 := lo (f10 7) (f10 9) + s7
  let s5 := lo (f10 0) (f10 6) + s6; let s4 := lo (f10 9) (f10 7) + s5
  let s3 := lo (f10 2) (f10 4) + s4; let s2 := lo (f10 4) (f10 2) + s3
  let s1 := lo (f10 6) (f10 0) + s2; let s0 := lo (f10 8) (f10 8) + s1
  (s0,
   ((((hi (f10 6) (f10 0) + (if (s2).ult (s3) then 1#32 else 0#32)) + (((hi (f10 2) (f10 4) + (if
   (s4).ult (s5) then 1#32 else 0#32)) + ((hi (f10 9) (f10 7) + (if (s5).ult (s6) then 1#32 else
   0#32)) + ((hi (f10 7) (f10 9) + ((((hi (f10 3) (f10 3) + hi (f10 1) (f10 5)) + hi (f10 5) (f10
   1)) + (if (s8).ult (lo (f10 3) (f10 3)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else
   0#32))) + (hi (f10 0) (f10 6) + (if (s6).ult (s7) then 1#32 else 0#32))))) + (hi (f10 4) (f10 2)
   + (if (s3).ult (s4) then 1#32 else 0#32)))) + (hi (f10 8) (f10 8) + (if (s1).ult (s2) then 1#32
   else 0#32))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb7 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 6) + lo (f10 3) (f10 4)
  let s7 := lo (f10 5) (f10 2) + s8; let s6 := lo (f10 9) (f10 8) + s7
  let s5 := lo (f10 0) (f10 7) + s6; let s4 := lo (f10 7) (f10 0) + s5
  let s3 := lo (f10 2) (f10 5) + s4; let s2 := lo (f10 4) (f10 3) + s3
  let s1 := lo (f10 6) (f10 1) + s2; let s0 := lo (f10 8) (f10 9) + s1
  (s0,
   (((hi (f10 8) (f10 9) + (if (s1).ult (s2) then 1#32 else 0#32)) + (((((hi (f10 7) (f10 0) + (if
   (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 0) (f10 7) + (if (s6).ult (s7) then 1#32 else
   0#32)) + (((((hi (f10 3) (f10 4) + hi (f10 1) (f10 6)) + hi (f10 5) (f10 2)) + (if (s8).ult (lo
   (f10 3) (f10 4)) then 1#32 else 0#32)) + (if (s7).ult (s8) then 1#32 else 0#32)) + hi (f10 9)
   (f10 8)))) + (hi (f10 2) (f10 5) + (if (s4).ult (s5) then 1#32 else 0#32))) + ((if (s3).ult (s4)
   then 1#32 else 0#32) + hi (f10 4) (f10 3))) + (hi (f10 6) (f10 1) + (if (s2).ult (s3) then 1#32
   else 0#32)))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private noncomputable def mulP2Limb8 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 7) + lo (f10 3) (f10 5)
  let s7 := lo (f10 5) (f10 3) + s8; let s6 := lo (f10 7) (f10 1) + s7
  let s5 := lo (f10 0) (f10 8) + s6; let s4 := lo (f10 9) (f10 9) + s5
  let s3 := lo (f10 2) (f10 6) + s4; let s2 := lo (f10 4) (f10 4) + s3
  let s1 := lo (f10 6) (f10 2) + s2; let s0 := lo (f10 8) (f10 0) + s1
  (s0,
   ((if (s0).ult (s1) then 1#32 else 0#32) + (((hi (f10 6) (f10 2) + (if (s2).ult (s3) then 1#32
   else 0#32)) + (((hi (f10 2) (f10 6) + (if (s4).ult (s5) then 1#32 else 0#32)) + (((hi (f10 0)
   (f10 8) + (if (s6).ult (s7) then 1#32 else 0#32)) + (((((hi (f10 3) (f10 5) + hi (f10 1) (f10 7))
   + hi (f10 5) (f10 3)) + (if (s8).ult (lo (f10 3) (f10 5)) then 1#32 else 0#32)) + (if (s7).ult
   (s8) then 1#32 else 0#32)) + hi (f10 7) (f10 1))) + (hi (f10 9) (f10 9) + (if (s5).ult (s6) then
   1#32 else 0#32)))) + (hi (f10 4) (f10 4) + (if (s3).ult (s4) then 1#32 else 0#32)))) + ((if
   (s1).ult (s2) then 1#32 else 0#32) + hi (f10 8) (f10 0)))))

private noncomputable def mulP2Limb9 (lo hi : Fin 10 → Fin 10 → BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let s8 := lo (f10 1) (f10 8) + lo (f10 3) (f10 6)
  let s7 := lo (f10 5) (f10 4) + s8; let s6 := lo (f10 7) (f10 2) + s7
  let s5 := lo (f10 0) (f10 9) + s6; let s4 := lo (f10 9) (f10 0) + s5
  let s3 := lo (f10 2) (f10 7) + s4; let s2 := lo (f10 4) (f10 5) + s3
  let s1 := lo (f10 6) (f10 3) + s2; let s0 := lo (f10 8) (f10 1) + s1
  (s0,
   (((hi (f10 8) (f10 1) + (if (s1).ult (s2) then 1#32 else 0#32)) + ((hi (f10 6) (f10 3) + (if
   (s2).ult (s3) then 1#32 else 0#32)) + ((hi (f10 4) (f10 5) + (if (s3).ult (s4) then 1#32 else
   0#32)) + ((hi (f10 2) (f10 7) + (if (s4).ult (s5) then 1#32 else 0#32)) + ((hi (f10 9) (f10 0) +
   (if (s5).ult (s6) then 1#32 else 0#32)) + ((hi (f10 7) (f10 2) + ((((hi (f10 1) (f10 8) + hi (f10
   3) (f10 6)) + hi (f10 5) (f10 4)) + (if (s8).ult (lo (f10 3) (f10 6)) then 1#32 else 0#32)) + (if
   (s7).ult (s8) then 1#32 else 0#32))) + (hi (f10 0) (f10 9) + (if (s6).ult (s7) then 1#32 else
   0#32)))))))) + (if (s0).ult (s1) then 1#32 else 0#32)))

private theorem mulP2Limb0_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + (((h2 + c3) + ((h3 + c4) + (((h6 + ((((h9 + h8) + h7) + c8) + c7)) + (h5 + c6)) +
    (h4 + c5)))) + (h1 + c2))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb0_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb0 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 0)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 0)) := by
  dsimp only [mulP2Limb0, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 2)) (P (f10 6) (f10 4)) (P (f10 4) (f10 6)) (P (f10 2) (f10 8))
    (P (f10 0) (f10 0)) (P (f10 9) (f10 1)) (P (f10 7) (f10 3)) (P (f10 5) (f10 5))
    (P (f10 1) (f10 9)) (P (f10 3) (f10 7))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 2)) + (P (f10 6) (f10 4)) + (P (f10 4) (f10 6)) +
      (P (f10 2) (f10 8)) + (P (f10 0) (f10 0)) + (P (f10 9) (f10 1)) + (P (f10 7) (f10 3)) +
      (P (f10 5) (f10 5)) + (P (f10 1) (f10 9)) + (P (f10 3) (f10 7)) =
      (P (f10 0) (f10 0)) + (P (f10 1) (f10 9)) + (P (f10 2) (f10 8)) + (P (f10 3) (f10 7)) +
      (P (f10 4) (f10 6)) + (P (f10 5) (f10 5)) + (P (f10 6) (f10 4)) + (P (f10 7) (f10 3)) +
      (P (f10 8) (f10 2)) + (P (f10 9) (f10 1)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb0_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb1_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((h1 + c2) + (((((((((h8 + h9) + h7) + c8) + c7) + h6) + (h5 + c6)) + (h4 + c5)) +
    (h3 + c4)) + (h2 + c3)))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb1_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb1 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 1)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 1)) := by
  dsimp only [mulP2Limb1, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 3)) (P (f10 6) (f10 5)) (P (f10 4) (f10 7)) (P (f10 2) (f10 9))
    (P (f10 1) (f10 0)) (P (f10 0) (f10 1)) (P (f10 9) (f10 2)) (P (f10 7) (f10 4))
    (P (f10 3) (f10 8)) (P (f10 5) (f10 6))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 3)) + (P (f10 6) (f10 5)) + (P (f10 4) (f10 7)) +
      (P (f10 2) (f10 9)) + (P (f10 1) (f10 0)) + (P (f10 0) (f10 1)) + (P (f10 9) (f10 2)) +
      (P (f10 7) (f10 4)) + (P (f10 3) (f10 8)) + (P (f10 5) (f10 6)) =
      (P (f10 0) (f10 1)) + (P (f10 1) (f10 0)) + (P (f10 2) (f10 9)) + (P (f10 3) (f10 8)) +
      (P (f10 4) (f10 7)) + (P (f10 5) (f10 6)) + (P (f10 6) (f10 5)) + (P (f10 7) (f10 4)) +
      (P (f10 8) (f10 3)) + (P (f10 9) (f10 2)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb1_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb2_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    ((((h1 + c2) + ((h2 + c3) + ((h3 + c4) + ((h4 + c5) + ((h5 + c6) + (h6 + ((((h9 + h8) + h7) +
    c8) + c7))))))) + (h0 + c1)) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb2_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb2 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 2)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 2)) := by
  dsimp only [mulP2Limb2, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 4)) (P (f10 6) (f10 6)) (P (f10 4) (f10 8)) (P (f10 2) (f10 0))
    (P (f10 9) (f10 3)) (P (f10 0) (f10 2)) (P (f10 7) (f10 5)) (P (f10 5) (f10 7))
    (P (f10 1) (f10 1)) (P (f10 3) (f10 9))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 4)) + (P (f10 6) (f10 6)) + (P (f10 4) (f10 8)) +
      (P (f10 2) (f10 0)) + (P (f10 9) (f10 3)) + (P (f10 0) (f10 2)) + (P (f10 7) (f10 5)) +
      (P (f10 5) (f10 7)) + (P (f10 1) (f10 1)) + (P (f10 3) (f10 9)) =
      (P (f10 0) (f10 2)) + (P (f10 1) (f10 1)) + (P (f10 2) (f10 0)) + (P (f10 3) (f10 9)) +
      (P (f10 4) (f10 8)) + (P (f10 5) (f10 7)) + (P (f10 6) (f10 6)) + (P (f10 7) (f10 5)) +
      (P (f10 8) (f10 4)) + (P (f10 9) (f10 3)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb2_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb3_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((h1 + c2) + (((((h5 + c6) + ((((h7 + (h8 + h9)) + c8) + c7) + h6)) + (h4 + c5)) +
    (h3 + c4)) + (h2 + c3)))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb3_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb3 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 3)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 3)) := by
  dsimp only [mulP2Limb3, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 5)) (P (f10 6) (f10 7)) (P (f10 4) (f10 9)) (P (f10 2) (f10 1))
    (P (f10 3) (f10 0)) (P (f10 0) (f10 3)) (P (f10 9) (f10 4)) (P (f10 7) (f10 6))
    (P (f10 1) (f10 2)) (P (f10 5) (f10 8))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 5)) + (P (f10 6) (f10 7)) + (P (f10 4) (f10 9)) +
      (P (f10 2) (f10 1)) + (P (f10 3) (f10 0)) + (P (f10 0) (f10 3)) + (P (f10 9) (f10 4)) +
      (P (f10 7) (f10 6)) + (P (f10 1) (f10 2)) + (P (f10 5) (f10 8)) =
      (P (f10 0) (f10 3)) + (P (f10 1) (f10 2)) + (P (f10 2) (f10 1)) + (P (f10 3) (f10 0)) +
      (P (f10 4) (f10 9)) + (P (f10 5) (f10 8)) + (P (f10 6) (f10 7)) + (P (f10 7) (f10 6)) +
      (P (f10 8) (f10 5)) + (P (f10 9) (f10 4)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb3_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb4_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((((((h5 + c6) + ((((h7 + (h9 + h8)) + c8) + c7) + h6)) + (h4 + c5)) + (h3 + c4))
    + (h2 + c3)) + (h1 + c2))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb4_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb4 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 4)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 4)) := by
  dsimp only [mulP2Limb4, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 6)) (P (f10 6) (f10 8)) (P (f10 4) (f10 0)) (P (f10 2) (f10 2))
    (P (f10 9) (f10 5)) (P (f10 0) (f10 4)) (P (f10 7) (f10 7)) (P (f10 5) (f10 9))
    (P (f10 1) (f10 3)) (P (f10 3) (f10 1))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 6)) + (P (f10 6) (f10 8)) + (P (f10 4) (f10 0)) +
      (P (f10 2) (f10 2)) + (P (f10 9) (f10 5)) + (P (f10 0) (f10 4)) + (P (f10 7) (f10 7)) +
      (P (f10 5) (f10 9)) + (P (f10 1) (f10 3)) + (P (f10 3) (f10 1)) =
      (P (f10 0) (f10 4)) + (P (f10 1) (f10 3)) + (P (f10 2) (f10 2)) + (P (f10 3) (f10 1)) +
      (P (f10 4) (f10 0)) + (P (f10 5) (f10 9)) + (P (f10 6) (f10 8)) + (P (f10 7) (f10 7)) +
      (P (f10 8) (f10 6)) + (P (f10 9) (f10 5)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb4_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb5_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((((((h4 + c5) + ((h5 + c6) + ((((h7 + (h8 + h9)) + c8) + c7) + h6))) + (h3 + c4)) + (h2 + c3))
    + (h1 + c2)) + (h0 + c1)) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb5_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb5 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 5)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 5)) := by
  dsimp only [mulP2Limb5, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 7)) (P (f10 6) (f10 9)) (P (f10 4) (f10 1)) (P (f10 2) (f10 3))
    (P (f10 5) (f10 0)) (P (f10 0) (f10 5)) (P (f10 9) (f10 6)) (P (f10 7) (f10 8))
    (P (f10 1) (f10 4)) (P (f10 3) (f10 2))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 7)) + (P (f10 6) (f10 9)) + (P (f10 4) (f10 1)) +
      (P (f10 2) (f10 3)) + (P (f10 5) (f10 0)) + (P (f10 0) (f10 5)) + (P (f10 9) (f10 6)) +
      (P (f10 7) (f10 8)) + (P (f10 1) (f10 4)) + (P (f10 3) (f10 2)) =
      (P (f10 0) (f10 5)) + (P (f10 1) (f10 4)) + (P (f10 2) (f10 3)) + (P (f10 3) (f10 2)) +
      (P (f10 4) (f10 1)) + (P (f10 5) (f10 0)) + (P (f10 6) (f10 9)) + (P (f10 7) (f10 8)) +
      (P (f10 8) (f10 7)) + (P (f10 9) (f10 6)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb5_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb6_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    ((((h1 + c2) + (((h3 + c4) + ((h4 + c5) + ((h6 + ((((h9 + h8) + h7) + c8) + c7)) + (h5 + c6))))
    + (h2 + c3))) + (h0 + c1)) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb6_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb6 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 6)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 6)) := by
  dsimp only [mulP2Limb6, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 8)) (P (f10 6) (f10 0)) (P (f10 4) (f10 2)) (P (f10 2) (f10 4))
    (P (f10 9) (f10 7)) (P (f10 0) (f10 6)) (P (f10 7) (f10 9)) (P (f10 5) (f10 1))
    (P (f10 1) (f10 5)) (P (f10 3) (f10 3))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 8)) + (P (f10 6) (f10 0)) + (P (f10 4) (f10 2)) +
      (P (f10 2) (f10 4)) + (P (f10 9) (f10 7)) + (P (f10 0) (f10 6)) + (P (f10 7) (f10 9)) +
      (P (f10 5) (f10 1)) + (P (f10 1) (f10 5)) + (P (f10 3) (f10 3)) =
      (P (f10 0) (f10 6)) + (P (f10 1) (f10 5)) + (P (f10 2) (f10 4)) + (P (f10 3) (f10 3)) +
      (P (f10 4) (f10 2)) + (P (f10 5) (f10 1)) + (P (f10 6) (f10 0)) + (P (f10 7) (f10 9)) +
      (P (f10 8) (f10 8)) + (P (f10 9) (f10 7)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb6_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb7_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + (((((h4 + c5) + ((h5 + c6) + (((((h9 + h8) + h7) + c8) + c7) + h6))) + (h3 + c4))
    + (c3 + h2)) + (h1 + c2))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb7_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb7 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 7)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 7)) := by
  dsimp only [mulP2Limb7, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 9)) (P (f10 6) (f10 1)) (P (f10 4) (f10 3)) (P (f10 2) (f10 5))
    (P (f10 7) (f10 0)) (P (f10 0) (f10 7)) (P (f10 9) (f10 8)) (P (f10 5) (f10 2))
    (P (f10 1) (f10 6)) (P (f10 3) (f10 4))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 9)) + (P (f10 6) (f10 1)) + (P (f10 4) (f10 3)) +
      (P (f10 2) (f10 5)) + (P (f10 7) (f10 0)) + (P (f10 0) (f10 7)) + (P (f10 9) (f10 8)) +
      (P (f10 5) (f10 2)) + (P (f10 1) (f10 6)) + (P (f10 3) (f10 4)) =
      (P (f10 0) (f10 7)) + (P (f10 1) (f10 6)) + (P (f10 2) (f10 5)) + (P (f10 3) (f10 4)) +
      (P (f10 4) (f10 3)) + (P (f10 5) (f10 2)) + (P (f10 6) (f10 1)) + (P (f10 7) (f10 0)) +
      (P (f10 8) (f10 9)) + (P (f10 9) (f10 8)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb7_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb8_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (c0 + (((h1 + c2) + (((h3 + c4) + (((h5 + c6) + (((((h9 + h8) + h7) + c8) + c7) + h6)) + (h4 +
    c5))) + (h2 + c3))) + (c1 + h0))) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb8_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb8 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 8)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 8)) := by
  dsimp only [mulP2Limb8, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 0)) (P (f10 6) (f10 2)) (P (f10 4) (f10 4)) (P (f10 2) (f10 6))
    (P (f10 9) (f10 9)) (P (f10 0) (f10 8)) (P (f10 7) (f10 1)) (P (f10 5) (f10 3))
    (P (f10 1) (f10 7)) (P (f10 3) (f10 5))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 0)) + (P (f10 6) (f10 2)) + (P (f10 4) (f10 4)) +
      (P (f10 2) (f10 6)) + (P (f10 9) (f10 9)) + (P (f10 0) (f10 8)) + (P (f10 7) (f10 1)) +
      (P (f10 5) (f10 3)) + (P (f10 1) (f10 7)) + (P (f10 3) (f10 5)) =
      (P (f10 0) (f10 8)) + (P (f10 1) (f10 7)) + (P (f10 2) (f10 6)) + (P (f10 3) (f10 5)) +
      (P (f10 4) (f10 4)) + (P (f10 5) (f10 3)) + (P (f10 6) (f10 2)) + (P (f10 7) (f10 1)) +
      (P (f10 8) (f10 0)) + (P (f10 9) (f10 9)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb8_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private theorem mulP2Limb9_hi_re (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 32) :
    (((h0 + c1) + ((h1 + c2) + ((h2 + c3) + ((h3 + c4) + ((h4 + c5) + ((h6 + ((((h8 + h9) + h7) +
    c8) + c7)) + (h5 + c6))))))) + c0) =
    h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 +
    c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by ac_rfl

private theorem mulP2Limb9_eq (a b : Fin 10 → BitVec 32) :
    let P := fe2625MulProd a b
    let r := mulP2Limb9 (fun i j => u64Lo (P i j)) (fun i j => u64Hi (P i j))
    r.1 = u64Lo (dalekMulRawSpec a b (f10 9)) ∧
    r.2 = u64Hi (dalekMulRawSpec a b (f10 9)) := by
  dsimp only [mulP2Limb9, dalekMulRawSpec]
  generalize fe2625MulProd a b = P
  have hC := sum10_right_chain
    (P (f10 8) (f10 1)) (P (f10 6) (f10 3)) (P (f10 4) (f10 5)) (P (f10 2) (f10 7))
    (P (f10 9) (f10 0)) (P (f10 0) (f10 9)) (P (f10 7) (f10 2)) (P (f10 5) (f10 4))
    (P (f10 1) (f10 8)) (P (f10 3) (f10 6))
  dsimp only at hC
  have hSum : (P (f10 8) (f10 1)) + (P (f10 6) (f10 3)) + (P (f10 4) (f10 5)) +
      (P (f10 2) (f10 7)) + (P (f10 9) (f10 0)) + (P (f10 0) (f10 9)) + (P (f10 7) (f10 2)) +
      (P (f10 5) (f10 4)) + (P (f10 1) (f10 8)) + (P (f10 3) (f10 6)) =
      (P (f10 0) (f10 9)) + (P (f10 1) (f10 8)) + (P (f10 2) (f10 7)) + (P (f10 3) (f10 6)) +
      (P (f10 4) (f10 5)) + (P (f10 5) (f10 4)) + (P (f10 6) (f10 3)) + (P (f10 7) (f10 2)) +
      (P (f10 8) (f10 1)) + (P (f10 9) (f10 0)) := by ac_rfl
  refine ⟨?_, ?_⟩
  · exact hC.1.trans (congrArg u64Lo hSum)
  · exact (mulP2Limb9_hi_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (hC.2.trans (congrArg u64Hi hSum))

private noncomputable def mulP2Summary (cs : CryptoSymStateV2) : MulP2Ckpt :=
  let g : Nat → BitVec 32 := match cs.mem.r0 with
    | .wordTree _ d _ t => t.get d
    | _ => fun _ => 0#32
  { pc := cs.pc,
    sp := (cs.regs.get .sp).eval,
    a0 := (cs.regs.get .a0).eval,
    a1 := (cs.regs.get .a1).eval,
    ra := (cs.regs.get .ra).eval,
    outLo := { w0 := g 182, w1 := g 184, w2 := g 186, w3 := g 188, w4 := g 190,
               w5 := g 192, w6 := g 194, w7 := g 196, w8 := g 198, w9 := g 200 },
    outHi := { w0 := g 183, w1 := g 185, w2 := g 187, w3 := g 189, w4 := g 191,
               w5 := g 193, w6 := g 195, w7 := g 197, w8 := g 199, w9 := g 201 },
    saved := { s11 := g 203, s10 := g 204, s9 := g 205, s8 := g 206, s7 := g 207, s6 := g 208,
               s5 := g 209, s4 := g 210, s3 := g 211, s2 := g 212, s1 := g 213, s0 := g 214,
               ra := g 215 },
    r0Base := cs.mem.r0.base,
    r0Sz := cs.mem.r0.size,
    r0Depth := match cs.mem.r0 with | .wordTree _ d _ _ => d | _ => 0,
    r1 := cs.mem.r1, r2 := cs.mem.r2, r3 := cs.mem.r3, r4 := cs.mem.r4, r5 := cs.mem.r5 }

private noncomputable def mulP2Exp (mulSp pOut ra : BitVec 32) (rf : RegFile 32)
    (lo hi : Fin 10 → Fin 10 → BitVec 32) : MulP2Ckpt :=
  let l0 := mulP2Limb0 lo hi; let l1 := mulP2Limb1 lo hi; let l2 := mulP2Limb2 lo hi
  let l3 := mulP2Limb3 lo hi; let l4 := mulP2Limb4 lo hi; let l5 := mulP2Limb5 lo hi
  let l6 := mulP2Limb6 lo hi; let l7 := mulP2Limb7 lo hi; let l8 := mulP2Limb8 lo hi
  let l9 := mulP2Limb9 lo hi
  { pc := 0x6000_f326#32,
    sp := mulSp + 0#32,
    a0 := pOut,
    a1 := mulSp + (0#32 + 728#32),
    ra := 0x6001_03b4#32,
    outLo := { w0 := l0.1, w1 := l1.1, w2 := l2.1, w3 := l3.1, w4 := l4.1,
               w5 := l5.1, w6 := l6.1, w7 := l7.1, w8 := l8.1, w9 := l9.1 },
    outHi := { w0 := l0.2, w1 := l1.2, w2 := l2.2, w3 := l3.2, w4 := l4.2,
               w5 := l5.2, w6 := l6.2, w7 := l7.2, w8 := l8.2, w9 := l9.2 },
    saved := { s11 := rf.X27, s10 := rf.X26, s9 := rf.X25, s8 := rf.X24, s7 := rf.X23,
               s6 := rf.X22, s5 := rf.X21, s4 := rf.X20, s3 := rf.X19, s2 := rf.X18,
               s1 := rf.X9, s0 := rf.X8, ra := ra },
    r0Base := mulSp, r0Sz := 864, r0Depth := 4,
    r1 := .empty, r2 := .empty, r3 := .empty, r4 := .empty, r5 := .empty }

private theorem fe2625_mul_phase2_correct (env : MmioEnv 32) (st437 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp pOut ra : BitVec 32) (stackW : Nat → BitVec 32)
    (rf : RegFile 32) (a b : Fin 10 → BitVec 32)
    (hM437 :
      let lo : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Lo (fe2625MulProd a b i j)
      let hi : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Hi (fe2625MulProd a b i j)
      (CryptoSymStateV2.mk 0x6000_fc78#32
        (mkCryptoRegsV2 st437.mach.data.regs (mulRegsOvs437 mulSp lo hi))
        (CryptoMemV2.mk
          (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra rf lo hi))
          .empty .empty .empty .empty .empty)).Matches frame st437) :
    ∃ (st1062 : MmioState 32) (sw : Nat → BitVec 32),
      Boot0Steps env 625 st437 st1062 ∧ st1062.mmioLog = st437.mmioLog ∧
      st1062.mach.pc = pc64 0x6000_f326#32 ∧
      st1062.mach.data.regs.get .sp = mulSp ∧
      st1062.mach.data.regs.get .a0 = pOut ∧
      st1062.mach.data.regs.get .a1 = mulSp + 728#32 ∧
      st1062.mach.data.regs.get .ra = 0x6001_03b4#32 ∧
      (CryptoRegionV2.word mulSp 216 sw).Valid ∧
      (st1062.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame) ∧
      (∀ k : Fin 10, sw (182 + 2 * k.val) = u64Lo (dalekMulRawSpec a b k)) ∧
      (∀ k : Fin 10, sw (182 + 2 * k.val + 1) = u64Hi (dalekMulRawSpec a b k)) ∧
      sw 203 = rf.X27 ∧ sw 204 = rf.X26 ∧ sw 205 = rf.X25 ∧ sw 206 = rf.X24 ∧
      sw 207 = rf.X23 ∧ sw 208 = rf.X22 ∧ sw 209 = rf.X21 ∧ sw 210 = rf.X20 ∧
      sw 211 = rf.X19 ∧ sw 212 = rf.X18 ∧ sw 213 = rf.X9 ∧ sw 214 = rf.X8 ∧ sw 215 = ra := by
  let lo : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Lo (fe2625MulProd a b i j)
  let hi : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Hi (fe2625MulProd a b i j)
  have hRun : (runMulP2_7
      ⟨0x6000_fc78#32, mkCryptoRegsV2 st437.mach.data.regs (mulRegsOvs437 mulSp lo hi),
       CryptoMemV2.mk (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra rf lo hi))
         .empty .empty .empty .empty .empty⟩).map mulP2Summary =
      some (mulP2Exp mulSp pOut ra rf lo hi) := rfl
  obtain ⟨cs7, st7, hB7, hL7, ⟨hPc7, hAg7, hMem7⟩, hEq⟩ :=
    runMulP2_7_sound env _ frame st437 mulP2Summary _ hM437 hRun
  rcases hMem7 with ⟨hR0V, _, _, _, _, _, hSep7⟩
  have hR1 : cs7.mem.r1 = .empty := congrArg MulP2Ckpt.r1 hEq
  have hR2 : cs7.mem.r2 = .empty := congrArg MulP2Ckpt.r2 hEq
  have hR3 : cs7.mem.r3 = .empty := congrArg MulP2Ckpt.r3 hEq
  have hR4 : cs7.mem.r4 = .empty := congrArg MulP2Ckpt.r4 hEq
  have hR5 : cs7.mem.r5 = .empty := congrArg MulP2Ckpt.r5 hEq
  have hR0B : cs7.mem.r0.base = mulSp := congrArg MulP2Ckpt.r0Base hEq
  have hR0S : cs7.mem.r0.size = 864 := congrArg MulP2Ckpt.r0Sz hEq
  have hR0D : (match cs7.mem.r0 with | .wordTree _ d _ _ => d | _ => 0) = 4 :=
    congrArg MulP2Ckpt.r0Depth hEq
  cases hR0 : cs7.mem.r0 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ => rw [hR0] at hR0D; cases hR0D
  | wordTree b0 d0 n0 t0 =>
    rw [hR0] at hR0B hR0S hR0D hR0V
    dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hR0B hR0S hR0D
    subst b0; subst d0
    have hn0 : n0 = 216 := by omega
    subst n0
    let sw : Nat → BitVec 32 := t0.get 4
    have hG : (match cs7.mem.r0 with | .wordTree _ d _ t => t.get d | _ => fun _ => 0#32) = sw := by
      rw [hR0]
    have hSepW : st7.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame := by
      unfold CryptoMemV2.asSep at hSep7
      rw [hR0, hR1, hR2, hR3, hR4, hR5] at hSep7
      unfold CryptoRegionV2.asSep at hSep7
      simp only [Std.ExtHashMap.sep_emp] at hSep7
      exact hSep7
    have c0 := mulP2Limb0_eq a b; have c1 := mulP2Limb1_eq a b; have c2 := mulP2Limb2_eq a b
    have c3 := mulP2Limb3_eq a b; have c4 := mulP2Limb4_eq a b; have c5 := mulP2Limb5_eq a b
    have c6 := mulP2Limb6_eq a b; have c7 := mulP2Limb7_eq a b; have c8 := mulP2Limb8_eq a b
    have c9 := mulP2Limb9_eq a b
    have hSw : ∀ idx,
        (match cs7.mem.r0 with | .wordTree _ d _ t => t.get d | _ => fun _ => 0#32) idx =
        sw idx := fun idx => congrFun hG idx
    refine ⟨st7, sw, hB7, hL7,
      hPc7.trans (congrArg pc64 (congrArg MulP2Ckpt.pc hEq)),
      ((hAg7 .sp).1.trans (congrArg MulP2Ckpt.sp hEq)).trans (BitVec.add_zero mulSp),
      (hAg7 .a0).1.trans (congrArg MulP2Ckpt.a0 hEq),
      ((hAg7 .a1).1.trans (congrArg MulP2Ckpt.a1 hEq)).trans
        (by dsimp only [mulP2Exp]; rw [BitVec.zero_add]),
      (hAg7 .ra).1.trans (congrArg MulP2Ckpt.ra hEq),
      ⟨hR0V.1, hR0V.2.1⟩, hSepW, ?_, ?_,
      (hSw 203).symm.trans (congrArg (fun x => x.saved.s11) hEq),
      (hSw 204).symm.trans (congrArg (fun x => x.saved.s10) hEq),
      (hSw 205).symm.trans (congrArg (fun x => x.saved.s9) hEq),
      (hSw 206).symm.trans (congrArg (fun x => x.saved.s8) hEq),
      (hSw 207).symm.trans (congrArg (fun x => x.saved.s7) hEq),
      (hSw 208).symm.trans (congrArg (fun x => x.saved.s6) hEq),
      (hSw 209).symm.trans (congrArg (fun x => x.saved.s5) hEq),
      (hSw 210).symm.trans (congrArg (fun x => x.saved.s4) hEq),
      (hSw 211).symm.trans (congrArg (fun x => x.saved.s3) hEq),
      (hSw 212).symm.trans (congrArg (fun x => x.saved.s2) hEq),
      (hSw 213).symm.trans (congrArg (fun x => x.saved.s1) hEq),
      (hSw 214).symm.trans (congrArg (fun x => x.saved.s0) hEq),
      (hSw 215).symm.trans (congrArg (fun x => x.saved.ra) hEq)⟩
    · intro ⟨kv, hkv⟩
      match kv with
      | 0 => exact ((hSw 182).symm.trans (congrArg (fun x => x.outLo.w0) hEq)).trans c0.1
      | 1 => exact ((hSw 184).symm.trans (congrArg (fun x => x.outLo.w1) hEq)).trans c1.1
      | 2 => exact ((hSw 186).symm.trans (congrArg (fun x => x.outLo.w2) hEq)).trans c2.1
      | 3 => exact ((hSw 188).symm.trans (congrArg (fun x => x.outLo.w3) hEq)).trans c3.1
      | 4 => exact ((hSw 190).symm.trans (congrArg (fun x => x.outLo.w4) hEq)).trans c4.1
      | 5 => exact ((hSw 192).symm.trans (congrArg (fun x => x.outLo.w5) hEq)).trans c5.1
      | 6 => exact ((hSw 194).symm.trans (congrArg (fun x => x.outLo.w6) hEq)).trans c6.1
      | 7 => exact ((hSw 196).symm.trans (congrArg (fun x => x.outLo.w7) hEq)).trans c7.1
      | 8 => exact ((hSw 198).symm.trans (congrArg (fun x => x.outLo.w8) hEq)).trans c8.1
      | 9 => exact ((hSw 200).symm.trans (congrArg (fun x => x.outLo.w9) hEq)).trans c9.1
    · intro ⟨kv, hkv⟩
      match kv with
      | 0 => exact ((hSw 183).symm.trans (congrArg (fun x => x.outHi.w0) hEq)).trans c0.2
      | 1 => exact ((hSw 185).symm.trans (congrArg (fun x => x.outHi.w1) hEq)).trans c1.2
      | 2 => exact ((hSw 187).symm.trans (congrArg (fun x => x.outHi.w2) hEq)).trans c2.2
      | 3 => exact ((hSw 189).symm.trans (congrArg (fun x => x.outHi.w3) hEq)).trans c3.2
      | 4 => exact ((hSw 191).symm.trans (congrArg (fun x => x.outHi.w4) hEq)).trans c4.2
      | 5 => exact ((hSw 193).symm.trans (congrArg (fun x => x.outHi.w5) hEq)).trans c5.2
      | 6 => exact ((hSw 195).symm.trans (congrArg (fun x => x.outHi.w6) hEq)).trans c6.2
      | 7 => exact ((hSw 197).symm.trans (congrArg (fun x => x.outHi.w7) hEq)).trans c7.2
      | 8 => exact ((hSw 199).symm.trans (congrArg (fun x => x.outHi.w8) hEq)).trans c8.2
      | 9 => exact ((hSw 201).symm.trans (congrArg (fun x => x.outHi.w9) hEq)).trans c9.2

/-! ## 3. Unconditional `fe2625_reduce` (`0x6000_f326`, 178 insns) & 15-Insn Epilogue -/

private noncomputable def tr_red_1a : List (BitVec 32 × Nat × Operation) := [
  (0x6000f326#32, 2, .ADDI .sp .sp (.int64 (-32))), (0x6000f328#32, 2, .SW .s0 ⟨.sp, (.int64 28)⟩),
  (0x6000f32a#32, 2, .SW .s1 ⟨.sp, (.int64 24)⟩), (0x6000f32c#32, 2, .SW .s2 ⟨.sp, (.int64 20)⟩),
  (0x6000f32e#32, 2, .SW .s3 ⟨.sp, (.int64 16)⟩), (0x6000f330#32, 2, .SW .s4 ⟨.sp, (.int64 12)⟩),
  (0x6000f332#32, 2, .SW .s5 ⟨.sp, (.int64 8)⟩), (0x6000f334#32, 2, .SW .s6 ⟨.sp, (.int64 4)⟩),
  (0x6000f336#32, 2, .SW .s7 ⟨.sp, (.int64 0)⟩), (0x6000f338#32, 4, .LW .a6 ⟨.a1, (.int64 0)⟩),
  (0x6000f33c#32, 2, .LW .a3 ⟨.a1, (.int64 4)⟩), (0x6000f33e#32, 4, .LW .t3 ⟨.a1, (.int64 8)⟩),
  (0x6000f342#32, 4, .LW .t0 ⟨.a1, (.int64 12)⟩), (0x6000f346#32, 4, .LW .a7 ⟨.a1, (.int64 32)⟩),
  (0x6000f34a#32, 2, .LW .a5 ⟨.a1, (.int64 36)⟩), (0x6000f34c#32, 4, .LW .t6 ⟨.a1, (.int64 40)⟩),
  (0x6000f350#32, 4, .LW .t1 ⟨.a1, (.int64 44)⟩), (0x6000f354#32, 4, .LW .t4 ⟨.a1, (.int64 16)⟩),
  (0x6000f358#32, 4, .LW .t2 ⟨.a1, (.int64 20)⟩), (0x6000f35c#32, 4, .LW .s2 ⟨.a1, (.int64 24)⟩),
  (0x6000f360#32, 4, .LW .t5 ⟨.a1, (.int64 28)⟩), (0x6000f364#32, 4, .SLLI .a2 .a3 6),
  (0x6000f368#32, 4, .SRLI .s0 .a6 26), (0x6000f36c#32, 2, .SRLI .a3 .a3 26),
  (0x6000f36e#32, 4, .SLLI .s1 .a5 6), (0x6000f372#32, 4, .SRLI .a4 .a7 26),
  (0x6000f376#32, 2, .SRLI .a5 .a5 26), (0x6000f378#32, 4, .OR .s3 .s0 .a2),
  (0x6000f37c#32, 2, .ADD .a3 .a3 .t0), (0x6000f37e#32, 2, .OR .a4 .a4 .s1),
  (0x6000f380#32, 2, .ADD .a5 .a5 .t1), (0x6000f382#32, 2, .LW .s0 ⟨.a1, (.int64 48)⟩),
  (0x6000f384#32, 4, .LW .s5 ⟨.a1, (.int64 52)⟩), (0x6000f388#32, 4, .LW .s6 ⟨.a1, (.int64 56)⟩),
  (0x6000f38c#32, 4, .LW .s4 ⟨.a1, (.int64 60)⟩), (0x6000f390#32, 4, .ADD .t0 .t3 .s3),
  (0x6000f394#32, 4, .ADD .t1 .t6 .a4), (0x6000f398#32, 4, .SLTU .a4 .t0 .t3),
  (0x6000f39c#32, 4, .SLTU .s1 .t1 .t6), (0x6000f3a0#32, 2, .ADD .a4 .a4 .a3),
  (0x6000f3a2#32, 4, .SRLI .a2 .t0 25), (0x6000f3a6#32, 2, .ADD .a5 .a5 .s1)
] -- 42 insns

private noncomputable def tr_red_1b : List (BitVec 32 × Nat × Operation) := [
  (0x6000f3a8#32, 4, .SLLI .a3 .a4 7), (0x6000f3ac#32, 2, .OR .a2 .a2 .a3),
  (0x6000f3ae#32, 4, .SRLI .a3 .t1 25), (0x6000f3b2#32, 2, .SRLI .a4 .a4 25),
  (0x6000f3b4#32, 2, .ADD .a4 .a4 .t2), (0x6000f3b6#32, 4, .SLLI .s1 .a5 7),
  (0x6000f3ba#32, 2, .SRLI .a5 .a5 25), (0x6000f3bc#32, 2, .OR .a3 .a3 .s1),
  (0x6000f3be#32, 2, .ADD .a5 .a5 .s5), (0x6000f3c0#32, 4, .ADD .t2 .t4 .a2),
  (0x6000f3c4#32, 4, .ADD .t6 .s0 .a3), (0x6000f3c8#32, 4, .SLTU .a2 .t2 .t4),
  (0x6000f3cc#32, 4, .SLTU .s1 .t6 .s0), (0x6000f3d0#32, 4, .SRLI .s0 .t2 26),
  (0x6000f3d4#32, 4, .SRLI .a3 .t6 26), (0x6000f3d8#32, 2, .ADD .a2 .a2 .a4),
  (0x6000f3da#32, 2, .ADD .a5 .a5 .s1), (0x6000f3dc#32, 4, .SLLI .a4 .a2 6),
  (0x6000f3e0#32, 2, .SRLI .a2 .a2 26), (0x6000f3e2#32, 4, .SLLI .s1 .a5 6),
  (0x6000f3e6#32, 2, .SRLI .a5 .a5 26), (0x6000f3e8#32, 2, .OR .a4 .a4 .s0),
  (0x6000f3ea#32, 2, .ADD .a2 .a2 .t5), (0x6000f3ec#32, 2, .OR .a3 .a3 .s1),
  (0x6000f3ee#32, 2, .ADD .s4 .s4 .a5), (0x6000f3f0#32, 4, .ADD .s5 .s2 .a4),
  (0x6000f3f4#32, 4, .ADD .s3 .s6 .a3), (0x6000f3f8#32, 4, .SLTU .a3 .s5 .s2),
  (0x6000f3fc#32, 4, .SLTU .a4 .s3 .s6), (0x6000f400#32, 4, .SRLI .a5 .s5 25),
  (0x6000f404#32, 4, .SRLI .s1 .s3 25), (0x6000f408#32, 2, .ADD .a2 .a2 .a3),
  (0x6000f40a#32, 2, .ADD .s4 .s4 .a4), (0x6000f40c#32, 4, .SLLI .a3 .a2 7),
  (0x6000f410#32, 4, .SLLI .a4 .s4 7), (0x6000f414#32, 4, .OR .t3 .a5 .a3),
  (0x6000f418#32, 4, .OR .t4 .s1 .a4)
] -- 37 insns

private noncomputable def tr_red_2a : List (BitVec 32 × Nat × Operation) := [
  (0x6000f41c#32, 4, .LW .s6 ⟨.a1, (.int64 64)⟩), (0x6000f420#32, 2, .LW .a4 ⟨.a1, (.int64 68)⟩),
  (0x6000f422#32, 4, .LW .s2 ⟨.a1, (.int64 72)⟩), (0x6000f426#32, 4, .LW .t5 ⟨.a1, (.int64 76)⟩),
  (0x6000f42a#32, 4, .SRLI .s0 .s4 25), (0x6000f42e#32, 4, .ADD .s4 .a4 .s0),
  (0x6000f432#32, 4, .LUI .a4 (.int64 0x4000)), (0x6000f436#32, 2, .ADDI .a4 .a4 (.int64 (-1))),
  (0x6000f438#32, 4, .AND .a3 .a7 .a4), (0x6000f43c#32, 2, .SRLI .a2 .a2 25),
  (0x6000f43e#32, 4, .ADD .s1 .a3 .t3), (0x6000f442#32, 4, .ADD .s7 .s6 .t4),
  (0x6000f446#32, 4, .SLTU .a3 .s1 .a3), (0x6000f44a#32, 4, .SLTU .s0 .s7 .s6),
  (0x6000f44e#32, 2, .ADD .a2 .a2 .a3), (0x6000f450#32, 4, .SRLI .a3 .s1 26),
  (0x6000f454#32, 2, .ADD .s0 .s0 .s4), (0x6000f456#32, 4, .SRLI .a5 .s7 26),
  (0x6000f45a#32, 2, .SLLI .a2 .a2 6), (0x6000f45c#32, 4, .OR .s4 .a3 .a2),
  (0x6000f460#32, 4, .SLLI .a3 .s0 6), (0x6000f464#32, 4, .OR .s6 .a5 .a3),
  (0x6000f468#32, 4, .LUI .a5 (.int64 0x2000)), (0x6000f46c#32, 4, .SRLI .t3 .s0 26),
  (0x6000f470#32, 2, .ADD .t3 .t3 .t5), (0x6000f472#32, 2, .ADDI .t5 .x0 (.int64 19)),
  (0x6000f474#32, 2, .ADDI .a5 .a5 (.int64 (-1))), (0x6000f476#32, 4, .AND .t4 .a6 .a4),
  (0x6000f47a#32, 4, .AND .a7 .t0 .a5), (0x6000f47e#32, 4, .AND .s0 .t1 .a5),
  (0x6000f482#32, 4, .AND .a6 .t2 .a4), (0x6000f486#32, 4, .AND .a2 .t6 .a4),
  (0x6000f48a#32, 4, .AND .t0 .s5 .a5), (0x6000f48e#32, 4, .AND .a3 .s3 .a5),
  (0x6000f492#32, 4, .SW .a6 ⟨.a1, (.int64 16)⟩), (0x6000f496#32, 4, .SW .x0 ⟨.a1, (.int64 20)⟩),
  (0x6000f49a#32, 4, .SW .t0 ⟨.a1, (.int64 24)⟩), (0x6000f49e#32, 4, .SW .x0 ⟨.a1, (.int64 28)⟩),
  (0x6000f4a2#32, 2, .SW .a2 ⟨.a1, (.int64 48)⟩), (0x6000f4a4#32, 4, .SW .x0 ⟨.a1, (.int64 52)⟩),
  (0x6000f4a8#32, 2, .SW .a3 ⟨.a1, (.int64 56)⟩), (0x6000f4aa#32, 4, .SW .x0 ⟨.a1, (.int64 60)⟩),
  (0x6000f4ae#32, 2, .AND .s1 .s1 .a4), (0x6000f4b0#32, 4, .AND .t1 .s7 .a4),
  (0x6000f4b4#32, 2, .ADD .s4 .s4 .s0), (0x6000f4b6#32, 2, .ADD .s6 .s6 .s2),
  (0x6000f4b8#32, 4, .SLTU .t6 .s4 .s0), (0x6000f4bc#32, 4, .SLTU .t2 .s6 .s2),
  (0x6000f4c0#32, 4, .AND .a5 .s6 .a5)
] -- 49 insns

private noncomputable def tr_red_2b : List (BitVec 32 × Nat × Operation) := [
  (0x6000f4c4#32, 4, .SRLI .s0 .s6 25), (0x6000f4c8#32, 2, .SW .s1 ⟨.a0, (.int64 16)⟩),
  (0x6000f4ca#32, 4, .SW .s4 ⟨.a0, (.int64 20)⟩), (0x6000f4ce#32, 2, .SW .a2 ⟨.a0, (.int64 24)⟩),
  (0x6000f4d0#32, 2, .SW .a3 ⟨.a0, (.int64 28)⟩), (0x6000f4d2#32, 2, .SW .s1 ⟨.a1, (.int64 32)⟩),
  (0x6000f4d4#32, 4, .SW .x0 ⟨.a1, (.int64 36)⟩), (0x6000f4d8#32, 4, .SW .s4 ⟨.a1, (.int64 40)⟩),
  (0x6000f4dc#32, 4, .SW .t6 ⟨.a1, (.int64 44)⟩), (0x6000f4e0#32, 2, .ADD .t2 .t2 .t3),
  (0x6000f4e2#32, 4, .SW .t1 ⟨.a1, (.int64 64)⟩), (0x6000f4e6#32, 4, .SW .x0 ⟨.a1, (.int64 68)⟩),
  (0x6000f4ea#32, 2, .SW .a5 ⟨.a1, (.int64 72)⟩), (0x6000f4ec#32, 4, .SW .x0 ⟨.a1, (.int64 76)⟩),
  (0x6000f4f0#32, 4, .SLLI .a2 .t2 7), (0x6000f4f4#32, 4, .SRLI .a3 .t2 25),
  (0x6000f4f8#32, 2, .OR .a2 .a2 .s0), (0x6000f4fa#32, 4, .MUL .a3 .a3 .t5),
  (0x6000f4fe#32, 4, .MULHU .s1 .a2 .t5), (0x6000f502#32, 4, .MUL .a2 .a2 .t5),
  (0x6000f506#32, 2, .ADD .a3 .a3 .s1), (0x6000f508#32, 2, .ADD .t4 .t4 .a2),
  (0x6000f50a#32, 4, .SLTU .a2 .t4 .a2), (0x6000f50e#32, 4, .SRLI .s1 .t4 26),
  (0x6000f512#32, 4, .AND .a4 .t4 .a4), (0x6000f516#32, 2, .ADD .a2 .a2 .a3),
  (0x6000f518#32, 2, .SLLI .a2 .a2 6), (0x6000f51a#32, 2, .OR .a2 .a2 .s1),
  (0x6000f51c#32, 2, .ADD .a7 .a7 .a2), (0x6000f51e#32, 4, .SLTU .a2 .a7 .a2),
  (0x6000f522#32, 2, .SW .a4 ⟨.a0, (.int64 0)⟩), (0x6000f524#32, 4, .SW .a7 ⟨.a0, (.int64 4)⟩),
  (0x6000f528#32, 4, .SW .a6 ⟨.a0, (.int64 8)⟩), (0x6000f52c#32, 4, .SW .t0 ⟨.a0, (.int64 12)⟩),
  (0x6000f530#32, 2, .SW .a4 ⟨.a1, (.int64 0)⟩), (0x6000f532#32, 4, .SW .x0 ⟨.a1, (.int64 4)⟩),
  (0x6000f536#32, 4, .SW .a7 ⟨.a1, (.int64 8)⟩), (0x6000f53a#32, 2, .SW .a2 ⟨.a1, (.int64 12)⟩),
  (0x6000f53c#32, 4, .SW .t1 ⟨.a0, (.int64 32)⟩), (0x6000f540#32, 2, .SW .a5 ⟨.a0, (.int64 36)⟩),
  (0x6000f542#32, 2, .LW .s0 ⟨.sp, (.int64 28)⟩), (0x6000f544#32, 2, .LW .s1 ⟨.sp, (.int64 24)⟩),
  (0x6000f546#32, 2, .LW .s2 ⟨.sp, (.int64 20)⟩), (0x6000f548#32, 2, .LW .s3 ⟨.sp, (.int64 16)⟩),
  (0x6000f54a#32, 2, .LW .s4 ⟨.sp, (.int64 12)⟩), (0x6000f54c#32, 2, .LW .s5 ⟨.sp, (.int64 8)⟩),
  (0x6000f54e#32, 2, .LW .s6 ⟨.sp, (.int64 4)⟩), (0x6000f550#32, 2, .LW .s7 ⟨.sp, (.int64 0)⟩),
  (0x6000f552#32, 2, .ADDI .sp .sp (.int64 32))
] -- 49 insns

private theorem chk_red_1a : boot0CheckTrace tr_red_1a := by decide
private theorem chk_red_1b : boot0CheckTrace tr_red_1b := by decide
private theorem chk_red_2a : boot0CheckTrace tr_red_2a := by decide
private theorem chk_red_2b : boot0CheckTrace tr_red_2b := by decide
private theorem boot0_red_ret :
    boot0FetchDecode 0x6000_f554#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure RedH1aRegs where
  r_t0 : BitVec 32
  r_a4 : BitVec 32
  r_a2 : BitVec 32
  r_t1 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_t4 : BitVec 32
  r_t2 : BitVec 32
  r_s2 : BitVec 32
  r_t5 : BitVec 32
  r_s0 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s4 : BitVec 32

private structure RedH1aCkpt where
  pc       : BitVec 32
  sp       : BitVec 32
  a0       : BitVec 32
  a1       : BitVec 32
  ra       : BitVec 32
  regs     : RedH1aRegs
  r0Base   : BitVec 32
  r0Sz     : Nat
  r0IsWord : Bool
  r1       : CryptoRegionV2
  r2       : CryptoRegionV2
  r3       : CryptoRegionV2
  r4       : CryptoRegionV2
  r5       : CryptoRegionV2

private noncomputable def runRedH2 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_red_2a cs0 with
  | none => none
  | some cs1 => cryptoSymTraceV2 tr_red_2b cs1

private theorem runRedH2_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runRedH2 cs0).map summary = some exp) :
    ∃ (cs2 : CryptoSymStateV2) (st2 : MmioState 32),
      Boot0Steps env 98 st0 st2 ∧ st2.mmioLog = st0.mmioLog ∧
      cs2.Matches frame st2 ∧ summary cs2 = exp := by
  obtain ⟨cs2, hR, hEq⟩ := option_map_some_exists hRun
  unfold runRedH2 at hR
  cases h1 : cryptoSymTraceV2 tr_red_2a cs0 with
  | none => rw [h1] at hR; cases hR
  | some cs1 =>
    rw [h1] at hR; dsimp only at hR
    obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_red_2a chk_red_2a hMatch h1
    obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_red_2b chk_red_2b hM1 hR
    exact ⟨cs2, st2, hB1.trans hB2, hL2.trans hL1, hM2, hEq⟩

private structure RedMid12 where
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t6 : BitVec 32
  r_s5 : BitVec 32
  r_a2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32

private structure RedMidCkpt where
  pc  : BitVec 32
  sp  : BitVec 32
  a0  : BitVec 32
  a1  : BitVec 32
  ra  : BitVec 32
  mid : RedMid12
  mem : CryptoMemV2

private structure RedCkpt where
  pc       : BitVec 32
  sp       : BitVec 32
  ra       : BitVec 32
  out      : MulLimbs10
  r0Base   : BitVec 32
  r0Sz     : Nat
  r0IsWord : Bool
  r1Base   : BitVec 32
  r1Sz     : Nat
  r1IsWord : Bool
  r2Base   : BitVec 32
  r2Sz     : Nat
  r2IsWord : Bool
  r3       : CryptoRegionV2
  r4       : CryptoRegionV2
  r5       : CryptoRegionV2

private noncomputable def redH1aExp (inW : Nat → BitVec 32) : RedH1aRegs :=
  let e0 := inW 2 + ((inW 0).ushiftRight 26 ||| (inW 1 <<< 6))
  let e1 := inW 10 + ((inW 8).ushiftRight 26 ||| (inW 9 <<< 6))
  let e2 := (if e0.ult (inW 2) then 1#32 else 0#32) + ((inW 1).ushiftRight 26 + inW 3)
  let e3 := ((inW 9).ushiftRight 26 + inW 11) + (if e1.ult (inW 10) then 1#32 else 0#32)
  { r_t0 := e0, r_a4 := e2, r_a2 := e0.ushiftRight 25, r_t1 := e1, r_a5 := e3,
    r_a6 := inW 0, r_a7 := inW 8, r_t4 := inW 4, r_t2 := inW 5, r_s2 := inW 6,
    r_t5 := inW 7, r_s0 := inW 12, r_s5 := inW 13, r_s6 := inW 14, r_s4 := inW 15 }

private noncomputable def redH1aSpec (L : Fin 10 → BitVec 64) : RedH1aRegs :=
  let l0 := L (f10 0); let l1 := L (f10 1); let l2 := L (f10 2); let l3 := L (f10 3)
  let l4 := L (f10 4); let l5 := L (f10 5); let l6 := L (f10 6); let l7 := L (f10 7)
  let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
  { r_t0 := u64Lo l1_1, r_a4 := u64Hi l1_1, r_a2 := (u64Lo l1_1).ushiftRight 25,
    r_t1 := u64Lo l5_1, r_a5 := u64Hi l5_1, r_a6 := u64Lo l0, r_a7 := u64Lo l4,
    r_t4 := u64Lo l2, r_t2 := u64Hi l2, r_s2 := u64Lo l3, r_t5 := u64Hi l3,
    r_s0 := u64Lo l6, r_s5 := u64Hi l6, r_s6 := u64Lo l7, r_s4 := u64Hi l7 }

private theorem redH1aExp_eq_spec (L : Fin 10 → BitVec 64) (inW : Nat → BitVec 32)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i)) :
    redH1aExp inW = redH1aSpec L := by
  have i0 := hLo (f10 0); have i1 := hHi (f10 0); have i2 := hLo (f10 1); have i3 := hHi (f10 1)
  have i4 := hLo (f10 2); have i5 := hHi (f10 2); have i6 := hLo (f10 3); have i7 := hHi (f10 3)
  have i8 := hLo (f10 4); have i9 := hHi (f10 4); have i10 := hLo (f10 5); have i11 := hHi (f10 5)
  have i12 := hLo (f10 6); have i13 := hHi (f10 6); have i14 := hLo (f10 7); have i15 := hHi (f10 7)
  dsimp only at i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15
  dsimp only [redH1aExp, redH1aSpec]
  let l0 := L (f10 0); let l1 := L (f10 1); let l4 := L (f10 4); let l5 := L (f10 5)
  let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
  have hAddHiC : ∀ x y : BitVec 64,
      (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
        u64Hi (x + y) := fun x y => by rw [BitVec.add_comm (u64Hi y)]; exact u64_add_hi_l2 x y
  have hAddHiR : ∀ x y : BitVec 64,
      (u64Hi y + u64Hi x) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
        u64Hi (x + y) := fun x y => by rw [BitVec.add_comm]; exact hAddHiC x y
  have he0 : inW 2 + ((inW 0).ushiftRight 26 ||| (inW 1 <<< 6)) = u64Lo l1_1 := by
    rw [i0, i1, i2, u64_shr_lo_m2 l0 26 (by decide) (by decide), u64_add_lo_m2]
  have he1 : inW 10 + ((inW 8).ushiftRight 26 ||| (inW 9 <<< 6)) = u64Lo l5_1 := by
    rw [i8, i9, i10, u64_shr_lo_m2 l4 26 (by decide) (by decide), u64_add_lo_m2]
  have he2 : (if (u64Lo l1_1).ult (inW 2) then 1#32 else 0#32) +
      ((inW 1).ushiftRight 26 + inW 3) = u64Hi l1_1 := by
    rw [← he0, i0, i1, i2, i3, u64_shr_lo_m2 l0 26 (by decide) (by decide),
        u64_shr_hi_m2 l0 26 (by decide), hAddHiC]
  have he3 : ((inW 9).ushiftRight 26 + inW 11) +
      (if (u64Lo l5_1).ult (inW 10) then 1#32 else 0#32) = u64Hi l5_1 := by
    rw [← he1, i8, i9, i10, i11, u64_shr_lo_m2 l4 26 (by decide) (by decide),
        u64_shr_hi_m2 l4 26 (by decide), hAddHiR]
  simp only [RedH1aRegs.mk.injEq]
  refine ⟨he0, ?_, by rw [he0], he1, ?_, i0, i8, i4, i5, i6, i7, i12, i13, i14, i15⟩
  · rw [he0]; exact he2
  · rw [he1]; exact he3

private noncomputable def redH1bExp (m : RedH1aRegs) : RedMid12 :=
  let e4 := m.r_t4 + (m.r_a2 ||| (m.r_a4 <<< 7))
  let e5 := m.r_s0 + (m.r_t1.ushiftRight 25 ||| (m.r_a5 <<< 7))
  let e6 := (if e4.ult m.r_t4 then 1#32 else 0#32) + (m.r_a4.ushiftRight 25 + m.r_t2)
  let e7 := (m.r_a5.ushiftRight 25 + m.r_s5) + (if e5.ult m.r_s0 then 1#32 else 0#32)
  let e8 := m.r_s2 + ((e6 <<< 6) ||| e4.ushiftRight 26)
  let e9 := m.r_s6 + (e5.ushiftRight 26 ||| (e7 <<< 6))
  let e10 := (e6.ushiftRight 26 + m.r_t5) + (if e8.ult m.r_s2 then 1#32 else 0#32)
  let e11 := (m.r_s4 + e7.ushiftRight 26) + (if e9.ult m.r_s6 then 1#32 else 0#32)
  { r_a6 := m.r_a6, r_a7 := m.r_a7, r_t0 := m.r_t0, r_t1 := m.r_t1, r_t2 := e4, r_t6 := e5,
    r_s5 := e8, r_a2 := e10, r_s3 := e9, r_s4 := e11,
    r_t3 := e8.ushiftRight 25 ||| (e10 <<< 7), r_t4 := e9.ushiftRight 25 ||| (e11 <<< 7) }

private noncomputable def redMidSpec (L : Fin 10 → BitVec 64) : RedMid12 :=
  let l0 := L (f10 0); let l1 := L (f10 1); let l2 := L (f10 2); let l3 := L (f10 3)
  let l4 := L (f10 4); let l5 := L (f10 5); let l6 := L (f10 6); let l7 := L (f10 7)
  let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
  let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
  let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
  { r_a6 := u64Lo l0, r_a7 := u64Lo l4, r_t0 := u64Lo l1_1, r_t1 := u64Lo l5_1,
    r_t2 := u64Lo l2_1, r_t6 := u64Lo l6_1, r_s5 := u64Lo l3_1, r_a2 := u64Hi l3_1,
    r_s3 := u64Lo l7_1, r_s4 := u64Hi l7_1,
    r_t3 := u64Lo (l3_1.ushiftRight 25), r_t4 := u64Lo (l7_1.ushiftRight 25) }

private theorem redH1bExp_eq_spec (L : Fin 10 → BitVec 64) :
    redH1bExp (redH1aSpec L) = redMidSpec L := by
  dsimp only [redH1bExp, redH1aSpec, redMidSpec]
  let l0 := L (f10 0); let l1 := L (f10 1); let l2 := L (f10 2); let l3 := L (f10 3)
  let l4 := L (f10 4); let l5 := L (f10 5); let l6 := L (f10 6); let l7 := L (f10 7)
  let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
  let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
  let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
  have hAddHiC : ∀ x y : BitVec 64,
      (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
        u64Hi (x + y) := fun x y => by rw [BitVec.add_comm (u64Hi y)]; exact u64_add_hi_l2 x y
  have hAddHiR : ∀ x y : BitVec 64,
      (u64Hi y + u64Hi x) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
        u64Hi (x + y) := fun x y => by rw [BitVec.add_comm]; exact hAddHiC x y
  have hAddHiRR : ∀ x y : BitVec 64,
      (u64Hi x + u64Hi y) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
        u64Hi (x + y) := fun x y => by rw [BitVec.add_comm]; exact u64_add_hi_l2 x y
  have he4 : u64Lo l2 + ((u64Lo l1_1).ushiftRight 25 ||| (u64Hi l1_1 <<< 7)) = u64Lo l2_1 := by
    rw [u64_shr_lo_m2 l1_1 25 (by decide) (by decide), u64_add_lo_m2]
  have he5 : u64Lo l6 + ((u64Lo l5_1).ushiftRight 25 ||| (u64Hi l5_1 <<< 7)) = u64Lo l6_1 := by
    rw [u64_shr_lo_m2 l5_1 25 (by decide) (by decide), u64_add_lo_m2]
  have he6 : (if (u64Lo l2_1).ult (u64Lo l2) then 1#32 else 0#32) +
      ((u64Hi l1_1).ushiftRight 25 + u64Hi l2) = u64Hi l2_1 := by
    rw [← he4, u64_shr_lo_m2 l1_1 25 (by decide) (by decide),
        u64_shr_hi_m2 l1_1 25 (by decide), hAddHiC]
  have he7 : ((u64Hi l5_1).ushiftRight 25 + u64Hi l6) +
      (if (u64Lo l6_1).ult (u64Lo l6) then 1#32 else 0#32) = u64Hi l6_1 := by
    rw [← he5, u64_shr_lo_m2 l5_1 25 (by decide) (by decide),
        u64_shr_hi_m2 l5_1 25 (by decide), hAddHiR]
  have he8 : u64Lo l3 + ((u64Hi l2_1 <<< 6) ||| (u64Lo l2_1).ushiftRight 26) = u64Lo l3_1 := by
    rw [u64_shr_lo'_m2 l2_1 26 (by decide) (by decide), u64_add_lo_m2]
  have he9 : u64Lo l7 + ((u64Lo l6_1).ushiftRight 26 ||| (u64Hi l6_1 <<< 6)) = u64Lo l7_1 := by
    rw [u64_shr_lo_m2 l6_1 26 (by decide) (by decide), u64_add_lo_m2]
  have he10 : ((u64Hi l2_1).ushiftRight 26 + u64Hi l3) +
      (if (u64Lo l3_1).ult (u64Lo l3) then 1#32 else 0#32) = u64Hi l3_1 := by
    rw [← he8, u64_shr_lo'_m2 l2_1 26 (by decide) (by decide),
        u64_shr_hi_m2 l2_1 26 (by decide), hAddHiR]
  have he11 : (u64Hi l7 + (u64Hi l6_1).ushiftRight 26) +
      (if (u64Lo l7_1).ult (u64Lo l7) then 1#32 else 0#32) = u64Hi l7_1 := by
    rw [← he9, u64_shr_lo_m2 l6_1 26 (by decide) (by decide),
        u64_shr_hi_m2 l6_1 26 (by decide), hAddHiRR]
  simp only [RedMid12.mk.injEq]
  refine ⟨trivial, trivial, trivial, trivial, he4, he5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he4, he6]; exact he8
  · rw [he4, he6, he8]; exact he10
  · rw [he5, he7]; exact he9
  · rw [he5, he7, he9]; exact he11
  · rw [he4, he6, he8, he10]; exact u64_shr_lo_m2 l3_1 25 (by decide) (by decide)
  · rw [he5, he7, he9, he11]; exact u64_shr_lo_m2 l7_1 25 (by decide) (by decide)

private noncomputable def redH2ExpLimbs (m : RedMid12) (inW : Nat → BitVec 32) : MulLimbs10 :=
  let e12 := m.r_a7 &&& 0x03ffffff#32
  let e13 := e12 + m.r_t3
  let e14 := inW 16 + m.r_t4
  let e15 := (if e14.ult (inW 16) then 1#32 else 0#32) + (inW 17 + m.r_s4.ushiftRight 25)
  let e16 := (e14.ushiftRight 26 ||| (e15 <<< 6)) + inW 18
  let e17 := (if e16.ult (inW 18) then 1#32 else 0#32) + (e15.ushiftRight 26 + inW 19)
  let e18 := (e17 <<< 7) ||| e16.ushiftRight 25
  let e19 := e18 * 19#32
  let e20 := (m.r_a6 &&& 0x03ffffff#32) + e19
  { w0 := e20 &&& 0x03ffffff#32,
    w1 := (m.r_t0 &&& 0x01ffffff#32) +
      ((((if e20.ult e19 then 1#32 else 0#32) +
        (e17.ushiftRight 25 * 19#32 + rvMulhu e18 19#32)) <<< 6) ||| e20.ushiftRight 26),
    w2 := m.r_t2 &&& 0x03ffffff#32,
    w3 := m.r_s5 &&& 0x01ffffff#32,
    w4 := e13 &&& 0x03ffffff#32,
    w5 := (e13.ushiftRight 26 |||
      ((m.r_a2.ushiftRight 25 + (if e13.ult e12 then 1#32 else 0#32)) <<< 6)) +
      (m.r_t1 &&& 0x01ffffff#32),
    w6 := m.r_t6 &&& 0x03ffffff#32,
    w7 := m.r_s3 &&& 0x01ffffff#32,
    w8 := e14 &&& 0x03ffffff#32,
    w9 := e16 &&& 0x01ffffff#32 }

private theorem redH2ExpLimbs_eq_spec (L : Fin 10 → BitVec 64) (inW : Nat → BitVec 32)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i)) :
    let r := redH2ExpLimbs (redMidSpec L) inW
    r.w0 = dalekReduceSpec63 L (f10 0) ∧ r.w1 = dalekReduceSpec63 L (f10 1) ∧
    r.w2 = dalekReduceSpec63 L (f10 2) ∧ r.w3 = dalekReduceSpec63 L (f10 3) ∧
    r.w4 = dalekReduceSpec63 L (f10 4) ∧ r.w5 = dalekReduceSpec63 L (f10 5) ∧
    r.w6 = dalekReduceSpec63 L (f10 6) ∧ r.w7 = dalekReduceSpec63 L (f10 7) ∧
    r.w8 = dalekReduceSpec63 L (f10 8) ∧ r.w9 = dalekReduceSpec63 L (f10 9) := by
  have i16 := hLo (f10 8); have i17 := hHi (f10 8)
  have i18 := hLo (f10 9); have i19 := hHi (f10 9)
  dsimp only at i16 i17 i18 i19
  dsimp only [redH2ExpLimbs, redMidSpec, dalekReduceSpec63]
  let l0 := L (f10 0); let l1 := L (f10 1); let l2 := L (f10 2); let l3 := L (f10 3)
  let l4 := L (f10 4); let l5 := L (f10 5); let l6 := L (f10 6); let l7 := L (f10 7)
  let l8 := L (f10 8); let l9 := L (f10 9)
  let l0_1 := l0 &&& 0x03ffffff#64; let l1_1 := l1 + l0.ushiftRight 26
  let l4_1 := l4 &&& 0x03ffffff#64; let l5_1 := l5 + l4.ushiftRight 26
  let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
  let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
  let l4_2 := l4_1 + l3_1.ushiftRight 25; let l8_1 := l8 + l7_1.ushiftRight 25
  let l9_1 := l9 + l8_1.ushiftRight 26
  let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  have hAddHiC : ∀ x y : BitVec 64,
      (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
        u64Hi (x + y) := fun x y => by rw [BitVec.add_comm (u64Hi y)]; exact u64_add_hi_l2 x y
  have he12 : u64Lo l4 &&& 0x03ffffff#32 = u64Lo l4_1 := u64_and_m26_m2 l4
  have he13 : u64Lo l4_1 + u64Lo (l3_1.ushiftRight 25) = u64Lo l4_2 := u64_add_lo_m2 _ _
  have he14 : inW 16 + u64Lo (l7_1.ushiftRight 25) = u64Lo l8_1 := by rw [i16, u64_add_lo_m2]
  have he15 : (if (u64Lo l8_1).ult (inW 16) then 1#32 else 0#32) +
      (inW 17 + (u64Hi l7_1).ushiftRight 25) = u64Hi l8_1 := by
    rw [← he14, i16, i17, u64_shr_hi_m2 l7_1 25 (by decide), u64_add_hi_l2]
  have he16 : ((u64Lo l8_1).ushiftRight 26 ||| (u64Hi l8_1 <<< 6)) + inW 18 = u64Lo l9_1 := by
    rw [i18, u64_shr_lo_m2 l8_1 26 (by decide) (by decide), BitVec.add_comm, u64_add_lo_m2]
  have he17 : (if (u64Lo l9_1).ult (inW 18) then 1#32 else 0#32) +
      ((u64Hi l8_1).ushiftRight 26 + inW 19) = u64Hi l9_1 := by
    rw [← he16, i18, i19, u64_shr_lo_m2 l8_1 26 (by decide) (by decide),
        u64_shr_hi_m2 l8_1 26 (by decide), BitVec.add_comm (u64Lo (l8_1.ushiftRight 26)), hAddHiC]
  have he18 : (u64Hi l9_1 <<< 7) ||| (u64Lo l9_1).ushiftRight 25 = u64Lo (l9_1.ushiftRight 25) :=
    u64_shr_lo'_m2 l9_1 25 (by decide) (by decide)
  have he19 : u64Lo (l9_1.ushiftRight 25) * 19#32 = u64Lo (l9_1.ushiftRight 25 * 19#64) :=
    u64_mul_lo_19_m2 (l9_1.ushiftRight 25)
  have he20 : (u64Lo l0 &&& 0x03ffffff#32) + u64Lo (l9_1.ushiftRight 25 * 19#64) = u64Lo l0_2 := by
    rw [u64_and_m26_m2 l0]; exact u64_add_lo_m2 l0_1 _
  have h42hi : (u64Hi l3_1).ushiftRight 25 +
      (if (u64Lo l4_2).ult (u64Lo l4_1) then 1#32 else 0#32) = u64Hi l4_2 := by
    have h1 := u64_add_hi_l2 l4_1 (l3_1.ushiftRight 25)
    rw [u64_and_m26_hi_m2 l4, BitVec.zero_add, BitVec.add_comm] at h1
    simp only [u64_add_lo_m2, ← u64_shr_hi_m2 l3_1 25 (by decide)] at h1
    exact h1
  have h02hi : (if (u64Lo l0_2).ult (u64Lo (l9_1.ushiftRight 25 * 19#64)) then 1#32 else 0#32) +
      ((u64Hi l9_1).ushiftRight 25 * 19#32 + rvMulhu (u64Lo (l9_1.ushiftRight 25)) 19#32) =
      u64Hi l0_2 := by
    rw [u64_shr_hi_m2 l9_1 25 (by decide), u64_mul_hi_19_m2 (l9_1.ushiftRight 25)]
    have h1 := u64_add_hi_r2 l0_1 (l9_1.ushiftRight 25 * 19#64)
    rw [u64_and_m26_hi_m2 l0, BitVec.zero_add, BitVec.add_comm] at h1
    simp only [u64_add_lo_m2] at h1
    exact h1
  refine ⟨?_, ?_, u64_and_m26_m2 l2_1, u64_and_m25_m2 l3_1, ?_, ?_,
          u64_and_m26_m2 l6_1, u64_and_m25_m2 l7_1, ?_, ?_⟩
  · change ((u64Lo l0 &&& 0x03ffffff#32) + _) &&& 0x03ffffff#32 = u64Lo (l0_2 &&& 0x03ffffff#64)
    rw [he14, he15, he16, he17, he18, he19, he20]; exact u64_and_m26_m2 l0_2
  · change (u64Lo l1_1 &&& 0x01ffffff#32) + _ =
      u64Lo ((l1_1 &&& 0x01ffffff#64) + l0_2.ushiftRight 26)
    rw [he14, he15, he16, he17, he18, he19, he20, h02hi,
        u64_shr_lo'_m2 l0_2 26 (by decide) (by decide), u64_and_m25_m2 l1_1, u64_add_lo_m2]
  · change ((u64Lo l4 &&& 0x03ffffff#32) + _) &&& 0x03ffffff#32 = u64Lo (l4_2 &&& 0x03ffffff#64)
    rw [he12, he13]; exact u64_and_m26_m2 l4_2
  · change _ + (u64Lo l5_1 &&& 0x01ffffff#32) =
      u64Lo ((l5_1 &&& 0x01ffffff#64) + l4_2.ushiftRight 26)
    rw [he12, he13, h42hi, u64_shr_lo_m2 l4_2 26 (by decide) (by decide),
        u64_and_m25_m2 l5_1, BitVec.add_comm, u64_add_lo_m2]
  · change (inW 16 + u64Lo (l7_1.ushiftRight 25)) &&& 0x03ffffff#32 = u64Lo (l8_1 &&& 0x03ffffff#64)
    rw [he14]; exact u64_and_m26_m2 l8_1
  · change _ &&& 0x01ffffff#32 = u64Lo (l9_1 &&& 0x01ffffff#64)
    rw [he14, he15, he16]; exact u64_and_m25_m2 l9_1

private theorem fe2625_reduce_h1a (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hPc : st.mach.pc = pc64 0x6000_f326#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hV0 : (CryptoRegionV2.word spBase 8 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 20 inW).Valid)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 20 inW).asSep ⋆ frame) :
    let mA := redH1aSpec L
    ∃ (stA : MmioState 32) (swM : Nat → BitVec 32),
      Boot0Steps env 42 st stA ∧ stA.mmioLog = st.mmioLog ∧
      (CryptoSymStateV2.mk 0x6000_f3a8#32
        (mkCryptoRegsV2 stA.mach.data.regs
          [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32),
           (.ra, .val ra), (.t0, .val mA.r_t0), (.a4, .val mA.r_a4), (.a2, .val mA.r_a2),
           (.t1, .val mA.r_t1), (.a5, .val mA.r_a5), (.a6, .val mA.r_a6), (.a7, .val mA.r_a7),
           (.t4, .val mA.r_t4), (.t2, .val mA.r_t2), (.s2, .val mA.r_s2), (.t5, .val mA.r_t5),
           (.s0, .val mA.r_s0), (.s5, .val mA.r_s5), (.s6, .val mA.r_s6), (.s4, .val mA.r_s4)])
        ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW,
         .empty, .empty, .empty⟩).Matches frame stA := by
  intro mA
  let m0 : CryptoMemV2 :=
    ⟨.word spBase 8 stackW, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 spBase 32#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hA0, rfl⟩
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hA1, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  let sumA (s : CryptoSymStateV2) : RedH1aCkpt :=
    { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
      a1 := (s.regs.get .a1).eval, ra := (s.regs.get .ra).eval,
      regs := { r_t0 := (s.regs.get .t0).eval, r_a4 := (s.regs.get .a4).eval,
                r_a2 := (s.regs.get .a2).eval, r_t1 := (s.regs.get .t1).eval,
                r_a5 := (s.regs.get .a5).eval, r_a6 := (s.regs.get .a6).eval,
                r_a7 := (s.regs.get .a7).eval, r_t4 := (s.regs.get .t4).eval,
                r_t2 := (s.regs.get .t2).eval, r_s2 := (s.regs.get .s2).eval,
                r_t5 := (s.regs.get .t5).eval, r_s0 := (s.regs.get .s0).eval,
                r_s5 := (s.regs.get .s5).eval, r_s6 := (s.regs.get .s6).eval,
                r_s4 := (s.regs.get .s4).eval },
      r0Base := s.mem.r0.base, r0Sz := s.mem.r0.size,
      r0IsWord := match s.mem.r0 with | .word _ _ _ => true | _ => false,
      r1 := s.mem.r1, r2 := s.mem.r2, r3 := s.mem.r3, r4 := s.mem.r4, r5 := s.mem.r5 }
  let expA : RedH1aCkpt :=
    { pc := 0x6000_f3a8#32, sp := spBase + 0#32, a0 := pOut + 0#32, a1 := pIn + 0#32, ra := ra,
      regs := redH1aExp inW, r0Base := spBase, r0Sz := 32, r0IsWord := true,
      r1 := .word pOut 10 outInit, r2 := .word pIn 20 inW,
      r3 := .empty, r4 := .empty, r5 := .empty }
  have hRunA : (cryptoSymTraceV2 tr_red_1a ⟨0x6000_f326#32, r0, m0⟩).map sumA = some expA := rfl
  obtain ⟨csA, stA, hBA, hLA, ⟨hPcA, hAgA, hMemA⟩, hCkA⟩ :=
    cryptoSymTraceV2_checkpoint env tr_red_1a chk_red_1a ⟨0x6000_f326#32, r0, m0⟩ frame st sumA expA
      ⟨hPc, hAg0, cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem⟩ hRunA
  have hRegsA : (sumA csA).regs = mA :=
    (congrArg RedH1aCkpt.regs hCkA).trans (redH1aExp_eq_spec L inW hInLo hInHi)
  have hA0W : (match csA.mem.r0 with | .word _ _ _ => true | _ => false) = true :=
    congrArg RedH1aCkpt.r0IsWord hCkA
  have hA0B : csA.mem.r0.base = spBase := congrArg RedH1aCkpt.r0Base hCkA
  have hA0S : csA.mem.r0.size = 32 := congrArg RedH1aCkpt.r0Sz hCkA
  have hA1m : csA.mem.r1 = .word pOut 10 outInit := congrArg RedH1aCkpt.r1 hCkA
  have hA2m : csA.mem.r2 = .word pIn 20 inW := congrArg RedH1aCkpt.r2 hCkA
  have hA3m : csA.mem.r3 = .empty := congrArg RedH1aCkpt.r3 hCkA
  have hA4m : csA.mem.r4 = .empty := congrArg RedH1aCkpt.r4 hCkA
  have hA5m : csA.mem.r5 = .empty := congrArg RedH1aCkpt.r5 hCkA
  cases ha0 : csA.mem.r0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ => rw [ha0] at hA0W; cases hA0W
  | word bm nm swM =>
    rw [ha0] at hA0B hA0S
    dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hA0B hA0S
    subst bm; have hnm : nm = 8 := by omega
    subst nm
    have hMemAEq : csA.mem =
        ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩ := by
      cases h : csA.mem; rw [h] at ha0 hA1m hA2m hA3m hA4m hA5m
      dsimp only at ha0 hA1m hA2m hA3m hA4m hA5m; rw [ha0, hA1m, hA2m, hA3m, hA4m, hA5m]
    rw [hMemAEq] at hMemA
    refine ⟨stA, swM, hBA, hLA, hPcA.trans (congrArg pc64 (congrArg RedH1aCkpt.pc hCkA)),
      ?_, hMemA⟩
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hAgA .sp).1.trans (congrArg RedH1aCkpt.sp hCkA), rfl⟩
    · exact ⟨by simp, (hAgA .a0).1.trans (congrArg RedH1aCkpt.a0 hCkA), rfl⟩
    · exact ⟨by simp, (hAgA .a1).1.trans (congrArg RedH1aCkpt.a1 hCkA), rfl⟩
    · exact ⟨by simp, (hAgA .ra).1.trans (congrArg RedH1aCkpt.ra hCkA), trivial⟩
    · exact ⟨by simp, (hAgA .t0).1.trans (congrArg RedH1aRegs.r_t0 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .a4).1.trans (congrArg RedH1aRegs.r_a4 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .a2).1.trans (congrArg RedH1aRegs.r_a2 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .t1).1.trans (congrArg RedH1aRegs.r_t1 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .a5).1.trans (congrArg RedH1aRegs.r_a5 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .a6).1.trans (congrArg RedH1aRegs.r_a6 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .a7).1.trans (congrArg RedH1aRegs.r_a7 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .t4).1.trans (congrArg RedH1aRegs.r_t4 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .t2).1.trans (congrArg RedH1aRegs.r_t2 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .s2).1.trans (congrArg RedH1aRegs.r_s2 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .t5).1.trans (congrArg RedH1aRegs.r_t5 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .s0).1.trans (congrArg RedH1aRegs.r_s0 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .s5).1.trans (congrArg RedH1aRegs.r_s5 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .s6).1.trans (congrArg RedH1aRegs.r_s6 hRegsA), trivial⟩
    · exact ⟨by simp, (hAgA .s4).1.trans (congrArg RedH1aRegs.r_s4 hRegsA), trivial⟩

private theorem fe2625_reduce_h1b (env : MmioEnv 32) (stA : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (swM outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hMatchA :
      let mA := redH1aSpec L
      (CryptoSymStateV2.mk 0x6000_f3a8#32
        (mkCryptoRegsV2 stA.mach.data.regs
          [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32),
           (.ra, .val ra), (.t0, .val mA.r_t0), (.a4, .val mA.r_a4), (.a2, .val mA.r_a2),
           (.t1, .val mA.r_t1), (.a5, .val mA.r_a5), (.a6, .val mA.r_a6), (.a7, .val mA.r_a7),
           (.t4, .val mA.r_t4), (.t2, .val mA.r_t2), (.s2, .val mA.r_s2), (.t5, .val mA.r_t5),
           (.s0, .val mA.r_s0), (.s5, .val mA.r_s5), (.s6, .val mA.r_s6), (.s4, .val mA.r_s4)])
        ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW,
         .empty, .empty, .empty⟩).Matches frame stA) :
    let ms := redMidSpec L
    ∃ stM : MmioState 32,
      Boot0Steps env 37 stA stM ∧ stM.mmioLog = stA.mmioLog ∧
      (CryptoSymStateV2.mk 0x6000_f41c#32
        (mkCryptoRegsV2 stM.mach.data.regs
          [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32),
           (.ra, .val ra), (.a6, .val ms.r_a6), (.a7, .val ms.r_a7), (.t0, .val ms.r_t0),
           (.t1, .val ms.r_t1), (.t2, .val ms.r_t2), (.t6, .val ms.r_t6), (.s5, .val ms.r_s5),
           (.a2, .val ms.r_a2), (.s3, .val ms.r_s3), (.s4, .val ms.r_s4), (.t3, .val ms.r_t3),
           (.t4, .val ms.r_t4)])
        ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW,
         .empty, .empty, .empty⟩).Matches frame stM := by
  intro ms
  let mA := redH1aSpec L
  let memA : CryptoMemV2 :=
    ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩
  let rA : CryptoRegsV2 := mkCryptoRegsV2 stA.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val mA.r_t0), (.a4, .val mA.r_a4), (.a2, .val mA.r_a2), (.t1, .val mA.r_t1),
     (.a5, .val mA.r_a5), (.a6, .val mA.r_a6), (.a7, .val mA.r_a7), (.t4, .val mA.r_t4),
     (.t2, .val mA.r_t2), (.s2, .val mA.r_s2), (.t5, .val mA.r_t5), (.s0, .val mA.r_s0),
     (.s5, .val mA.r_s5), (.s6, .val mA.r_s6), (.s4, .val mA.r_s4)]
  let sumB (s : CryptoSymStateV2) : RedMidCkpt :=
    { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
      a1 := (s.regs.get .a1).eval, ra := (s.regs.get .ra).eval,
      mid := { r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval,
               r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval,
               r_t2 := (s.regs.get .t2).eval, r_t6 := (s.regs.get .t6).eval,
               r_s5 := (s.regs.get .s5).eval, r_a2 := (s.regs.get .a2).eval,
               r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval,
               r_t3 := (s.regs.get .t3).eval, r_t4 := (s.regs.get .t4).eval },
      mem := s.mem }
  let expB : RedMidCkpt :=
    { pc := 0x6000_f41c#32, sp := spBase + 0#32, a0 := pOut + 0#32, a1 := pIn + 0#32, ra := ra,
      mid := redH1bExp mA, mem := memA }
  have hRunB : (cryptoSymTraceV2 tr_red_1b ⟨0x6000_f3a8#32, rA, memA⟩).map sumB = some expB := rfl
  obtain ⟨csM, stM, hBM, hLM, ⟨hPcM, hAgM, hMemM⟩, hCkM⟩ :=
    cryptoSymTraceV2_checkpoint env tr_red_1b chk_red_1b ⟨0x6000_f3a8#32, rA, memA⟩ frame stA
      sumB expB hMatchA hRunB
  have hMidEq : (sumB csM).mid = ms :=
    (congrArg RedMidCkpt.mid hCkM).trans (redH1bExp_eq_spec L)
  have hMemMEq : csM.mem = memA := congrArg RedMidCkpt.mem hCkM
  rw [hMemMEq] at hMemM
  refine ⟨stM, hBM, hLM, hPcM.trans (congrArg pc64 (congrArg RedMidCkpt.pc hCkM)), ?_, hMemM⟩
  apply mkCryptoRegsV2_agrees; intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact ⟨by simp, (hAgM .sp).1.trans (congrArg RedMidCkpt.sp hCkM), rfl⟩
  · exact ⟨by simp, (hAgM .a0).1.trans (congrArg RedMidCkpt.a0 hCkM), rfl⟩
  · exact ⟨by simp, (hAgM .a1).1.trans (congrArg RedMidCkpt.a1 hCkM), rfl⟩
  · exact ⟨by simp, (hAgM .ra).1.trans (congrArg RedMidCkpt.ra hCkM), trivial⟩
  · exact ⟨by simp, (hAgM .a6).1.trans (congrArg RedMid12.r_a6 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .a7).1.trans (congrArg RedMid12.r_a7 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .t0).1.trans (congrArg RedMid12.r_t0 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .t1).1.trans (congrArg RedMid12.r_t1 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .t2).1.trans (congrArg RedMid12.r_t2 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .t6).1.trans (congrArg RedMid12.r_t6 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .s5).1.trans (congrArg RedMid12.r_s5 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .a2).1.trans (congrArg RedMid12.r_a2 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .s3).1.trans (congrArg RedMid12.r_s3 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .s4).1.trans (congrArg RedMid12.r_s4 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .t3).1.trans (congrArg RedMid12.r_t3 hMidEq), trivial⟩
  · exact ⟨by simp, (hAgM .t4).1.trans (congrArg RedMid12.r_t4 hMidEq), trivial⟩

private theorem fe2625_reduce_h2 (env : MmioEnv 32) (stM : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (swM outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hRaAl : ra.toNat % 2 = 0)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMatch :
      let ms := redMidSpec L
      (CryptoSymStateV2.mk 0x6000_f41c#32
        (mkCryptoRegsV2 stM.mach.data.regs
          [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32),
           (.ra, .val ra), (.a6, .val ms.r_a6), (.a7, .val ms.r_a7), (.t0, .val ms.r_t0),
           (.t1, .val ms.r_t1), (.t2, .val ms.r_t2), (.t6, .val ms.r_t6), (.s5, .val ms.r_s5),
           (.a2, .val ms.r_a2), (.s3, .val ms.r_s3), (.s4, .val ms.r_s4), (.t3, .val ms.r_t3),
           (.t4, .val ms.r_t4)])
        ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW,
         .empty, .empty, .empty⟩).Matches frame stM) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 99 stM st' ∧ st'.mmioLog = stM.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 20 inW').asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec63 L i) := by
  let ms := redMidSpec L
  let mM : CryptoMemV2 :=
    ⟨.word spBase 8 swM, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩
  let rM : CryptoRegsV2 := mkCryptoRegsV2 stM.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32),
     (.ra, .val ra), (.a6, .val ms.r_a6), (.a7, .val ms.r_a7), (.t0, .val ms.r_t0),
     (.t1, .val ms.r_t1), (.t2, .val ms.r_t2), (.t6, .val ms.r_t6), (.s5, .val ms.r_s5),
     (.a2, .val ms.r_a2), (.s3, .val ms.r_s3), (.s4, .val ms.r_s4), (.t3, .val ms.r_t3),
     (.t4, .val ms.r_t4)]
  let summary (s : CryptoSymStateV2) : RedCkpt :=
    let w1 := match s.mem.r1 with | .word _ _ w => w | _ => outInit
    { pc := s.pc, sp := (s.regs.get .sp).eval, ra := (s.regs.get .ra).eval,
      out := { w0 := w1 0, w1 := w1 1, w2 := w1 2, w3 := w1 3, w4 := w1 4,
               w5 := w1 5, w6 := w1 6, w7 := w1 7, w8 := w1 8, w9 := w1 9 },
      r0Base := s.mem.r0.base, r0Sz := s.mem.r0.size,
      r0IsWord := match s.mem.r0 with | .word _ _ _ => true | _ => false,
      r1Base := s.mem.r1.base, r1Sz := s.mem.r1.size,
      r1IsWord := match s.mem.r1 with | .word _ _ _ => true | _ => false,
      r2Base := s.mem.r2.base, r2Sz := s.mem.r2.size,
      r2IsWord := match s.mem.r2 with | .word _ _ _ => true | _ => false,
      r3 := s.mem.r3, r4 := s.mem.r4, r5 := s.mem.r5 }
  let exp : RedCkpt :=
    { pc := 0x6000_f554#32, sp := spBase + 32#32, ra := ra, out := redH2ExpLimbs ms inW,
      r0Base := spBase, r0Sz := 32, r0IsWord := true,
      r1Base := pOut, r1Sz := 40, r1IsWord := true,
      r2Base := pIn, r2Sz := 80, r2IsWord := true,
      r3 := .empty, r4 := .empty, r5 := .empty }
  have hRun2 : (runRedH2 ⟨0x6000_f41c#32, rM, mM⟩).map summary = some exp := rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    runRedH2_sound env ⟨0x6000_f41c#32, rM, mM⟩ frame stM summary exp hMatch hRun2
  have hPc1Eq : st1.mach.pc = pc64 0x6000_f554#32 :=
    hPc1.trans (congrArg pc64 (congrArg RedCkpt.pc hCk))
  have hRa1Eq : st1.mach.data.regs.get .ra = ra :=
    (hAg1 .ra).1.trans (congrArg RedCkpt.ra hCk)
  obtain ⟨st2, hRet, hL2, hPc2, hRegs2, hDmem2⟩ :=
    boot0Step_ret env hPc1Eq hRa1Eq hRaAl boot0_red_ret
  rcases hMem1 with ⟨_, _, _, _, _, _, hSep1⟩
  have hR0W : (match cs1.mem.r0 with | .word _ _ _ => true | _ => false) = true :=
    congrArg RedCkpt.r0IsWord hCk
  have hR1W : (match cs1.mem.r1 with | .word _ _ _ => true | _ => false) = true :=
    congrArg RedCkpt.r1IsWord hCk
  have hR2W : (match cs1.mem.r2 with | .word _ _ _ => true | _ => false) = true :=
    congrArg RedCkpt.r2IsWord hCk
  have hR0B : cs1.mem.r0.base = spBase := congrArg RedCkpt.r0Base hCk
  have hR0S : cs1.mem.r0.size = 32 := congrArg RedCkpt.r0Sz hCk
  have hR1B : cs1.mem.r1.base = pOut := congrArg RedCkpt.r1Base hCk
  have hR1S : cs1.mem.r1.size = 40 := congrArg RedCkpt.r1Sz hCk
  have hR2B : cs1.mem.r2.base = pIn := congrArg RedCkpt.r2Base hCk
  have hR2S : cs1.mem.r2.size = 80 := congrArg RedCkpt.r2Sz hCk
  have hR3 : cs1.mem.r3 = .empty := congrArg RedCkpt.r3 hCk
  have hR4 : cs1.mem.r4 = .empty := congrArg RedCkpt.r4 hCk
  have hR5 : cs1.mem.r5 = .empty := congrArg RedCkpt.r5 hCk
  cases hr0 : cs1.mem.r0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ => rw [hr0] at hR0W; cases hR0W
  | word b0 n0 sw' =>
    cases hr1 : cs1.mem.r1 with
    | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ => rw [hr1] at hR1W; cases hR1W
    | word b1 n1 ow' =>
      cases hr2 : cs1.mem.r2 with
      | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ => rw [hr2] at hR2W; cases hR2W
      | word b2 n2 iw' =>
        rw [hr0] at hR0B hR0S; rw [hr1] at hR1B hR1S; rw [hr2] at hR2B hR2S
        dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hR0B hR0S hR1B hR1S hR2B hR2S
        subst b0; subst b1; subst b2
        have hn0 : n0 = 8 := by omega
        have hn1 : n1 = 10 := by omega
        have hn2 : n2 = 20 := by omega
        subst n0; subst n1; subst n2
        have hSep2 : st2.mach.data.dmem =⋆
            (CryptoRegionV2.word spBase 8 sw').asSep ⋆
            (CryptoRegionV2.word pOut 10 ow').asSep ⋆
            (CryptoRegionV2.word pIn 20 iw').asSep ⋆ frame := by
          rw [hDmem2]; unfold CryptoMemV2.asSep at hSep1
          rw [hr0, hr1, hr2, hR3, hR4, hR5] at hSep1
          unfold CryptoRegionV2.asSep at hSep1; simp only [Std.ExtHashMap.sep_emp] at hSep1
          exact hSep1
        have hW1 : (match cs1.mem.r1 with | .word _ _ w => w | _ => outInit) = ow' := by rw [hr1]
        have hOw : ∀ j, (match cs1.mem.r1 with | .word _ _ w => w | _ => outInit) j = ow' j :=
          fun j => congrFun hW1 j
        obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩ :=
          redH2ExpLimbs_eq_spec L inW hInLo hInHi
        refine ⟨st2, sw', ow', iw', hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)),
          hL2.trans hL1, hPc2,
          by rw [hRegs2]; exact (hAg1 .sp).1.trans (congrArg RedCkpt.sp hCk), hSep2, ?_⟩
        intro ⟨iv, hiv⟩
        match iv with
        | 0 => exact ((hOw 0).symm.trans (congrArg (fun x => x.out.w0) hCk)).trans hs0
        | 1 => exact ((hOw 1).symm.trans (congrArg (fun x => x.out.w1) hCk)).trans hs1
        | 2 => exact ((hOw 2).symm.trans (congrArg (fun x => x.out.w2) hCk)).trans hs2
        | 3 => exact ((hOw 3).symm.trans (congrArg (fun x => x.out.w3) hCk)).trans hs3
        | 4 => exact ((hOw 4).symm.trans (congrArg (fun x => x.out.w4) hCk)).trans hs4
        | 5 => exact ((hOw 5).symm.trans (congrArg (fun x => x.out.w5) hCk)).trans hs5
        | 6 => exact ((hOw 6).symm.trans (congrArg (fun x => x.out.w6) hCk)).trans hs6
        | 7 => exact ((hOw 7).symm.trans (congrArg (fun x => x.out.w7) hCk)).trans hs7
        | 8 => exact ((hOw 8).symm.trans (congrArg (fun x => x.out.w8) hCk)).trans hs8
        | 9 => exact ((hOw 9).symm.trans (congrArg (fun x => x.out.w9) hCk)).trans hs9

private theorem fe2625_reduce_exact_v2 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW : Nat → BitVec 32) (L : Fin 10 → BitVec 64)
    (hPc : st.mach.pc = pc64 0x6000_f326#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spBase 8 stackW).Valid)
    (hV1 : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hV2 : (CryptoRegionV2.word pIn 20 inW).Valid)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 20 inW).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 8 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pIn 20 inW').asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec63 L i) := by
  obtain ⟨stA, swM, hBA, hLA, hMA⟩ := fe2625_reduce_h1a env st frame spBase pOut pIn ra
    stackW outInit inW L hPc hSp hA0 hA1 hRa hV0 hV1 hV2 hInLo hInHi hMem
  obtain ⟨stM, hBB, hLB, hM⟩ := fe2625_reduce_h1b env stA frame spBase pOut pIn ra
    swM outInit inW L hMA
  obtain ⟨st', sw', ow', iw', hB2, hL2, hPc', hSp', hMem', hSpec⟩ :=
    fe2625_reduce_h2 env stM frame spBase pOut pIn ra swM outInit inW L hRaAl hInLo hInHi hM
  exact ⟨st', sw', ow', iw', (hBA.trans hBB).trans hB2, (hL2.trans hLB).trans hLA,
    hPc', hSp', hMem', hSpec⟩

private noncomputable def tr_mul_epil : List (BitVec 32 × Nat × Operation) := [
  (0x600103b4#32, 4, .LW .ra ⟨.sp, (.int64 860)⟩), (0x600103b8#32, 4, .LW .s0 ⟨.sp, (.int64 856)⟩),
  (0x600103bc#32, 4, .LW .s1 ⟨.sp, (.int64 852)⟩), (0x600103c0#32, 4, .LW .s2 ⟨.sp, (.int64 848)⟩),
  (0x600103c4#32, 4, .LW .s3 ⟨.sp, (.int64 844)⟩), (0x600103c8#32, 4, .LW .s4 ⟨.sp, (.int64 840)⟩),
  (0x600103cc#32, 4, .LW .s5 ⟨.sp, (.int64 836)⟩), (0x600103d0#32, 4, .LW .s6 ⟨.sp, (.int64 832)⟩),
  (0x600103d4#32, 4, .LW .s7 ⟨.sp, (.int64 828)⟩), (0x600103d8#32, 4, .LW .s8 ⟨.sp, (.int64 824)⟩),
  (0x600103dc#32, 4, .LW .s9 ⟨.sp, (.int64 820)⟩), (0x600103e0#32, 4, .LW .s10 ⟨.sp, (.int64 816)⟩),
  (0x600103e4#32, 4, .LW .s11 ⟨.sp, (.int64 812)⟩), (0x600103e8#32, 4, .ADDI .sp .sp (.int64 864))
] -- 14 insns

private theorem chk_mul_epil : boot0CheckTrace tr_mul_epil := by decide
private theorem boot0_mul_ret :
    boot0FetchDecode 0x6001_03ec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure MulEpilCkpt where
  pc  : BitVec 32
  sp  : BitVec 32
  cal : MulSaved13
  mem : CryptoMemV2

private theorem fe2625_mul_epilogue (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp ra : BitVec 32) (sw : Nat → BitVec 32) (rf : RegFile 32)
    (hPc : st.mach.pc = pc64 0x6001_03b4#32)
    (hSp : st.mach.data.regs.get .sp = mulSp)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word mulSp 216 sw).Valid)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame)
    (h203 : sw 203 = rf.X27) (h204 : sw 204 = rf.X26) (h205 : sw 205 = rf.X25)
    (h206 : sw 206 = rf.X24) (h207 : sw 207 = rf.X23) (h208 : sw 208 = rf.X22)
    (h209 : sw 209 = rf.X21) (h210 : sw 210 = rf.X20) (h211 : sw 211 = rf.X19)
    (h212 : sw 212 = rf.X18) (h213 : sw 213 = rf.X9) (h214 : sw 214 = rf.X8)
    (h215 : sw 215 = ra) :
    ∃ st', Boot0Steps env 15 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = mulSp + 864#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = rf.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame) := by
  let m0 : CryptoMemV2 := ⟨.word mulSp 216 sw, .empty, .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs [(.sp, .ptr 0 mulSp 0#32)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
  let summary (s : CryptoSymStateV2) : MulEpilCkpt :=
    { pc := s.pc, sp := (s.regs.get .sp).eval,
      cal := { s11 := (s.regs.get .s11).eval, s10 := (s.regs.get .s10).eval,
               s9 := (s.regs.get .s9).eval, s8 := (s.regs.get .s8).eval,
               s7 := (s.regs.get .s7).eval, s6 := (s.regs.get .s6).eval,
               s5 := (s.regs.get .s5).eval, s4 := (s.regs.get .s4).eval,
               s3 := (s.regs.get .s3).eval, s2 := (s.regs.get .s2).eval,
               s1 := (s.regs.get .s1).eval, s0 := (s.regs.get .s0).eval,
               ra := (s.regs.get .ra).eval },
      mem := s.mem }
  let exp : MulEpilCkpt :=
    { pc := 0x6001_03ec#32, sp := mulSp + (0#32 + 864#32),
      cal := { s11 := sw 203, s10 := sw 204, s9 := sw 205, s8 := sw 206, s7 := sw 207,
               s6 := sw 208, s5 := sw 209, s4 := sw 210, s3 := sw 211, s2 := sw 212,
               s1 := sw 213, s0 := sw 214, ra := sw 215 },
      mem := m0 }
  have hRun : (cryptoSymTraceV2 tr_mul_epil ⟨0x6001_03b4#32, r0, m0⟩).map summary = some exp := rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mul_epil chk_mul_epil _ frame st summary exp
      ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV0 hMem⟩ hRun
  have hPc1Eq : st1.mach.pc = pc64 0x6001_03ec#32 :=
    hPc1.trans (congrArg pc64 (congrArg MulEpilCkpt.pc hCk))
  have hRa1Eq : st1.mach.data.regs.get .ra = ra :=
    ((hAg1 .ra).1.trans (congrArg (fun x => x.cal.ra) hCk)).trans h215
  obtain ⟨st2, hRet, hL2, hPc2, hRegs2, hDmem2⟩ :=
    boot0Step_ret env hPc1Eq hRa1Eq hRaAl boot0_mul_ret
  have hMemEq : cs1.mem = m0 := congrArg MulEpilCkpt.mem hCk
  rw [hMemEq] at hMem1
  have hSep2 : st2.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 216 sw).asSep ⋆ frame := by
    rw [hDmem2]; exact (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st2, hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)), hL2.trans hL1, hPc2,
    ?_, ?_, hSep2⟩
  · rw [hRegs2]
    exact ((hAg1 .sp).1.trans (congrArg MulEpilCkpt.sp hCk)).trans
      (by dsimp only [exp]; rw [BitVec.zero_add])
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hRegs2]; exact ((hAg1 .s0).1.trans (congrArg (fun x => x.cal.s0) hCk)).trans h214
    · rw [hRegs2]; exact ((hAg1 .s1).1.trans (congrArg (fun x => x.cal.s1) hCk)).trans h213
    · rw [hRegs2]; exact ((hAg1 .s2).1.trans (congrArg (fun x => x.cal.s2) hCk)).trans h212
    · rw [hRegs2]; exact ((hAg1 .s3).1.trans (congrArg (fun x => x.cal.s3) hCk)).trans h211
    · rw [hRegs2]; exact ((hAg1 .s4).1.trans (congrArg (fun x => x.cal.s4) hCk)).trans h210
    · rw [hRegs2]; exact ((hAg1 .s5).1.trans (congrArg (fun x => x.cal.s5) hCk)).trans h209
    · rw [hRegs2]; exact ((hAg1 .s6).1.trans (congrArg (fun x => x.cal.s6) hCk)).trans h208
    · rw [hRegs2]; exact ((hAg1 .s7).1.trans (congrArg (fun x => x.cal.s7) hCk)).trans h207
    · rw [hRegs2]; exact ((hAg1 .s8).1.trans (congrArg (fun x => x.cal.s8) hCk)).trans h206
    · rw [hRegs2]; exact ((hAg1 .s9).1.trans (congrArg (fun x => x.cal.s9) hCk)).trans h205
    · rw [hRegs2]; exact ((hAg1 .s10).1.trans (congrArg (fun x => x.cal.s10) hCk)).trans h204
    · rw [hRegs2]; exact ((hAg1 .s11).1.trans (congrArg (fun x => x.cal.s11) hCk)).trans h203

/-! ## 4. Full 1,255-Step Composition & Public Headline Theorems -/

/-- Pure end-to-end specification of `FieldElement2625::mul`:
`dalekReduceSpec63 (dalekMulRawSpec a b)`. -/
@[expose] def dalekMulSpec (a b : Fin 10 → BitVec 32) : Fin 10 → BitVec 32 :=
  dalekReduceSpec63 (dalekMulRawSpec a b)

/-- **Generalized Algebraic Soundness (`dalekMulSpec_mod_p25519_gen`, `<= std3`):**
For ALL 10-limb inputs satisfying `Fe2625MulBoundsOk Ba Bb` (including `(2^27, 3 * 2^26)` and
`(3 * 2^26, 2^27)`), `dalekMulSpec a b` is exact mod `p25519` with `< 2 ^ 26` output limbs! -/
theorem dalekMulSpec_mod_p25519_gen (a b : Fin 10 → BitVec 32) {Ba Bb : Nat}
    (hOk : Fe2625MulBoundsOk Ba Bb)
    (hA : ∀ i : Fin 10, (a i).toNat < Ba) (hB : ∀ i : Fin 10, (b i).toNat < Bb) :
    fe2625Val (dalekMulSpec a b) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
    ∀ i : Fin 10, (dalekMulSpec a b i).toNat < 2 ^ 26 := by
  have hBnd := dalekMulRawSpec_lt_2_63_gen a b hOk hA hB
  have hRed := dalekReduceSpec63_mod_p25519 (dalekMulRawSpec a b) hBnd
  exact ⟨hRed.1.trans (dalekMulRawSpec_mod_p25519_gen a b hOk hA hB), hRed.2⟩

/-- **Pure Algebraic Soundness (`dalekMulSpec_mod_p25519`, `<= std3`):**
For ALL 10-limb inputs with `< 2 ^ 27` per limb, `dalekMulSpec a b` is exact modulo
`p25519 = 2 ^ 255 - 19` and every output limb fits strictly below `2 ^ 26`! -/
theorem dalekMulSpec_mod_p25519 (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    fe2625Val (dalekMulSpec a b) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
    ∀ i : Fin 10, (dalekMulSpec a b i).toNat < 2 ^ 26 :=
  dalekMulSpec_mod_p25519_gen a b ⟨by decide, by decide, by decide⟩ hA hB

private theorem wordRegionV2_valid_split {base : BitVec 32} {n1 n2 : Nat} {w : Nat → BitVec 32}
    (hN2 : 0 < n2) (hV : (CryptoRegionV2.word base (n1 + n2) w).Valid) :
    (CryptoRegionV2.word base n1 w).Valid ∧
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).Valid := by
  rcases hV with ⟨hAl, hFit⟩
  have h4n1 : (BitVec.ofNat 32 (4 * n1)).toNat = 4 * n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAdd : (base + BitVec.ofNat 32 (4 * n1)).toNat = base.toNat + 4 * n1 := by
    rw [BitVec.toNat_add, h4n1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨hAl, by omega⟩, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

private theorem flatMap_congr_m2 {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem wordRegionV2_merge (base : BitVec 32) (n1 n2 : Nat)
    (w1 w2 : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
    (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
    (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  intro w
  rw [wordRegionV2_split_at base n1 n2 w hSz]
  congr 1
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_m2; intro i hi; rw [List.mem_range] at hi
    dsimp only [w]; rw [ite_eq_left hi]
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_m2; intro i _
    dsimp only [w]; rw [ite_eq_right (by omega : ¬(n1 + i < n1)), Nat.add_sub_cancel_left]

local instance : Std.Associative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_ac {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) : m =⋆ Q :=
  h ▸ hm

/-- **Generalized 1,255-Step Machine-Code Correctness of `FieldElement2625::mul`
(`0x6000_f630`, `<= std3`, arbitrary `Fe2625MulBoundsOk Ba Bb`):**
Covers `(2^27, 2^27)`, `(2^27, 3 * 2^26)`, `(3 * 2^26, 2^27)` for direct Wave-2 composition! -/
theorem bao1xBoot0_fe2625_mul_mod_p25519_gen (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    {Ba Bb : Nat} (hOk : Fe2625MulBoundsOk Ba Bb)
    (hPc : st.mach.pc = pc64 0x6000_f630#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hStV : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hAV : (CryptoRegionV2.word pA 10 aW).Valid) (hBV : (CryptoRegionV2.word pB 10 bW).Valid)
    (hABnd : ∀ i < 10, (aW i).toNat < Ba) (hBBnd : ∀ i < 10, (bW i).toNat < Bb)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => aW i.val
    let b : Fin 10 → BitVec 32 := fun i => bW i.val
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekMulSpec a b i) ∧
      fe2625Val (fun i => outW i.val) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  intro a b
  let mulSp : BitVec 32 := spBase + 32#32
  have hSpEq : spBase + 896#32 = mulSp + 864#32 := by
    dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hStSplitV := wordRegionV2_valid_split (n1 := 8) (n2 := 216) (by decide) hStV
  have hV8 : (CryptoRegionV2.word spBase 8 stackW).Valid := hStSplitV.1
  have hV216 : (CryptoRegionV2.word mulSp 216 (fun i => stackW (8 + i))).Valid := hStSplitV.2
  have hMem1 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 216 (fun i => stackW (8 + i))).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
      ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame) := by
    rw [wordRegionV2_split_at spBase 8 216 stackW (by decide)] at hMem
    exact sep_ac (by ac_rfl) hMem
  obtain ⟨st437, hB1, hL1, hM437⟩ := fe2625_mul_phase1_correct env st
    ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame)
    mulSp pOut pA pB ra (fun i => stackW (8 + i)) aW bW
    hPc (hSp.trans hSpEq) hA0 hA1 hA2 hRa hV216 hAV hBV hMem1
  obtain ⟨st1062, sw, hB2, hL2, hPc2, hSp2, hA0_2, hA1_2, hRa2, hSwV, hMem2,
          hSwLo, hSwHi, h203, h204, h205, h206, h207, h208, h209, h210,
          h211, h212, h213, h214, h215⟩ :=
    fe2625_mul_phase2_correct env st437
      ((CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆
        ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆
          (CryptoRegionV2.word pOut 10 outInit).asSep ⋆ frame))
      mulSp pOut ra (fun i => stackW (8 + i)) st.mach.data.regs a b hM437
  have hSwSplitA := wordRegionV2_valid_split (n1 := 182) (n2 := 34) (by decide) hSwV
  have hSwSplitB := wordRegionV2_valid_split (n1 := 20) (n2 := 14) (by decide) hSwSplitA.2
  have hInV : (CryptoRegionV2.word (mulSp + 728#32) 20 (fun i => sw (182 + i))).Valid :=
    hSwSplitB.1
  have hSwEq : (CryptoRegionV2.word mulSp 216 sw).asSep =
      (CryptoRegionV2.word mulSp 182 sw).asSep ⋆
      ((CryptoRegionV2.word (mulSp + 728#32) 20 (fun i => sw (182 + i))).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14
         (fun i => sw (182 + (20 + i)))).asSep) := by
    rw [wordRegionV2_split_at mulSp 182 34 sw (by decide)]
    rw [wordRegionV2_split_at (mulSp + 728#32) 20 14 (fun i => sw (182 + i)) (by decide)]
  have hMemRed : st1062.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 8 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word (mulSp + 728#32) 20 (fun i => sw (182 + i))).asSep ⋆
      ((CryptoRegionV2.word mulSp 182 sw).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14 (fun i => sw (182 + (20 + i)))).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) := by
    rw [hSwEq] at hMem2
    exact sep_ac (by ac_rfl) hMem2
  obtain ⟨st1240, stackW8', outW, inW', hB3, hL3, hPc3, hSp3, hMem3, hOutSpec⟩ :=
    fe2625_reduce_exact_v2 env st1062
      ((CryptoRegionV2.word mulSp 182 sw).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14 (fun i => sw (182 + (20 + i)))).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame)
      spBase pOut (mulSp + 728#32) 0x6001_03b4#32 stackW outInit (fun i => sw (182 + i))
      (dalekMulRawSpec a b) hPc2 hSp2 hA0_2 hA1_2 hRa2 (by decide) hV8 hOutV hInV
      hSwLo hSwHi hMemRed
  let sw34 : Nat → BitVec 32 := fun i => if i < 20 then inW' i else sw (182 + (20 + (i - 20)))
  let sw216 : Nat → BitVec 32 := fun i => if i < 182 then sw i else sw34 (i - 182)
  have hSw216Eq : (CryptoRegionV2.word mulSp 182 sw).asSep ⋆
      ((CryptoRegionV2.word (mulSp + 728#32) 20 inW').asSep ⋆
       (CryptoRegionV2.word ((mulSp + 728#32) + 80#32) 14
         (fun i => sw (182 + (20 + i)))).asSep) =
      (CryptoRegionV2.word mulSp 216 sw216).asSep := by
    rw [wordRegionV2_merge (mulSp + 728#32) 20 14 inW' (fun i => sw (182 + (20 + i))) (by decide)]
    exact wordRegionV2_merge mulSp 182 34 sw sw34 (by decide)
  have hMemEpil : st1240.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 216 sw216).asSep ⋆
      ((CryptoRegionV2.word spBase 8 stackW8').asSep ⋆
       (CryptoRegionV2.word pOut 10 outW).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) := by
    rw [← hSw216Eq]
    exact sep_ac (by ac_rfl) hMem3
  obtain ⟨st1255, hB4, hL4, hPc4, hSp4, hCal4, hMem4⟩ :=
    fe2625_mul_epilogue env st1240
      ((CryptoRegionV2.word spBase 8 stackW8').asSep ⋆
       (CryptoRegionV2.word pOut 10 outW).asSep ⋆
       (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame)
      mulSp ra sw216 st.mach.data.regs hPc3 hSp3 hRaAl hSwV hMemEpil
      h203 h204 h205 h206 h207 h208 h209 h210 h211 h212 h213 h214 h215
  let stackW' : Nat → BitVec 32 := fun i => if i < 8 then stackW8' i else sw216 (i - 8)
  have hMemFinal : st1255.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 outW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
    rw [← wordRegionV2_merge spBase 8 216 stackW8' sw216 (by decide)]
    exact sep_ac (by ac_rfl) hMem4
  have hAlg := dalekMulSpec_mod_p25519_gen a b hOk
    (fun i => hABnd i.val i.isLt) (fun i => hBBnd i.val i.isLt)
  have hOutFn : (fun i : Fin 10 => outW i.val) = dalekMulSpec a b := funext hOutSpec
  refine ⟨st1255, stackW', outW, ((hB1.trans hB2).trans hB3).trans hB4,
    by rw [hL4, hL3, hL2, hL1], hPc4, hSp4.trans hSpEq.symm, hCal4, hMemFinal, hOutSpec,
    by rw [hOutFn]; exact hAlg.1, fun i hi => by rw [hOutSpec ⟨i, hi⟩]; exact hAlg.2 ⟨i, hi⟩⟩

/-- **Universal 1,255-Step Machine-Code Correctness of `FieldElement2625::mul`
(`0x6000_f630`, `47` callers in `bao1x-boot0.img`, `< 2 ^ 27` symmetric corollary, `<= std3`).** -/
theorem bao1xBoot0_fe2625_mul_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_f630#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 896#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hStV : (CryptoRegionV2.word spBase 224 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 10 outInit).Valid)
    (hAV : (CryptoRegionV2.word pA 10 aW).Valid) (hBV : (CryptoRegionV2.word pB 10 bW).Valid)
    (hABnd : ∀ i < 10, (aW i).toNat < 2 ^ 27) (hBBnd : ∀ i < 10, (bW i).toNat < 2 ^ 27)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 224 stackW).asSep ⋆ (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => aW i.val
    let b : Fin 10 → BitVec 32 := fun i => bW i.val
    ∃ (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env 1255 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 896#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW').asSep ⋆ (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW i.val = dalekMulSpec a b i) ∧
      fe2625Val (fun i => outW i.val) % p25519 = (fe2625Val a * fe2625Val b) % p25519 ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) :=
  bao1xBoot0_fe2625_mul_mod_p25519_gen env st frame spBase pOut pA pB stackW outInit aW bW ra
    ⟨by decide, by decide, by decide⟩ hPc hSp hA0 hA1 hA2 hRa hRaAl hStV hOutV hAV hBV
    hABnd hBBnd hMem

/-- **Compositional `CryptoCallSpec` wrapper for `FieldElement2625::mul` (`0x6000_f630`, `224` w):**
Because `CryptoCallSpec` carries no ghost heap variable, `Post` existentially quantifies input
limbs; Boot0 callers compose `bao1xBoot0_fe2625_mul_mod_p25519{_gen}` directly for limb binding. -/
@[expose] def fe2625MulCallSpec (env : MmioEnv 32) : CryptoCallSpec env 0x6000_f630#32 where
  Pre rf P := ∃ (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32),
    rf.get .sp = spBase + 896#32 ∧ rf.get .a0 = pOut ∧ rf.get .a1 = pA ∧ rf.get .a2 = pB ∧
    (CryptoRegionV2.word spBase 224 stackW).Valid ∧
    (CryptoRegionV2.word pOut 10 outInit).Valid ∧
    (CryptoRegionV2.word pA 10 aW).Valid ∧ (CryptoRegionV2.word pB 10 bW).Valid ∧
    (∀ i < 10, (aW i).toNat < 2 ^ 27) ∧ (∀ i < 10, (bW i).toNat < 2 ^ 27) ∧
    P = ((CryptoRegionV2.word spBase 224 stackW).asSep ⋆
         (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
         (CryptoRegionV2.word pA 10 aW).asSep ⋆
         (CryptoRegionV2.word pB 10 bW).asSep)
  Post rf rf' Q :=
    rf'.get .sp = rf.get .sp ∧
    (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      rf'.get r = rf.get r) ∧
    ∃ (spBase : BitVec 32) (stackW' outW aW bW : Nat → BitVec 32),
      rf.get .sp = spBase + 896#32 ∧
      Q = ((CryptoRegionV2.word spBase 224 stackW').asSep ⋆
           (CryptoRegionV2.word (rf.get .a0) 10 outW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a1) 10 aW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a2) 10 bW).asSep) ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519
  sound st P frame ra hPc hRa hAl hMem hPre := by
    rcases hPre with ⟨spBase, pOut, pA, pB, stackW, outInit, aW, bW,
      hSp, hA0, hA1, hA2, hStV, hOutV, hAV, hBV, hABnd, hBBnd, hPEq⟩
    rw [hPEq] at hMem
    have hMemA : st.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 224 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
      simpa only [Std.ExtHashMap.sep_assoc] using hMem
    obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', _, hMod, hOutBnd⟩ :=
      bao1xBoot0_fe2625_mul_mod_p25519 env st frame spBase pOut pA pB stackW outInit aW bW ra
        hPc hSp hA0 hA1 hA2 hRa hAl hStV hOutV hAV hBV hABnd hBBnd hMemA
    refine ⟨1255, st',
      (CryptoRegionV2.word spBase 224 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 10 outW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep,
      hB, hLog, hPc', by simpa only [Std.ExtHashMap.sep_assoc] using hMem',
      hSp'.trans hSp.symm, hCal, spBase, stackW', outW, aW, bW, hSp,
      by rw [hA0, hA1, hA2], hOutBnd, hMod⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekMulSpec_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekMulSpec_mod_p25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_mul_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_mul_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
