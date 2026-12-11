/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarPhase2B

/-!
# Phase-2B Tier 2C (Part 5): Full Universal Machine-Code Proof of `Scalar29::montgomery_mul`
(`0x6000_e164`, `1,255` RV32IMAC insns + `Scalar29::sub_l` call + epilogue + `ret`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, 100% self-contained:
1. Stage 2C (`0x6000edbe..0x6000_df36`, `227` RV32IMAC insns across `seg 6..10`, Montgomery steps
   `n_6..n_8` + `q_0..q_7` + `AUIPC+JALR` call to `Scalar29::sub_l`).
2. Epilogue + `ret` (`0x6000_f074..0x6000_f0aa`, `15` insns) restoring `sp` and `s0..s11`.
3. End-to-end headline theorem **`bao1xBoot0_scalar29_montgomery_mul_mod_L`** and compositional
   **`scalar29MontMulCallSpec`** proving canonical output `< edL` and
   `(2 ^ 261 * scalar29Val out) % edL = (scalar29Val a * scalar29Val b) % edL` on `bao1x-boot0.img`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Montgomery Helpers (`n_6..n_8`, `q_0..q_7`) & Verified Sub-Traces (`6..10` + Epilogue) -/

private theorem montP6_snd_eq (z : Fin 17 → BitVec 64) : (montP6 z).2 = (s64Lo ((montP5 z).1 + z
    (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64
    (montP5 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP6_fst_eq (z : Fin 17 → BitVec 64) : (((montP5 z).1 + z (f17 6) + mL64 (montP2
    z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1)) +
    mL64 (montP6 z).2 (f9 0)).ushiftRight 29 = (montP6 z).1 := rfl
private theorem u64_mul_L8_lo_p6 (z : Fin 17 → BitVec 64) : (s64Lo ((montP5 z).1 + z (f17 6) + mL64
    (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2
    (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP6 z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m6 (z : Fin 17 → BitVec 64) : (montP6 z).2 <<< 20 = s64Lo (mL64
    (montP6 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p6 (z : Fin 17 → BitVec 64) : (montP6 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP6 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montP7_snd_eq (z : Fin 17 → BitVec 64) : (montP7 z).2 = (s64Lo ((montP6 z).1 + z
    (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64
    (montP6 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP7_fst_eq (z : Fin 17 → BitVec 64) : (((montP6 z).1 + z (f17 7) + mL64 (montP3
    z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1)) +
    mL64 (montP7 z).2 (f9 0)).ushiftRight 29 = (montP7 z).1 := rfl
private theorem u64_mul_L8_lo_p7 (z : Fin 17 → BitVec 64) : (s64Lo ((montP6 z).1 + z (f17 7) + mL64
    (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2
    (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP7 z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m7 (z : Fin 17 → BitVec 64) : (montP7 z).2 <<< 20 = s64Lo (mL64
    (montP7 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p7 (z : Fin 17 → BitVec 64) : (montP7 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP7 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montP8_snd_eq (z : Fin 17 → BitVec 64) : (montP8 z).2 = (s64Lo ((montP7 z).1 + z
    (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64
    (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP8_fst_eq (z : Fin 17 → BitVec 64) : (((montP7 z).1 + z (f17 8) + mL64 (montP0
    z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) +
    mL64 (montP7 z).2 (f9 1)) + mL64 (montP8 z).2 (f9 0)).ushiftRight 29 = (montP8 z).1 := rfl
private theorem u64_mul_L8_lo_p8 (z : Fin 17 → BitVec 64) : (s64Lo ((montP7 z).1 + z (f17 8) + mL64
    (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2
    (f9 2) + mL64 (montP7 z).2 (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP8 z).2 (f9 8))
    := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m8 (z : Fin 17 → BitVec 64) : (montP8 z).2 <<< 20 = s64Lo (mL64
    (montP8 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p8 (z : Fin 17 → BitVec 64) : (montP8 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP8 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montQ0_snd_eq (z : Fin 17 → BitVec 64) : (montQ0 z).2 = s64Lo ((montP8 z).1 + z (f17
    9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9 3) + mL64
    (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1)) &&& SCALAR_M29 := rfl
private theorem montQ0_fst_eq (z : Fin 17 → BitVec 64) : ((montP8 z).1 + z (f17 9) + mL64 (montP1
    z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) +
    mL64 (montP8 z).2 (f9 1)).ushiftRight 29 = (montQ0 z).1 := rfl
private theorem montQ1_snd_eq (z : Fin 17 → BitVec 64) : (montQ1 z).2 = s64Lo ((montQ0 z).1 + z (f17
    10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7 z).2 (f9 3) + mL64
    (montP8 z).2 (f9 2)) &&& SCALAR_M29 := rfl
private theorem montQ1_fst_eq (z : Fin 17 → BitVec 64) : ((montQ0 z).1 + z (f17 10) + mL64 (montP2
    z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9
    2)).ushiftRight 29 = (montQ1 z).1 := rfl
private theorem montQ2_snd_eq (z : Fin 17 → BitVec 64) : (montQ2 z).2 = s64Lo ((montQ1 z).1 + z (f17
    11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8 z).2 (f9 3)) &&&
    SCALAR_M29 := rfl
private theorem montQ2_fst_eq (z : Fin 17 → BitVec 64) : ((montQ1 z).1 + z (f17 11) + mL64 (montP3
    z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8 z).2 (f9 3)).ushiftRight 29 = (montQ2 z).1
    := rfl
private theorem montQ3_snd_eq (z : Fin 17 → BitVec 64) : (montQ3 z).2 = s64Lo ((montQ2 z).1 + z (f17
    12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4)) &&& SCALAR_M29 := rfl
private theorem montQ3_fst_eq (z : Fin 17 → BitVec 64) : ((montQ2 z).1 + z (f17 12) + mL64 (montP4
    z).2 (f9 8) + mL64 (montP8 z).2 (f9 4)).ushiftRight 29 = (montQ3 z).1 := rfl
private theorem montQ4_snd_eq (z : Fin 17 → BitVec 64) : (montQ4 z).2 = s64Lo ((montQ3 z).1 + z (f17
    13) + mL64 (montP5 z).2 (f9 8)) &&& SCALAR_M29 := rfl
private theorem montQ4_fst_eq (z : Fin 17 → BitVec 64) : ((montQ3 z).1 + z (f17 13) + mL64 (montP5
    z).2 (f9 8)).ushiftRight 29 = (montQ4 z).1 := rfl
private theorem montQ5_snd_eq (z : Fin 17 → BitVec 64) : (montQ5 z).2 = s64Lo ((montQ4 z).1 + z (f17
    14) + mL64 (montP6 z).2 (f9 8)) &&& SCALAR_M29 := rfl
private theorem montQ5_fst_eq (z : Fin 17 → BitVec 64) : ((montQ4 z).1 + z (f17 14) + mL64 (montP6
    z).2 (f9 8)).ushiftRight 29 = (montQ5 z).1 := rfl
private theorem montQ6_snd_eq (z : Fin 17 → BitVec 64) : (montQ6 z).2 = s64Lo ((montQ5 z).1 + z (f17
    15) + mL64 (montP7 z).2 (f9 8)) &&& SCALAR_M29 := rfl
private theorem montQ6_fst_eq (z : Fin 17 → BitVec 64) : ((montQ5 z).1 + z (f17 15) + mL64 (montP7
    z).2 (f9 8)).ushiftRight 29 = (montQ6 z).1 := rfl
private theorem montQ7_snd_eq (z : Fin 17 → BitVec 64) : (montQ7 z).2 = s64Lo ((montQ6 z).1 + z (f17
    16) + mL64 (montP8 z).2 (f9 8)) &&& SCALAR_M29 := rfl
private theorem montQ7_fst_eq (z : Fin 17 → BitVec 64) : ((montQ6 z).1 + z (f17 16) + mL64 (montP8
    z).2 (f9 8)).ushiftRight 29 = (montQ7 z).1 := rfl

private noncomputable def tr_sp2b_6 : List (BitVec 32 × Nat × Operation) := [
  (0x6000edbe#32, 4, .MUL .a4 .a3 .s6), (0x6000edc2#32, 4, .AND .a1 .a4 .t6),
  (0x6000edc6#32, 4, .MULHU .s0 .a1 .t4), (0x6000edca#32, 2, .ADD .a2 .a2 .s0),
  (0x6000edcc#32, 4, .MULHU .s0 .a1 .t1), (0x6000edd0#32, 4, .ADD .t3 .t0 .s0),
  (0x6000edd4#32, 4, .MULHU .s0 .a1 .t2), (0x6000edd8#32, 2, .ADD .s5 .s5 .s0),
  (0x6000edda#32, 4, .MULHU .s0 .a1 .s11), (0x6000edde#32, 2, .ADD .s7 .s7 .s0),
  (0x6000ede0#32, 4, .MULHU .s0 .a1 .a7), (0x6000ede4#32, 4, .ADDI .t5 .x0 (.int64 333)),
  (0x6000ede8#32, 2, .ADD .a6 .a6 .s0), (0x6000edea#32, 4, .SRLI .a5 .a1 12),
  (0x6000edee#32, 4, .LW .s0 ⟨.sp, (.int64 376)⟩), (0x6000edf2#32, 2, .ADD .a5 .a5 .s0),
  (0x6000edf4#32, 2, .SLLI .a4 .a4 20), (0x6000edf6#32, 2, .ADD .ra .ra .a4),
  (0x6000edf8#32, 4, .SLTU .t0 .ra .a4), (0x6000edfc#32, 2, .ADD .t0 .t0 .a5),
  (0x6000edfe#32, 4, .MUL .a4 .a1 .t4), (0x6000ee02#32, 2, .ADD .a3 .a3 .a4),
  (0x6000ee04#32, 4, .SLTU .a4 .a3 .a4), (0x6000ee08#32, 4, .ADD .s9 .a2 .a4),
  (0x6000ee0c#32, 4, .MUL .a4 .a1 .t1), (0x6000ee10#32, 2, .ADD .a4 .a4 .s1),
  (0x6000ee12#32, 4, .SLTU .a5 .a4 .s1), (0x6000ee16#32, 2, .ADD .a5 .a5 .t3),
  (0x6000ee18#32, 4, .MUL .s1 .a1 .t2), (0x6000ee1c#32, 2, .ADD .s1 .s1 .s8),
  (0x6000ee1e#32, 4, .SLTU .s0 .s1 .s8), (0x6000ee22#32, 2, .ADD .s5 .s5 .s0),
  (0x6000ee24#32, 4, .MUL .s0 .a1 .s11), (0x6000ee28#32, 2, .ADD .s0 .s0 .a0),
  (0x6000ee2a#32, 4, .SLTU .a0 .s0 .a0), (0x6000ee2e#32, 2, .ADD .s7 .s7 .a0),
  (0x6000ee30#32, 4, .MUL .a1 .a1 .t5), (0x6000ee34#32, 4, .LW .a0 ⟨.sp, (.int64 348)⟩),
  (0x6000ee38#32, 4, .ADD .t3 .a0 .a1), (0x6000ee3c#32, 4, .SLTU .a0 .t3 .a0),
  (0x6000ee40#32, 2, .ADD .a6 .a6 .a0), (0x6000ee42#32, 2, .SRLI .a3 .a3 29),
  (0x6000ee44#32, 4, .SLLI .a2 .s9 3), (0x6000ee48#32, 2, .OR .a2 .a2 .a3),
  (0x6000ee4a#32, 4, .SRLI .a3 .s9 29), (0x6000ee4e#32, 2, .ADD .a3 .a3 .a5),
  (0x6000ee50#32, 2, .ADD .a2 .a2 .a4), (0x6000ee52#32, 4, .SLTU .a4 .a2 .a4),
  (0x6000ee56#32, 2, .ADD .a3 .a3 .a4)
] -- 49 insns

private noncomputable def tr_sp2b_7 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ee58#32, 4, .MUL .a4 .a2 .s6), (0x6000ee5c#32, 4, .AND .a1 .a4 .t6),
  (0x6000ee60#32, 4, .MULHU .a0 .a1 .t4), (0x6000ee64#32, 2, .ADD .a0 .a0 .a3),
  (0x6000ee66#32, 4, .MULHU .a3 .a1 .t1), (0x6000ee6a#32, 2, .ADD .s5 .s5 .a3),
  (0x6000ee6c#32, 4, .MULHU .a3 .a1 .t2), (0x6000ee70#32, 2, .ADD .s7 .s7 .a3),
  (0x6000ee72#32, 4, .MULHU .a3 .a1 .s11), (0x6000ee76#32, 2, .ADD .a6 .a6 .a3),
  (0x6000ee78#32, 4, .MULHU .a3 .a1 .t5), (0x6000ee7c#32, 4, .ADD .s8 .s3 .a3),
  (0x6000ee80#32, 4, .SRLI .a5 .a1 12), (0x6000ee84#32, 4, .LW .a3 ⟨.sp, (.int64 380)⟩),
  (0x6000ee88#32, 2, .ADD .a5 .a5 .a3), (0x6000ee8a#32, 2, .SLLI .a4 .a4 20),
  (0x6000ee8c#32, 4, .LW .a7 ⟨.sp, (.int64 360)⟩), (0x6000ee90#32, 2, .ADD .a7 .a7 .a4),
  (0x6000ee92#32, 4, .SLTU .a4 .a7 .a4), (0x6000ee96#32, 4, .ADD .s3 .a5 .a4),
  (0x6000ee9a#32, 4, .MUL .a5 .a1 .t4), (0x6000ee9e#32, 2, .ADD .a2 .a2 .a5),
  (0x6000eea0#32, 4, .SLTU .a5 .a2 .a5), (0x6000eea4#32, 4, .ADD .s9 .a0 .a5),
  (0x6000eea8#32, 4, .MUL .a5 .a1 .t1), (0x6000eeac#32, 2, .ADD .a5 .a5 .s1),
  (0x6000eeae#32, 4, .SLTU .s1 .a5 .s1), (0x6000eeb2#32, 2, .ADD .s5 .s5 .s1),
  (0x6000eeb4#32, 4, .MUL .s1 .a1 .t2), (0x6000eeb8#32, 2, .ADD .s1 .s1 .s0),
  (0x6000eeba#32, 4, .SLTU .s0 .s1 .s0), (0x6000eebe#32, 2, .ADD .s7 .s7 .s0),
  (0x6000eec0#32, 4, .MUL .s0 .a1 .s11), (0x6000eec4#32, 2, .ADD .s0 .s0 .t3),
  (0x6000eec6#32, 4, .SLTU .a4 .s0 .t3), (0x6000eeca#32, 2, .ADD .a6 .a6 .a4),
  (0x6000eecc#32, 4, .MUL .a1 .a1 .t5), (0x6000eed0#32, 4, .LW .a0 ⟨.sp, (.int64 356)⟩),
  (0x6000eed4#32, 2, .ADD .a1 .a1 .a0), (0x6000eed6#32, 4, .SLTU .a3 .a1 .a0),
  (0x6000eeda#32, 2, .ADD .s8 .s8 .a3), (0x6000eedc#32, 2, .SRLI .a2 .a2 29),
  (0x6000eede#32, 4, .SLLI .a0 .s9 3), (0x6000eee2#32, 2, .OR .a0 .a0 .a2),
  (0x6000eee4#32, 4, .SRLI .a2 .s9 29), (0x6000eee8#32, 2, .ADD .a2 .a2 .s5),
  (0x6000eeea#32, 2, .ADD .a0 .a0 .a5), (0x6000eeec#32, 4, .SLTU .a5 .a0 .a5),
  (0x6000eef0#32, 4, .MUL .a4 .a0 .s6), (0x6000eef4#32, 2, .ADD .a2 .a2 .a5)
] -- 50 insns

private noncomputable def tr_sp2b_8 : List (BitVec 32 × Nat × Operation) := [
  (0x6000eef6#32, 4, .AND .a5 .a4 .t6), (0x6000eefa#32, 4, .MULHU .a3 .a5 .t4),
  (0x6000eefe#32, 4, .ADD .t3 .a3 .a2), (0x6000ef02#32, 4, .MULHU .a3 .a5 .t1),
  (0x6000ef06#32, 2, .ADD .s7 .s7 .a3), (0x6000ef08#32, 4, .MULHU .a3 .a5 .t2),
  (0x6000ef0c#32, 2, .ADD .a6 .a6 .a3), (0x6000ef0e#32, 4, .MULHU .a3 .a5 .s11),
  (0x6000ef12#32, 2, .ADD .s8 .s8 .a3), (0x6000ef14#32, 4, .MULHU .a3 .a5 .t5),
  (0x6000ef18#32, 2, .ADD .s2 .s2 .a3), (0x6000ef1a#32, 4, .MUL .a3 .a5 .t4),
  (0x6000ef1e#32, 4, .MUL .s9 .a5 .t1), (0x6000ef22#32, 4, .MUL .t4 .a5 .t2),
  (0x6000ef26#32, 4, .MUL .t1 .a5 .s11), (0x6000ef2a#32, 4, .MUL .t5 .a5 .t5),
  (0x6000ef2e#32, 2, .SRLI .a5 .a5 12), (0x6000ef30#32, 4, .LW .a2 ⟨.sp, (.int64 384)⟩),
  (0x6000ef34#32, 2, .ADD .a5 .a5 .a2), (0x6000ef36#32, 2, .SLLI .a4 .a4 20),
  (0x6000ef38#32, 4, .LW .s5 ⟨.sp, (.int64 388)⟩), (0x6000ef3c#32, 2, .ADD .s5 .s5 .a4),
  (0x6000ef3e#32, 4, .SLTU .a4 .s5 .a4), (0x6000ef42#32, 2, .ADD .a5 .a5 .a4),
  (0x6000ef44#32, 2, .ADD .a0 .a0 .a3), (0x6000ef46#32, 4, .SLTU .a3 .a0 .a3),
  (0x6000ef4a#32, 2, .ADD .t3 .t3 .a3), (0x6000ef4c#32, 4, .ADD .a2 .s1 .s9),
  (0x6000ef50#32, 4, .SLTU .a4 .a2 .s1), (0x6000ef54#32, 2, .ADD .a4 .a4 .s7),
  (0x6000ef56#32, 2, .ADD .t4 .t4 .s0), (0x6000ef58#32, 4, .SLTU .s1 .t4 .s0),
  (0x6000ef5c#32, 2, .ADD .a6 .a6 .s1), (0x6000ef5e#32, 2, .ADD .t1 .t1 .a1),
  (0x6000ef60#32, 4, .SLTU .a1 .t1 .a1), (0x6000ef64#32, 2, .ADD .a1 .a1 .s8),
  (0x6000ef66#32, 2, .ADD .t5 .t5 .s4), (0x6000ef68#32, 2, .SRLI .a0 .a0 29),
  (0x6000ef6a#32, 4, .SLTU .s1 .t5 .s4), (0x6000ef6e#32, 2, .ADD .s1 .s1 .s2),
  (0x6000ef70#32, 4, .SLLI .a3 .t3 3), (0x6000ef74#32, 2, .OR .a0 .a0 .a3),
  (0x6000ef76#32, 4, .SRLI .a3 .t3 29), (0x6000ef7a#32, 2, .ADD .a3 .a3 .a4),
  (0x6000ef7c#32, 2, .ADD .a0 .a0 .a2), (0x6000ef7e#32, 4, .SLTU .a2 .a0 .a2),
  (0x6000ef82#32, 4, .SRLI .a4 .a0 29), (0x6000ef86#32, 2, .ADD .a2 .a2 .a3),
  (0x6000ef88#32, 4, .SLLI .a3 .a2 3), (0x6000ef8c#32, 2, .OR .a3 .a3 .a4),
  (0x6000ef8e#32, 4, .AND .a0 .a0 .t6), (0x6000ef92#32, 2, .SRLI .a2 .a2 29)
] -- 52 insns

private noncomputable def tr_sp2b_9 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ef94#32, 2, .ADD .a2 .a2 .a6), (0x6000ef96#32, 2, .ADD .a3 .a3 .t4),
  (0x6000ef98#32, 4, .AND .a4 .a3 .t6), (0x6000ef9c#32, 4, .SW .a0 ⟨.sp, (.int64 392)⟩),
  (0x6000efa0#32, 4, .SLTU .a0 .a3 .t4), (0x6000efa4#32, 2, .SRLI .a3 .a3 29),
  (0x6000efa6#32, 2, .ADD .a0 .a0 .a2), (0x6000efa8#32, 4, .SLLI .a2 .a0 3),
  (0x6000efac#32, 2, .OR .a2 .a2 .a3), (0x6000efae#32, 2, .SRLI .a0 .a0 29),
  (0x6000efb0#32, 2, .ADD .a0 .a0 .a1), (0x6000efb2#32, 2, .ADD .a2 .a2 .t1),
  (0x6000efb4#32, 4, .AND .a1 .a2 .t6), (0x6000efb8#32, 4, .SW .a4 ⟨.sp, (.int64 396)⟩),
  (0x6000efbc#32, 4, .SLTU .a3 .a2 .t1), (0x6000efc0#32, 2, .SRLI .a2 .a2 29),
  (0x6000efc2#32, 2, .ADD .a0 .a0 .a3), (0x6000efc4#32, 4, .SLLI .a3 .a0 3),
  (0x6000efc8#32, 2, .OR .a2 .a2 .a3), (0x6000efca#32, 2, .SRLI .a0 .a0 29),
  (0x6000efcc#32, 2, .ADD .a0 .a0 .s1), (0x6000efce#32, 2, .ADD .a2 .a2 .t5),
  (0x6000efd0#32, 4, .AND .a3 .a2 .t6), (0x6000efd4#32, 4, .SW .a1 ⟨.sp, (.int64 400)⟩),
  (0x6000efd8#32, 4, .SLTU .a1 .a2 .t5), (0x6000efdc#32, 2, .ADD .a0 .a0 .a1),
  (0x6000efde#32, 2, .SRLI .a2 .a2 29), (0x6000efe0#32, 4, .SW .a3 ⟨.sp, (.int64 404)⟩),
  (0x6000efe4#32, 4, .SLLI .a1 .a0 3), (0x6000efe8#32, 2, .OR .a1 .a1 .a2),
  (0x6000efea#32, 2, .SRLI .a0 .a0 29)
] -- 31 insns

private noncomputable def tr_sp2b_10 : List (BitVec 32 × Nat × Operation) := [
  (0x6000efec#32, 4, .LW .a2 ⟨.sp, (.int64 368)⟩), (0x6000eff0#32, 2, .ADD .a0 .a0 .a2),
  (0x6000eff2#32, 2, .ADD .a1 .a1 .s10), (0x6000eff4#32, 4, .SLTU .a2 .a1 .s10),
  (0x6000eff8#32, 4, .SRLI .a3 .a1 29), (0x6000effc#32, 2, .ADD .a0 .a0 .a2),
  (0x6000effe#32, 4, .SLLI .a2 .a0 3), (0x6000f002#32, 2, .OR .a2 .a2 .a3),
  (0x6000f004#32, 2, .SRLI .a0 .a0 29), (0x6000f006#32, 2, .ADD .a0 .a0 .t0),
  (0x6000f008#32, 2, .ADD .a2 .a2 .ra), (0x6000f00a#32, 4, .SLTU .a3 .a2 .ra),
  (0x6000f00e#32, 4, .SRLI .a4 .a2 29), (0x6000f012#32, 2, .ADD .a0 .a0 .a3),
  (0x6000f014#32, 4, .SLLI .a3 .a0 3), (0x6000f018#32, 2, .OR .a3 .a3 .a4),
  (0x6000f01a#32, 2, .SRLI .a0 .a0 29), (0x6000f01c#32, 2, .ADD .a0 .a0 .s3),
  (0x6000f01e#32, 2, .ADD .a3 .a3 .a7), (0x6000f020#32, 4, .SLTU .a4 .a3 .a7),
  (0x6000f024#32, 4, .SRLI .s1 .a3 29), (0x6000f028#32, 2, .ADD .a0 .a0 .a4),
  (0x6000f02a#32, 4, .SLLI .a4 .a0 3), (0x6000f02e#32, 2, .OR .a4 .a4 .s1),
  (0x6000f030#32, 2, .SRLI .a0 .a0 29), (0x6000f032#32, 2, .ADD .a0 .a0 .a5),
  (0x6000f034#32, 2, .ADD .a4 .a4 .s5), (0x6000f036#32, 4, .SLTU .a5 .a4 .s5),
  (0x6000f03a#32, 2, .ADD .a0 .a0 .a5), (0x6000f03c#32, 4, .AND .a1 .a1 .t6),
  (0x6000f040#32, 4, .AND .a2 .a2 .t6), (0x6000f044#32, 4, .AND .a3 .a3 .t6),
  (0x6000f048#32, 4, .AND .a5 .a4 .t6), (0x6000f04c#32, 2, .SRLI .a4 .a4 29),
  (0x6000f04e#32, 2, .SLLI .a0 .a0 3), (0x6000f050#32, 2, .OR .a0 .a0 .a4),
  (0x6000f052#32, 4, .SW .a1 ⟨.sp, (.int64 408)⟩), (0x6000f056#32, 4, .SW .a2 ⟨.sp, (.int64 412)⟩),
  (0x6000f05a#32, 4, .SW .a3 ⟨.sp, (.int64 416)⟩), (0x6000f05e#32, 4, .SW .a5 ⟨.sp, (.int64 420)⟩),
  (0x6000f062#32, 4, .SW .a0 ⟨.sp, (.int64 424)⟩), (0x6000f066#32, 2, .ADDI .a1 .sp (.int64 392)),
  (0x6000f068#32, 4, .LW .a0 ⟨.sp, (.int64 352)⟩), (0x6000f06c#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x6000f070#32, 4, .JALR .ra .ra (.int64 (-310)))
] -- 45 insns

private theorem chk_sp2b_6 : boot0CheckTrace tr_sp2b_6 := by decide
private theorem chk_sp2b_7 : boot0CheckTrace tr_sp2b_7 := by decide
private theorem chk_sp2b_8 : boot0CheckTrace tr_sp2b_8 := by decide
private theorem chk_sp2b_9 : boot0CheckTrace tr_sp2b_9 := by decide
private theorem chk_sp2b_10 : boot0CheckTrace tr_sp2b_10 := by decide

private noncomputable def tr_mmul_epil : List (BitVec 32 × Nat × Operation) := [
  (0x6000f074#32, 4, .LW .ra ⟨.sp, (.int64 476)⟩), (0x6000f078#32, 4, .LW .s0 ⟨.sp, (.int64 472)⟩),
  (0x6000f07c#32, 4, .LW .s1 ⟨.sp, (.int64 468)⟩), (0x6000f080#32, 4, .LW .s2 ⟨.sp, (.int64 464)⟩),
  (0x6000f084#32, 4, .LW .s3 ⟨.sp, (.int64 460)⟩), (0x6000f088#32, 4, .LW .s4 ⟨.sp, (.int64 456)⟩),
  (0x6000f08c#32, 4, .LW .s5 ⟨.sp, (.int64 452)⟩), (0x6000f090#32, 4, .LW .s6 ⟨.sp, (.int64 448)⟩),
  (0x6000f094#32, 4, .LW .s7 ⟨.sp, (.int64 444)⟩), (0x6000f098#32, 4, .LW .s8 ⟨.sp, (.int64 440)⟩),
  (0x6000f09c#32, 4, .LW .s9 ⟨.sp, (.int64 436)⟩), (0x6000f0a0#32, 4, .LW .s10 ⟨.sp, (.int64 432)⟩),
  (0x6000f0a4#32, 4, .LW .s11 ⟨.sp, (.int64 428)⟩), (0x6000f0a8#32, 2, .ADDI .sp .sp (.int64 480))
] -- 14 insns

private theorem chk_mmul_epil : boot0CheckTrace tr_mmul_epil := by decide
private theorem dec_mmul_ret :
    boot0FetchDecode 0x6000_f0aa#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 2. Stage-2C Modular Segment Proofs (`0x6000edbe..0x6000_df36`, `227` insns) -/

private structure Cut6Regs where
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a6 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s7 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut6Canon (z : Fin 17 → BitVec 64) : Cut6Regs :=
  {
    r_a2 := s64Lo (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
      mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))),
    r_a3 := s64Hi (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
      mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))),
    r_ra := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s0 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3))),
    r_s1 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))),
    r_s10 := s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_s11 := edL29 (f9 3),
    r_s2 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s3 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s4 := s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s5 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))),
    r_s6 := SCALAR_LFACTOR,
    r_s7 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3))),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t1 := edL29 (f9 1),
    r_t2 := edL29 (f9 2),
    r_t3 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))),
    r_t4 := edL29 (f9 0),
    r_t5 := edL29 (f9 4),
    r_t6 := SCALAR_M29 }

private structure Cut7Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a2 : BitVec 32
  r_a4 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s7 : BitVec 32
  r_s8 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut7Canon (z : Fin 17 → BitVec 64) : Cut7Regs :=
  {
    r_a0 := s64Lo (((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
      mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))),
    r_a1 := s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))),
    r_a2 := s64Hi (((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
      mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))),
    r_a4 := s64Lo ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
      mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1)) *
      SCALAR_LFACTOR,
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3))),
    r_a7 := s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_ra := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s0 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3))),
    r_s1 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))),
    r_s10 := s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_s11 := edL29 (f9 3),
    r_s2 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s3 := s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_s4 := s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s7 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))),
    r_s8 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t1 := edL29 (f9 1),
    r_t2 := edL29 (f9 2),
    r_t4 := edL29 (f9 0),
    r_t5 := edL29 (f9 4),
    r_t6 := SCALAR_M29 }

private structure Cut8Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s3 : BitVec 32
  r_s5 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut8Canon (z : Fin 17 → BitVec 64) : Cut8Regs :=
  {
    r_a0 := (montQ0 z).2,
    r_a1 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8
      z).2 (f9 3))),
    r_a2 := s64Hi ((montQ0 z).1),
    r_a3 := s64Lo ((montQ0 z).1),
    r_a5 := s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))),
    r_a7 := s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_ra := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s1 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))),
    r_s10 := s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_s3 := s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_s5 := s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t1 := s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8
      z).2 (f9 3))),
    r_t4 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))),
    r_t5 := s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))),
    r_t6 := SCALAR_M29 }

private structure Cut9Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a5 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s10 : BitVec 32
  r_s3 : BitVec 32
  r_s5 : BitVec 32
  r_t0 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut9Canon (z : Fin 17 → BitVec 64) : Cut9Regs :=
  {
    r_a0 := s64Hi ((montQ3 z).1),
    r_a1 := s64Lo ((montQ3 z).1),
    r_a5 := s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_ra := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s10 := s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_s3 := s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_s5 := s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t6 := SCALAR_M29 }

private noncomputable def seg6_out (rIn : Cut5Regs) (w : Nat → BitVec 32) :
    Cut6Regs :=
  let v0 := rIn.r_a3 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_t4)
  let v3 := rIn.r_a2 + v2; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_t0 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_s5 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_s7 + v8; let v10 := rvMulhu (v1) (rIn.r_a7); let v11 := rIn.r_a6 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 94; let v14 := v0 <<< 20
  let v15 := rIn.r_ra + v14; let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v16 + v13
  let v18 := v1 * rIn.r_t4; let v19 := rIn.r_a3 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t1
  let v23 := v22 + rIn.r_s1; let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32
  let v25 := v24 + v5; let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_s8
  let v28 := if (v27).ult (rIn.r_s8) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_a0
  let v32 := if (v31).ult (rIn.r_a0) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * 0x0000014d#32; let v35 := w 87 + v34
  let v36 := if (v35).ult (w 87) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v39 ||| v38
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v42 + v44
  let outR : Cut6Regs :=
    { r_a2 := v43, r_a3 := v45, r_a6 := v37, r_ra := v15, r_s0 := v31, r_s1 := v27,
      r_s10 := rIn.r_s10, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s3 := rIn.r_s3, r_s4 := rIn.r_s4,
      r_s5 := v29, r_s6 := rIn.r_s6, r_s7 := v33, r_t0 := v17, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2,
      r_t3 := v35, r_t4 := rIn.r_t4, r_t5 := 0x0000014d#32, r_t6 := rIn.r_t6 }
  outR

private theorem seg6_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut5Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut5Canon z)
    (h_w87 : w 87 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))))
    (h_w94 : w 94 = s64Hi (z (f17 14)))
    :
    seg6_out rIn w = cut6Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4)))
    := congrArg Cut5Regs.r_a0 hR
  have h_r_a2 : rIn.r_a2 = s64Hi (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64
    (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := congrArg
    Cut5Regs.r_a2 hR
  have h_r_a3 : rIn.r_a3 = s64Lo (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64
    (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := congrArg
    Cut5Regs.r_a3 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg Cut5Regs.r_a6
    hR
  have h_r_a7 : rIn.r_a7 = edL29 (f9 4) := congrArg Cut5Regs.r_a7 hR
  have h_r_ra : rIn.r_ra = s64Lo (z (f17 14)) := congrArg Cut5Regs.r_ra hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
    mL64 (montP5 z).2 (f9 2))) := congrArg Cut5Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    Cut5Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut5Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut5Regs.r_s2
    hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg Cut5Regs.r_s3
    hR
  have h_r_s4 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut5Regs.r_s4
    hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3))) := congrArg Cut5Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = SCALAR_LFACTOR := congrArg Cut5Regs.r_s6 hR
  have h_r_s7 : rIn.r_s7 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4)))
    := congrArg Cut5Regs.r_s7 hR
  have h_r_s8 : rIn.r_s8 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3))) := congrArg Cut5Regs.r_s8 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
    mL64 (montP5 z).2 (f9 2))) := congrArg Cut5Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = edL29 (f9 1) := congrArg Cut5Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut5Regs.r_t2 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 0) := congrArg Cut5Regs.r_t4 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut5Regs.r_t6 hR
  let x0 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))
  let x1 := ((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64
    (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8)); let x3 := z (f17 14)
  let x4 := (z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9
    2))
  let x5 := (z (f17 13) + mL64 (montP5 z).2 (f9 8))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x7 := (z (f17 11) + mL64 (montP3 z).2 (f9 8))
  let x8 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9
    3))
  let x9 := mL64 (montP6 z).2 (f9 0); let x10 := mL64 (montP6 z).2 (f9 1)
  let x11 := mL64 (montP6 z).2 (f9 2); let x12 := mL64 (montP6 z).2 (f9 3)
  let x13 := mL64 (montP6 z).2 (f9 4); let x14 := mL64 (montP6 z).2 (f9 8); let x15 := (x3 + x14)
  let x16 := (x1 + x9); let x17 := (x10 + x4); let x18 := (x11 + x8); let x19 := (x12 + x0)
  let x20 := (x2 + x13); let x21 := (montP6 z).1; let x22 := (x21 + x17)
  let v0 := rIn.r_a3 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_t4)
  let v3 := rIn.r_a2 + v2; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_t0 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_s5 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_s7 + v8; let v10 := rvMulhu (v1) (rIn.r_a7); let v11 := rIn.r_a6 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 94; let v14 := v0 <<< 20
  let v15 := rIn.r_ra + v14; let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v16 + v13
  let v18 := v1 * rIn.r_t4; let v19 := rIn.r_a3 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t1
  let v23 := v22 + rIn.r_s1; let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32
  let v25 := v24 + v5; let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_s8
  let v28 := if (v27).ult (rIn.r_s8) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_a0
  let v32 := if (v31).ult (rIn.r_a0) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * 0x0000014d#32; let v35 := w 87 + v34
  let v36 := if (v35).ult (w 87) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v39 ||| v38
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v42 + v44
  have h_v0 : v0 = s64Lo ((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2
    (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a3) h_r_s6
  have h_v1 : v1 = (montP6 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t6).trans (montP6_snd_eq z).symm
  have h_v2 : v2 = s64Hi x9 := (congrArg2 rvMulhu h_v1 h_r_t4).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_r_a2 h_v2
  have h_v4 : v4 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_t1).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x10 + s64Hi x4)) rfl h_r_t0 h_v4 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_t2).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add_to v7 ((s64Hi x11 + s64Hi x8)) rfl h_r_s5 h_v6 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_s11).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add v9 rfl h_r_s7 h_v8
  have h_v10 : v10 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_a7).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x13 + s64Hi x2)) rfl h_r_a6 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p6 z)
  have h_v13 := hi_add v13 rfl h_v12 h_w94
  have h_v14 : v14 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p6 z)
  have h_v15 := lo_add v15 x15 rfl h_r_ra h_v14 rfl
  have h_v16 := sltu_hi v16 x15 x14 x3 rfl h_v15 h_v14 (bv64_add_sub_right x3 x14)
  have h_v17 := hi_add_to v17 (s64Hi x15) rfl h_v16 h_v13 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x3]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x9 := (congrArg2 (· * ·) h_v1 h_r_t4).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x16 rfl h_r_a3 h_v18 rfl
  have h_v20 := sltu_hi v20 x16 x9 x1 rfl h_v19 h_v18 (bv64_add_sub_right x1 x9)
  have h_v21 := hi_add_to v21 (s64Hi x16) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v22 : v22 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_t1).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x17 rfl h_v22 h_r_s1 rfl
  have h_v24 := sltu_hi v24 x17 x4 x10 rfl h_v23 h_r_s1 (bv64_add_sub_right x10 x4)
  have h_v25 := hi_add_to v25 (s64Hi x17) rfl h_v24 h_v5 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x4]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_t2).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x18 rfl h_v26 h_r_s8 rfl
  have h_v28 := sltu_hi v28 x18 x8 x11 rfl h_v27 h_r_s8 (bv64_add_sub_right x11 x8)
  have h_v29 := hi_add_to v29 (s64Hi x18) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v30 : v30 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_s11).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x19 rfl h_v30 h_r_a0 rfl
  have h_v32 := sltu_hi v32 x19 x0 x12 rfl h_v31 h_r_a0 (bv64_add_sub_right x12 x0)
  have h_v33 := hi_add_to v33 (s64Hi x19) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x12,
    s64Hi x19]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v34 : v34 = s64Lo x13 := (congrArg2 (· * ·) h_v1 edL29_4_eq).trans (u64_mul_lo_s (montP6
    z).2 (edL29 (f9 4)))
  have h_v35 := lo_add v35 x20 rfl h_w87 h_v34 rfl
  have h_v36 := sltu_hi v36 x20 x2 x13 rfl h_v35 h_w87 (bv64_add_sub_left x2 x13)
  have h_v37 := hi_add_to v37 (s64Hi x20) rfl h_v11 h_v36 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x2,
    s64Hi x20]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v38 : v38 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v39 : v39 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v40 : v40 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v39 h_v38).trans (u64_shr29_lo_hl
    x16)).trans (congrArg s64Lo (montP6_fst_eq z))
  have h_v41 : v41 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP6_fst_eq z))
  have h_v42 := hi_add_to v42 ((s64Hi x17 + s64Hi x21)) rfl h_v41 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x17, s64Hi x21]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v43 := lo_add v43 x22 rfl h_v40 h_v23 rfl
  have h_v44 := sltu_hi v44 x22 x17 x21 rfl h_v43 h_v23 (bv64_add_sub_right x21 x17)
  have h_v45 := hi_add_to v45 (s64Hi x22) rfl h_v42 h_v44 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : Cut6Regs :=
    { r_a2 := v43, r_a3 := v45, r_a6 := v37, r_ra := v15, r_s0 := v31, r_s1 := v27,
      r_s10 := rIn.r_s10, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s3 := rIn.r_s3, r_s4 := rIn.r_s4,
      r_s5 := v29, r_s6 := rIn.r_s6, r_s7 := v33, r_t0 := v17, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2,
      r_t3 := v35, r_t4 := rIn.r_t4, r_t5 := 0x0000014d#32, r_t6 := rIn.r_t6 }
  have h_or0 : v43 = s64Lo (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2
    (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))) := h_v43.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP6 z).1, mL64 (montP3 z).2 (f9 4), mL64 (montP4 z).2 (f9 3), mL64
    (montP5 z).2 (f9 2), mL64 (montP6 z).2 (f9 1), z (f17 7)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or1 : v45 = s64Hi (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2
    (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))) := h_v45.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP6 z).1, mL64 (montP3 z).2 (f9 4), mL64 (montP4 z).2 (f9 3), mL64
    (montP5 z).2 (f9 2), mL64 (montP6 z).2 (f9 1), z (f17 7)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or2 : v37 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))) :=
    h_v37
  have h_or3 : v15 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_v15
  have h_or4 : v31 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3))) := h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), z (f17 9)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or5 : v27 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64
    (montP6 z).2 (f9 2), z (f17 8)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or6 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_s10
  have h_or7 : rIn.r_s11 = edL29 (f9 3) := h_r_s11
  have h_or8 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s2
  have h_or9 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_r_s3
  have h_or10 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s4
  have h_or11 : v29 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq
    (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64
    (montP6 z).2 (f9 2), z (f17 8)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or12 : rIn.r_s6 = SCALAR_LFACTOR := h_r_s6
  have h_or13 : v33 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3))) := h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), z (f17 9)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or14 : v17 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_v17
  have h_or15 : rIn.r_t1 = edL29 (f9 1) := h_r_t1; have h_or16 : rIn.r_t2 = edL29 (f9 2) := h_r_t2
  have h_or17 : v35 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))) :=
    h_v35
  have h_or18 : rIn.r_t4 = edL29 (f9 0) := h_r_t4
  have h_or19 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or20 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  change outR = _
  dsimp only [outR, cut6Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19, h_or20]

private theorem scalar29_mmul_seg6 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000edbe#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a2 := st0.mach.data.regs.get .a2,
        r_a3 := st0.mach.data.regs.get .a3, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
        r_s3 := st0.mach.data.regs.get .s3, r_s4 := st0.mach.data.regs.get .s4,
        r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
        r_s7 := st0.mach.data.regs.get .s7, r_s8 := st0.mach.data.regs.get .s8,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t4 := st0.mach.data.regs.get .t4,
        r_t6 := st0.mach.data.regs.get .t6 : Cut5Regs } = cut5Canon z)
    (h_w87 : w 87 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))))
    (h_w94 : w 94 = s64Hi (z (f17 14)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 49 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000ee58#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a2 := st1.mach.data.regs.get .a2, r_a3 := st1.mach.data.regs.get .a3,
        r_a6 := st1.mach.data.regs.get .a6, r_ra := st1.mach.data.regs.get .ra,
        r_s0 := st1.mach.data.regs.get .s0, r_s1 := st1.mach.data.regs.get .s1,
        r_s10 := st1.mach.data.regs.get .s10, r_s11 := st1.mach.data.regs.get .s11,
        r_s2 := st1.mach.data.regs.get .s2, r_s3 := st1.mach.data.regs.get .s3,
        r_s4 := st1.mach.data.regs.get .s4, r_s5 := st1.mach.data.regs.get .s5,
        r_s6 := st1.mach.data.regs.get .s6, r_s7 := st1.mach.data.regs.get .s7,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t3 := st1.mach.data.regs.get .t3,
        r_t4 := st1.mach.data.regs.get .t4, r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : Cut6Regs } = cut6Canon z := by
  intro wOut
  let rIn : Cut5Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a2 := st0.mach.data.regs.get .a2,
      r_a3 := st0.mach.data.regs.get .a3, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
      r_s3 := st0.mach.data.regs.get .s3, r_s4 := st0.mach.data.regs.get .s4,
      r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
      r_s7 := st0.mach.data.regs.get .s7, r_s8 := st0.mach.data.regs.get .s8,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t4 := st0.mach.data.regs.get .t4,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a2,
    .val rIn.r_a2), (.a3, .val rIn.r_a3), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val
    rIn.r_ra), (.s1, .val rIn.r_s1), (.s10, .val rIn.r_s10), (.s11, .val rIn.r_s11), (.s2, .val
    rIn.r_s2), (.s3, .val rIn.r_s3), (.s4, .val rIn.r_s4), (.s5, .val rIn.r_s5), (.s6, .val
    rIn.r_s6), (.s7, .val rIn.r_s7), (.s8, .val rIn.r_s8), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t4, .val rIn.r_t4), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg6_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut6Regs × CryptoMemV2 :=
    let rO : Cut6Regs :=
      { r_a2 := (s.regs.get .a2).eval, r_a3 := (s.regs.get .a3).eval, r_a6 := (s.regs.get .a6).eval,
        r_ra := (s.regs.get .ra).eval, r_s0 := (s.regs.get .s0).eval, r_s1 := (s.regs.get .s1).eval,
        r_s10 := (s.regs.get .s10).eval, r_s11 := (s.regs.get .s11).eval,
        r_s2 := (s.regs.get .s2).eval, r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval,
        r_s5 := (s.regs.get .s5).eval, r_s6 := (s.regs.get .s6).eval, r_s7 := (s.regs.get .s7).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t3 := (s.regs.get .t3).eval, r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut6Regs × CryptoMemV2 := (0x6000ee58#32, mulSp + 0#32, o,
    ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_6 chk_sp2b_6 ⟨0x6000edbe#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg6_out_eq z rIn w hRegs h_w87 h_w94
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut6Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a2).1, (hAg1 .a3).1, (hAg1 .a6).1, (hAg1 .ra).1, (hAg1 .s0).1, (hAg1 .s1).1, (hAg1
      .s10).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s3).1, (hAg1 .s4).1, (hAg1 .s5).1, (hAg1 .s6).1,
      (hAg1 .s7).1, (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t3).1, (hAg1 .t4).1, (hAg1
      .t5).1, (hAg1 .t6).1]

private noncomputable def seg7_out (rIn : Cut6Regs) (w : Nat → BitVec 32) :
    Cut7Regs :=
  let v0 := rIn.r_a2 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_t4)
  let v3 := v2 + rIn.r_a3; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_s5 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_s7 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_a6 + v8; let v10 := rvMulhu (v1) (rIn.r_t5); let v11 := rIn.r_s3 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 95; let v14 := v0 <<< 20; let v15 := w 90 + v14
  let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v13 + v16; let v18 := v1 * rIn.r_t4
  let v19 := rIn.r_a2 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t1; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_s0
  let v28 := if (v27).ult (rIn.r_s0) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_t3
  let v32 := if (v31).ult (rIn.r_t3) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * rIn.r_t5; let v35 := v34 + w 89
  let v36 := if (v35).ult (w 89) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v39 ||| v38
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v43 * rIn.r_s6; let v46 := v42 + v44
  let outR : Cut7Regs :=
    { r_a0 := v43, r_a1 := v35, r_a2 := v46, r_a4 := v45, r_a6 := v33, r_a7 := v15,
      r_ra := rIn.r_ra, r_s0 := v31, r_s1 := v27, r_s10 := rIn.r_s10, r_s11 := rIn.r_s11,
      r_s2 := rIn.r_s2, r_s3 := v17, r_s4 := rIn.r_s4, r_s7 := v29, r_s8 := v37, r_t0 := rIn.r_t0,
      r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t4 := rIn.r_t4, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  outR

private theorem seg7_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut6Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut6Canon z)
    (h_w89 : w 89 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))))
    (h_w90 : w 90 = s64Lo (z (f17 15)))
    (h_w95 : w 95 = s64Hi (z (f17 15)))
    :
    seg7_out rIn w = cut7Canon z := by
  have h_r_a2 : rIn.r_a2 = s64Lo (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64
    (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))) := congrArg
    Cut6Regs.r_a2 hR
  have h_r_a3 : rIn.r_a3 = s64Hi (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64
    (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))) := congrArg
    Cut6Regs.r_a3 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9
    4))) := congrArg Cut6Regs.r_a6 hR
  have h_r_ra : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut6Regs.r_ra
    hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3))) := congrArg Cut6Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := congrArg Cut6Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    Cut6Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut6Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut6Regs.r_s2
    hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg Cut6Regs.r_s3
    hR
  have h_r_s4 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut6Regs.r_s4
    hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := congrArg Cut6Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = SCALAR_LFACTOR := congrArg Cut6Regs.r_s6 hR
  have h_r_s7 : rIn.r_s7 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3))) := congrArg Cut6Regs.r_s7 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut6Regs.r_t0
    hR
  have h_r_t1 : rIn.r_t1 = edL29 (f9 1) := congrArg Cut6Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut6Regs.r_t2 hR
  have h_r_t3 : rIn.r_t3 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9
    4))) := congrArg Cut6Regs.r_t3 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 0) := congrArg Cut6Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 4) := congrArg Cut6Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut6Regs.r_t6 hR
  let x0 := ((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64
    (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))
  let x1 := (z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))
  let x2 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x3 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9
    3))
  let x4 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9
    3) + mL64 (montP6 z).2 (f9 2))
  let x5 := (z (f17 13) + mL64 (montP5 z).2 (f9 8))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x7 := (z (f17 11) + mL64 (montP3 z).2 (f9 8)); let x8 := z (f17 15)
  let x9 := mL64 (montP7 z).2 (f9 0); let x10 := mL64 (montP7 z).2 (f9 1)
  let x11 := mL64 (montP7 z).2 (f9 2); let x12 := mL64 (montP7 z).2 (f9 3)
  let x13 := mL64 (montP7 z).2 (f9 4); let x14 := mL64 (montP7 z).2 (f9 8); let x15 := (x8 + x14)
  let x16 := (x0 + x9); let x17 := (x10 + x4); let x18 := (x11 + x3); let x19 := (x12 + x1)
  let x20 := (x13 + x7); let x21 := (montP7 z).1; let x22 := (x21 + x17)
  let v0 := rIn.r_a2 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_t4)
  let v3 := v2 + rIn.r_a3; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_s5 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_s7 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_a6 + v8; let v10 := rvMulhu (v1) (rIn.r_t5); let v11 := rIn.r_s3 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 95; let v14 := v0 <<< 20; let v15 := w 90 + v14
  let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v13 + v16; let v18 := v1 * rIn.r_t4
  let v19 := rIn.r_a2 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t1; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_s0
  let v28 := if (v27).ult (rIn.r_s0) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_t3
  let v32 := if (v31).ult (rIn.r_t3) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * rIn.r_t5; let v35 := v34 + w 89
  let v36 := if (v35).ult (w 89) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v39 ||| v38
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v43 * rIn.r_s6; let v46 := v42 + v44
  have h_v0 : v0 = s64Lo ((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2
    (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a2) h_r_s6
  have h_v1 : v1 = (montP7 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t6).trans (montP7_snd_eq z).symm
  have h_v2 : v2 = s64Hi x9 := (congrArg2 rvMulhu h_v1 h_r_t4).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add_to v3 ((s64Hi x0 + s64Hi x9)) rfl h_v2 h_r_a3 (bv_expr_eq (bvEnv [s64Hi x0,
    s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v4 : v4 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_t1).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x10 + s64Hi x4)) rfl h_r_s5 h_v4 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_t2).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add_to v7 ((s64Hi x11 + s64Hi x3)) rfl h_r_s7 h_v6 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_s11).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add v9 rfl h_r_a6 h_v8
  have h_v10 : v10 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_t5).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x13 + s64Hi x7)) rfl h_r_s3 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p7 z)
  have h_v13 := hi_add v13 rfl h_v12 h_w95
  have h_v14 : v14 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p7 z)
  have h_v15 := lo_add v15 x15 rfl h_w90 h_v14 rfl
  have h_v16 := sltu_hi v16 x15 x14 x8 rfl h_v15 h_v14 (bv64_add_sub_right x8 x14)
  have h_v17 := hi_add_to v17 (s64Hi x15) rfl h_v13 h_v16 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x9 := (congrArg2 (· * ·) h_v1 h_r_t4).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x16 rfl h_r_a2 h_v18 rfl
  have h_v20 := sltu_hi v20 x16 x9 x0 rfl h_v19 h_v18 (bv64_add_sub_right x0 x9)
  have h_v21 := hi_add_to v21 (s64Hi x16) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v22 : v22 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_t1).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x17 rfl h_v22 h_r_s1 rfl
  have h_v24 := sltu_hi v24 x17 x4 x10 rfl h_v23 h_r_s1 (bv64_add_sub_right x10 x4)
  have h_v25 := hi_add_to v25 (s64Hi x17) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_t2).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x18 rfl h_v26 h_r_s0 rfl
  have h_v28 := sltu_hi v28 x18 x3 x11 rfl h_v27 h_r_s0 (bv64_add_sub_right x11 x3)
  have h_v29 := hi_add_to v29 (s64Hi x18) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v30 : v30 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_s11).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x19 rfl h_v30 h_r_t3 rfl
  have h_v32 := sltu_hi v32 x19 x1 x12 rfl h_v31 h_r_t3 (bv64_add_sub_right x12 x1)
  have h_v33 := hi_add_to v33 (s64Hi x19) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x12,
    s64Hi x19]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v34 : v34 = s64Lo x13 := (congrArg2 (· * ·) h_v1 h_r_t5).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 4)))
  have h_v35 := lo_add v35 x20 rfl h_v34 h_w89 rfl
  have h_v36 := sltu_hi v36 x20 x7 x13 rfl h_v35 h_w89 (bv64_add_sub_right x13 x7)
  have h_v37 := hi_add_to v37 (s64Hi x20) rfl h_v11 h_v36 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x7]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v38 : v38 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v39 : v39 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v40 : v40 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v39 h_v38).trans (u64_shr29_lo_hl
    x16)).trans (congrArg s64Lo (montP7_fst_eq z))
  have h_v41 : v41 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP7_fst_eq z))
  have h_v42 := hi_add_to v42 ((s64Hi x17 + s64Hi x21)) rfl h_v41 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x17, s64Hi x21]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v43 := lo_add v43 x22 rfl h_v40 h_v23 rfl
  have h_v44 := sltu_hi v44 x22 x17 x21 rfl h_v43 h_v23 (bv64_add_sub_right x21 x17)
  have h_v45 : v45 = s64Lo ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2
    (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1)) *
    SCALAR_LFACTOR := congrArg2 (· * ·) (h_v43.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP7
    z).1, mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64 (montP6
    z).2 (f9 2), mL64 (montP7 z).2 (f9 1), z (f17 8)]) (.p (.a 0) (.p (.a 5) (.p (.p (.p (.p (.a 6)
    (.a 1)) (.a 2)) (.a 3)) (.a 4)))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3))
    (.a 4)) (.a 5)) rfl))) h_r_s6
  have h_v46 := hi_add_to v46 (s64Hi x22) rfl h_v42 h_v44 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : Cut7Regs :=
    { r_a0 := v43, r_a1 := v35, r_a2 := v46, r_a4 := v45, r_a6 := v33, r_a7 := v15,
      r_ra := rIn.r_ra, r_s0 := v31, r_s1 := v27, r_s10 := rIn.r_s10, r_s11 := rIn.r_s11,
      r_s2 := rIn.r_s2, r_s3 := v17, r_s4 := rIn.r_s4, r_s7 := v29, r_s8 := v37, r_t0 := rIn.r_t0,
      r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t4 := rIn.r_t4, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  have h_or0 : v43 = s64Lo (((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2
    (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))) :=
    h_v43.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP7 z).1, mL64 (montP0 z).2 (f9 8), mL64
    (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64 (montP6 z).2 (f9 2), mL64 (montP7 z).2 (f9
    1), z (f17 8)]) (.p (.a 0) (.p (.a 5) (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4))))
    (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))
  have h_or1 : v35 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))) :=
    h_v35.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64 (montP7 z).2 (f9
    4), z (f17 11)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or2 : v46 = s64Hi (((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2
    (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))) :=
    h_v46.trans (congrArg s64Hi (bv_expr_eq (bvEnv [(montP7 z).1, mL64 (montP0 z).2 (f9 8), mL64
    (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64 (montP6 z).2 (f9 2), mL64 (montP7 z).2 (f9
    1), z (f17 8)]) (.p (.a 0) (.p (.a 5) (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4))))
    (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))
  have h_or3 : v45 = s64Lo ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2
    (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1)) *
    SCALAR_LFACTOR := h_v45
  have h_or4 : v33 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64
    (montP7 z).2 (f9 3))) := h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9
    8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), z (f17 10)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or5 : v15 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_v15
  have h_or6 : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_ra
  have h_or7 : v31 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64
    (montP7 z).2 (f9 3))) := h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9
    8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), z (f17 10)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or8 : v27 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64
    (montP7 z).2 (f9 2), z (f17 9)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or9 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_s10
  have h_or10 : rIn.r_s11 = edL29 (f9 3) := h_r_s11
  have h_or11 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s2
  have h_or12 : v17 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_v17
  have h_or13 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s4
  have h_or14 : v29 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq
    (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64
    (montP7 z).2 (f9 2), z (f17 9)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or15 : v37 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))) :=
    h_v37.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64 (montP7 z).2 (f9
    4), z (f17 11)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or16 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_t0
  have h_or17 : rIn.r_t1 = edL29 (f9 1) := h_r_t1; have h_or18 : rIn.r_t2 = edL29 (f9 2) := h_r_t2
  have h_or19 : rIn.r_t4 = edL29 (f9 0) := h_r_t4; have h_or20 : rIn.r_t5 = edL29 (f9 4) := h_r_t5
  have h_or21 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  change outR = _
  dsimp only [outR, cut7Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19, h_or20, h_or21]

private theorem scalar29_mmul_seg7 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000ee58#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
        r_a6 := st0.mach.data.regs.get .a6, r_ra := st0.mach.data.regs.get .ra,
        r_s0 := st0.mach.data.regs.get .s0, r_s1 := st0.mach.data.regs.get .s1,
        r_s10 := st0.mach.data.regs.get .s10, r_s11 := st0.mach.data.regs.get .s11,
        r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
        r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
        r_s6 := st0.mach.data.regs.get .s6, r_s7 := st0.mach.data.regs.get .s7,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
        r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : Cut6Regs } = cut6Canon z)
    (h_w89 : w 89 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))))
    (h_w90 : w 90 = s64Lo (z (f17 15)))
    (h_w95 : w 95 = s64Hi (z (f17 15)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 50 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000eef6#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a2 := st1.mach.data.regs.get .a2, r_a4 := st1.mach.data.regs.get .a4,
        r_a6 := st1.mach.data.regs.get .a6, r_a7 := st1.mach.data.regs.get .a7,
        r_ra := st1.mach.data.regs.get .ra, r_s0 := st1.mach.data.regs.get .s0,
        r_s1 := st1.mach.data.regs.get .s1, r_s10 := st1.mach.data.regs.get .s10,
        r_s11 := st1.mach.data.regs.get .s11, r_s2 := st1.mach.data.regs.get .s2,
        r_s3 := st1.mach.data.regs.get .s3, r_s4 := st1.mach.data.regs.get .s4,
        r_s7 := st1.mach.data.regs.get .s7, r_s8 := st1.mach.data.regs.get .s8,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t4 := st1.mach.data.regs.get .t4,
        r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : Cut7Regs } = cut7Canon z := by
  intro wOut
  let rIn : Cut6Regs :=
    { r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
      r_a6 := st0.mach.data.regs.get .a6, r_ra := st0.mach.data.regs.get .ra,
      r_s0 := st0.mach.data.regs.get .s0, r_s1 := st0.mach.data.regs.get .s1,
      r_s10 := st0.mach.data.regs.get .s10, r_s11 := st0.mach.data.regs.get .s11,
      r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
      r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
      r_s6 := st0.mach.data.regs.get .s6, r_s7 := st0.mach.data.regs.get .s7,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
      r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a2, .val rIn.r_a2), (.a3,
    .val rIn.r_a3), (.a6, .val rIn.r_a6), (.ra, .val rIn.r_ra), (.s0, .val rIn.r_s0), (.s1, .val
    rIn.r_s1), (.s10, .val rIn.r_s10), (.s11, .val rIn.r_s11), (.s2, .val rIn.r_s2), (.s3, .val
    rIn.r_s3), (.s4, .val rIn.r_s4), (.s5, .val rIn.r_s5), (.s6, .val rIn.r_s6), (.s7, .val
    rIn.r_s7), (.t0, .val rIn.r_t0), (.t1, .val rIn.r_t1), (.t2, .val rIn.r_t2), (.t3, .val
    rIn.r_t3), (.t4, .val rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg7_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut7Regs × CryptoMemV2 :=
    let rO : Cut7Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a2 := (s.regs.get .a2).eval,
        r_a4 := (s.regs.get .a4).eval, r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval,
        r_ra := (s.regs.get .ra).eval, r_s0 := (s.regs.get .s0).eval, r_s1 := (s.regs.get .s1).eval,
        r_s10 := (s.regs.get .s10).eval, r_s11 := (s.regs.get .s11).eval,
        r_s2 := (s.regs.get .s2).eval, r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval,
        r_s7 := (s.regs.get .s7).eval, r_s8 := (s.regs.get .s8).eval, r_t0 := (s.regs.get .t0).eval,
        r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval, r_t4 := (s.regs.get .t4).eval,
        r_t5 := (s.regs.get .t5).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut7Regs × CryptoMemV2 := (0x6000eef6#32, mulSp + 0#32, o,
    ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_7 chk_sp2b_7 ⟨0x6000ee58#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg7_out_eq z rIn w hRegs h_w89 h_w90 h_w95
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut7Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a2).1, (hAg1 .a4).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1
      .ra).1, (hAg1 .s0).1, (hAg1 .s1).1, (hAg1 .s10).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s3).1,
      (hAg1 .s4).1, (hAg1 .s7).1, (hAg1 .s8).1, (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1
      .t4).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def seg8_out (rIn : Cut7Regs) (w : Nat → BitVec 32) :
    Cut8Regs :=
  let v0 := rIn.r_a4 &&& rIn.r_t6; let v1 := rvMulhu (v0) (rIn.r_t4); let v2 := v1 + rIn.r_a2
  let v3 := rvMulhu (v0) (rIn.r_t1); let v4 := rIn.r_s7 + v3; let v5 := rvMulhu (v0) (rIn.r_t2)
  let v6 := rIn.r_a6 + v5; let v7 := rvMulhu (v0) (rIn.r_s11); let v8 := rIn.r_s8 + v7
  let v9 := rvMulhu (v0) (rIn.r_t5); let v10 := rIn.r_s2 + v9; let v11 := v0 * rIn.r_t4
  let v12 := v0 * rIn.r_t1; let v13 := v0 * rIn.r_t2; let v14 := v0 * rIn.r_s11
  let v15 := v0 * rIn.r_t5; let v16 := (v0).ushiftRight 12; let v17 := v16 + w 96
  let v18 := rIn.r_a4 <<< 20; let v19 := w 97 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v17 + v20; let v22 := rIn.r_a0 + v11
  let v23 := if (v22).ult (v11) then 1#32 else 0#32; let v24 := v2 + v23; let v25 := rIn.r_s1 + v12
  let v26 := if (v25).ult (rIn.r_s1) then 1#32 else 0#32; let v27 := v26 + v4
  let v28 := v13 + rIn.r_s0; let v29 := if (v28).ult (rIn.r_s0) then 1#32 else 0#32
  let v30 := v6 + v29; let v31 := v14 + rIn.r_a1
  let v32 := if (v31).ult (rIn.r_a1) then 1#32 else 0#32; let v33 := v32 + v8
  let v34 := v15 + rIn.r_s4; let v35 := (v22).ushiftRight 29
  let v36 := if (v34).ult (rIn.r_s4) then 1#32 else 0#32; let v37 := v36 + v10; let v38 := v24 <<< 3
  let v39 := v35 ||| v38; let v40 := (v24).ushiftRight 29; let v41 := v40 + v27
  let v42 := v39 + v25; let v43 := if (v42).ult (v25) then 1#32 else 0#32
  let v44 := (v42).ushiftRight 29; let v45 := v43 + v41; let v46 := v45 <<< 3
  let v47 := v46 ||| v44; let v48 := v42 &&& rIn.r_t6; let v49 := (v45).ushiftRight 29
  let outR : Cut8Regs :=
    { r_a0 := v48, r_a1 := v33, r_a2 := v49, r_a3 := v47, r_a5 := v21, r_a6 := v30,
      r_a7 := rIn.r_a7, r_ra := rIn.r_ra, r_s1 := v37, r_s10 := rIn.r_s10, r_s3 := rIn.r_s3,
      r_s5 := v19, r_t0 := rIn.r_t0, r_t1 := v31, r_t4 := v28, r_t5 := v34, r_t6 := rIn.r_t6 }
  outR

private theorem seg8_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut7Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut7Canon z)
    (h_w96 : w 96 = s64Hi (z (f17 16)))
    (h_w97 : w 97 = s64Lo (z (f17 16)))
    :
    seg8_out rIn w = cut8Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64
    (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2
    (f9 1))) := congrArg Cut7Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9
    4))) := congrArg Cut7Regs.r_a1 hR
  have h_r_a2 : rIn.r_a2 = s64Hi (((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64
    (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2
    (f9 1))) := congrArg Cut7Regs.r_a2 hR
  have h_r_a4 : rIn.r_a4 = s64Lo ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4
    z).2 (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1)) *
    SCALAR_LFACTOR := congrArg Cut7Regs.r_a4 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3))) := congrArg Cut7Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg Cut7Regs.r_a7
    hR
  have h_r_ra : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut7Regs.r_ra
    hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3))) := congrArg Cut7Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := congrArg Cut7Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    Cut7Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut7Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut7Regs.r_s2
    hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg Cut7Regs.r_s3
    hR
  have h_r_s4 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut7Regs.r_s4
    hR
  have h_r_s7 : rIn.r_s7 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := congrArg Cut7Regs.r_s7 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9
    4))) := congrArg Cut7Regs.r_s8 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut7Regs.r_t0
    hR
  have h_r_t1 : rIn.r_t1 = edL29 (f9 1) := congrArg Cut7Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut7Regs.r_t2 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 0) := congrArg Cut7Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 4) := congrArg Cut7Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut7Regs.r_t6 hR
  let x0 := ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))
  let x1 := (z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7 z).2
    (f9 3))
  let x3 := (z (f17 15) + mL64 (montP7 z).2 (f9 8))
  let x4 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x5 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9
    3) + mL64 (montP7 z).2 (f9 2))
  let x6 := (z (f17 13) + mL64 (montP5 z).2 (f9 8))
  let x7 := (z (f17 12) + mL64 (montP4 z).2 (f9 8)); let x8 := z (f17 16)
  let x9 := mL64 (montP8 z).2 (f9 0); let x10 := mL64 (montP8 z).2 (f9 1)
  let x11 := mL64 (montP8 z).2 (f9 2); let x12 := mL64 (montP8 z).2 (f9 3)
  let x13 := mL64 (montP8 z).2 (f9 4); let x14 := mL64 (montP8 z).2 (f9 8); let x15 := (x8 + x14)
  let x16 := (x0 + x9); let x17 := (x5 + x10); let x18 := (x11 + x2); let x19 := (x12 + x1)
  let x20 := (x13 + x7); let x21 := (montP8 z).1; let x22 := (x21 + x17); let x23 := (montQ0 z).1
  let v0 := rIn.r_a4 &&& rIn.r_t6; let v1 := rvMulhu (v0) (rIn.r_t4); let v2 := v1 + rIn.r_a2
  let v3 := rvMulhu (v0) (rIn.r_t1); let v4 := rIn.r_s7 + v3; let v5 := rvMulhu (v0) (rIn.r_t2)
  let v6 := rIn.r_a6 + v5; let v7 := rvMulhu (v0) (rIn.r_s11); let v8 := rIn.r_s8 + v7
  let v9 := rvMulhu (v0) (rIn.r_t5); let v10 := rIn.r_s2 + v9; let v11 := v0 * rIn.r_t4
  let v12 := v0 * rIn.r_t1; let v13 := v0 * rIn.r_t2; let v14 := v0 * rIn.r_s11
  let v15 := v0 * rIn.r_t5; let v16 := (v0).ushiftRight 12; let v17 := v16 + w 96
  let v18 := rIn.r_a4 <<< 20; let v19 := w 97 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v17 + v20; let v22 := rIn.r_a0 + v11
  let v23 := if (v22).ult (v11) then 1#32 else 0#32; let v24 := v2 + v23; let v25 := rIn.r_s1 + v12
  let v26 := if (v25).ult (rIn.r_s1) then 1#32 else 0#32; let v27 := v26 + v4
  let v28 := v13 + rIn.r_s0; let v29 := if (v28).ult (rIn.r_s0) then 1#32 else 0#32
  let v30 := v6 + v29; let v31 := v14 + rIn.r_a1
  let v32 := if (v31).ult (rIn.r_a1) then 1#32 else 0#32; let v33 := v32 + v8
  let v34 := v15 + rIn.r_s4; let v35 := (v22).ushiftRight 29
  let v36 := if (v34).ult (rIn.r_s4) then 1#32 else 0#32; let v37 := v36 + v10; let v38 := v24 <<< 3
  let v39 := v35 ||| v38; let v40 := (v24).ushiftRight 29; let v41 := v40 + v27
  let v42 := v39 + v25; let v43 := if (v42).ult (v25) then 1#32 else 0#32
  let v44 := (v42).ushiftRight 29; let v45 := v43 + v41; let v46 := v45 <<< 3
  let v47 := v46 ||| v44; let v48 := v42 &&& rIn.r_t6; let v49 := (v45).ushiftRight 29
  have h_v0 : v0 = (montP8 z).2 := (congrArg2 (· &&& ·) h_r_a4 h_r_t6).trans (montP8_snd_eq z).symm
  have h_v1 : v1 = s64Hi x9 := (congrArg2 rvMulhu h_v0 h_r_t4).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 0)))
  have h_v2 := hi_add_to v2 ((s64Hi x0 + s64Hi x9)) rfl h_v1 h_r_a2 (bv_expr_eq (bvEnv [s64Hi x0,
    s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v3 : v3 = s64Hi x10 := (congrArg2 rvMulhu h_v0 h_r_t1).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 1)))
  have h_v4 := hi_add_to v4 ((s64Hi x10 + s64Hi x5)) rfl h_r_s7 h_v3 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x5]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v5 : v5 = s64Hi x11 := (congrArg2 rvMulhu h_v0 h_r_t2).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 2)))
  have h_v6 := hi_add_to v6 ((s64Hi x11 + s64Hi x2)) rfl h_r_a6 h_v5 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v7 : v7 = s64Hi x12 := (congrArg2 rvMulhu h_v0 h_r_s11).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 3)))
  have h_v8 := hi_add v8 rfl h_r_s8 h_v7
  have h_v9 : v9 = s64Hi x13 := (congrArg2 rvMulhu h_v0 h_r_t5).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 4)))
  have h_v10 := hi_add_to v10 ((s64Hi x13 + s64Hi x7)) rfl h_r_s2 h_v9 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v11 : v11 = s64Lo x9 := (congrArg2 (· * ·) h_v0 h_r_t4).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 0)))
  have h_v12 : v12 = s64Lo x10 := (congrArg2 (· * ·) h_v0 h_r_t1).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 1)))
  have h_v13 : v13 = s64Lo x11 := (congrArg2 (· * ·) h_v0 h_r_t2).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 2)))
  have h_v14 : v14 = s64Lo x12 := (congrArg2 (· * ·) h_v0 h_r_s11).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 3)))
  have h_v15 : v15 = s64Lo x13 := (congrArg2 (· * ·) h_v0 h_r_t5).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 4)))
  have h_v16 : v16 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v0).trans (u64_mul_L8_hi_p8 z)
  have h_v17 := hi_add v17 rfl h_v16 h_w96
  have h_v18 : v18 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_r_a4).trans
    (u64_mul_L8_lo_p8 z)
  have h_v19 := lo_add v19 x15 rfl h_w97 h_v18 rfl
  have h_v20 := sltu_hi v20 x15 x14 x8 rfl h_v19 h_v18 (bv64_add_sub_right x8 x14)
  have h_v21 := hi_add_to v21 (s64Hi x15) rfl h_v17 h_v20 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v22 := lo_add v22 x16 rfl h_r_a0 h_v11 rfl
  have h_v23 := sltu_hi v23 x16 x9 x0 rfl h_v22 h_v11 (bv64_add_sub_right x0 x9)
  have h_v24 := hi_add_to v24 (s64Hi x16) rfl h_v2 h_v23 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v25 := lo_add v25 x17 rfl h_r_s1 h_v12 rfl
  have h_v26 := sltu_hi v26 x17 x5 x10 rfl h_v25 h_r_s1 (bv64_add_sub_left x5 x10)
  have h_v27 := hi_add_to v27 (s64Hi x17) rfl h_v26 h_v4 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x5]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v28 := lo_add v28 x18 rfl h_v13 h_r_s0 rfl
  have h_v29 := sltu_hi v29 x18 x2 x11 rfl h_v28 h_r_s0 (bv64_add_sub_right x11 x2)
  have h_v30 := hi_add_to v30 (s64Hi x18) rfl h_v6 h_v29 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x2]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v31 := lo_add v31 x19 rfl h_v14 h_r_a1 rfl
  have h_v32 := sltu_hi v32 x19 x1 x12 rfl h_v31 h_r_a1 (bv64_add_sub_right x12 x1)
  have h_v33 := hi_add_to v33 (s64Hi x19) rfl h_v32 h_v8 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x12,
    s64Hi x19]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v34 := lo_add v34 x20 rfl h_v15 h_r_s4 rfl
  have h_v35 : v35 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v22
  have h_v36 := sltu_hi v36 x20 x7 x13 rfl h_v34 h_r_s4 (bv64_add_sub_right x13 x7)
  have h_v37 := hi_add_to v37 (s64Hi x20) rfl h_v36 h_v10 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x7]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v38 : v38 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v24
  have h_v39 : v39 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v35 h_v38).trans (u64_shr29_lo_lh
    x16)).trans (congrArg s64Lo (montP8_fst_eq z))
  have h_v40 : v40 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v24).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP8_fst_eq z))
  have h_v41 := hi_add_to v41 ((s64Hi x17 + s64Hi x21)) rfl h_v40 h_v27 (bv_expr_eq (bvEnv [s64Hi
    x17, s64Hi x21]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v42 := lo_add v42 x22 rfl h_v39 h_v25 rfl
  have h_v43 := sltu_hi v43 x22 x17 x21 rfl h_v42 h_v25 (bv64_add_sub_right x21 x17)
  have h_v44 : v44 = (s64Lo x22).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v42
  have h_v45 := hi_add_to v45 (s64Hi x22) rfl h_v43 h_v41 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v46 : v46 = s64Hi x22 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v45
  have h_v47 : v47 = s64Lo x23 := ((congrArg2 (· ||| ·) h_v46 h_v44).trans (u64_shr29_lo_hl
    x22)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [(montP8 z).1, mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64 (montP7 z).2 (f9 2), mL64 (montP8
    z).2 (f9 1), z (f17 9)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl)
    (montQ0_fst_eq z)))
  have h_v48 : v48 = (montQ0 z).2 := (congrArg2 (· &&& ·) (h_v42.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [(montP8 z).1, mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9
    3), mL64 (montP7 z).2 (f9 2), mL64 (montP8 z).2 (f9 1), z (f17 9)]) (.p (.a 0) (.p (.p (.p (.p
    (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a
    1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))) h_r_t6).trans (montQ0_snd_eq z).symm
  have h_v49 : v49 = s64Hi x23 := ((congrArg (·.ushiftRight 29) h_v45).trans (u64_shr29_hi
    x22)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [(montP8 z).1, mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64 (montP7 z).2 (f9 2), mL64 (montP8
    z).2 (f9 1), z (f17 9)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl)
    (montQ0_fst_eq z)))
  let outR : Cut8Regs :=
    { r_a0 := v48, r_a1 := v33, r_a2 := v49, r_a3 := v47, r_a5 := v21, r_a6 := v30,
      r_a7 := rIn.r_a7, r_ra := rIn.r_ra, r_s1 := v37, r_s10 := rIn.r_s10, r_s3 := rIn.r_s3,
      r_s5 := v19, r_t0 := rIn.r_t0, r_t1 := v31, r_t4 := v28, r_t5 := v34, r_t6 := rIn.r_t6 }
  have h_or0 : v48 = (montQ0 z).2 := h_v48
  have h_or1 : v33 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64
    (montP8 z).2 (f9 3))) := h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9
    8), mL64 (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), z (f17 11)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or2 : v49 = s64Hi ((montQ0 z).1) := h_v49; have h_or3 : v47 = s64Lo ((montQ0 z).1) := h_v47
  have h_or4 : v21 = s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_v21
  have h_or5 : v30 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64
    (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := h_v30.trans (congrArg s64Hi (bv_expr_eq
    (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), mL64
    (montP8 z).2 (f9 2), z (f17 10)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or6 : rIn.r_a7 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_r_a7
  have h_or7 : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_ra
  have h_or8 : v37 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))) :=
    h_v37.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64 (montP8 z).2 (f9
    4), z (f17 12)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or9 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_s10
  have h_or10 : rIn.r_s3 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_r_s3
  have h_or11 : v19 = s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_v19
  have h_or12 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_t0
  have h_or13 : v31 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) +
    mL64 (montP8 z).2 (f9 3))) := h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2
    (f9 8), mL64 (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), z (f17 11)]) (.p (.a 2) (.p (.p (.a
    3) (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or14 : v28 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) +
    mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := h_v28.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), mL64
    (montP8 z).2 (f9 2), z (f17 10)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or15 : v34 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))) :=
    h_v34.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64 (montP8 z).2 (f9
    4), z (f17 12)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or16 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  change outR = _
  dsimp only [outR, cut8Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16]

private theorem scalar29_mmul_seg8 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000eef6#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a2 := st0.mach.data.regs.get .a2, r_a4 := st0.mach.data.regs.get .a4,
        r_a6 := st0.mach.data.regs.get .a6, r_a7 := st0.mach.data.regs.get .a7,
        r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
        r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
        r_s3 := st0.mach.data.regs.get .s3, r_s4 := st0.mach.data.regs.get .s4,
        r_s7 := st0.mach.data.regs.get .s7, r_s8 := st0.mach.data.regs.get .s8,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t4 := st0.mach.data.regs.get .t4,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : Cut7Regs } = cut7Canon z)
    (h_w96 : w 96 = s64Hi (z (f17 16)))
    (h_w97 : w 97 = s64Lo (z (f17 16)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 52 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000ef94#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a2 := st1.mach.data.regs.get .a2, r_a3 := st1.mach.data.regs.get .a3,
        r_a5 := st1.mach.data.regs.get .a5, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s1 := st1.mach.data.regs.get .s1, r_s10 := st1.mach.data.regs.get .s10,
        r_s3 := st1.mach.data.regs.get .s3, r_s5 := st1.mach.data.regs.get .s5,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t4 := st1.mach.data.regs.get .t4, r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : Cut8Regs } = cut8Canon z := by
  intro wOut
  let rIn : Cut7Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a2 := st0.mach.data.regs.get .a2, r_a4 := st0.mach.data.regs.get .a4,
      r_a6 := st0.mach.data.regs.get .a6, r_a7 := st0.mach.data.regs.get .a7,
      r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
      r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
      r_s3 := st0.mach.data.regs.get .s3, r_s4 := st0.mach.data.regs.get .s4,
      r_s7 := st0.mach.data.regs.get .s7, r_s8 := st0.mach.data.regs.get .s8,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t4 := st0.mach.data.regs.get .t4,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a2, .val rIn.r_a2), (.a4, .val rIn.r_a4), (.a6, .val rIn.r_a6), (.a7, .val
    rIn.r_a7), (.ra, .val rIn.r_ra), (.s0, .val rIn.r_s0), (.s1, .val rIn.r_s1), (.s10, .val
    rIn.r_s10), (.s11, .val rIn.r_s11), (.s2, .val rIn.r_s2), (.s3, .val rIn.r_s3), (.s4, .val
    rIn.r_s4), (.s7, .val rIn.r_s7), (.s8, .val rIn.r_s8), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t4, .val rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val
    rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg8_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut8Regs × CryptoMemV2 :=
    let rO : Cut8Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a2 := (s.regs.get .a2).eval,
        r_a3 := (s.regs.get .a3).eval, r_a5 := (s.regs.get .a5).eval, r_a6 := (s.regs.get .a6).eval,
        r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval, r_s1 := (s.regs.get .s1).eval,
        r_s10 := (s.regs.get .s10).eval, r_s3 := (s.regs.get .s3).eval,
        r_s5 := (s.regs.get .s5).eval, r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval,
        r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut8Regs × CryptoMemV2 := (0x6000ef94#32, mulSp + 0#32, o,
    ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_8 chk_sp2b_8 ⟨0x6000eef6#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg8_out_eq z rIn w hRegs h_w96 h_w97
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut8Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a2).1, (hAg1 .a3).1, (hAg1 .a5).1, (hAg1 .a6).1, (hAg1
      .a7).1, (hAg1 .ra).1, (hAg1 .s1).1, (hAg1 .s10).1, (hAg1 .s3).1, (hAg1 .s5).1, (hAg1 .t0).1,
      (hAg1 .t1).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def seg9_out (rIn : Cut8Regs) (_w : Nat → BitVec 32) :
    Cut9Regs × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v0 := rIn.r_a2 + rIn.r_a6; let v1 := rIn.r_a3 + rIn.r_t4; let v2 := v1 &&& rIn.r_t6
  let v3 := if (v1).ult (rIn.r_t4) then 1#32 else 0#32; let v4 := (v1).ushiftRight 29
  let v5 := v3 + v0; let v6 := v5 <<< 3; let v7 := v6 ||| v4; let v8 := (v5).ushiftRight 29
  let v9 := v8 + rIn.r_a1; let v10 := v7 + rIn.r_t1; let v11 := v10 &&& rIn.r_t6
  let v12 := if (v10).ult (rIn.r_t1) then 1#32 else 0#32; let v13 := (v10).ushiftRight 29
  let v14 := v9 + v12; let v15 := v14 <<< 3; let v16 := v13 ||| v15; let v17 := (v14).ushiftRight 29
  let v18 := v17 + rIn.r_s1; let v19 := v16 + rIn.r_t5; let v20 := v19 &&& rIn.r_t6
  let v21 := if (v19).ult (rIn.r_t5) then 1#32 else 0#32; let v22 := v18 + v21
  let v23 := (v19).ushiftRight 29; let v24 := v22 <<< 3; let v25 := v24 ||| v23
  let v26 := (v22).ushiftRight 29
  let outR : Cut9Regs :=
    { r_a0 := v26, r_a1 := v25, r_a5 := rIn.r_a5, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s10 := rIn.r_s10, r_s3 := rIn.r_s3, r_s5 := rIn.r_s5, r_t0 := rIn.r_t0, r_t6 := rIn.r_t6 }
  (outR, rIn.r_a0, v2, v11, v20)

private theorem seg9_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut8Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut8Canon z)
    :
    seg9_out rIn w = (cut9Canon z, (montQ0 z).2, (montQ1 z).2, (montQ2 z).2, (montQ3 z).2) := by
  have h_r_a0 : rIn.r_a0 = (montQ0 z).2 := congrArg Cut8Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4)
    + mL64 (montP8 z).2 (f9 3))) := congrArg Cut8Regs.r_a1 hR
  have h_r_a2 : rIn.r_a2 = s64Hi ((montQ0 z).1) := congrArg Cut8Regs.r_a2 hR
  have h_r_a3 : rIn.r_a3 = s64Lo ((montQ0 z).1) := congrArg Cut8Regs.r_a3 hR
  have h_r_a5 : rIn.r_a5 = s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := congrArg Cut8Regs.r_a5
    hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := congrArg Cut8Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg Cut8Regs.r_a7
    hR
  have h_r_ra : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut8Regs.r_ra
    hR
  have h_r_s1 : rIn.r_s1 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9
    4))) := congrArg Cut8Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    Cut8Regs.r_s10 hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg Cut8Regs.r_s3
    hR
  have h_r_s5 : rIn.r_s5 = s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := congrArg Cut8Regs.r_s5
    hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut8Regs.r_t0
    hR
  have h_r_t1 : rIn.r_t1 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4)
    + mL64 (montP8 z).2 (f9 3))) := congrArg Cut8Regs.r_t1 hR
  have h_r_t4 : rIn.r_t4 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := congrArg Cut8Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9
    4))) := congrArg Cut8Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut8Regs.r_t6 hR
  let x0 := (z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8 z).2
    (f9 3))
  let x1 := (montQ0 z).1; let x2 := (z (f17 16) + mL64 (montP8 z).2 (f9 8))
  let x3 := (z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7 z).2
    (f9 3) + mL64 (montP8 z).2 (f9 2))
  let x4 := (z (f17 15) + mL64 (montP7 z).2 (f9 8))
  let x5 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))
  let x7 := (z (f17 13) + mL64 (montP5 z).2 (f9 8)); let x8 := (x1 + x3); let x9 := (montQ1 z).1
  let x10 := (x9 + x0); let x11 := (montQ2 z).1; let x12 := (x11 + x6); let x13 := (montQ3 z).1
  let v0 := rIn.r_a2 + rIn.r_a6; let v1 := rIn.r_a3 + rIn.r_t4; let v2 := v1 &&& rIn.r_t6
  let v3 := if (v1).ult (rIn.r_t4) then 1#32 else 0#32; let v4 := (v1).ushiftRight 29
  let v5 := v3 + v0; let v6 := v5 <<< 3; let v7 := v6 ||| v4; let v8 := (v5).ushiftRight 29
  let v9 := v8 + rIn.r_a1; let v10 := v7 + rIn.r_t1; let v11 := v10 &&& rIn.r_t6
  let v12 := if (v10).ult (rIn.r_t1) then 1#32 else 0#32; let v13 := (v10).ushiftRight 29
  let v14 := v9 + v12; let v15 := v14 <<< 3; let v16 := v13 ||| v15; let v17 := (v14).ushiftRight 29
  let v18 := v17 + rIn.r_s1; let v19 := v16 + rIn.r_t5; let v20 := v19 &&& rIn.r_t6
  let v21 := if (v19).ult (rIn.r_t5) then 1#32 else 0#32; let v22 := v18 + v21
  let v23 := (v19).ushiftRight 29; let v24 := v22 <<< 3; let v25 := v24 ||| v23
  let v26 := (v22).ushiftRight 29
  have h_v0 := hi_add v0 rfl h_r_a2 h_r_a6; have h_v1 := lo_add v1 x8 rfl h_r_a3 h_r_t4 rfl
  have h_v2 : v2 = (montQ1 z).2 := (congrArg2 (· &&& ·) (h_v1.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), mL64
    (montP8 z).2 (f9 2), (montQ0 z).1, z (f17 10)]) (.p (.a 4) (.p (.p (.p (.p (.a 5) (.a 0)) (.a
    1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 4) (.a 5)) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl)))
    h_r_t6).trans (montQ1_snd_eq z).symm
  have h_v3 := sltu_hi v3 x8 x3 x1 rfl h_v1 h_r_t4 (bv64_add_sub_right x1 x3)
  have h_v4 : v4 = (s64Lo x8).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v1
  have h_v5 := hi_add_to v5 (s64Hi x8) rfl h_v3 h_v0 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x3, s64Hi
    x8]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v6 : v6 = s64Hi x8 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v5
  have h_v7 : v7 = s64Lo x9 := ((congrArg2 (· ||| ·) h_v6 h_v4).trans (u64_shr29_lo_hl x8)).trans
    (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9
    4), mL64 (montP7 z).2 (f9 3), mL64 (montP8 z).2 (f9 2), (montQ0 z).1, z (f17 10)]) (.p (.a 4)
    (.p (.p (.p (.p (.a 5) (.a 0)) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 4) (.a 5)) (.a
    0)) (.a 1)) (.a 2)) (.a 3)) rfl) (montQ1_fst_eq z)))
  have h_v8 : v8 = s64Hi x9 := ((congrArg (·.ushiftRight 29) h_v5).trans (u64_shr29_hi x8)).trans
    (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9
    4), mL64 (montP7 z).2 (f9 3), mL64 (montP8 z).2 (f9 2), (montQ0 z).1, z (f17 10)]) (.p (.a 4)
    (.p (.p (.p (.p (.a 5) (.a 0)) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 4) (.a 5)) (.a
    0)) (.a 1)) (.a 2)) (.a 3)) rfl) (montQ1_fst_eq z)))
  have h_v9 := hi_add_to v9 ((s64Hi x0 + s64Hi x9)) rfl h_v8 h_r_a1 (bv_expr_eq (bvEnv [s64Hi x0,
    s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 := lo_add v10 x10 rfl h_v7 h_r_t1 rfl
  have h_v11 : v11 = (montQ2 z).2 := (congrArg2 (· &&& ·) (h_v10.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP3 z).2 (f9 8), mL64 (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), (montQ1
    z).1, z (f17 11)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p (.p (.p (.a 3)
    (.a 4)) (.a 0)) (.a 1)) (.a 2)) rfl))) h_r_t6).trans (montQ2_snd_eq z).symm
  have h_v12 := sltu_hi v12 x10 x0 x9 rfl h_v10 h_r_t1 (bv64_add_sub_right x9 x0)
  have h_v13 : v13 = (s64Lo x10).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v10
  have h_v14 := hi_add_to v14 (s64Hi x10) rfl h_v9 h_v12 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x10,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v15 : v15 = s64Hi x10 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v14
  have h_v16 : v16 = s64Lo x11 := ((congrArg2 (· ||| ·) h_v13 h_v15).trans (u64_shr29_lo_lh
    x10)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64
    (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), (montQ1 z).1, z (f17 11)]) (.p (.a 3) (.p (.p (.p
    (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p (.p (.p (.a 3) (.a 4)) (.a 0)) (.a 1)) (.a 2)) rfl)
    (montQ2_fst_eq z)))
  have h_v17 : v17 = s64Hi x11 := ((congrArg (·.ushiftRight 29) h_v14).trans (u64_shr29_hi
    x10)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64
    (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), (montQ1 z).1, z (f17 11)]) (.p (.a 3) (.p (.p (.p
    (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p (.p (.p (.a 3) (.a 4)) (.a 0)) (.a 1)) (.a 2)) rfl)
    (montQ2_fst_eq z)))
  have h_v18 := hi_add v18 rfl h_v17 h_r_s1; have h_v19 := lo_add v19 x12 rfl h_v16 h_r_t5 rfl
  have h_v20 : v20 = (montQ3 z).2 := (congrArg2 (· &&& ·) (h_v19.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP4 z).2 (f9 8), mL64 (montP8 z).2 (f9 4), (montQ2 z).1, z (f17 12)]) (.p (.a
    2) (.p (.p (.a 3) (.a 0)) (.a 1))) (.p (.p (.p (.a 2) (.a 3)) (.a 0)) (.a 1)) rfl)))
    h_r_t6).trans (montQ3_snd_eq z).symm
  have h_v21 := sltu_hi v21 x12 x6 x11 rfl h_v19 h_r_t5 (bv64_add_sub_right x11 x6)
  have h_v22 := hi_add_to v22 (s64Hi x12) rfl h_v18 h_v21 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x12,
    s64Hi x6]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v23 : v23 = (s64Lo x12).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v24 : v24 = s64Hi x12 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v22
  have h_v25 : v25 = s64Lo x13 := ((congrArg2 (· ||| ·) h_v24 h_v23).trans (u64_shr29_lo_hl
    x12)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64
    (montP8 z).2 (f9 4), (montQ2 z).1, z (f17 12)]) (.p (.a 2) (.p (.p (.a 3) (.a 0)) (.a 1))) (.p
    (.p (.p (.a 2) (.a 3)) (.a 0)) (.a 1)) rfl) (montQ3_fst_eq z)))
  have h_v26 : v26 = s64Hi x13 := ((congrArg (·.ushiftRight 29) h_v22).trans (u64_shr29_hi
    x12)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64
    (montP8 z).2 (f9 4), (montQ2 z).1, z (f17 12)]) (.p (.a 2) (.p (.p (.a 3) (.a 0)) (.a 1))) (.p
    (.p (.p (.a 2) (.a 3)) (.a 0)) (.a 1)) rfl) (montQ3_fst_eq z)))
  let outR : Cut9Regs :=
    { r_a0 := v26, r_a1 := v25, r_a5 := rIn.r_a5, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s10 := rIn.r_s10, r_s3 := rIn.r_s3, r_s5 := rIn.r_s5, r_t0 := rIn.r_t0, r_t6 := rIn.r_t6 }
  have h_or0 : v26 = s64Hi ((montQ3 z).1) := h_v26; have h_or1 : v25 = s64Lo ((montQ3 z).1) := h_v25
  have h_or2 : rIn.r_a5 = s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_r_a5
  have h_or3 : rIn.r_a7 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_r_a7
  have h_or4 : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_ra
  have h_or5 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_s10
  have h_or6 : rIn.r_s3 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_r_s3
  have h_or7 : rIn.r_s5 = s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_r_s5
  have h_or8 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_t0
  have h_or9 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  have h_sw0 : rIn.r_a0 = (montQ0 z).2 := h_r_a0
  have h_sw1 : v2 = (montQ1 z).2 := h_v2
  have h_sw2 : v11 = (montQ2 z).2 := h_v11
  have h_sw3 : v20 = (montQ3 z).2 := h_v20
  change (outR, rIn.r_a0, v2, v11, v20) = _
  dsimp only [outR, cut9Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_sw0, h_sw1, h_sw2,
      h_sw3]

private theorem scalar29_mmul_seg9 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000ef94#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
        r_a5 := st0.mach.data.regs.get .a5, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
        r_s3 := st0.mach.data.regs.get .s3, r_s5 := st0.mach.data.regs.get .s5,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : Cut8Regs } = cut8Canon z)
    :
    let wOut : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd w 98 ((montQ0 z).2)) 99 ((montQ1 z).2))
      100 ((montQ2 z).2)) 101 ((montQ3 z).2))
    ∃ st1 : MmioState 32,
      Boot0Steps env 31 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000efec#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a5 := st1.mach.data.regs.get .a5, r_a7 := st1.mach.data.regs.get .a7,
        r_ra := st1.mach.data.regs.get .ra, r_s10 := st1.mach.data.regs.get .s10,
        r_s3 := st1.mach.data.regs.get .s3, r_s5 := st1.mach.data.regs.get .s5,
        r_t0 := st1.mach.data.regs.get .t0,
        r_t6 := st1.mach.data.regs.get .t6 : Cut9Regs } = cut9Canon z := by
  intro wOut
  let rIn : Cut8Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
      r_a5 := st0.mach.data.regs.get .a5, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
      r_s3 := st0.mach.data.regs.get .s3, r_s5 := st0.mach.data.regs.get .s5,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a2, .val rIn.r_a2), (.a3, .val rIn.r_a3), (.a5, .val rIn.r_a5), (.a6, .val
    rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val rIn.r_ra), (.s1, .val rIn.r_s1), (.s10, .val
    rIn.r_s10), (.s3, .val rIn.r_s3), (.s5, .val rIn.r_s5), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t4, .val rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg9_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut9Regs × CryptoMemV2 :=
    let rO : Cut9Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a5 := (s.regs.get .a5).eval,
        r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval,
        r_s10 := (s.regs.get .s10).eval, r_s3 := (s.regs.get .s3).eval,
        r_s5 := (s.regs.get .s5).eval, r_t0 := (s.regs.get .t0).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut9Regs × CryptoMemV2 := (0x6000efec#32, mulSp + 0#32, o.1,
    ⟨.word mulSp 120 (wUpd (wUpd (wUpd (wUpd w 98 (o.2.1)) 99 (o.2.2.1)) 100 (o.2.2.2.1)) 101
    (o.2.2.2.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_9 chk_sp2b_9 ⟨0x6000ef94#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg9_out_eq z rIn w hRegs
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd (wUpd (wUpd (wUpd w 98 (o.2.1)) 99 (o.2.2.1)) 100 (o.2.2.2.1)) 101
      (o.2.2.2.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut9Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a5).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1 .s10).1, (hAg1
      .s3).1, (hAg1 .s5).1, (hAg1 .t0).1, (hAg1 .t6).1]

private noncomputable def seg10_out (rIn : Cut9Regs) (w : Nat → BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v0 := rIn.r_a0 + w 92; let v1 := rIn.r_a1 + rIn.r_s10
  let v2 := if (v1).ult (rIn.r_s10) then 1#32 else 0#32; let v3 := (v1).ushiftRight 29
  let v4 := v0 + v2; let v5 := v4 <<< 3; let v6 := v5 ||| v3; let v7 := (v4).ushiftRight 29
  let v8 := v7 + rIn.r_t0; let v9 := v6 + rIn.r_ra
  let v10 := if (v9).ult (rIn.r_ra) then 1#32 else 0#32; let v11 := (v9).ushiftRight 29
  let v12 := v8 + v10; let v13 := v12 <<< 3; let v14 := v13 ||| v11; let v15 := (v12).ushiftRight 29
  let v16 := v15 + rIn.r_s3; let v17 := v14 + rIn.r_a7
  let v18 := if (v17).ult (rIn.r_a7) then 1#32 else 0#32; let v19 := (v17).ushiftRight 29
  let v20 := v16 + v18; let v21 := v20 <<< 3; let v22 := v21 ||| v19
  let v23 := (v20).ushiftRight 29; let v24 := v23 + rIn.r_a5; let v25 := v22 + rIn.r_s5
  let v26 := if (v25).ult (rIn.r_s5) then 1#32 else 0#32; let v27 := v24 + v26
  let v28 := v1 &&& rIn.r_t6; let v29 := v9 &&& rIn.r_t6; let v30 := v17 &&& rIn.r_t6
  let v31 := v25 &&& rIn.r_t6; let v32 := (v25).ushiftRight 29; let v33 := v27 <<< 3
  let v34 := v33 ||| v32
  (v28, v29, v30, v31, v34)

private theorem seg10_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut9Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut9Canon z)
    (h_w92 : w 92 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))))
    :
    seg10_out rIn w = ((montQ4 z).2, (montQ5 z).2, (montQ6 z).2, (montQ7 z).2, s64Lo ((montQ7 z).1))
      := by
  have h_r_a0 : rIn.r_a0 = s64Hi ((montQ3 z).1) := congrArg Cut9Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Lo ((montQ3 z).1) := congrArg Cut9Regs.r_a1 hR
  have h_r_a5 : rIn.r_a5 = s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := congrArg Cut9Regs.r_a5
    hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg Cut9Regs.r_a7
    hR
  have h_r_ra : rIn.r_ra = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut9Regs.r_ra
    hR
  have h_r_s10 : rIn.r_s10 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    Cut9Regs.r_s10 hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg Cut9Regs.r_s3
    hR
  have h_r_s5 : rIn.r_s5 = s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := congrArg Cut9Regs.r_s5
    hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg Cut9Regs.r_t0
    hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut9Regs.r_t6 hR
  let x0 := (montQ3 z).1; let x1 := (z (f17 16) + mL64 (montP8 z).2 (f9 8))
  let x2 := (z (f17 15) + mL64 (montP7 z).2 (f9 8))
  let x3 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x4 := (z (f17 13) + mL64 (montP5 z).2 (f9 8)); let x5 := (x0 + x4); let x6 := (montQ4 z).1
  let x7 := (x6 + x3); let x8 := (montQ5 z).1; let x9 := (x8 + x2); let x10 := (montQ6 z).1
  let x11 := (x10 + x1); let x12 := (montQ7 z).1
  let v0 := rIn.r_a0 + w 92; let v1 := rIn.r_a1 + rIn.r_s10
  let v2 := if (v1).ult (rIn.r_s10) then 1#32 else 0#32; let v3 := (v1).ushiftRight 29
  let v4 := v0 + v2; let v5 := v4 <<< 3; let v6 := v5 ||| v3; let v7 := (v4).ushiftRight 29
  let v8 := v7 + rIn.r_t0; let v9 := v6 + rIn.r_ra
  let v10 := if (v9).ult (rIn.r_ra) then 1#32 else 0#32; let v11 := (v9).ushiftRight 29
  let v12 := v8 + v10; let v13 := v12 <<< 3; let v14 := v13 ||| v11; let v15 := (v12).ushiftRight 29
  let v16 := v15 + rIn.r_s3; let v17 := v14 + rIn.r_a7
  let v18 := if (v17).ult (rIn.r_a7) then 1#32 else 0#32; let v19 := (v17).ushiftRight 29
  let v20 := v16 + v18; let v21 := v20 <<< 3; let v22 := v21 ||| v19
  let v23 := (v20).ushiftRight 29; let v24 := v23 + rIn.r_a5; let v25 := v22 + rIn.r_s5
  let v26 := if (v25).ult (rIn.r_s5) then 1#32 else 0#32; let v27 := v24 + v26
  let v28 := v1 &&& rIn.r_t6; let v29 := v9 &&& rIn.r_t6; let v30 := v17 &&& rIn.r_t6
  let v31 := v25 &&& rIn.r_t6; let v32 := (v25).ushiftRight 29; let v33 := v27 <<< 3
  let v34 := v33 ||| v32
  have h_v0 := hi_add v0 rfl h_r_a0 h_w92; have h_v1 := lo_add v1 x5 rfl h_r_a1 h_r_s10 rfl
  have h_v2 := sltu_hi v2 x5 x4 x0 rfl h_v1 h_r_s10 (bv64_add_sub_right x0 x4)
  have h_v3 : v3 = (s64Lo x5).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v1
  have h_v4 := hi_add_to v4 (s64Hi x5) rfl h_v0 h_v2 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x4, s64Hi
    x5]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v5 : v5 = s64Hi x5 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v4
  have h_v6 : v6 = s64Lo x6 := ((congrArg2 (· ||| ·) h_v5 h_v3).trans (u64_shr29_lo_hl x5)).trans
    (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), (montQ3 z).1, z (f17
    13)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl) (montQ4_fst_eq z)))
  have h_v7 : v7 = s64Hi x6 := ((congrArg (·.ushiftRight 29) h_v4).trans (u64_shr29_hi x5)).trans
    (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), (montQ3 z).1, z (f17
    13)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl) (montQ4_fst_eq z)))
  have h_v8 := hi_add_to v8 ((s64Hi x3 + s64Hi x6)) rfl h_v7 h_r_t0 (bv_expr_eq (bvEnv [s64Hi x3,
    s64Hi x6]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v9 := lo_add v9 x7 rfl h_v6 h_r_ra rfl
  have h_v10 := sltu_hi v10 x7 x3 x6 rfl h_v9 h_r_ra (bv64_add_sub_right x6 x3)
  have h_v11 : v11 = (s64Lo x7).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v9
  have h_v12 := hi_add_to v12 (s64Hi x7) rfl h_v8 h_v10 (bv_expr_eq (bvEnv [s64Hi x3, s64Hi x6,
    s64Hi x7]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v13 : v13 = s64Hi x7 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v12
  have h_v14 : v14 = s64Lo x8 := ((congrArg2 (· ||| ·) h_v13 h_v11).trans (u64_shr29_lo_hl
    x7)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP6 z).2 (f9 8), (montQ4
    z).1, z (f17 14)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ5_fst_eq z)))
  have h_v15 : v15 = s64Hi x8 := ((congrArg (·.ushiftRight 29) h_v12).trans (u64_shr29_hi x7)).trans
    (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP6 z).2 (f9 8), (montQ4 z).1, z (f17
    14)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl) (montQ5_fst_eq z)))
  have h_v16 := hi_add_to v16 ((s64Hi x2 + s64Hi x8)) rfl h_v15 h_r_s3 (bv_expr_eq (bvEnv [s64Hi x2,
    s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v17 := lo_add v17 x9 rfl h_v14 h_r_a7 rfl
  have h_v18 := sltu_hi v18 x9 x2 x8 rfl h_v17 h_r_a7 (bv64_add_sub_right x8 x2)
  have h_v19 : v19 = (s64Lo x9).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v17
  have h_v20 := hi_add_to v20 (s64Hi x9) rfl h_v16 h_v18 (bv_expr_eq (bvEnv [s64Hi x2, s64Hi x8,
    s64Hi x9]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v21 : v21 = s64Hi x9 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v20
  have h_v22 : v22 = s64Lo x10 := ((congrArg2 (· ||| ·) h_v21 h_v19).trans (u64_shr29_lo_hl
    x9)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP7 z).2 (f9 8), (montQ5
    z).1, z (f17 15)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ6_fst_eq z)))
  have h_v23 : v23 = s64Hi x10 := ((congrArg (·.ushiftRight 29) h_v20).trans (u64_shr29_hi
    x9)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP7 z).2 (f9 8), (montQ5
    z).1, z (f17 15)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ6_fst_eq z)))
  have h_v24 := hi_add_to v24 ((s64Hi x1 + s64Hi x10)) rfl h_v23 h_r_a5 (bv_expr_eq (bvEnv [s64Hi
    x1, s64Hi x10]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v25 := lo_add v25 x11 rfl h_v22 h_r_s5 rfl
  have h_v26 := sltu_hi v26 x11 x1 x10 rfl h_v25 h_r_s5 (bv64_add_sub_right x10 x1)
  have h_v27 := hi_add_to v27 (s64Hi x11) rfl h_v24 h_v26 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x10,
    s64Hi x11]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v28 : v28 = (montQ4 z).2 := (congrArg2 (· &&& ·) (h_v1.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP5 z).2 (f9 8), (montQ3 z).1, z (f17 13)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p
    (.p (.a 1) (.a 2)) (.a 0)) rfl))) h_r_t6).trans (montQ4_snd_eq z).symm
  have h_v29 : v29 = (montQ5 z).2 := (congrArg2 (· &&& ·) (h_v9.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP6 z).2 (f9 8), (montQ4 z).1, z (f17 14)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p
    (.p (.a 1) (.a 2)) (.a 0)) rfl))) h_r_t6).trans (montQ5_snd_eq z).symm
  have h_v30 : v30 = (montQ6 z).2 := (congrArg2 (· &&& ·) (h_v17.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP7 z).2 (f9 8), (montQ5 z).1, z (f17 15)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p
    (.p (.a 1) (.a 2)) (.a 0)) rfl))) h_r_t6).trans (montQ6_snd_eq z).symm
  have h_v31 : v31 = (montQ7 z).2 := (congrArg2 (· &&& ·) (h_v25.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP8 z).2 (f9 8), (montQ6 z).1, z (f17 16)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p
    (.p (.a 1) (.a 2)) (.a 0)) rfl))) h_r_t6).trans (montQ7_snd_eq z).symm
  have h_v32 : v32 = (s64Lo x11).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v25
  have h_v33 : v33 = s64Hi x11 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v27
  have h_v34 : v34 = s64Lo x12 := ((congrArg2 (· ||| ·) h_v33 h_v32).trans (u64_shr29_lo_hl
    x11)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP8 z).2 (f9 8), (montQ6
    z).1, z (f17 16)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ7_fst_eq z)))
  have h_sw0 : v28 = (montQ4 z).2 := h_v28; have h_sw1 : v29 = (montQ5 z).2 := h_v29
  have h_sw2 : v30 = (montQ6 z).2 := h_v30; have h_sw3 : v31 = (montQ7 z).2 := h_v31
  have h_sw4 : v34 = s64Lo ((montQ7 z).1) := h_v34
  change (v28, v29, v30, v31, v34) = _
  rw [h_sw0, h_sw1, h_sw2, h_sw3, h_sw4]

private theorem scalar29_mmul_seg10 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp pOut : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000efec#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a5 := st0.mach.data.regs.get .a5, r_a7 := st0.mach.data.regs.get .a7,
        r_ra := st0.mach.data.regs.get .ra, r_s10 := st0.mach.data.regs.get .s10,
        r_s3 := st0.mach.data.regs.get .s3, r_s5 := st0.mach.data.regs.get .s5,
        r_t0 := st0.mach.data.regs.get .t0,
        r_t6 := st0.mach.data.regs.get .t6 : Cut9Regs } = cut9Canon z)
    (h_w88 : w 88 = pOut)
    (h_w92 : w 92 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))))
    :
    let wOut : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd (wUpd w 102 ((montQ4 z).2)) 103 ((montQ5
      z).2)) 104 ((montQ6 z).2)) 105 ((montQ7 z).2)) 106 (s64Lo ((montQ7 z).1)))
    ∃ st1 : MmioState 32,
      Boot0Steps env 45 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000df36#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      st1.mach.data.regs.get .a0 = pOut ∧ st1.mach.data.regs.get .a1 = mulSp + 392#32 ∧
      st1.mach.data.regs.get .ra = 0x6000_f074#32 := by
  intro wOut
  let rIn : Cut9Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a5 := st0.mach.data.regs.get .a5, r_a7 := st0.mach.data.regs.get .a7,
      r_ra := st0.mach.data.regs.get .ra, r_s10 := st0.mach.data.regs.get .s10,
      r_s3 := st0.mach.data.regs.get .s3, r_s5 := st0.mach.data.regs.get .s5,
      r_t0 := st0.mach.data.regs.get .t0, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a5, .val rIn.r_a5), (.a7, .val rIn.r_a7), (.ra, .val rIn.r_ra), (.s10, .val
    rIn.r_s10), (.s3, .val rIn.r_s3), (.s5, .val rIn.r_s5), (.t0, .val rIn.r_t0), (.t6, .val
    rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp,
        rfl, trivial⟩
  let o := seg10_out rIn w
  let getOut (s : CryptoSymStateV2) :
      BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × CryptoMemV2 :=
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .a0).eval, (s.regs.get .a1).eval,
     (s.regs.get .ra).eval, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × CryptoMemV2 :=
    (0x6000df36#32, mulSp + 0#32, w 88, mulSp + 392#32, 0x6000_f074#32, ⟨.word mulSp 120 (wUpd (wUpd
      (wUpd (wUpd (wUpd w 102 (o.1)) 103 (o.2.1)) 104 (o.2.2.1)) 105 (o.2.2.2.1)) 106 (o.2.2.2.2)),
      .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_10 chk_sp2b_10 ⟨0x6000efec#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg10_out_eq z rIn w hRegs h_w92
  have hMemEq : cs1.mem = exp.2.2.2.2.2 := congrArg (fun x => x.2.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd (wUpd (wUpd (wUpd (wUpd w 102 (o.1)) 103 (o.2.1)) 104 (o.2.2.1)) 105
      (o.2.2.2.1)) 106 (o.2.2.2.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  exact ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1,
    ((hAg1 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk1)).trans h_w88,
    (hAg1 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk1),
    (hAg1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1)⟩

/-! ## 3. Epilogue (`0x6000_f074..0x6000_f0aa`), Full Composition, & `CryptoCallSpec` -/

private structure MmulCal12 where
  sp : BitVec 32
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

private theorem scalar29_mmul_epil_ret (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp ra : BitVec 32) (w : Nat → BitVec 32) (rf0 : RegFile 32)
    (hPc : st0.mach.pc = pc64 0x6000_f074#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hRaAl : ra.toNat % 2 = 0)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hSav : { w_107 := w 107, w_108 := w 108, w_109 := w 109, w_110 := w 110,
              w_111 := w 111, w_112 := w 112, w_113 := w 113, w_114 := w 114,
              w_115 := w 115, w_116 := w 116, w_117 := w 117, w_118 := w 118,
              w_119 := w 119 : ScalarSaved13 } = scalarSaved13Exp ra rf0) :
    ∃ st2 : MmioState 32,
      Boot0Steps env 15 st0 st2 ∧ st2.mmioLog = st0.mmioLog ∧ st2.mach.pc = pc64 ra ∧
      st2.mach.data.regs.get .sp = mulSp + 480#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st2.mach.data.regs.get r = rf0.get r) ∧
      (st2.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame) := by
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
  let getEpil (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × MmulCal12 × CryptoMemV2 :=
    (s.pc, (s.regs.get .ra).eval,
     { sp := (s.regs.get .sp).eval, s0 := (s.regs.get .s0).eval, s1 := (s.regs.get .s1).eval,
       s2 := (s.regs.get .s2).eval, s3 := (s.regs.get .s3).eval, s4 := (s.regs.get .s4).eval,
       s5 := (s.regs.get .s5).eval, s6 := (s.regs.get .s6).eval, s7 := (s.regs.get .s7).eval,
       s8 := (s.regs.get .s8).eval, s9 := (s.regs.get .s9).eval, s10 := (s.regs.get .s10).eval,
       s11 := (s.regs.get .s11).eval }, s.mem)
  let expEpil : BitVec 32 × BitVec 32 × MmulCal12 × CryptoMemV2 :=
    (0x6000_f0aa#32, w 119,
     { sp := mulSp + (0#32 + 480#32), s0 := w 118, s1 := w 117, s2 := w 116, s3 := w 115,
       s4 := w 114, s5 := w 113, s6 := w 112, s7 := w 111, s8 := w 110, s9 := w 109,
       s10 := w 108, s11 := w 107 }, m0)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mmul_epil chk_mmul_epil ⟨0x6000_f074#32, r0, m0⟩ frame st0
      getEpil expEpil ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have h119 : w 119 = ra := congrArg ScalarSaved13.w_119 hSav
  obtain ⟨st2, hRet, hL2, hPc2, hR2, hD2⟩ := boot0Step_ret env
    (hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)))
    (((hAg1 .ra).1.trans (congrArg (fun x => x.2.1) hCk1)).trans h119) hRaAl dec_mmul_ret
  have hMemEq : cs1.mem = m0 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hCal := congrArg (fun x => x.2.2.1) hCk1
  refine ⟨st2, hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)), by rw [hL2, hL1], hPc2,
    by rw [hR2, (hAg1 .sp).1.trans (congrArg MmulCal12.sp hCal)]
       dsimp only [expEpil]; rw [BitVec.zero_add], ?_,
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hMem1).2⟩
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hR2]; exact ((hAg1 .s0).1.trans (congrArg MmulCal12.s0 hCal)).trans
      (congrArg ScalarSaved13.w_118 hSav)
  · rw [hR2]; exact ((hAg1 .s1).1.trans (congrArg MmulCal12.s1 hCal)).trans
      (congrArg ScalarSaved13.w_117 hSav)
  · rw [hR2]; exact ((hAg1 .s2).1.trans (congrArg MmulCal12.s2 hCal)).trans
      (congrArg ScalarSaved13.w_116 hSav)
  · rw [hR2]; exact ((hAg1 .s3).1.trans (congrArg MmulCal12.s3 hCal)).trans
      (congrArg ScalarSaved13.w_115 hSav)
  · rw [hR2]; exact ((hAg1 .s4).1.trans (congrArg MmulCal12.s4 hCal)).trans
      (congrArg ScalarSaved13.w_114 hSav)
  · rw [hR2]; exact ((hAg1 .s5).1.trans (congrArg MmulCal12.s5 hCal)).trans
      (congrArg ScalarSaved13.w_113 hSav)
  · rw [hR2]; exact ((hAg1 .s6).1.trans (congrArg MmulCal12.s6 hCal)).trans
      (congrArg ScalarSaved13.w_112 hSav)
  · rw [hR2]; exact ((hAg1 .s7).1.trans (congrArg MmulCal12.s7 hCal)).trans
      (congrArg ScalarSaved13.w_111 hSav)
  · rw [hR2]; exact ((hAg1 .s8).1.trans (congrArg MmulCal12.s8 hCal)).trans
      (congrArg ScalarSaved13.w_110 hSav)
  · rw [hR2]; exact ((hAg1 .s9).1.trans (congrArg MmulCal12.s9 hCal)).trans
      (congrArg ScalarSaved13.w_109 hSav)
  · rw [hR2]; exact ((hAg1 .s10).1.trans (congrArg MmulCal12.s10 hCal)).trans
      (congrArg ScalarSaved13.w_108 hSav)
  · rw [hR2]; exact ((hAg1 .s11).1.trans (congrArg MmulCal12.s11 hCal)).trans
      (congrArg ScalarSaved13.w_107 hSav)

private theorem wordRegionV2_valid_split_sp {base : BitVec 32} {n1 n2 : Nat} {w : Nat → BitVec 32}
    (hN2 : 0 < n2) (hV : (CryptoRegionV2.word base (n1 + n2) w).Valid) :
    (CryptoRegionV2.word base n1 w).Valid ∧
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).Valid := by
  rcases hV with ⟨hAl, hFit⟩
  have h4n1 : (BitVec.ofNat 32 (4 * n1)).toNat = 4 * n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAdd : (base + BitVec.ofNat 32 (4 * n1)).toNat = base.toNat + 4 * n1 := by
    rw [BitVec.toNat_add, h4n1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨hAl, by omega⟩, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

private theorem flatMap_congr_sp {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem wordRegionV2_merge_sp (base : BitVec 32) (n1 n2 : Nat)
    (w1 w2 : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
    (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
    (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  intro w
  rw [wordRegionV2_split_at base n1 n2 w hSz]
  congr 1
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_sp; intro i hi; rw [List.mem_range] at hi
    dsimp only [w]; rw [ite_eq_left hi]
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_sp; intro i _
    dsimp only [w]; rw [ite_eq_right (by omega : ¬(n1 + i < n1)), Nat.add_sub_cancel_left]

local instance : Std.Associative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (fun P Q : Mem 32 → Prop => P ⋆ Q) :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_ac_sp {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

/-- **Universal End-to-End Machine-Code Correctness of `Scalar29::montgomery_mul`
(`0x6000_e164` in `bao1x-boot0.img`, `<= std3`):**
Directly on the exact `93,296`-byte `bao1x-boot0.img` binary under `Boot0Steps`, for ANY valid
`576`-byte (`144`-word) stack, `36`-byte output buffer (`pOut.toNat + 36 < 2 ^ 32`), two `36`-byte
`Scalar29` input buffers with `∀ i < 9, (aW i).toNat < 2 ^ 29 ∧ (bW i).toNat < 2 ^ 29` and
`scalar29Val a * scalar29Val b < edL * 2 ^ 261`, and `.rodata` constant `BASEPOINT_ORDER`:
- Executes all `1,255` RV32IMAC instructions of `montgomery_mul` + the full `Scalar29::sub_l` call
  with ZERO MMIO events,
- Restores `sp` and all `12` callee-saved registers `s0..s11`,
- Writes `outW i = dalekScalarMontMulSpec a b i` with every output limb `< 2 ^ 29`,
- Proves canonical range `scalar29Val out < edL` and exact Montgomery congruence
  `(2 ^ 261 * scalar29Val out) % edL = (scalar29Val a * scalar29Val b) % edL`! -/
theorem bao1xBoot0_scalar29_montgomery_mul_mod_L (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_e164#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 576#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut)
    (hA1 : st.mach.data.regs.get .a1 = pA)
    (hA2 : st.mach.data.regs.get .a2 = pB)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hStV : (CryptoRegionV2.word spBase 144 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 9 outInit).Valid)
    (hOutFit : pOut.toNat + 36 < 2 ^ 32)
    (hAV : (CryptoRegionV2.word pA 9 aW).Valid)
    (hBV : (CryptoRegionV2.word pB 9 bW).Valid)
    (hABnd : ∀ i < 9, (aW i).toNat < 2 ^ 29)
    (hBBnd : ∀ i < 9, (bW i).toNat < 2 ^ 29)
    (hProd : scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val) < edL * 2 ^ 261)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 144 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
      (CryptoRegionV2.word pA 9 aW).asSep ⋆
      (CryptoRegionV2.word pB 9 bW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let a : Fin 9 → BitVec 32 := fun i => aW i.val
    let b : Fin 9 → BitVec 32 := fun i => bW i.val
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 576#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 144 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 9 outW).asSep ⋆
        (CryptoRegionV2.word pA 9 aW).asSep ⋆
        (CryptoRegionV2.word pB 9 bW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
      (∀ i : Fin 9, outW i.val = dalekScalarMontMulSpec a b i) ∧
      (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
      scalar29Val (fun i => outW i.val) < edL ∧
      (2 ^ 261 * scalar29Val (fun i => outW i.val)) % edL =
        (scalar29Val a * scalar29Val b) % edL := by
  intro a b
  let mulSp : BitVec 32 := spBase + 96#32
  have hSpEq : spBase + 576#32 = mulSp + 480#32 := by
    dsimp only [mulSp]; rw [BitVec.add_assoc]; rfl
  have hStSplitV := wordRegionV2_valid_split_sp (n1 := 24) (n2 := 120) (by decide) hStV
  have hV24 : (CryptoRegionV2.word spBase 24 stackW).Valid := hStSplitV.1
  have hV120 : (CryptoRegionV2.word mulSp 120 (fun i => stackW (24 + i))).Valid := hStSplitV.2
  let frame1 : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 24 stackW).asSep ⋆ (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame
  have hMem1 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 120 (fun i => stackW (24 + i))).asSep ⋆
      (CryptoRegionV2.word pA 9 aW).asSep ⋆ (CryptoRegionV2.word pB 9 bW).asSep ⋆ frame1 := by
    rw [wordRegionV2_split_at spBase 24 120 stackW (by decide)] at hMem
    exact sep_ac_sp (by
      dsimp only [frame1, mulSp]; rw [show BitVec.ofNat 32 (4 * 24) = 96#32 from rfl]; ac_rfl) hMem
  obtain ⟨st303, hB1, hL1, hM303⟩ := scalar29_mmul_phase1_correct env st frame1
    mulSp pOut pA pB ra (fun i => stackW (24 + i)) aW bW
    hPc (hSp.trans hSpEq) hA0 hA1 hA2 hRa hV120 hAV hBV hMem1
  let P : Fin 65 → BitVec 64 := scalarKaratsubaProd65 a b
  let z : Fin 17 → BitVec 64 := scalarKaratsubaRecombine P
  let frameP : Mem 32 → Prop :=
    (CryptoRegionV2.word pA 9 aW).asSep ⋆ (CryptoRegionV2.word pB 9 bW).asSep ⋆ frame1
  obtain ⟨st717, w717, hB2a, hL2a, hPc717, hSp717, hWV717, hMem717,
          hRegs717, hSpA717, hSpB717, hSav717⟩ :=
    scalar29_mmul_seg0_correct env st303 frameP mulSp pOut ra
      (fun i => stackW (24 + i)) st.mach.data.regs P hM303
  obtain ⟨st1013, hB2b, hL2b, hPc1013, hSp1013, hMem1013, hReg1013⟩ :=
    scalar29_mmul_phase2b_correct env st717 frameP mulSp pOut w717 P
      hPc717 hSp717 hWV717 hMem717 hRegs717 hSpA717 hSpB717
  let wS5 : Nat → BitVec 32 := scalarW1013 z w717
  obtain ⟨stS6, hBS6, hLS6, hPcS6, hSpS6, hMemS6, hRegS6⟩ :=
    scalar29_mmul_seg6 env st1013 frameP mulSp wS5 z hPc1013 hSp1013 hWV717 hMem1013 hReg1013 rfl
      (congrArg Scalar717SpB.w_94 hSpB717)
  let wS6 := wS5
  obtain ⟨stS7, hBS7, hLS7, hPcS7, hSpS7, hMemS7, hRegS7⟩ :=
    scalar29_mmul_seg7 env stS6 frameP mulSp wS6 z hPcS6 hSpS6 hWV717 hMemS6 hRegS6 rfl (congrArg
      Scalar717SpB.w_90 hSpB717) (congrArg Scalar717SpB.w_95 hSpB717)
  let wS7 := wS6
  obtain ⟨stS8, hBS8, hLS8, hPcS8, hSpS8, hMemS8, hRegS8⟩ :=
    scalar29_mmul_seg8 env stS7 frameP mulSp wS7 z hPcS7 hSpS7 hWV717 hMemS7 hRegS7 (congrArg
      Scalar717SpB.w_96 hSpB717) (congrArg Scalar717SpB.w_97 hSpB717)
  let wS8 := wS7
  obtain ⟨stS9, hBS9, hLS9, hPcS9, hSpS9, hMemS9, hRegS9⟩ :=
    scalar29_mmul_seg9 env stS8 frameP mulSp wS8 z hPcS8 hSpS8 hWV717 hMemS8 hRegS8
  let wS9 : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd wS8 98 ((montQ0 z).2)) 99 ((montQ1 z).2)) 100
    ((montQ2 z).2)) 101 ((montQ3 z).2))
  obtain ⟨st1240, hBS10, hLS10, hPc1240, hSp1240, hMem1240, hA0_1240, hA1_1240, hRa1240⟩ :=
    scalar29_mmul_seg10 env stS9 frameP mulSp pOut wS9 z hPcS9 hSpS9 hWV717 hMemS9 hRegS9 (congrArg
      Scalar717SpB.w_88 hSpB717) rfl
  let w1240 : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd (wUpd wS9 102 ((montQ4 z).2)) 103 ((montQ5
    z).2)) 104 ((montQ6 z).2)) 105 ((montQ7 z).2)) 106 (s64Lo ((montQ7 z).1)))
  have hZEq : z = dalekScalarMulInternal a b :=
    funext (scalarKaratsubaRecombine_eq_schoolbook a b (fun i => hABnd i.val i.isLt)
      (fun i => hBBnd i.val i.isLt))
  have hAlg := dalekScalarMontMulSpec_mod_L a b
    (fun i => hABnd i.val i.isLt) (fun i => hBBnd i.val i.isLt) hProd
  have hW1240In : ∀ i : Fin 9, w1240 (98 + i.val) = dalekScalarMontReduceSpec z i := by
    intro ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    | _ + 9, h => exact absurd h (by omega)
  have hRedLt : ∀ i < 9, (w1240 (98 + i)).toNat < 2 ^ 29 := by
    intro i hi
    rw [hW1240In ⟨i, hi⟩, hZEq]
    obtain ⟨hZ, hZV⟩ := scalar_mulInternal_bounds_finish a b
      (fun j => hABnd j.val j.isLt) (fun j => hBBnd j.val j.isLt)
    exact (dalekScalarMontReduceSpec_sound (dalekScalarMulInternal a b) hZ
      (hZV.symm ▸ hProd)).1 ⟨i, hi⟩
  have hSwSplitA := wordRegionV2_valid_split_sp (n1 := 98) (n2 := 22) (by decide) hWV717
  have hSwSplitB := wordRegionV2_valid_split_sp (n1 := 9) (n2 := 13) (by decide) hSwSplitA.2
  have hInV : (CryptoRegionV2.word (mulSp + 392#32) 9 (fun i => w1240 (98 + i))).Valid :=
    hSwSplitB.1
  have hSwEq : (CryptoRegionV2.word mulSp 120 w1240).asSep =
      (CryptoRegionV2.word mulSp 98 w1240).asSep ⋆
      ((CryptoRegionV2.word (mulSp + 392#32) 9 (fun i => w1240 (98 + i))).asSep ⋆
       (CryptoRegionV2.word ((mulSp + 392#32) + 36#32) 13
         (fun i => w1240 (98 + (9 + i)))).asSep) := by
    rw [wordRegionV2_split_at mulSp 98 22 w1240 (by decide)]
    rw [wordRegionV2_split_at (mulSp + 392#32) 9 13 (fun i => w1240 (98 + i)) (by decide)]
  let frameSub : Mem 32 → Prop :=
    (CryptoRegionV2.word mulSp 98 w1240).asSep ⋆
    (CryptoRegionV2.word ((mulSp + 392#32) + 36#32) 13 (fun i => w1240 (98 + (9 + i)))).asSep ⋆
    (CryptoRegionV2.word pA 9 aW).asSep ⋆ (CryptoRegionV2.word pB 9 bW).asSep ⋆ frame
  have hMemSub : st1240.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 24 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
      (CryptoRegionV2.word (mulSp + 392#32) 9 (fun i => w1240 (98 + i))).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frameSub := by
    rw [hSwEq] at hMem1240
    exact sep_ac_sp (by dsimp only [frameP, frame1, frameSub]; ac_rfl) hMem1240
  obtain ⟨kSub, stSub, sw24', outW, hBSub, hLSub, hPcSub, hSpSub, _, hMemSub', hOutSub, _, _⟩ :=
    bao1xBoot0_scalar29_sub_l_correct env st1240 frameSub spBase pOut (mulSp + 392#32)
      0x6000_f074#32 stackW outInit (fun i => w1240 (98 + i))
      hPc1240 hSp1240 hA0_1240 hA1_1240 hRa1240 (by decide)
      hV24 hOutV hOutFit hInV hRedLt hMemSub
  let frameEp : Mem 32 → Prop :=
    (CryptoRegionV2.word spBase 24 sw24').asSep ⋆
    (CryptoRegionV2.word pOut 9 outW).asSep ⋆
    (CryptoRegionV2.word pA 9 aW).asSep ⋆ (CryptoRegionV2.word pB 9 bW).asSep ⋆
    (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame
  have hMemEp : stSub.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 120 w1240).asSep ⋆ frameEp := by
    rw [hSwEq]; exact sep_ac_sp (by dsimp only [frameSub, frameEp]; ac_rfl) hMemSub'
  obtain ⟨stFin, hBEp, hLEp, hPcFin, hSpFin, hCalFin, hMemFin⟩ :=
    scalar29_mmul_epil_ret env stSub frameEp mulSp ra w1240 st.mach.data.regs
      hPcSub hSpSub hRaAl hWV717 hMemEp hSav717
  let stackW' : Nat → BitVec 32 := fun i => if i < 24 then sw24' i else w1240 (i - 24)
  have hMemOut : stFin.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 144 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 9 outW).asSep ⋆
      (CryptoRegionV2.word pA 9 aW).asSep ⋆ (CryptoRegionV2.word pB 9 bW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame := by
    rw [← wordRegionV2_merge_sp spBase 24 120 sw24' w1240 (by decide)]
    exact sep_ac_sp (by
      dsimp only [frameEp, mulSp]; rw [show BitVec.ofNat 32 (4 * 24) = 96#32 from rfl]; ac_rfl)
      hMemFin
  have hOutSpec : ∀ i : Fin 9, outW i.val = dalekScalarMontMulSpec a b i := by
    intro i
    have hInEq : (fun j : Fin 9 => w1240 (98 + j.val)) =
        dalekScalarMontReduceSpec (dalekScalarMulInternal a b) := by
      funext j; rw [hW1240In j, hZEq]
    exact (hOutSub i).trans (by rw [hInEq]; rfl)
  have hOutFun : (fun i : Fin 9 => outW i.val) = dalekScalarMontMulSpec a b := funext hOutSpec
  refine ⟨_, stFin, stackW', outW,
    (((((((hB1.trans hB2a).trans hB2b).trans hBS6).trans hBS7).trans hBS8).trans hBS9).trans
      hBS10).trans (hBSub.trans hBEp),
    by rw [hLEp, hLSub, hLS10, hLS9, hLS8, hLS7, hLS6, hL2b, hL2a, hL1],
    hPcFin, hSpFin.trans hSpEq.symm, hCalFin, hMemOut, hOutSpec,
    fun i hi => by rw [hOutSpec ⟨i, hi⟩]; exact hAlg.1 ⟨i, hi⟩,
    by rw [hOutFun]; exact hAlg.2.1,
    by rw [hOutFun]; exact hAlg.2.2⟩

/-- **Compositional `CryptoCallSpec` for `Scalar29::montgomery_mul` (`0x6000_e164`, `144` stack
words = `576` bytes):** Ready for direct composition in `Scalar29::montgomery_invert` and
Ed25519 signature verification! -/
@[expose] def scalar29MontMulCallSpec (env : MmioEnv 32) :
    CryptoCallSpec env 0x6000_e164#32 where
  Pre rf P := ∃ (spBase pOut pA pB : BitVec 32) (stackW outInit aW bW : Nat → BitVec 32),
    rf.get .sp = spBase + 576#32 ∧ rf.get .a0 = pOut ∧ rf.get .a1 = pA ∧ rf.get .a2 = pB ∧
    (CryptoRegionV2.word spBase 144 stackW).Valid ∧
    (CryptoRegionV2.word pOut 9 outInit).Valid ∧ pOut.toNat + 36 < 2 ^ 32 ∧
    (CryptoRegionV2.word pA 9 aW).Valid ∧ (CryptoRegionV2.word pB 9 bW).Valid ∧
    (∀ i < 9, (aW i).toNat < 2 ^ 29) ∧ (∀ i < 9, (bW i).toNat < 2 ^ 29) ∧
    scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val) < edL * 2 ^ 261 ∧
    P = ((CryptoRegionV2.word spBase 144 stackW).asSep ⋆
         (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
         (CryptoRegionV2.word pA 9 aW).asSep ⋆
         (CryptoRegionV2.word pB 9 bW).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep)
  Post rf rf' Q :=
    rf'.get .sp = rf.get .sp ∧
    (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      rf'.get r = rf.get r) ∧
    ∃ (spBase : BitVec 32) (stackW' outW aW bW : Nat → BitVec 32),
      rf.get .sp = spBase + 576#32 ∧
      Q = ((CryptoRegionV2.word spBase 144 stackW').asSep ⋆
           (CryptoRegionV2.word (rf.get .a0) 9 outW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a1) 9 aW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a2) 9 bW).asSep ⋆
           (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep) ∧
      (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
      scalar29Val (fun i => outW i.val) < edL ∧
      (2 ^ 261 * scalar29Val (fun i => outW i.val)) % edL =
        (scalar29Val (fun i => aW i.val) * scalar29Val (fun i => bW i.val)) % edL
  sound st P frame ra hPc hRa hAl hMem hPre := by
    rcases hPre with ⟨spBase, pOut, pA, pB, stackW, outInit, aW, bW,
      hSp, hA0, hA1, hA2, hStV, hOutV, hOutFit, hAV, hBV, hABnd, hBBnd, hProd, hPEq⟩
    rw [hPEq] at hMem
    obtain ⟨k, st', stackW', outW, hB, hL, hPc', hSp', hCal, hMem', _, hOutLt, hOutCan, hOutMod⟩ :=
      bao1xBoot0_scalar29_montgomery_mul_mod_L env st frame spBase pOut pA pB stackW outInit aW bW
        ra hPc hSp hA0 hA1 hA2 hRa hAl hStV hOutV hOutFit hAV hBV hABnd hBBnd hProd
        (by simpa only [Std.ExtHashMap.sep_assoc] using hMem)
    refine ⟨k, st',
      (CryptoRegionV2.word spBase 144 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 9 outW).asSep ⋆
      (CryptoRegionV2.word pA 9 aW).asSep ⋆
      (CryptoRegionV2.word pB 9 bW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep,
      hB, hL, hPc', by simpa only [Std.ExtHashMap.sep_assoc] using hMem',
      hSp'.trans hSp.symm, hCal, spBase, stackW', outW, aW, bW, hSp,
      by rw [hA0, hA1, hA2], hOutLt, hOutCan, hOutMod⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar29_montgomery_mul_mod_L'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar29_montgomery_mul_mod_L

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
