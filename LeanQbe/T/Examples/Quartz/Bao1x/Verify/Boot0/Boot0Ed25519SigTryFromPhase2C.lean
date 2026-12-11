/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase2B

/-!
# Phase-2B Tier 2D (Part 4): `InternalSignature::try_from` Stage 2C (`0x600129fe..0x6000_df36`,
`181` insns) & Full `1,260`-Step Inline `montgomery_mul(s, R)` Proof (`0x6001_1cf6..0x6000_df36`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase2C`)
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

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

private noncomputable def tr_stf_p2b_6 : List (BitVec 32 × Nat × Operation) := [
  (0x600129fe#32, 4, .MUL .a4 .a0 .s11), (0x60012a02#32, 4, .AND .a5 .a4 .s2),
  (0x60012a06#32, 4, .MULHU .a3 .a5 .t6), (0x60012a0a#32, 4, .ADD .s3 .a3 .a1),
  (0x60012a0e#32, 4, .MULHU .a3 .a5 .t5), (0x60012a12#32, 2, .ADD .t3 .t3 .a3),
  (0x60012a14#32, 4, .MULHU .a3 .a5 .ra), (0x60012a18#32, 2, .ADD .s8 .s8 .a3),
  (0x60012a1a#32, 4, .MULHU .a3 .a5 .s9), (0x60012a1e#32, 4, .ADD .a7 .a6 .a3),
  (0x60012a22#32, 4, .MULHU .a3 .a5 .t4), (0x60012a26#32, 2, .ADD .s4 .s4 .a3),
  (0x60012a28#32, 4, .SRLI .a3 .a5 12), (0x60012a2c#32, 4, .LW .a1 ⟨.sp, (.int64 344)⟩),
  (0x60012a30#32, 2, .ADD .a3 .a3 .a1), (0x60012a32#32, 2, .SLLI .a4 .a4 20),
  (0x60012a34#32, 4, .LW .t2 ⟨.sp, (.int64 332)⟩), (0x60012a38#32, 2, .ADD .t2 .t2 .a4),
  (0x60012a3a#32, 4, .SLTU .a6 .t2 .a4), (0x60012a3e#32, 2, .ADD .a6 .a6 .a3),
  (0x60012a40#32, 4, .MUL .a3 .a5 .t6), (0x60012a44#32, 2, .ADD .a0 .a0 .a3),
  (0x60012a46#32, 4, .SLTU .a3 .a0 .a3), (0x60012a4a#32, 2, .ADD .s3 .s3 .a3),
  (0x60012a4c#32, 4, .MUL .a1 .a5 .t5), (0x60012a50#32, 2, .ADD .a1 .a1 .s1),
  (0x60012a52#32, 4, .SLTU .a3 .a1 .s1), (0x60012a56#32, 2, .ADD .t3 .t3 .a3),
  (0x60012a58#32, 4, .MUL .s1 .a5 .ra), (0x60012a5c#32, 2, .ADD .s1 .s1 .s0),
  (0x60012a5e#32, 4, .SLTU .a3 .s1 .s0), (0x60012a62#32, 2, .ADD .s8 .s8 .a3),
  (0x60012a64#32, 4, .MUL .a3 .a5 .s9), (0x60012a68#32, 2, .ADD .a3 .a3 .a2),
  (0x60012a6a#32, 4, .SLTU .a2 .a3 .a2), (0x60012a6e#32, 2, .ADD .a7 .a7 .a2),
  (0x60012a70#32, 4, .MUL .a5 .a5 .t4), (0x60012a74#32, 4, .LW .a2 ⟨.sp, (.int64 320)⟩),
  (0x60012a78#32, 2, .ADD .a5 .a5 .a2), (0x60012a7a#32, 2, .SRLI .a0 .a0 29),
  (0x60012a7c#32, 4, .SLTU .s0 .a5 .a2), (0x60012a80#32, 2, .ADD .s4 .s4 .s0),
  (0x60012a82#32, 4, .SLLI .a4 .s3 3), (0x60012a86#32, 2, .OR .a0 .a0 .a4),
  (0x60012a88#32, 4, .SRLI .a4 .s3 29)
] -- 45 insns

private noncomputable def tr_stf_p2b_7 : List (BitVec 32 × Nat × Operation) := [
  (0x60012a8c#32, 2, .ADD .a4 .a4 .t3), (0x60012a8e#32, 2, .ADD .a0 .a0 .a1),
  (0x60012a90#32, 4, .SLTU .a1 .a0 .a1), (0x60012a94#32, 4, .MUL .a2 .a0 .s11),
  (0x60012a98#32, 2, .ADD .a1 .a1 .a4), (0x60012a9a#32, 4, .AND .a4 .a2 .s2),
  (0x60012a9e#32, 4, .MULHU .s0 .a4 .t6), (0x60012aa2#32, 4, .ADD .t3 .s0 .a1),
  (0x60012aa6#32, 4, .MULHU .a1 .a4 .t5), (0x60012aaa#32, 2, .ADD .s8 .s8 .a1),
  (0x60012aac#32, 4, .MULHU .a1 .a4 .ra), (0x60012ab0#32, 2, .ADD .a7 .a7 .a1),
  (0x60012ab2#32, 4, .MULHU .a1 .a4 .s9), (0x60012ab6#32, 2, .ADD .s4 .s4 .a1),
  (0x60012ab8#32, 4, .ADDI .t4 .x0 (.int64 333)), (0x60012abc#32, 4, .MULHU .a1 .a4 .t4),
  (0x60012ac0#32, 2, .ADD .s5 .s5 .a1), (0x60012ac2#32, 4, .MUL .a1 .a4 .t6),
  (0x60012ac6#32, 4, .MUL .s10 .a4 .t5), (0x60012aca#32, 4, .MUL .t6 .a4 .ra),
  (0x60012ace#32, 4, .MUL .t5 .a4 .s9), (0x60012ad2#32, 4, .MUL .s3 .a4 .t4),
  (0x60012ad6#32, 2, .SRLI .a4 .a4 12), (0x60012ad8#32, 4, .LW .s0 ⟨.sp, (.int64 348)⟩),
  (0x60012adc#32, 2, .ADD .a4 .a4 .s0), (0x60012ade#32, 2, .SLLI .a2 .a2 20),
  (0x60012ae0#32, 4, .LW .s9 ⟨.sp, (.int64 356)⟩), (0x60012ae4#32, 2, .ADD .s9 .s9 .a2),
  (0x60012ae6#32, 4, .SLTU .a2 .s9 .a2), (0x60012aea#32, 2, .ADD .a4 .a4 .a2),
  (0x60012aec#32, 2, .ADD .a0 .a0 .a1), (0x60012aee#32, 4, .SLTU .a1 .a0 .a1),
  (0x60012af2#32, 2, .ADD .t3 .t3 .a1), (0x60012af4#32, 4, .ADD .s0 .s1 .s10),
  (0x60012af8#32, 4, .SLTU .a2 .s0 .s1), (0x60012afc#32, 2, .ADD .a2 .a2 .s8),
  (0x60012afe#32, 2, .ADD .t6 .t6 .a3), (0x60012b00#32, 4, .SLTU .a3 .t6 .a3),
  (0x60012b04#32, 2, .ADD .a3 .a3 .a7), (0x60012b06#32, 2, .ADD .t5 .t5 .a5),
  (0x60012b08#32, 4, .SLTU .a5 .t5 .a5), (0x60012b0c#32, 2, .ADD .a5 .a5 .s4),
  (0x60012b0e#32, 4, .LW .a1 ⟨.sp, (.int64 304)⟩), (0x60012b12#32, 2, .ADD .s3 .s3 .a1),
  (0x60012b14#32, 2, .SRLI .a0 .a0 29), (0x60012b16#32, 4, .SLTU .s1 .s3 .a1),
  (0x60012b1a#32, 2, .ADD .s1 .s1 .s5), (0x60012b1c#32, 4, .SLLI .a1 .t3 3),
  (0x60012b20#32, 2, .OR .a0 .a0 .a1), (0x60012b22#32, 4, .SRLI .a1 .t3 29),
  (0x60012b26#32, 2, .ADD .a1 .a1 .a2), (0x60012b28#32, 2, .ADD .a0 .a0 .s0),
  (0x60012b2a#32, 4, .SLTU .a2 .a0 .s0), (0x60012b2e#32, 4, .SRLI .s0 .a0 29),
  (0x60012b32#32, 2, .ADD .a1 .a1 .a2), (0x60012b34#32, 4, .SLLI .a2 .a1 3),
  (0x60012b38#32, 2, .OR .a2 .a2 .s0)
] -- 57 insns

private noncomputable def tr_stf_p2b_8 : List (BitVec 32 × Nat × Operation) := [
  (0x60012b3a#32, 4, .AND .a0 .a0 .s2), (0x60012b3e#32, 2, .SRLI .a1 .a1 29),
  (0x60012b40#32, 2, .ADD .a1 .a1 .a3), (0x60012b42#32, 2, .ADD .a2 .a2 .t6),
  (0x60012b44#32, 4, .AND .a3 .a2 .s2), (0x60012b48#32, 4, .SW .a0 ⟨.sp, (.int64 360)⟩),
  (0x60012b4c#32, 4, .SLTU .a0 .a2 .t6), (0x60012b50#32, 2, .SRLI .a2 .a2 29),
  (0x60012b52#32, 2, .ADD .a0 .a0 .a1), (0x60012b54#32, 4, .SLLI .a1 .a0 3),
  (0x60012b58#32, 2, .OR .a1 .a1 .a2), (0x60012b5a#32, 2, .SRLI .a0 .a0 29),
  (0x60012b5c#32, 2, .ADD .a0 .a0 .a5), (0x60012b5e#32, 2, .ADD .a1 .a1 .t5),
  (0x60012b60#32, 4, .AND .a2 .a1 .s2), (0x60012b64#32, 4, .SW .a3 ⟨.sp, (.int64 364)⟩),
  (0x60012b68#32, 4, .SLTU .a3 .a1 .t5), (0x60012b6c#32, 2, .SRLI .a1 .a1 29),
  (0x60012b6e#32, 2, .ADD .a0 .a0 .a3), (0x60012b70#32, 4, .SLLI .a3 .a0 3),
  (0x60012b74#32, 2, .OR .a1 .a1 .a3), (0x60012b76#32, 2, .SRLI .a0 .a0 29),
  (0x60012b78#32, 2, .ADD .a0 .a0 .s1), (0x60012b7a#32, 2, .ADD .a1 .a1 .s3),
  (0x60012b7c#32, 4, .AND .a3 .a1 .s2), (0x60012b80#32, 4, .SW .a2 ⟨.sp, (.int64 368)⟩),
  (0x60012b84#32, 4, .SLTU .a2 .a1 .s3), (0x60012b88#32, 2, .ADD .a0 .a0 .a2),
  (0x60012b8a#32, 2, .SRLI .a1 .a1 29), (0x60012b8c#32, 4, .SW .a3 ⟨.sp, (.int64 372)⟩),
  (0x60012b90#32, 4, .SLLI .a2 .a0 3), (0x60012b94#32, 2, .OR .a1 .a1 .a2),
  (0x60012b96#32, 2, .SRLI .a0 .a0 29), (0x60012b98#32, 2, .ADD .a0 .a0 .t1),
  (0x60012b9a#32, 4, .LW .a2 ⟨.sp, (.int64 352)⟩), (0x60012b9e#32, 2, .ADD .a1 .a1 .a2),
  (0x60012ba0#32, 4, .SLTU .a2 .a1 .a2), (0x60012ba4#32, 4, .SRLI .a3 .a1 29),
  (0x60012ba8#32, 2, .ADD .a0 .a0 .a2), (0x60012baa#32, 4, .SLLI .a2 .a0 3),
  (0x60012bae#32, 2, .OR .a2 .a2 .a3), (0x60012bb0#32, 2, .SRLI .a0 .a0 29),
  (0x60012bb2#32, 2, .ADD .a0 .a0 .t0), (0x60012bb4#32, 2, .ADD .a2 .a2 .s6),
  (0x60012bb6#32, 4, .SLTU .a3 .a2 .s6), (0x60012bba#32, 4, .SRLI .a5 .a2 29),
  (0x60012bbe#32, 2, .ADD .a0 .a0 .a3), (0x60012bc0#32, 4, .SLLI .a3 .a0 3),
  (0x60012bc4#32, 2, .OR .a3 .a3 .a5), (0x60012bc6#32, 2, .SRLI .a0 .a0 29),
  (0x60012bc8#32, 2, .ADD .a0 .a0 .a6), (0x60012bca#32, 2, .ADD .a3 .a3 .t2),
  (0x60012bcc#32, 4, .SLTU .a5 .a3 .t2), (0x60012bd0#32, 4, .SRLI .s1 .a3 29),
  (0x60012bd4#32, 2, .ADD .a0 .a0 .a5), (0x60012bd6#32, 4, .SLLI .a5 .a0 3),
  (0x60012bda#32, 2, .OR .a5 .a5 .s1), (0x60012bdc#32, 2, .SRLI .a0 .a0 29),
  (0x60012bde#32, 2, .ADD .a0 .a0 .a4), (0x60012be0#32, 2, .ADD .a5 .a5 .s9),
  (0x60012be2#32, 4, .SLTU .a4 .a5 .s9), (0x60012be6#32, 2, .ADD .a0 .a0 .a4)
] -- 62 insns

private noncomputable def tr_stf_p2b_9 : List (BitVec 32 × Nat × Operation) := [
  (0x60012be8#32, 4, .AND .a1 .a1 .s2), (0x60012bec#32, 4, .AND .a2 .a2 .s2),
  (0x60012bf0#32, 4, .AND .a3 .a3 .s2), (0x60012bf4#32, 4, .AND .a4 .a5 .s2),
  (0x60012bf8#32, 2, .SRLI .a5 .a5 29), (0x60012bfa#32, 2, .SLLI .a0 .a0 3),
  (0x60012bfc#32, 2, .OR .a0 .a0 .a5), (0x60012bfe#32, 4, .SW .a1 ⟨.sp, (.int64 376)⟩),
  (0x60012c02#32, 4, .SW .a2 ⟨.sp, (.int64 380)⟩), (0x60012c06#32, 4, .SW .a3 ⟨.sp, (.int64 384)⟩),
  (0x60012c0a#32, 4, .SW .a4 ⟨.sp, (.int64 388)⟩), (0x60012c0e#32, 4, .SW .a0 ⟨.sp, (.int64 392)⟩),
  (0x60012c12#32, 2, .ADDI .a0 .sp (.int64 488)), (0x60012c14#32, 2, .ADDI .a1 .sp (.int64 360)),
  (0x60012c16#32, 2, .ADDI .s0 .sp (.int64 360)), (0x60012c18#32, 4, .AUIPC .ra (.int64 0xffffb)),
  (0x60012c1c#32, 4, .JALR .ra .ra (.int64 798))
] -- 17 insns

private theorem chk_stf_p2b_6 : boot0CheckTrace tr_stf_p2b_6 := by decide
private theorem chk_stf_p2b_7 : boot0CheckTrace tr_stf_p2b_7 := by decide
private theorem chk_stf_p2b_8 : boot0CheckTrace tr_stf_p2b_8 := by decide
private theorem chk_stf_p2b_9 : boot0CheckTrace tr_stf_p2b_9 := by decide

private structure SigCut6Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a3 : BitVec 32
  r_a4 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s1 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def sigCut6Canon (z : Fin 17 → BitVec 64) : SigCut6Regs :=
  {
    r_a0 := s64Lo ((montP7 z).1),
    r_a1 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))),
    r_a3 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3))),
    r_a4 := s64Hi ((montP7 z).1),
    r_a5 := s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))),
    r_a6 := s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_a7 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3))),
    r_ra := edL29 (f9 2),
    r_s1 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))),
    r_s11 := SCALAR_LFACTOR,
    r_s2 := SCALAR_M29,
    r_s4 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))),
    r_s5 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s6 := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))),
    r_s9 := edL29 (f9 3),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t1 := s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_t2 := s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_t3 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))),
    r_t5 := edL29 (f9 1),
    r_t6 := edL29 (f9 0) }

private structure SigCut7Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a4 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_s1 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s6 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def sigCut7Canon (z : Fin 17 → BitVec 64) : SigCut7Regs :=
  {
    r_a0 := s64Lo (((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
      mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1))),
    r_a1 := s64Hi (((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
      mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1))),
    r_a2 := s64Lo ((montQ0 z).1),
    r_a3 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))),
    r_a4 := s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_a5 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8
      z).2 (f9 3))),
    r_a6 := s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_s1 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))),
    r_s2 := SCALAR_M29,
    r_s3 := s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))),
    r_s6 := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s9 := s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t1 := s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_t2 := s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_t5 := s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8
      z).2 (f9 3))),
    r_t6 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7
      z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) }

private structure SigCut8Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a5 : BitVec 32
  r_s2 : BitVec 32

private noncomputable def sigCut8Canon (z : Fin 17 → BitVec 64) : SigCut8Regs :=
  {
    r_a0 := s64Hi (((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_a1 := s64Lo (((montQ3 z).1 + z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_a2 := s64Lo (((montQ4 z).1 + z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_a3 := s64Lo (((montQ5 z).1 + z (f17 15) + mL64 (montP7 z).2 (f9 8))),
    r_a5 := s64Lo (((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))),
    r_s2 := SCALAR_M29 }

private noncomputable def stf_seg6_out (rIn : SigCut5Regs) (w : Nat → BitVec 32) :
    SigCut6Regs :=
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := v2 + rIn.r_a1; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t3 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_s8 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_a6 + v8; let v10 := rvMulhu (v1) (rIn.r_t4); let v11 := rIn.r_s4 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 86; let v14 := v0 <<< 20; let v15 := w 83 + v14
  let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v16 + v13; let v18 := v1 * rIn.r_t6
  let v19 := rIn.r_a0 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t5; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_s0
  let v28 := if (v27).ult (rIn.r_s0) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := v30 + rIn.r_a2
  let v32 := if (v31).ult (rIn.r_a2) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * rIn.r_t4; let v35 := v34 + w 80; let v36 := (v19).ushiftRight 29
  let v37 := if (v35).ult (w 80) then 1#32 else 0#32; let v38 := v11 + v37; let v39 := v21 <<< 3
  let v40 := v36 ||| v39; let v41 := (v21).ushiftRight 29
  let outR : SigCut6Regs :=
    { r_a0 := v40, r_a1 := v23, r_a3 := v31, r_a4 := v41, r_a5 := v35, r_a6 := v17, r_a7 := v33,
      r_ra := rIn.r_ra, r_s1 := v27, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s4 := v38,
      r_s5 := rIn.r_s5, r_s6 := rIn.r_s6, r_s8 := v29, r_s9 := rIn.r_s9, r_t0 := rIn.r_t0,
      r_t1 := rIn.r_t1, r_t2 := v15, r_t3 := v25, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  outR

private theorem stf_seg6_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut5Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut5Canon z)
    (h_w80 : w 80 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))))
    (h_w83 : w 83 = s64Lo (z (f17 15)))
    (h_w86 : w 86 = s64Hi (z (f17 15)))
    :
    stf_seg6_out rIn w = sigCut6Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64
    (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))) := congrArg
    SigCut5Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64
    (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))) := congrArg
    SigCut5Regs.r_a1 hR
  have h_r_a2 : rIn.r_a2 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9
    4))) := congrArg SigCut5Regs.r_a2 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9
    4))) := congrArg SigCut5Regs.r_a6 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg SigCut5Regs.r_ra hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3))) := congrArg SigCut5Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := congrArg SigCut5Regs.r_s1 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg SigCut5Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut5Regs.r_s2 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg
    SigCut5Regs.r_s4 hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg
    SigCut5Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg
    SigCut5Regs.r_s6 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3))) := congrArg SigCut5Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg SigCut5Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg
    SigCut5Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    SigCut5Regs.r_t1 hR
  have h_r_t3 : rIn.r_t3 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := congrArg SigCut5Regs.r_t3 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 4) := congrArg SigCut5Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 1) := congrArg SigCut5Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = edL29 (f9 0) := congrArg SigCut5Regs.r_t6 hR
  let x0 := ((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64
    (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))
  let x1 := (z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))
  let x2 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9
    3))
  let x3 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9
    3) + mL64 (montP6 z).2 (f9 2))
  let x4 := (z (f17 11) + mL64 (montP3 z).2 (f9 8))
  let x5 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x6 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x7 := (z (f17 13) + mL64 (montP5 z).2 (f9 8)); let x8 := z (f17 15)
  let x9 := mL64 (montP7 z).2 (f9 0); let x10 := mL64 (montP7 z).2 (f9 1)
  let x11 := mL64 (montP7 z).2 (f9 2); let x12 := mL64 (montP7 z).2 (f9 3)
  let x13 := mL64 (montP7 z).2 (f9 4); let x14 := mL64 (montP7 z).2 (f9 8); let x15 := (x8 + x14)
  let x16 := (x0 + x9); let x17 := (x10 + x3); let x18 := (x11 + x2); let x19 := (x12 + x1)
  let x20 := (x13 + x4); let x21 := (montP7 z).1
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := v2 + rIn.r_a1; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t3 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_s8 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_a6 + v8; let v10 := rvMulhu (v1) (rIn.r_t4); let v11 := rIn.r_s4 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 86; let v14 := v0 <<< 20; let v15 := w 83 + v14
  let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v16 + v13; let v18 := v1 * rIn.r_t6
  let v19 := rIn.r_a0 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t5; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_s0
  let v28 := if (v27).ult (rIn.r_s0) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := v30 + rIn.r_a2
  let v32 := if (v31).ult (rIn.r_a2) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * rIn.r_t4; let v35 := v34 + w 80; let v36 := (v19).ushiftRight 29
  let v37 := if (v35).ult (w 80) then 1#32 else 0#32; let v38 := v11 + v37; let v39 := v21 <<< 3
  let v40 := v36 ||| v39; let v41 := (v21).ushiftRight 29
  have h_v0 : v0 = s64Lo ((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2
    (f9 3) + mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a0) h_r_s11
  have h_v1 : v1 = (montP7 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_s2).trans (montP7_snd_eq z).symm
  have h_v2 : v2 = s64Hi x9 := (congrArg2 rvMulhu h_v1 h_r_t6).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add_to v3 ((s64Hi x0 + s64Hi x9)) rfl h_v2 h_r_a1 (bv_expr_eq (bvEnv [s64Hi x0,
    s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v4 : v4 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_t5).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x10 + s64Hi x3)) rfl h_r_t3 h_v4 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_ra).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add_to v7 ((s64Hi x11 + s64Hi x2)) rfl h_r_s8 h_v6 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_s9).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add v9 rfl h_r_a6 h_v8
  have h_v10 : v10 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_t4).trans (u64_mul_hi_s (montP7 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x13 + s64Hi x4)) rfl h_r_s4 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p7 z)
  have h_v13 := hi_add v13 rfl h_v12 h_w86
  have h_v14 : v14 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p7 z)
  have h_v15 := lo_add v15 x15 rfl h_w83 h_v14 rfl
  have h_v16 := sltu_hi v16 x15 x14 x8 rfl h_v15 h_v14 (bv64_add_sub_right x8 x14)
  have h_v17 := hi_add_to v17 (s64Hi x15) rfl h_v16 h_v13 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x8]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x9 := (congrArg2 (· * ·) h_v1 h_r_t6).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x16 rfl h_r_a0 h_v18 rfl
  have h_v20 := sltu_hi v20 x16 x9 x0 rfl h_v19 h_v18 (bv64_add_sub_right x0 x9)
  have h_v21 := hi_add_to v21 (s64Hi x16) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v22 : v22 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_t5).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x17 rfl h_v22 h_r_s1 rfl
  have h_v24 := sltu_hi v24 x17 x3 x10 rfl h_v23 h_r_s1 (bv64_add_sub_right x10 x3)
  have h_v25 := hi_add_to v25 (s64Hi x17) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_ra).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x18 rfl h_v26 h_r_s0 rfl
  have h_v28 := sltu_hi v28 x18 x2 x11 rfl h_v27 h_r_s0 (bv64_add_sub_right x11 x2)
  have h_v29 := hi_add_to v29 (s64Hi x18) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x2]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v30 : v30 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_s9).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x19 rfl h_v30 h_r_a2 rfl
  have h_v32 := sltu_hi v32 x19 x1 x12 rfl h_v31 h_r_a2 (bv64_add_sub_right x12 x1)
  have h_v33 := hi_add_to v33 (s64Hi x19) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x12,
    s64Hi x19]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v34 : v34 = s64Lo x13 := (congrArg2 (· * ·) h_v1 h_r_t4).trans (u64_mul_lo_s (montP7 z).2
    (edL29 (f9 4)))
  have h_v35 := lo_add v35 x20 rfl h_v34 h_w80 rfl
  have h_v36 : v36 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v37 := sltu_hi v37 x20 x4 x13 rfl h_v35 h_w80 (bv64_add_sub_right x13 x4)
  have h_v38 := hi_add_to v38 (s64Hi x20) rfl h_v11 h_v37 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v39 : v39 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v40 : v40 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v36 h_v39).trans (u64_shr29_lo_lh
    x16)).trans (congrArg s64Lo (montP7_fst_eq z))
  have h_v41 : v41 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP7_fst_eq z))
  let outR : SigCut6Regs :=
    { r_a0 := v40, r_a1 := v23, r_a3 := v31, r_a4 := v41, r_a5 := v35, r_a6 := v17, r_a7 := v33,
      r_ra := rIn.r_ra, r_s1 := v27, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s4 := v38,
      r_s5 := rIn.r_s5, r_s6 := rIn.r_s6, r_s8 := v29, r_s9 := rIn.r_s9, r_t0 := rIn.r_t0,
      r_t1 := rIn.r_t1, r_t2 := v15, r_t3 := v25, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  have h_or0 : v40 = s64Lo ((montP7 z).1) := h_v40
  have h_or1 : v23 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))) := h_v23.trans
    (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64
    (montP5 z).2 (f9 3), mL64 (montP6 z).2 (f9 2), mL64 (montP7 z).2 (f9 1), z (f17 8)]) (.p (.a 4)
    (.p (.p (.p (.p (.a 5) (.a 0)) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 5) (.a 0)) (.a
    1)) (.a 2)) (.a 3)) (.a 4)) rfl))
  have h_or2 : v31 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64
    (montP7 z).2 (f9 3))) := h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9
    8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), z (f17 10)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or3 : v41 = s64Hi ((montP7 z).1) := h_v41
  have h_or4 : v35 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))) :=
    h_v35.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64 (montP7 z).2 (f9
    4), z (f17 11)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or5 : v17 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_v17
  have h_or6 : v33 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64
    (montP7 z).2 (f9 3))) := h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9
    8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), z (f17 10)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or7 : rIn.r_ra = edL29 (f9 2) := h_r_ra
  have h_or8 : v27 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64
    (montP7 z).2 (f9 2), z (f17 9)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or9 : rIn.r_s11 = SCALAR_LFACTOR := h_r_s11; have h_or10 : rIn.r_s2 = SCALAR_M29 := h_r_s2
  have h_or11 : v38 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))) :=
    h_v38.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64 (montP7 z).2 (f9
    4), z (f17 11)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or12 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s5
  have h_or13 : rIn.r_s6 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_s6
  have h_or14 : v29 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq
    (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64
    (montP7 z).2 (f9 2), z (f17 9)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or15 : rIn.r_s9 = edL29 (f9 3) := h_r_s9
  have h_or16 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_t0
  have h_or17 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_t1
  have h_or18 : v15 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_v15
  have h_or19 : v25 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))) := h_v25.trans
    (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64
    (montP5 z).2 (f9 3), mL64 (montP6 z).2 (f9 2), mL64 (montP7 z).2 (f9 1), z (f17 8)]) (.p (.a 4)
    (.p (.p (.p (.p (.a 5) (.a 0)) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 5) (.a 0)) (.a
    1)) (.a 2)) (.a 3)) (.a 4)) rfl))
  have h_or20 : rIn.r_t5 = edL29 (f9 1) := h_r_t5; have h_or21 : rIn.r_t6 = edL29 (f9 0) := h_r_t6
  change outR = _
  dsimp only [outR, sigCut6Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19, h_or20, h_or21]

private theorem sigTryFrom_seg6 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x600129fe#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a2 := st0.mach.data.regs.get .a2, r_a6 := st0.mach.data.regs.get .a6,
        r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
        r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
        r_s2 := st0.mach.data.regs.get .s2, r_s4 := st0.mach.data.regs.get .s4,
        r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t3 := st0.mach.data.regs.get .t3, r_t4 := st0.mach.data.regs.get .t4,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut5Regs } = sigCut5Canon z)
    (h_w80 : w 80 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))))
    (h_w83 : w 83 = s64Lo (z (f17 15)))
    (h_w86 : w 86 = s64Hi (z (f17 15)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 45 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x60012a8c#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a3 := st1.mach.data.regs.get .a3, r_a4 := st1.mach.data.regs.get .a4,
        r_a5 := st1.mach.data.regs.get .a5, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s1 := st1.mach.data.regs.get .s1, r_s11 := st1.mach.data.regs.get .s11,
        r_s2 := st1.mach.data.regs.get .s2, r_s4 := st1.mach.data.regs.get .s4,
        r_s5 := st1.mach.data.regs.get .s5, r_s6 := st1.mach.data.regs.get .s6,
        r_s8 := st1.mach.data.regs.get .s8, r_s9 := st1.mach.data.regs.get .s9,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t3 := st1.mach.data.regs.get .t3,
        r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut6Regs } = sigCut6Canon z := by
  intro wOut
  let rIn : SigCut5Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a2 := st0.mach.data.regs.get .a2, r_a6 := st0.mach.data.regs.get .a6,
      r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
      r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
      r_s2 := st0.mach.data.regs.get .s2, r_s4 := st0.mach.data.regs.get .s4,
      r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t3 := st0.mach.data.regs.get .t3, r_t4 := st0.mach.data.regs.get .t4,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a2, .val rIn.r_a2), (.a6, .val rIn.r_a6), (.ra, .val rIn.r_ra), (.s0, .val
    rIn.r_s0), (.s1, .val rIn.r_s1), (.s11, .val rIn.r_s11), (.s2, .val rIn.r_s2), (.s4, .val
    rIn.r_s4), (.s5, .val rIn.r_s5), (.s6, .val rIn.r_s6), (.s8, .val rIn.r_s8), (.s9, .val
    rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val rIn.r_t1), (.t3, .val rIn.r_t3), (.t4, .val
    rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg6_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut6Regs × CryptoMemV2
    :=
    let rO : SigCut6Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a3 := (s.regs.get .a3).eval,
        r_a4 := (s.regs.get .a4).eval, r_a5 := (s.regs.get .a5).eval, r_a6 := (s.regs.get .a6).eval,
        r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval, r_s1 := (s.regs.get .s1).eval,
        r_s11 := (s.regs.get .s11).eval, r_s2 := (s.regs.get .s2).eval,
        r_s4 := (s.regs.get .s4).eval, r_s5 := (s.regs.get .s5).eval, r_s6 := (s.regs.get .s6).eval,
        r_s8 := (s.regs.get .s8).eval, r_s9 := (s.regs.get .s9).eval, r_t0 := (s.regs.get .t0).eval,
        r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval, r_t3 := (s.regs.get .t3).eval,
        r_t5 := (s.regs.get .t5).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut6Regs × CryptoMemV2 :=
    (0x60012a8c#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o, ⟨.word mulSp 99 w, .empty, .empty,
      .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_6 chk_stf_p2b_6 ⟨0x600129fe#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg6_out_eq z rIn w hRegs h_w80 h_w83 h_w86
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut6Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a3).1, (hAg1 .a4).1, (hAg1 .a5).1, (hAg1 .a6).1, (hAg1
      .a7).1, (hAg1 .ra).1, (hAg1 .s1).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s4).1, (hAg1 .s5).1,
      (hAg1 .s6).1, (hAg1 .s8).1, (hAg1 .s9).1, (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1
      .t3).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def stf_seg7_out (rIn : SigCut6Regs) (w : Nat → BitVec 32) :
    SigCut7Regs :=
  let v0 := rIn.r_a4 + rIn.r_t3; let v1 := rIn.r_a0 + rIn.r_a1
  let v2 := if (v1).ult (rIn.r_a1) then 1#32 else 0#32; let v3 := v1 * rIn.r_s11; let v4 := v2 + v0
  let v5 := v3 &&& rIn.r_s2; let v6 := rvMulhu (v5) (rIn.r_t6); let v7 := v6 + v4
  let v8 := rvMulhu (v5) (rIn.r_t5); let v9 := rIn.r_s8 + v8; let v10 := rvMulhu (v5) (rIn.r_ra)
  let v11 := rIn.r_a7 + v10; let v12 := rvMulhu (v5) (rIn.r_s9); let v13 := rIn.r_s4 + v12
  let v14 := rvMulhu (v5) (0x0000014d#32); let v15 := rIn.r_s5 + v14; let v16 := v5 * rIn.r_t6
  let v17 := v5 * rIn.r_t5; let v18 := v5 * rIn.r_ra; let v19 := v5 * rIn.r_s9
  let v20 := v5 * 0x0000014d#32; let v21 := (v5).ushiftRight 12; let v22 := v21 + w 87
  let v23 := v3 <<< 20; let v24 := w 89 + v23; let v25 := if (v24).ult (v23) then 1#32 else 0#32
  let v26 := v22 + v25; let v27 := v1 + v16; let v28 := if (v27).ult (v16) then 1#32 else 0#32
  let v29 := v7 + v28; let v30 := rIn.r_s1 + v17
  let v31 := if (v30).ult (rIn.r_s1) then 1#32 else 0#32; let v32 := v31 + v9
  let v33 := v18 + rIn.r_a3; let v34 := if (v33).ult (rIn.r_a3) then 1#32 else 0#32
  let v35 := v34 + v11; let v36 := v19 + rIn.r_a5
  let v37 := if (v36).ult (rIn.r_a5) then 1#32 else 0#32; let v38 := v37 + v13
  let v39 := v20 + w 76; let v40 := (v27).ushiftRight 29
  let v41 := if (v39).ult (w 76) then 1#32 else 0#32; let v42 := v41 + v15; let v43 := v29 <<< 3
  let v44 := v40 ||| v43; let v45 := (v29).ushiftRight 29; let v46 := v45 + v32
  let v47 := v44 + v30; let v48 := if (v47).ult (v30) then 1#32 else 0#32
  let v49 := (v47).ushiftRight 29; let v50 := v46 + v48; let v51 := v50 <<< 3
  let v52 := v51 ||| v49
  let outR : SigCut7Regs :=
    { r_a0 := v47, r_a1 := v50, r_a2 := v52, r_a3 := v35, r_a4 := v26, r_a5 := v38,
      r_a6 := rIn.r_a6, r_s1 := v42, r_s2 := rIn.r_s2, r_s3 := v39, r_s6 := rIn.r_s6, r_s9 := v24,
      r_t0 := rIn.r_t0, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t5 := v36, r_t6 := v33 }
  outR

private theorem stf_seg7_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut6Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut6Canon z)
    (h_w76 : w 76 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))))
    (h_w87 : w 87 = s64Hi (z (f17 16)))
    (h_w89 : w 89 = s64Lo (z (f17 16)))
    :
    stf_seg7_out rIn w = sigCut7Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Lo ((montP7 z).1) := congrArg SigCut6Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))) := congrArg
    SigCut6Regs.r_a1 hR
  have h_r_a3 : rIn.r_a3 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3))) := congrArg SigCut6Regs.r_a3 hR
  have h_r_a4 : rIn.r_a4 = s64Hi ((montP7 z).1) := congrArg SigCut6Regs.r_a4 hR
  have h_r_a5 : rIn.r_a5 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9
    4))) := congrArg SigCut6Regs.r_a5 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg
    SigCut6Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3))) := congrArg SigCut6Regs.r_a7 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg SigCut6Regs.r_ra hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := congrArg SigCut6Regs.r_s1 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg SigCut6Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut6Regs.r_s2 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9
    4))) := congrArg SigCut6Regs.r_s4 hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg
    SigCut6Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg
    SigCut6Regs.r_s6 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
    mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2))) := congrArg SigCut6Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg SigCut6Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg
    SigCut6Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    SigCut6Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg
    SigCut6Regs.r_t2 hR
  have h_r_t3 : rIn.r_t3 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))) := congrArg
    SigCut6Regs.r_t3 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 1) := congrArg SigCut6Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = edL29 (f9 0) := congrArg SigCut6Regs.r_t6 hR
  let x0 := (montP7 z).1
  let x1 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9
    3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7 z).2
    (f9 3))
  let x3 := (z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4))
  let x4 := (z (f17 15) + mL64 (montP7 z).2 (f9 8))
  let x5 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9
    3) + mL64 (montP7 z).2 (f9 2))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x7 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x8 := (z (f17 13) + mL64 (montP5 z).2 (f9 8)); let x9 := z (f17 16); let x10 := (x0 + x1)
  let x11 := mL64 (montP8 z).2 (f9 0); let x12 := mL64 (montP8 z).2 (f9 1)
  let x13 := mL64 (montP8 z).2 (f9 2); let x14 := mL64 (montP8 z).2 (f9 3)
  let x15 := mL64 (montP8 z).2 (f9 4); let x16 := mL64 (montP8 z).2 (f9 8); let x17 := (x9 + x16)
  let x18 := (x10 + x11); let x19 := (x5 + x12); let x20 := (x13 + x2); let x21 := (x14 + x3)
  let x22 := (x15 + x6); let x23 := (montP8 z).1; let x24 := (x23 + x19); let x25 := (montQ0 z).1
  let v0 := rIn.r_a4 + rIn.r_t3; let v1 := rIn.r_a0 + rIn.r_a1
  let v2 := if (v1).ult (rIn.r_a1) then 1#32 else 0#32; let v3 := v1 * rIn.r_s11; let v4 := v2 + v0
  let v5 := v3 &&& rIn.r_s2; let v6 := rvMulhu (v5) (rIn.r_t6); let v7 := v6 + v4
  let v8 := rvMulhu (v5) (rIn.r_t5); let v9 := rIn.r_s8 + v8; let v10 := rvMulhu (v5) (rIn.r_ra)
  let v11 := rIn.r_a7 + v10; let v12 := rvMulhu (v5) (rIn.r_s9); let v13 := rIn.r_s4 + v12
  let v14 := rvMulhu (v5) (0x0000014d#32); let v15 := rIn.r_s5 + v14; let v16 := v5 * rIn.r_t6
  let v17 := v5 * rIn.r_t5; let v18 := v5 * rIn.r_ra; let v19 := v5 * rIn.r_s9
  let v20 := v5 * 0x0000014d#32; let v21 := (v5).ushiftRight 12; let v22 := v21 + w 87
  let v23 := v3 <<< 20; let v24 := w 89 + v23; let v25 := if (v24).ult (v23) then 1#32 else 0#32
  let v26 := v22 + v25; let v27 := v1 + v16; let v28 := if (v27).ult (v16) then 1#32 else 0#32
  let v29 := v7 + v28; let v30 := rIn.r_s1 + v17
  let v31 := if (v30).ult (rIn.r_s1) then 1#32 else 0#32; let v32 := v31 + v9
  let v33 := v18 + rIn.r_a3; let v34 := if (v33).ult (rIn.r_a3) then 1#32 else 0#32
  let v35 := v34 + v11; let v36 := v19 + rIn.r_a5
  let v37 := if (v36).ult (rIn.r_a5) then 1#32 else 0#32; let v38 := v37 + v13
  let v39 := v20 + w 76; let v40 := (v27).ushiftRight 29
  let v41 := if (v39).ult (w 76) then 1#32 else 0#32; let v42 := v41 + v15; let v43 := v29 <<< 3
  let v44 := v40 ||| v43; let v45 := (v29).ushiftRight 29; let v46 := v45 + v32
  let v47 := v44 + v30; let v48 := if (v47).ult (v30) then 1#32 else 0#32
  let v49 := (v47).ushiftRight 29; let v50 := v46 + v48; let v51 := v50 <<< 3
  let v52 := v51 ||| v49
  have h_v0 := hi_add v0 rfl h_r_a4 h_r_t3; have h_v1 := lo_add v1 x10 rfl h_r_a0 h_r_a1 rfl
  have h_v2 := sltu_hi v2 x10 x1 x0 rfl h_v1 h_r_a1 (bv64_add_sub_right x0 x1)
  have h_v3 : v3 = s64Lo ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2
    (f9 4) + mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1)) *
    SCALAR_LFACTOR := congrArg2 (· * ·) (h_v1.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP7
    z).1, mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64 (montP6
    z).2 (f9 2), mL64 (montP7 z).2 (f9 1), z (f17 8)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1))
    (.a 2)) (.a 3)) (.a 4)) (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3))
    (.a 4)) (.a 5)) rfl))) h_r_s11
  have h_v4 := hi_add_to v4 (s64Hi x10) rfl h_v2 h_v0 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x1, s64Hi
    x10]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v5 : v5 = (montP8 z).2 := (congrArg2 (· &&& ·) h_v3 h_r_s2).trans (montP8_snd_eq z).symm
  have h_v6 : v6 = s64Hi x11 := (congrArg2 rvMulhu h_v5 h_r_t6).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 0)))
  have h_v7 := hi_add_to v7 ((s64Hi x10 + s64Hi x11)) rfl h_v6 h_v4 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x11]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x12 := (congrArg2 rvMulhu h_v5 h_r_t5).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 1)))
  have h_v9 := hi_add_to v9 ((s64Hi x12 + s64Hi x5)) rfl h_r_s8 h_v8 (bv_expr_eq (bvEnv [s64Hi x12,
    s64Hi x5]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x13 := (congrArg2 rvMulhu h_v5 h_r_ra).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 2)))
  have h_v11 := hi_add_to v11 ((s64Hi x13 + s64Hi x2)) rfl h_r_a7 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x14 := (congrArg2 rvMulhu h_v5 h_r_s9).trans (u64_mul_hi_s (montP8 z).2
    (edL29 (f9 3)))
  have h_v13 := hi_add_to v13 ((s64Hi x14 + s64Hi x3)) rfl h_r_s4 h_v12 (bv_expr_eq (bvEnv [s64Hi
    x14, s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v14 : v14 = s64Hi x15 := (congrArg2 rvMulhu h_v5 edL29_4_eq).trans (u64_mul_hi_s (montP8
    z).2 (edL29 (f9 4)))
  have h_v15 := hi_add_to v15 ((s64Hi x15 + s64Hi x6)) rfl h_r_s5 h_v14 (bv_expr_eq (bvEnv [s64Hi
    x15, s64Hi x6]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v16 : v16 = s64Lo x11 := (congrArg2 (· * ·) h_v5 h_r_t6).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 0)))
  have h_v17 : v17 = s64Lo x12 := (congrArg2 (· * ·) h_v5 h_r_t5).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 1)))
  have h_v18 : v18 = s64Lo x13 := (congrArg2 (· * ·) h_v5 h_r_ra).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 2)))
  have h_v19 : v19 = s64Lo x14 := (congrArg2 (· * ·) h_v5 h_r_s9).trans (u64_mul_lo_s (montP8 z).2
    (edL29 (f9 3)))
  have h_v20 : v20 = s64Lo x15 := (congrArg2 (· * ·) h_v5 edL29_4_eq).trans (u64_mul_lo_s (montP8
    z).2 (edL29 (f9 4)))
  have h_v21 : v21 = s64Hi x16 := (congrArg (·.ushiftRight 12) h_v5).trans (u64_mul_L8_hi_p8 z)
  have h_v22 := hi_add v22 rfl h_v21 h_w87
  have h_v23 : v23 = s64Lo x16 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v3).trans
    (u64_mul_L8_lo_p8 z)
  have h_v24 := lo_add v24 x17 rfl h_w89 h_v23 rfl
  have h_v25 := sltu_hi v25 x17 x16 x9 rfl h_v24 h_v23 (bv64_add_sub_right x9 x16)
  have h_v26 := hi_add_to v26 (s64Hi x17) rfl h_v22 h_v25 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x17,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v27 := lo_add v27 x18 rfl h_v1 h_v16 rfl
  have h_v28 := sltu_hi v28 x18 x11 x10 rfl h_v27 h_v16 (bv64_add_sub_right x10 x11)
  have h_v29 := hi_add_to v29 (s64Hi x18) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x11,
    s64Hi x18]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v30 := lo_add v30 x19 rfl h_r_s1 h_v17 rfl
  have h_v31 := sltu_hi v31 x19 x5 x12 rfl h_v30 h_r_s1 (bv64_add_sub_left x5 x12)
  have h_v32 := hi_add_to v32 (s64Hi x19) rfl h_v31 h_v9 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x19,
    s64Hi x5]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v33 := lo_add v33 x20 rfl h_v18 h_r_a3 rfl
  have h_v34 := sltu_hi v34 x20 x2 x13 rfl h_v33 h_r_a3 (bv64_add_sub_right x13 x2)
  have h_v35 := hi_add_to v35 (s64Hi x20) rfl h_v34 h_v11 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x2,
    s64Hi x20]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v36 := lo_add v36 x21 rfl h_v19 h_r_a5 rfl
  have h_v37 := sltu_hi v37 x21 x3 x14 rfl h_v36 h_r_a5 (bv64_add_sub_right x14 x3)
  have h_v38 := hi_add_to v38 (s64Hi x21) rfl h_v37 h_v13 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x21,
    s64Hi x3]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v39 := lo_add v39 x22 rfl h_v20 h_w76 rfl
  have h_v40 : v40 = (s64Lo x18).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v27
  have h_v41 := sltu_hi v41 x22 x6 x15 rfl h_v39 h_w76 (bv64_add_sub_right x15 x6)
  have h_v42 := hi_add_to v42 (s64Hi x22) rfl h_v41 h_v15 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x22,
    s64Hi x6]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v43 : v43 = s64Hi x18 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v29
  have h_v44 : v44 = s64Lo x23 := ((congrArg2 (· ||| ·) h_v40 h_v43).trans (u64_shr29_lo_lh
    x18)).trans (congrArg s64Lo (shr29_eq_of (congrArg (· + x11) (bv_expr_eq (bvEnv [(montP7 z).1,
    mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64 (montP6 z).2
    (f9 2), mL64 (montP7 z).2 (f9 1), z (f17 8)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a
    2)) (.a 3)) (.a 4)) (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a
    4)) (.a 5)) rfl)) (montP8_fst_eq z)))
  have h_v45 : v45 = s64Hi x23 := ((congrArg (·.ushiftRight 29) h_v29).trans (u64_shr29_hi
    x18)).trans (congrArg s64Hi (shr29_eq_of (congrArg (· + x11) (bv_expr_eq (bvEnv [(montP7 z).1,
    mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64 (montP6 z).2
    (f9 2), mL64 (montP7 z).2 (f9 1), z (f17 8)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a
    2)) (.a 3)) (.a 4)) (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a
    4)) (.a 5)) rfl)) (montP8_fst_eq z)))
  have h_v46 := hi_add_to v46 ((s64Hi x19 + s64Hi x23)) rfl h_v45 h_v32 (bv_expr_eq (bvEnv [s64Hi
    x19, s64Hi x23]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v47 := lo_add v47 x24 rfl h_v44 h_v30 rfl
  have h_v48 := sltu_hi v48 x24 x19 x23 rfl h_v47 h_v30 (bv64_add_sub_right x23 x19)
  have h_v49 : v49 = (s64Lo x24).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v47
  have h_v50 := hi_add_to v50 (s64Hi x24) rfl h_v46 h_v48 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x23,
    s64Hi x24]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v51 : v51 = s64Hi x24 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v50
  have h_v52 : v52 = s64Lo x25 := ((congrArg2 (· ||| ·) h_v51 h_v49).trans (u64_shr29_lo_hl
    x24)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [(montP8 z).1, mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64 (montP7 z).2 (f9 2), mL64 (montP8
    z).2 (f9 1), z (f17 9)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl)
    (montQ0_fst_eq z)))
  let outR : SigCut7Regs :=
    { r_a0 := v47, r_a1 := v50, r_a2 := v52, r_a3 := v35, r_a4 := v26, r_a5 := v38,
      r_a6 := rIn.r_a6, r_s1 := v42, r_s2 := rIn.r_s2, r_s3 := v39, r_s6 := rIn.r_s6, r_s9 := v24,
      r_t0 := rIn.r_t0, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t5 := v36, r_t6 := v33 }
  have h_or0 : v47 = s64Lo (((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2
    (f9 4) + mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1))) :=
    h_v47.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP8 z).1, mL64 (montP1 z).2 (f9 8), mL64
    (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64 (montP7 z).2 (f9 2), mL64 (montP8 z).2 (f9
    1), z (f17 9)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)))
    (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))
  have h_or1 : v50 = s64Hi (((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2
    (f9 4) + mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1))) :=
    h_v50.trans (congrArg s64Hi (bv_expr_eq (bvEnv [(montP8 z).1, mL64 (montP1 z).2 (f9 8), mL64
    (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), mL64 (montP7 z).2 (f9 2), mL64 (montP8 z).2 (f9
    1), z (f17 9)]) (.p (.a 0) (.p (.p (.p (.p (.p (.a 6) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)))
    (.p (.p (.p (.p (.p (.p (.a 0) (.a 6)) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))
  have h_or2 : v52 = s64Lo ((montQ0 z).1) := h_v52
  have h_or3 : v35 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64
    (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := h_v35.trans (congrArg s64Hi (bv_expr_eq
    (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), mL64
    (montP8 z).2 (f9 2), z (f17 10)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or4 : v26 = s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_v26
  have h_or5 : v38 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64
    (montP8 z).2 (f9 3))) := h_v38.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9
    8), mL64 (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), z (f17 11)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or6 : rIn.r_a6 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_r_a6
  have h_or7 : v42 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))) :=
    h_v42.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64 (montP8 z).2 (f9
    4), z (f17 12)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or8 : rIn.r_s2 = SCALAR_M29 := h_r_s2
  have h_or9 : v39 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))) :=
    h_v39.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64 (montP8 z).2 (f9
    4), z (f17 12)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or10 : rIn.r_s6 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_s6
  have h_or11 : v24 = s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_v24
  have h_or12 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_r_t0
  have h_or13 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_t1
  have h_or14 : rIn.r_t2 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_r_t2
  have h_or15 : v36 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) +
    mL64 (montP8 z).2 (f9 3))) := h_v36.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2
    (f9 8), mL64 (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), z (f17 11)]) (.p (.a 2) (.p (.p (.a
    3) (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or16 : v33 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) +
    mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := h_v33.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), mL64
    (montP8 z).2 (f9 2), z (f17 10)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  change outR = _
  dsimp only [outR, sigCut7Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16]

private theorem sigTryFrom_seg7 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x60012a8c#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a3 := st0.mach.data.regs.get .a3, r_a4 := st0.mach.data.regs.get .a4,
        r_a5 := st0.mach.data.regs.get .a5, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
        r_s2 := st0.mach.data.regs.get .s2, r_s4 := st0.mach.data.regs.get .s4,
        r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut6Regs } = sigCut6Canon z)
    (h_w76 : w 76 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))))
    (h_w87 : w 87 = s64Hi (z (f17 16)))
    (h_w89 : w 89 = s64Lo (z (f17 16)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 57 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x60012b3a#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a2 := st1.mach.data.regs.get .a2, r_a3 := st1.mach.data.regs.get .a3,
        r_a4 := st1.mach.data.regs.get .a4, r_a5 := st1.mach.data.regs.get .a5,
        r_a6 := st1.mach.data.regs.get .a6, r_s1 := st1.mach.data.regs.get .s1,
        r_s2 := st1.mach.data.regs.get .s2, r_s3 := st1.mach.data.regs.get .s3,
        r_s6 := st1.mach.data.regs.get .s6, r_s9 := st1.mach.data.regs.get .s9,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut7Regs } = sigCut7Canon z := by
  intro wOut
  let rIn : SigCut6Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a3 := st0.mach.data.regs.get .a3, r_a4 := st0.mach.data.regs.get .a4,
      r_a5 := st0.mach.data.regs.get .a5, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
      r_s2 := st0.mach.data.regs.get .s2, r_s4 := st0.mach.data.regs.get .s4,
      r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a3, .val rIn.r_a3), (.a4, .val rIn.r_a4), (.a5, .val rIn.r_a5), (.a6, .val
    rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val rIn.r_ra), (.s1, .val rIn.r_s1), (.s11, .val
    rIn.r_s11), (.s2, .val rIn.r_s2), (.s4, .val rIn.r_s4), (.s5, .val rIn.r_s5), (.s6, .val
    rIn.r_s6), (.s8, .val rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t3, .val rIn.r_t3), (.t5, .val rIn.r_t5), (.t6, .val
    rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg7_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut7Regs × CryptoMemV2
    :=
    let rO : SigCut7Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a2 := (s.regs.get .a2).eval,
        r_a3 := (s.regs.get .a3).eval, r_a4 := (s.regs.get .a4).eval, r_a5 := (s.regs.get .a5).eval,
        r_a6 := (s.regs.get .a6).eval, r_s1 := (s.regs.get .s1).eval, r_s2 := (s.regs.get .s2).eval,
        r_s3 := (s.regs.get .s3).eval, r_s6 := (s.regs.get .s6).eval, r_s9 := (s.regs.get .s9).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t5 := (s.regs.get .t5).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut7Regs × CryptoMemV2 :=
    (0x60012b3a#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o, ⟨.word mulSp 99 w, .empty, .empty,
      .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_7 chk_stf_p2b_7 ⟨0x60012a8c#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg7_out_eq z rIn w hRegs h_w76 h_w87 h_w89
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut7Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a2).1, (hAg1 .a3).1, (hAg1 .a4).1, (hAg1 .a5).1, (hAg1
      .a6).1, (hAg1 .s1).1, (hAg1 .s2).1, (hAg1 .s3).1, (hAg1 .s6).1, (hAg1 .s9).1, (hAg1 .t0).1,
      (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def stf_seg8_out (rIn : SigCut7Regs) (w : Nat → BitVec 32) :
    SigCut8Regs × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v0 := rIn.r_a0 &&& rIn.r_s2; let v1 := (rIn.r_a1).ushiftRight 29; let v2 := v1 + rIn.r_a3
  let v3 := rIn.r_a2 + rIn.r_t6; let v4 := v3 &&& rIn.r_s2
  let v5 := if (v3).ult (rIn.r_t6) then 1#32 else 0#32; let v6 := (v3).ushiftRight 29
  let v7 := v5 + v2; let v8 := v7 <<< 3; let v9 := v8 ||| v6; let v10 := (v7).ushiftRight 29
  let v11 := v10 + rIn.r_a5; let v12 := v9 + rIn.r_t5; let v13 := v12 &&& rIn.r_s2
  let v14 := if (v12).ult (rIn.r_t5) then 1#32 else 0#32; let v15 := (v12).ushiftRight 29
  let v16 := v11 + v14; let v17 := v16 <<< 3; let v18 := v15 ||| v17
  let v19 := (v16).ushiftRight 29; let v20 := v19 + rIn.r_s1; let v21 := v18 + rIn.r_s3
  let v22 := v21 &&& rIn.r_s2; let v23 := if (v21).ult (rIn.r_s3) then 1#32 else 0#32
  let v24 := v20 + v23; let v25 := (v21).ushiftRight 29; let v26 := v24 <<< 3
  let v27 := v25 ||| v26; let v28 := (v24).ushiftRight 29; let v29 := v28 + rIn.r_t1
  let v30 := v27 + w 88; let v31 := if (v30).ult (w 88) then 1#32 else 0#32
  let v32 := (v30).ushiftRight 29; let v33 := v29 + v31; let v34 := v33 <<< 3
  let v35 := v34 ||| v32; let v36 := (v33).ushiftRight 29; let v37 := v36 + rIn.r_t0
  let v38 := v35 + rIn.r_s6; let v39 := if (v38).ult (rIn.r_s6) then 1#32 else 0#32
  let v40 := (v38).ushiftRight 29; let v41 := v37 + v39; let v42 := v41 <<< 3
  let v43 := v42 ||| v40; let v44 := (v41).ushiftRight 29; let v45 := v44 + rIn.r_a6
  let v46 := v43 + rIn.r_t2; let v47 := if (v46).ult (rIn.r_t2) then 1#32 else 0#32
  let v48 := (v46).ushiftRight 29; let v49 := v45 + v47; let v50 := v49 <<< 3
  let v51 := v50 ||| v48; let v52 := (v49).ushiftRight 29; let v53 := v52 + rIn.r_a4
  let v54 := v51 + rIn.r_s9; let v55 := if (v54).ult (rIn.r_s9) then 1#32 else 0#32
  let v56 := v53 + v55
  let outR : SigCut8Regs :=
    { r_a0 := v56, r_a1 := v30, r_a2 := v38, r_a3 := v46, r_a5 := v54, r_s2 := rIn.r_s2 }
  (outR, v0, v4, v13, v22)

private theorem stf_seg8_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut7Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut7Canon z)
    (h_w88 : w 88 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))))
    :
    stf_seg8_out rIn w = (sigCut8Canon z, (montQ0 z).2, (montQ1 z).2, (montQ2 z).2, (montQ3 z).2) :=
      by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64
    (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2
    (f9 1))) := congrArg SigCut7Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi (((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64
    (montP5 z).2 (f9 4) + mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2
    (f9 1))) := congrArg SigCut7Regs.r_a1 hR
  have h_r_a2 : rIn.r_a2 = s64Lo ((montQ0 z).1) := congrArg SigCut7Regs.r_a2 hR
  have h_r_a3 : rIn.r_a3 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := congrArg SigCut7Regs.r_a3 hR
  have h_r_a4 : rIn.r_a4 = s64Hi ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_a4 hR
  have h_r_a5 : rIn.r_a5 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4)
    + mL64 (montP8 z).2 (f9 3))) := congrArg SigCut7Regs.r_a5 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_a6 hR
  have h_r_s1 : rIn.r_s1 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9
    4))) := congrArg SigCut7Regs.r_s1 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut7Regs.r_s2 hR
  have h_r_s3 : rIn.r_s3 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9
    4))) := congrArg SigCut7Regs.r_s3 hR
  have h_r_s6 : rIn.r_s6 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_s6 hR
  have h_r_s9 : rIn.r_s9 = s64Lo ((z (f17 16) + mL64 (montP8 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = s64Lo ((z (f17 15) + mL64 (montP7 z).2 (f9 8))) := congrArg
    SigCut7Regs.r_t2 hR
  have h_r_t5 : rIn.r_t5 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4)
    + mL64 (montP8 z).2 (f9 3))) := congrArg SigCut7Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4)
    + mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))) := congrArg SigCut7Regs.r_t6 hR
  let x0 := ((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1))
  let x1 := (montQ0 z).1
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) + mL64 (montP7 z).2
    (f9 3) + mL64 (montP8 z).2 (f9 2))
  let x3 := (z (f17 16) + mL64 (montP8 z).2 (f9 8))
  let x4 := (z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) + mL64 (montP8 z).2
    (f9 3))
  let x5 := (z (f17 15) + mL64 (montP7 z).2 (f9 8))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))
  let x7 := (z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x8 := (z (f17 13) + mL64 (montP5 z).2 (f9 8)); let x9 := (x1 + x2); let x10 := (montQ1 z).1
  let x11 := (x10 + x4); let x12 := (montQ2 z).1; let x13 := (x12 + x6); let x14 := (montQ3 z).1
  let x15 := (x14 + x8); let x16 := (montQ4 z).1; let x17 := (x16 + x7); let x18 := (montQ5 z).1
  let x19 := (x18 + x5); let x20 := (montQ6 z).1; let x21 := (x20 + x3)
  let v0 := rIn.r_a0 &&& rIn.r_s2; let v1 := (rIn.r_a1).ushiftRight 29; let v2 := v1 + rIn.r_a3
  let v3 := rIn.r_a2 + rIn.r_t6; let v4 := v3 &&& rIn.r_s2
  let v5 := if (v3).ult (rIn.r_t6) then 1#32 else 0#32; let v6 := (v3).ushiftRight 29
  let v7 := v5 + v2; let v8 := v7 <<< 3; let v9 := v8 ||| v6; let v10 := (v7).ushiftRight 29
  let v11 := v10 + rIn.r_a5; let v12 := v9 + rIn.r_t5; let v13 := v12 &&& rIn.r_s2
  let v14 := if (v12).ult (rIn.r_t5) then 1#32 else 0#32; let v15 := (v12).ushiftRight 29
  let v16 := v11 + v14; let v17 := v16 <<< 3; let v18 := v15 ||| v17
  let v19 := (v16).ushiftRight 29; let v20 := v19 + rIn.r_s1; let v21 := v18 + rIn.r_s3
  let v22 := v21 &&& rIn.r_s2; let v23 := if (v21).ult (rIn.r_s3) then 1#32 else 0#32
  let v24 := v20 + v23; let v25 := (v21).ushiftRight 29; let v26 := v24 <<< 3
  let v27 := v25 ||| v26; let v28 := (v24).ushiftRight 29; let v29 := v28 + rIn.r_t1
  let v30 := v27 + w 88; let v31 := if (v30).ult (w 88) then 1#32 else 0#32
  let v32 := (v30).ushiftRight 29; let v33 := v29 + v31; let v34 := v33 <<< 3
  let v35 := v34 ||| v32; let v36 := (v33).ushiftRight 29; let v37 := v36 + rIn.r_t0
  let v38 := v35 + rIn.r_s6; let v39 := if (v38).ult (rIn.r_s6) then 1#32 else 0#32
  let v40 := (v38).ushiftRight 29; let v41 := v37 + v39; let v42 := v41 <<< 3
  let v43 := v42 ||| v40; let v44 := (v41).ushiftRight 29; let v45 := v44 + rIn.r_a6
  let v46 := v43 + rIn.r_t2; let v47 := if (v46).ult (rIn.r_t2) then 1#32 else 0#32
  let v48 := (v46).ushiftRight 29; let v49 := v45 + v47; let v50 := v49 <<< 3
  let v51 := v50 ||| v48; let v52 := (v49).ushiftRight 29; let v53 := v52 + rIn.r_a4
  let v54 := v51 + rIn.r_s9; let v55 := if (v54).ult (rIn.r_s9) then 1#32 else 0#32
  let v56 := v53 + v55
  have h_v0 : v0 = (montQ0 z).2 := (congrArg2 (· &&& ·) (h_r_a0) h_r_s2).trans (montQ0_snd_eq
    z).symm
  have h_v1 : v1 = s64Hi x1 := ((congrArg (·.ushiftRight 29) h_r_a1).trans (u64_shr29_hi x0)).trans
    (congrArg s64Hi (montQ0_fst_eq z))
  have h_v2 := hi_add v2 rfl h_v1 h_r_a3; have h_v3 := lo_add v3 x9 rfl h_r_a2 h_r_t6 rfl
  have h_v4 : v4 = (montQ1 z).2 := (congrArg2 (· &&& ·) (h_v3.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9 4), mL64 (montP7 z).2 (f9 3), mL64
    (montP8 z).2 (f9 2), (montQ0 z).1, z (f17 10)]) (.p (.a 4) (.p (.p (.p (.p (.a 5) (.a 0)) (.a
    1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 4) (.a 5)) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl)))
    h_r_s2).trans (montQ1_snd_eq z).symm
  have h_v5 := sltu_hi v5 x9 x2 x1 rfl h_v3 h_r_t6 (bv64_add_sub_right x1 x2)
  have h_v6 : v6 = (s64Lo x9).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v3
  have h_v7 := hi_add_to v7 (s64Hi x9) rfl h_v5 h_v2 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x2, s64Hi
    x9]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v8 : v8 = s64Hi x9 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v7
  have h_v9 : v9 = s64Lo x10 := ((congrArg2 (· ||| ·) h_v8 h_v6).trans (u64_shr29_lo_hl x9)).trans
    (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9
    4), mL64 (montP7 z).2 (f9 3), mL64 (montP8 z).2 (f9 2), (montQ0 z).1, z (f17 10)]) (.p (.a 4)
    (.p (.p (.p (.p (.a 5) (.a 0)) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 4) (.a 5)) (.a
    0)) (.a 1)) (.a 2)) (.a 3)) rfl) (montQ1_fst_eq z)))
  have h_v10 : v10 = s64Hi x10 := ((congrArg (·.ushiftRight 29) h_v7).trans (u64_shr29_hi x9)).trans
    (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9
    4), mL64 (montP7 z).2 (f9 3), mL64 (montP8 z).2 (f9 2), (montQ0 z).1, z (f17 10)]) (.p (.a 4)
    (.p (.p (.p (.p (.a 5) (.a 0)) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.p (.p (.a 4) (.a 5)) (.a
    0)) (.a 1)) (.a 2)) (.a 3)) rfl) (montQ1_fst_eq z)))
  have h_v11 := hi_add v11 rfl h_v10 h_r_a5; have h_v12 := lo_add v12 x11 rfl h_v9 h_r_t5 rfl
  have h_v13 : v13 = (montQ2 z).2 := (congrArg2 (· &&& ·) (h_v12.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP3 z).2 (f9 8), mL64 (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), (montQ1
    z).1, z (f17 11)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p (.p (.p (.a 3)
    (.a 4)) (.a 0)) (.a 1)) (.a 2)) rfl))) h_r_s2).trans (montQ2_snd_eq z).symm
  have h_v14 := sltu_hi v14 x11 x4 x10 rfl h_v12 h_r_t5 (bv64_add_sub_right x10 x4)
  have h_v15 : v15 = (s64Lo x11).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v12
  have h_v16 := hi_add_to v16 (s64Hi x11) rfl h_v11 h_v14 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x11,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v17 : v17 = s64Hi x11 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v16
  have h_v18 : v18 = s64Lo x12 := ((congrArg2 (· ||| ·) h_v15 h_v17).trans (u64_shr29_lo_lh
    x11)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64
    (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), (montQ1 z).1, z (f17 11)]) (.p (.a 3) (.p (.p (.p
    (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p (.p (.p (.a 3) (.a 4)) (.a 0)) (.a 1)) (.a 2)) rfl)
    (montQ2_fst_eq z)))
  have h_v19 : v19 = s64Hi x12 := ((congrArg (·.ushiftRight 29) h_v16).trans (u64_shr29_hi
    x11)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), mL64
    (montP7 z).2 (f9 4), mL64 (montP8 z).2 (f9 3), (montQ1 z).1, z (f17 11)]) (.p (.a 3) (.p (.p (.p
    (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p (.p (.p (.a 3) (.a 4)) (.a 0)) (.a 1)) (.a 2)) rfl)
    (montQ2_fst_eq z)))
  have h_v20 := hi_add v20 rfl h_v19 h_r_s1; have h_v21 := lo_add v21 x13 rfl h_v18 h_r_s3 rfl
  have h_v22 : v22 = (montQ3 z).2 := (congrArg2 (· &&& ·) (h_v21.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP4 z).2 (f9 8), mL64 (montP8 z).2 (f9 4), (montQ2 z).1, z (f17 12)]) (.p (.a
    2) (.p (.p (.a 3) (.a 0)) (.a 1))) (.p (.p (.p (.a 2) (.a 3)) (.a 0)) (.a 1)) rfl)))
    h_r_s2).trans (montQ3_snd_eq z).symm
  have h_v23 := sltu_hi v23 x13 x6 x12 rfl h_v21 h_r_s3 (bv64_add_sub_right x12 x6)
  have h_v24 := hi_add_to v24 (s64Hi x13) rfl h_v20 h_v23 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x13,
    s64Hi x6]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v25 : v25 = (s64Lo x13).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v21
  have h_v26 : v26 = s64Hi x13 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v24
  have h_v27 : v27 = s64Lo x14 := ((congrArg2 (· ||| ·) h_v25 h_v26).trans (u64_shr29_lo_lh
    x13)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64
    (montP8 z).2 (f9 4), (montQ2 z).1, z (f17 12)]) (.p (.a 2) (.p (.p (.a 3) (.a 0)) (.a 1))) (.p
    (.p (.p (.a 2) (.a 3)) (.a 0)) (.a 1)) rfl) (montQ3_fst_eq z)))
  have h_v28 : v28 = s64Hi x14 := ((congrArg (·.ushiftRight 29) h_v24).trans (u64_shr29_hi
    x13)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), mL64
    (montP8 z).2 (f9 4), (montQ2 z).1, z (f17 12)]) (.p (.a 2) (.p (.p (.a 3) (.a 0)) (.a 1))) (.p
    (.p (.p (.a 2) (.a 3)) (.a 0)) (.a 1)) rfl) (montQ3_fst_eq z)))
  have h_v29 := hi_add v29 rfl h_v28 h_r_t1; have h_v30 := lo_add v30 x15 rfl h_v27 h_w88 rfl
  have h_v31 := sltu_hi v31 x15 x8 x14 rfl h_v30 h_w88 (bv64_add_sub_right x14 x8)
  have h_v32 : v32 = (s64Lo x15).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v30
  have h_v33 := hi_add_to v33 (s64Hi x15) rfl h_v29 h_v31 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v34 : v34 = s64Hi x15 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v33
  have h_v35 : v35 = s64Lo x16 := ((congrArg2 (· ||| ·) h_v34 h_v32).trans (u64_shr29_lo_hl
    x15)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), (montQ3
    z).1, z (f17 13)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ4_fst_eq z)))
  have h_v36 : v36 = s64Hi x16 := ((congrArg (·.ushiftRight 29) h_v33).trans (u64_shr29_hi
    x15)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), (montQ3
    z).1, z (f17 13)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ4_fst_eq z)))
  have h_v37 := hi_add v37 rfl h_v36 h_r_t0; have h_v38 := lo_add v38 x17 rfl h_v35 h_r_s6 rfl
  have h_v39 := sltu_hi v39 x17 x7 x16 rfl h_v38 h_r_s6 (bv64_add_sub_right x16 x7)
  have h_v40 : v40 = (s64Lo x17).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v38
  have h_v41 := hi_add_to v41 (s64Hi x17) rfl h_v37 h_v39 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x17,
    s64Hi x7]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v42 : v42 = s64Hi x17 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v41
  have h_v43 : v43 = s64Lo x18 := ((congrArg2 (· ||| ·) h_v42 h_v40).trans (u64_shr29_lo_hl
    x17)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP6 z).2 (f9 8), (montQ4
    z).1, z (f17 14)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ5_fst_eq z)))
  have h_v44 : v44 = s64Hi x18 := ((congrArg (·.ushiftRight 29) h_v41).trans (u64_shr29_hi
    x17)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP6 z).2 (f9 8), (montQ4
    z).1, z (f17 14)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ5_fst_eq z)))
  have h_v45 := hi_add v45 rfl h_v44 h_r_a6; have h_v46 := lo_add v46 x19 rfl h_v43 h_r_t2 rfl
  have h_v47 := sltu_hi v47 x19 x5 x18 rfl h_v46 h_r_t2 (bv64_add_sub_right x18 x5)
  have h_v48 : v48 = (s64Lo x19).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v46
  have h_v49 := hi_add_to v49 (s64Hi x19) rfl h_v45 h_v47 (bv_expr_eq (bvEnv [s64Hi x18, s64Hi x19,
    s64Hi x5]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v50 : v50 = s64Hi x19 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v49
  have h_v51 : v51 = s64Lo x20 := ((congrArg2 (· ||| ·) h_v50 h_v48).trans (u64_shr29_lo_hl
    x19)).trans (congrArg s64Lo (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP7 z).2 (f9 8), (montQ5
    z).1, z (f17 15)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ6_fst_eq z)))
  have h_v52 : v52 = s64Hi x20 := ((congrArg (·.ushiftRight 29) h_v49).trans (u64_shr29_hi
    x19)).trans (congrArg s64Hi (shr29_eq_of (bv_expr_eq (bvEnv [mL64 (montP7 z).2 (f9 8), (montQ5
    z).1, z (f17 15)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl)
    (montQ6_fst_eq z)))
  have h_v53 := hi_add v53 rfl h_v52 h_r_a4; have h_v54 := lo_add v54 x21 rfl h_v51 h_r_s9 rfl
  have h_v55 := sltu_hi v55 x21 x3 x20 rfl h_v54 h_r_s9 (bv64_add_sub_right x20 x3)
  have h_v56 := hi_add_to v56 (s64Hi x21) rfl h_v53 h_v55 (bv_expr_eq (bvEnv [s64Hi x20, s64Hi x21,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  let outR : SigCut8Regs :=
    { r_a0 := v56, r_a1 := v30, r_a2 := v38, r_a3 := v46, r_a5 := v54, r_s2 := rIn.r_s2 }
  have h_or0 : v56 = s64Hi (((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_v56.trans
    (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP8 z).2 (f9 8), (montQ6 z).1, z (f17 16)]) (.p (.a
    1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl))
  have h_or1 : v30 = s64Lo (((montQ3 z).1 + z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_v30.trans
    (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), (montQ3 z).1, z (f17 13)]) (.p (.a
    1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl))
  have h_or2 : v38 = s64Lo (((montQ4 z).1 + z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_v38.trans
    (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP6 z).2 (f9 8), (montQ4 z).1, z (f17 14)]) (.p (.a
    1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl))
  have h_or3 : v46 = s64Lo (((montQ5 z).1 + z (f17 15) + mL64 (montP7 z).2 (f9 8))) := h_v46.trans
    (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP7 z).2 (f9 8), (montQ5 z).1, z (f17 15)]) (.p (.a
    1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl))
  have h_or4 : v54 = s64Lo (((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))) := h_v54.trans
    (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP8 z).2 (f9 8), (montQ6 z).1, z (f17 16)]) (.p (.a
    1) (.p (.a 2) (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0)) rfl))
  have h_or5 : rIn.r_s2 = SCALAR_M29 := h_r_s2
  have h_sw0 : v0 = (montQ0 z).2 := h_v0
  have h_sw1 : v4 = (montQ1 z).2 := h_v4
  have h_sw2 : v13 = (montQ2 z).2 := h_v13
  have h_sw3 : v22 = (montQ3 z).2 := h_v22
  change (outR, v0, v4, v13, v22) = _
  dsimp only [outR, sigCut8Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_sw0, h_sw1, h_sw2, h_sw3]

private theorem sigTryFrom_seg8 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x60012b3a#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
        r_a4 := st0.mach.data.regs.get .a4, r_a5 := st0.mach.data.regs.get .a5,
        r_a6 := st0.mach.data.regs.get .a6, r_s1 := st0.mach.data.regs.get .s1,
        r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
        r_s6 := st0.mach.data.regs.get .s6, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut7Regs } = sigCut7Canon z)
    (h_w88 : w 88 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))))
    :
    let wOut : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd w 90 ((montQ0 z).2)) 91 ((montQ1 z).2)) 92
      ((montQ2 z).2)) 93 ((montQ3 z).2))
    ∃ st1 : MmioState 32,
      Boot0Steps env 62 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x60012be8#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a2 := st1.mach.data.regs.get .a2, r_a3 := st1.mach.data.regs.get .a3,
        r_a5 := st1.mach.data.regs.get .a5,
        r_s2 := st1.mach.data.regs.get .s2 : SigCut8Regs } = sigCut8Canon z := by
  intro wOut
  let rIn : SigCut7Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
      r_a4 := st0.mach.data.regs.get .a4, r_a5 := st0.mach.data.regs.get .a5,
      r_a6 := st0.mach.data.regs.get .a6, r_s1 := st0.mach.data.regs.get .s1,
      r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
      r_s6 := st0.mach.data.regs.get .s6, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t5 := st0.mach.data.regs.get .t5,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a2, .val rIn.r_a2), (.a3, .val rIn.r_a3), (.a4, .val rIn.r_a4), (.a5, .val
    rIn.r_a5), (.a6, .val rIn.r_a6), (.s1, .val rIn.r_s1), (.s2, .val rIn.r_s2), (.s3, .val
    rIn.r_s3), (.s6, .val rIn.r_s6), (.s9, .val rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg8_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut8Regs × CryptoMemV2
    :=
    let rO : SigCut8Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a2 := (s.regs.get .a2).eval,
        r_a3 := (s.regs.get .a3).eval, r_a5 := (s.regs.get .a5).eval,
        r_s2 := (s.regs.get .s2).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut8Regs × CryptoMemV2 :=
    (0x60012be8#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o.1, ⟨.word mulSp 99 (wUpd (wUpd (wUpd
      (wUpd w 90 (o.2.1)) 91 (o.2.2.1)) 92 (o.2.2.2.1)) 93 (o.2.2.2.2)), .empty, .empty, .empty,
      .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_8 chk_stf_p2b_8 ⟨0x60012b3a#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg8_out_eq z rIn w hRegs h_w88
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd (wUpd (wUpd (wUpd w 90 (o.2.1)) 91 (o.2.2.1)) 92 (o.2.2.2.1)) 93 (o.2.2.2.2))
      = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut8Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a2).1, (hAg1 .a3).1, (hAg1 .a5).1, (hAg1 .s2).1]

private noncomputable def stf_seg9_out (rIn : SigCut8Regs) (_w : Nat → BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v0 := rIn.r_a1 &&& rIn.r_s2; let v1 := rIn.r_a2 &&& rIn.r_s2; let v2 := rIn.r_a3 &&& rIn.r_s2
  let v3 := rIn.r_a5 &&& rIn.r_s2; let v4 := (rIn.r_a5).ushiftRight 29; let v5 := rIn.r_a0 <<< 3
  let v6 := v5 ||| v4
  (v0, v1, v2, v3, v6)

private theorem stf_seg9_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut8Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut8Canon z)
    :
    stf_seg9_out rIn w = ((montQ4 z).2, (montQ5 z).2, (montQ6 z).2, (montQ7 z).2, s64Lo ((montQ7
      z).1)) := by
  have h_r_a0 : rIn.r_a0 = s64Hi (((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))) :=
    congrArg SigCut8Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Lo (((montQ3 z).1 + z (f17 13) + mL64 (montP5 z).2 (f9 8))) :=
    congrArg SigCut8Regs.r_a1 hR
  have h_r_a2 : rIn.r_a2 = s64Lo (((montQ4 z).1 + z (f17 14) + mL64 (montP6 z).2 (f9 8))) :=
    congrArg SigCut8Regs.r_a2 hR
  have h_r_a3 : rIn.r_a3 = s64Lo (((montQ5 z).1 + z (f17 15) + mL64 (montP7 z).2 (f9 8))) :=
    congrArg SigCut8Regs.r_a3 hR
  have h_r_a5 : rIn.r_a5 = s64Lo (((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))) :=
    congrArg SigCut8Regs.r_a5 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut8Regs.r_s2 hR
  let x0 := ((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))
  let x1 := ((montQ3 z).1 + z (f17 13) + mL64 (montP5 z).2 (f9 8))
  let x2 := ((montQ4 z).1 + z (f17 14) + mL64 (montP6 z).2 (f9 8))
  let x3 := ((montQ5 z).1 + z (f17 15) + mL64 (montP7 z).2 (f9 8)); let x4 := (montQ7 z).1
  let v0 := rIn.r_a1 &&& rIn.r_s2; let v1 := rIn.r_a2 &&& rIn.r_s2; let v2 := rIn.r_a3 &&& rIn.r_s2
  let v3 := rIn.r_a5 &&& rIn.r_s2; let v4 := (rIn.r_a5).ushiftRight 29; let v5 := rIn.r_a0 <<< 3
  let v6 := v5 ||| v4
  have h_v0 : v0 = (montQ4 z).2 := (congrArg2 (· &&& ·) (h_r_a1) h_r_s2).trans (montQ4_snd_eq
    z).symm
  have h_v1 : v1 = (montQ5 z).2 := (congrArg2 (· &&& ·) (h_r_a2) h_r_s2).trans (montQ5_snd_eq
    z).symm
  have h_v2 : v2 = (montQ6 z).2 := (congrArg2 (· &&& ·) (h_r_a3) h_r_s2).trans (montQ6_snd_eq
    z).symm
  have h_v3 : v3 = (montQ7 z).2 := (congrArg2 (· &&& ·) (h_r_a5) h_r_s2).trans (montQ7_snd_eq
    z).symm
  have h_v4 : v4 = (s64Lo x0).ushiftRight 29 := congrArg (·.ushiftRight 29) h_r_a5
  have h_v5 : v5 = s64Hi x0 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_r_a0
  have h_v6 : v6 = s64Lo x4 := ((congrArg2 (· ||| ·) h_v5 h_v4).trans (u64_shr29_lo_hl x0)).trans
    (congrArg s64Lo (montQ7_fst_eq z))
  have h_sw0 : v0 = (montQ4 z).2 := h_v0
  have h_sw1 : v1 = (montQ5 z).2 := h_v1
  have h_sw2 : v2 = (montQ6 z).2 := h_v2
  have h_sw3 : v3 = (montQ7 z).2 := h_v3
  have h_sw4 : v6 = s64Lo ((montQ7 z).1) := h_v6
  change (v0, v1, v2, v3, v6) = _
  rw [h_sw0, h_sw1, h_sw2, h_sw3, h_sw4]

private theorem sigTryFrom_seg9 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x60012be8#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
        r_a5 := st0.mach.data.regs.get .a5,
        r_s2 := st0.mach.data.regs.get .s2 : SigCut8Regs } = sigCut8Canon z)
    :
    let wOut : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd (wUpd w 94 ((montQ4 z).2)) 95 ((montQ5
      z).2)) 96 ((montQ6 z).2)) 97 ((montQ7 z).2)) 98 (s64Lo ((montQ7 z).1)))
    ∃ st1 : MmioState 32,
      Boot0Steps env 17 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000df36#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      st1.mach.data.regs.get .a0 = mulSp + 488#32 ∧ st1.mach.data.regs.get .a1 = mulSp + 360#32 ∧
      st1.mach.data.regs.get .s0 = mulSp + 360#32 ∧ st1.mach.data.regs.get .ra = 0x6001_2c20#32 :=
        by
  intro wOut
  let rIn : SigCut8Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a2 := st0.mach.data.regs.get .a2, r_a3 := st0.mach.data.regs.get .a3,
      r_a5 := st0.mach.data.regs.get .a5, r_s2 := st0.mach.data.regs.get .s2 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a2, .val rIn.r_a2), (.a3, .val rIn.r_a3), (.a5, .val rIn.r_a5), (.s2, .val
    rIn.r_s2)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg9_out rIn w
  let getOut (s : CryptoSymStateV2) :
      BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
        CryptoMemV2 :=
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, (s.regs.get .a0).eval,
     (s.regs.get .a1).eval, (s.regs.get .s0).eval, (s.regs.get .ra).eval, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    CryptoMemV2 :=
    (0x6000df36#32, mulSp + 0#32, st0.mach.data.regs.get .s7, mulSp + 488#32, mulSp + 360#32, mulSp
      + 360#32, 0x6001_2c20#32, ⟨.word mulSp 99 (wUpd (wUpd (wUpd (wUpd (wUpd w 94 (o.1)) 95
      (o.2.1)) 96 (o.2.2.1)) 97 (o.2.2.2.1)) 98 (o.2.2.2.2)), .empty, .empty, .empty, .empty,
      .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_9 chk_stf_p2b_9 ⟨0x60012be8#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg9_out_eq z rIn w hRegs
  have hMemEq : cs1.mem = exp.2.2.2.2.2.2.2 := congrArg (fun x => x.2.2.2.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd (wUpd (wUpd (wUpd (wUpd w 94 (o.1)) 95 (o.2.1)) 96 (o.2.2.1)) 97 (o.2.2.2.1))
      98 (o.2.2.2.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  exact ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1,
    (hAg1 .a0).1.trans (congrArg (fun x => x.2.2.2.1) hCk1),
    (hAg1 .a1).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1),
    (hAg1 .s0).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk1),
    (hAg1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk1)⟩

/-- **Full `1,260`-Step Inline `montgomery_mul(s, R)` Theorem (`sigTryFrom_mont_red_correct`,
`0x6001_1cf6..0x6000_df36`, `<= std3`):**
Unpacks `w[90..97]` into `s := unpackWords8ToScalar29 (fun i => w (90 + i.val))`, computes
`dalekScalarMontReduceSpec (dalekScalarMulInternal s scalarR)` into `w1314[90..98]`, preserves
`w 0, 1, 77, 78` and `.s7`, and dispatches directly into `Scalar29::sub_l` (`0x6000_df36`) with
`a0 = mulSp + 488#32`, `a1 = mulSp + 360#32`, `s0 = mulSp + 360#32`, `ra = 0x6001_2c20#32`! -/
theorem sigTryFrom_mont_red_correct (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32)
    (hPc : st0.mach.pc = pc64 0x6001_1cf6#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame) :
    let s : Fin 9 → BitVec 32 := unpackWords8ToScalar29 (fun i => w (90 + i.val))
    ∃ (st1314 : MmioState 32) (w1314 : Nat → BitVec 32),
      Boot0Steps env 1260 st0 st1314 ∧ st1314.mmioLog = st0.mmioLog ∧
      st1314.mach.pc = pc64 0x6000_df36#32 ∧ st1314.mach.data.regs.get .sp = mulSp ∧
      st1314.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      st1314.mach.data.regs.get .a0 = mulSp + 488#32 ∧
      st1314.mach.data.regs.get .a1 = mulSp + 360#32 ∧
      st1314.mach.data.regs.get .s0 = mulSp + 360#32 ∧
      st1314.mach.data.regs.get .ra = 0x6001_2c20#32 ∧
      (CryptoRegionV2.word mulSp 99 w1314).Valid ∧
      (st1314.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w1314).asSep ⋆ frame) ∧
      (∀ i : Fin 9, w1314 (90 + i.val) =
        dalekScalarMontReduceSpec (dalekScalarMulInternal s scalarR) i) ∧
      (∀ i < 9, (w1314 (90 + i)).toNat < 2 ^ 29) ∧
      w1314 0 = w 0 ∧ w1314 1 = w 1 ∧ w1314 77 = w 77 ∧ w1314 78 = w 78 := by
  intro s
  obtain ⟨st319, hB1, hL1, hS7_1, hM319⟩ :=
    sigTryFrom_phase1_correct env st0 frame mulSp w hPc hSp hWV hMem
  obtain ⟨st873, w873, hB2a, hL2a, hPc873, hSp873, hS7_2a, hWV873, hMem873,
          hRegs873, hSpA873, hSpB873, hSav873⟩ :=
    sigTryFrom_seg0_correct env st319 frame mulSp w hM319
  let z := scalarKaratsubaRecombine (scalarKaratsubaProd65 s scalarR)
  obtain ⟨st1133, hB2b, hL2b, hPc1133, hSp1133, hS7_2b, hMem1133, hReg1133⟩ :=
    sigTryFrom_phase2b_correct env st873 frame mulSp w873 z
      hPc873 hSp873 hWV873 hMem873 hRegs873 hSpA873 hSpB873
  let wS5 : Nat → BitVec 32 := sigW1133 z w873
  obtain ⟨stS6, hBS6, hLS6, hPcS6, hSpS6, hS7S6, hMemS6, hRegS6⟩ :=
    sigTryFrom_seg6 env st1133 frame mulSp wS5 z hPc1133 hSp1133 hWV873 hMem1133 hReg1133 rfl
      (congrArg Sig873SpB.w_83 hSpB873) (congrArg Sig873SpB.w_86 hSpB873)
  let wS6 := wS5
  obtain ⟨stS7, hBS7, hLS7, hPcS7, hSpS7, hS7S7, hMemS7, hRegS7⟩ :=
    sigTryFrom_seg7 env stS6 frame mulSp wS6 z hPcS6 hSpS6 hWV873 hMemS6 hRegS6 rfl (congrArg
      Sig873SpB.w_87 hSpB873) (congrArg Sig873SpB.w_89 hSpB873)
  let wS7 := wS6
  obtain ⟨stS8, hBS8, hLS8, hPcS8, hSpS8, hS7S8, hMemS8, hRegS8⟩ :=
    sigTryFrom_seg8 env stS7 frame mulSp wS7 z hPcS7 hSpS7 hWV873 hMemS7 hRegS7 rfl
  let wS8 : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd wS7 90 ((montQ0 z).2)) 91 ((montQ1 z).2)) 92
    ((montQ2 z).2)) 93 ((montQ3 z).2))
  obtain ⟨st1314, hBS9, hLS9, hPc1314, hSp1314, hS7S9, hMem1314, hA0_1314, hA1_1314, hS0_1314,
    hRa1314⟩ :=
    sigTryFrom_seg9 env stS8 frame mulSp wS8 z hPcS8 hSpS8 hWV873 hMemS8 hRegS8
  let w1314 : Nat → BitVec 32 := (wUpd (wUpd (wUpd (wUpd (wUpd wS8 94 ((montQ4 z).2)) 95 ((montQ5
    z).2)) 96 ((montQ6 z).2)) 97 ((montQ7 z).2)) 98 (s64Lo ((montQ7 z).1)))
  have hS : ∀ i : Fin 9, (s i).toNat < 2 ^ 29 := unpackWords8ToScalar29_lt_29 _
  have hZEq : z = dalekScalarMulInternal s scalarR :=
    funext (scalarKaratsubaRecombine_eq_schoolbook s scalarR hS scalarR_lt_29)
  have hW90 : ∀ i : Fin 9, w1314 (90 + i.val) = dalekScalarMontReduceSpec z i := by
    intro ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    | _ + 9, h => exact absurd h (by omega)
  have hRedLt : ∀ i < 9, (w1314 (90 + i)).toNat < 2 ^ 29 := by
    intro i hi
    rw [hW90 ⟨i, hi⟩, hZEq]
    obtain ⟨hZ, hZV⟩ := scalar_mulInternal_bounds_finish s scalarR hS scalarR_lt_29
    have hS261 : scalar29Val s < 2 ^ 261 := by
      have h256 : scalar29Val s < 2 ^ 256 := by
        have hv := unpackWords8ToScalar29_val (fun j => w (90 + j.val))
        change scalar29Val (unpackWords8ToScalar29 (fun j => w (90 + j.val))) < 2 ^ 256
        rw [hv]
        have b : ∀ k : Fin 8, (w (90 + k.val)).toNat < 2 ^ 32 := fun k => (w _).isLt
        have s1 : ∀ {a v p : Nat}, a < 2 ^ p → v < 2 ^ 32 → a + v * 2 ^ p < 2 ^ (p + 32) := by
          intro a v p ha hv'
          have h1 := Nat.mul_le_mul_right (2 ^ p) (show v + 1 ≤ 2 ^ 32 from hv')
          rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm 32 p] at h1; omega
        exact s1 (s1 (s1 (s1 (s1 (s1 (s1 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩))
          (b ⟨2, by decide⟩)) (b ⟨3, by decide⟩)) (b ⟨4, by decide⟩))
          (b ⟨5, by decide⟩)) (b ⟨6, by decide⟩)) (b ⟨7, by decide⟩)
      exact Nat.lt_trans h256 (by decide)
    have hRLt : scalar29Val scalarR < edL := by rw [scalarR_val]; exact Nat.mod_lt _ (by decide)
    have hProd : scalar29Val s * scalar29Val scalarR < edL * 2 ^ 261 := by
      rw [Nat.mul_comm edL (2 ^ 261)]; exact Nat.mul_lt_mul_of_lt_of_lt hS261 hRLt
    exact (dalekScalarMontReduceSpec_sound (dalekScalarMulInternal s scalarR) hZ
      (hZV.symm ▸ hProd)).1 ⟨i, hi⟩
  exact ⟨st1314, w1314,
    ((((((hB1.trans hB2a).trans hB2b).trans hBS6).trans hBS7).trans hBS8).trans hBS9),
    by rw [hLS9, hLS8, hLS7, hLS6, hL2b, hL2a, hL1],
    hPc1314, hSp1314, by rw [hS7S9, hS7S8, hS7S7, hS7S6, hS7_2b, hS7_2a, hS7_1],
    hA0_1314, hA1_1314, hS0_1314, hRa1314, hWV873, hMem1314,
    fun i => (hW90 i).trans (by rw [hZEq]), hRedLt,
    congrArg SigSaved4.w_0 hSav873, congrArg SigSaved4.w_1 hSav873,
    congrArg SigSaved4.w_77 hSav873, congrArg SigSaved4.w_78 hSav873⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sigTryFrom_mont_red_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sigTryFrom_mont_red_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
