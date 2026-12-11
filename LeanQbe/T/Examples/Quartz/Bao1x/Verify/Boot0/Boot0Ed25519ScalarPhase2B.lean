/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarPhase2A

/-!
# Phase-2B Tier 2C (Part 4): `Scalar29::montgomery_mul` Stage 2B (`0x6000_ea12..0x6000edbe`,
`296` insns = Montgomery Steps `n_1..n_5`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarPhase2B`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, 100% self-contained: executes `seg 1..5` (`0x6000_ea12..0x6000edbe`, `296`
branchless RV32IMAC insns) on the flat `120`-word stack `w717`, proving exact agreement with
`cut5Canon z` and `scalarW1013 z w717`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Flat-Stack Update Helper, Montgomery Helpers (`n_1..n_5`), & Sub-Traces (`1..5`) -/

/-- Single-slot functional update on a flat `Nat → BitVec 32` stack array. -/
@[expose] def wUpd (w : Nat → BitVec 32) (idx : Nat) (v : BitVec 32) : Nat → BitVec 32 :=
  fun j => if j == idx then v else w j

theorem bv64_add_sub_left (a b : BitVec 64) : (a + b) - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem bv64_add_sub_right (a b : BitVec 64) : (a + b) - b = a :=
  BitVec.add_sub_cancel a b

theorem shr29_eq_of {s t r : BitVec 64} (h : s = t) (ht : t.ushiftRight 29 = r) :
    s.ushiftRight 29 = r := h ▸ ht

private theorem montP1_snd_eq (z : Fin 17 → BitVec 64) : (montP1 z).2 = (s64Lo ((montP0 z).1 + z
    (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP1_fst_eq (z : Fin 17 → BitVec 64) : (((montP0 z).1 + z (f17 1) + mL64 (montP0
    z).2 (f9 1)) + mL64 (montP1 z).2 (f9 0)).ushiftRight 29 = (montP1 z).1 := rfl
private theorem u64_mul_L8_lo_p1 (z : Fin 17 → BitVec 64) : (s64Lo ((montP0 z).1 + z (f17 1) + mL64
    (montP0 z).2 (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP1 z).2 (f9 8)) :=
    u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m1 (z : Fin 17 → BitVec 64) : (montP1 z).2 <<< 20 = s64Lo (mL64
    (montP1 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p1 (z : Fin 17 → BitVec 64) : (montP1 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP1 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montP2_snd_eq (z : Fin 17 → BitVec 64) : (montP2 z).2 = (s64Lo ((montP1 z).1 + z
    (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29
    := rfl
private theorem montP2_fst_eq (z : Fin 17 → BitVec 64) : (((montP1 z).1 + z (f17 2) + mL64 (montP0
    z).2 (f9 2) + mL64 (montP1 z).2 (f9 1)) + mL64 (montP2 z).2 (f9 0)).ushiftRight 29 = (montP2
    z).1 := rfl
private theorem u64_mul_L8_lo_p2 (z : Fin 17 → BitVec 64) : (s64Lo ((montP1 z).1 + z (f17 2) + mL64
    (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP2
    z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m2 (z : Fin 17 → BitVec 64) : (montP2 z).2 <<< 20 = s64Lo (mL64
    (montP2 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p2 (z : Fin 17 → BitVec 64) : (montP2 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP2 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montP3_snd_eq (z : Fin 17 → BitVec 64) : (montP3 z).2 = (s64Lo ((montP2 z).1 + z
    (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1)) *
    SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP3_fst_eq (z : Fin 17 → BitVec 64) : (((montP2 z).1 + z (f17 3) + mL64 (montP0
    z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1)) + mL64 (montP3 z).2 (f9
    0)).ushiftRight 29 = (montP3 z).1 := rfl
private theorem u64_mul_L8_lo_p3 (z : Fin 17 → BitVec 64) : (s64Lo ((montP2 z).1 + z (f17 3) + mL64
    (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1)) * SCALAR_LFACTOR) <<<
    20 = s64Lo (mL64 (montP3 z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m3 (z : Fin 17 → BitVec 64) : (montP3 z).2 <<< 20 = s64Lo (mL64
    (montP3 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p3 (z : Fin 17 → BitVec 64) : (montP3 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP3 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montP4_snd_eq (z : Fin 17 → BitVec 64) : (montP4 z).2 = (s64Lo ((montP3 z).1 + z
    (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64
    (montP3 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP4_fst_eq (z : Fin 17 → BitVec 64) : (((montP3 z).1 + z (f17 4) + mL64 (montP0
    z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1)) +
    mL64 (montP4 z).2 (f9 0)).ushiftRight 29 = (montP4 z).1 := rfl
private theorem u64_mul_L8_lo_p4 (z : Fin 17 → BitVec 64) : (s64Lo ((montP3 z).1 + z (f17 4) + mL64
    (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2
    (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP4 z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m4 (z : Fin 17 → BitVec 64) : (montP4 z).2 <<< 20 = s64Lo (mL64
    (montP4 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p4 (z : Fin 17 → BitVec 64) : (montP4 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP4 z).2 (f9 8)) := u64_mul_L8_hi_masked _
private theorem montP5_snd_eq (z : Fin 17 → BitVec 64) : (montP5 z).2 = (s64Lo ((montP4 z).1 + z
    (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64
    (montP4 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl
private theorem montP5_fst_eq (z : Fin 17 → BitVec 64) : (((montP4 z).1 + z (f17 5) + mL64 (montP1
    z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1)) +
    mL64 (montP5 z).2 (f9 0)).ushiftRight 29 = (montP5 z).1 := rfl
private theorem u64_mul_L8_lo_p5 (z : Fin 17 → BitVec 64) : (s64Lo ((montP4 z).1 + z (f17 5) + mL64
    (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2
    (f9 1)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP5 z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_lo_m5 (z : Fin 17 → BitVec 64) : (montP5 z).2 <<< 20 = s64Lo (mL64
    (montP5 z).2 (f9 8)) := u64_mul_L8_lo_masked _
private theorem u64_mul_L8_hi_p5 (z : Fin 17 → BitVec 64) : (montP5 z).2.ushiftRight 12 = s64Hi
    (mL64 (montP5 z).2 (f9 8)) := u64_mul_L8_hi_masked _

private noncomputable def tr_sp2b_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ea12#32, 4, .MUL .a2 .t5 .t6), (0x6000ea16#32, 2, .LW .t4 ⟨.sp, (.int64 184)⟩),
  (0x6000ea18#32, 4, .AND .a5 .a2 .t4), (0x6000ea1c#32, 2, .LW .s5 ⟨.sp, (.int64 220)⟩),
  (0x6000ea1e#32, 4, .MULHU .s0 .a5 .s5), (0x6000ea22#32, 2, .ADD .s0 .s0 .s4),
  (0x6000ea24#32, 2, .LW .s3 ⟨.sp, (.int64 180)⟩), (0x6000ea26#32, 4, .MULHU .a3 .a5 .s3),
  (0x6000ea2a#32, 2, .LW .a0 ⟨.sp, (.int64 240)⟩), (0x6000ea2c#32, 2, .ADD .a3 .a3 .a0),
  (0x6000ea2e#32, 2, .LW .t2 ⟨.sp, (.int64 216)⟩), (0x6000ea30#32, 4, .MULHU .s1 .a5 .t2),
  (0x6000ea34#32, 2, .ADD .s1 .s1 .s6), (0x6000ea36#32, 4, .MULHU .a0 .a5 .s11),
  (0x6000ea3a#32, 4, .ADD .s4 .s2 .a0), (0x6000ea3e#32, 4, .ADDI .a7 .x0 (.int64 333)),
  (0x6000ea42#32, 4, .MULHU .a4 .a5 .a7), (0x6000ea46#32, 2, .ADD .s10 .s10 .a4),
  (0x6000ea48#32, 4, .LW .a0 ⟨.sp, (.int64 364)⟩), (0x6000ea4c#32, 4, .SLTU .a4 .a1 .a0),
  (0x6000ea50#32, 4, .SUB .a0 .a6 .a4), (0x6000ea54#32, 4, .SW .a0 ⟨.sp, (.int64 316)⟩),
  (0x6000ea58#32, 4, .SRLI .a1 .a5 12), (0x6000ea5c#32, 2, .ADD .a1 .a1 .t3),
  (0x6000ea5e#32, 2, .SLLI .a2 .a2 20), (0x6000ea60#32, 2, .LW .a0 ⟨.sp, (.int64 228)⟩),
  (0x6000ea62#32, 4, .ADD .s6 .a0 .a2), (0x6000ea66#32, 4, .SLTU .a4 .s6 .a0),
  (0x6000ea6a#32, 2, .ADD .a4 .a4 .a1), (0x6000ea6c#32, 4, .MUL .a1 .a5 .s5),
  (0x6000ea70#32, 2, .ADD .t5 .t5 .a1), (0x6000ea72#32, 4, .SLTU .a1 .t5 .a1),
  (0x6000ea76#32, 4, .ADD .a6 .s0 .a1), (0x6000ea7a#32, 4, .MUL .s0 .a5 .s3),
  (0x6000ea7e#32, 2, .LW .a0 ⟨.sp, (.int64 252)⟩), (0x6000ea80#32, 2, .ADD .s0 .s0 .a0),
  (0x6000ea82#32, 4, .SLTU .a0 .s0 .a0), (0x6000ea86#32, 4, .ADD .t3 .a3 .a0),
  (0x6000ea8a#32, 4, .MUL .a3 .a5 .t2), (0x6000ea8e#32, 2, .LW .a0 ⟨.sp, (.int64 244)⟩),
  (0x6000ea90#32, 2, .ADD .a3 .a3 .a0), (0x6000ea92#32, 4, .SLTU .a0 .a3 .a0),
  (0x6000ea96#32, 4, .ADD .s2 .s1 .a0), (0x6000ea9a#32, 4, .MUL .s1 .a5 .s11),
  (0x6000ea9e#32, 2, .ADD .s1 .s1 .s7), (0x6000eaa0#32, 4, .SLTU .a0 .s1 .s7),
  (0x6000eaa4#32, 2, .ADD .s4 .s4 .a0), (0x6000eaa6#32, 4, .MUL .a0 .a5 .a7),
  (0x6000eaaa#32, 4, .ADDI .s7 .x0 (.int64 333)), (0x6000eaae#32, 4, .ADD .a7 .t0 .a0),
  (0x6000eab2#32, 4, .SLTU .a5 .a7 .t0), (0x6000eab6#32, 2, .ADD .s10 .s10 .a5),
  (0x6000eab8#32, 4, .LW .a1 ⟨.sp, (.int64 332)⟩), (0x6000eabc#32, 2, .ADD .a4 .a4 .a1),
  (0x6000eabe#32, 4, .LW .a2 ⟨.sp, (.int64 328)⟩), (0x6000eac2#32, 2, .ADD .a2 .a2 .s6),
  (0x6000eac4#32, 4, .SLTU .a5 .a2 .s6), (0x6000eac8#32, 4, .LW .a1 ⟨.sp, (.int64 340)⟩),
  (0x6000eacc#32, 2, .ADD .a5 .a5 .a1), (0x6000eace#32, 4, .ADD .t0 .a4 .a5),
  (0x6000ead2#32, 4, .LW .a5 ⟨.sp, (.int64 344)⟩), (0x6000ead6#32, 2, .ADD .a5 .a5 .a2),
  (0x6000ead8#32, 4, .SLTU .a2 .a5 .a2), (0x6000eadc#32, 4, .LW .a1 ⟨.sp, (.int64 336)⟩),
  (0x6000eae0#32, 2, .ADD .a2 .a2 .a1), (0x6000eae2#32, 4, .SRLI .a4 .t5 29),
  (0x6000eae6#32, 4, .SLLI .a1 .a6 3), (0x6000eaea#32, 2, .OR .a1 .a1 .a4),
  (0x6000eaec#32, 4, .SRLI .a4 .a6 29), (0x6000eaf0#32, 2, .ADD .a4 .a4 .t3),
  (0x6000eaf2#32, 2, .ADD .a2 .a2 .t0), (0x6000eaf4#32, 4, .LW .s6 ⟨.sp, (.int64 348)⟩),
  (0x6000eaf8#32, 2, .ADD .s6 .s6 .a5), (0x6000eafa#32, 4, .SW .s6 ⟨.sp, (.int64 344)⟩),
  (0x6000eafe#32, 4, .SLTU .a5 .s6 .a5), (0x6000eb02#32, 4, .LW .a0 ⟨.sp, (.int64 376)⟩),
  (0x6000eb06#32, 2, .SUB .a5 .a5 .a0), (0x6000eb08#32, 2, .ADD .a2 .a2 .a5),
  (0x6000eb0a#32, 4, .LW .a0 ⟨.sp, (.int64 372)⟩), (0x6000eb0e#32, 4, .SLTU .a5 .s6 .a0),
  (0x6000eb12#32, 2, .SUB .a2 .a2 .a5), (0x6000eb14#32, 4, .SW .a2 ⟨.sp, (.int64 340)⟩),
  (0x6000eb18#32, 4, .ADD .t5 .s0 .a1), (0x6000eb1c#32, 4, .SLTU .a2 .t5 .s0),
  (0x6000eb20#32, 4, .ADD .a5 .a4 .a2)
] -- 85 insns

private noncomputable def tr_sp2b_2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000eb24#32, 4, .MUL .a6 .t5 .t6), (0x6000eb28#32, 2, .ADD .s6 .x0 .t6),
  (0x6000eb2a#32, 2, .ADD .t6 .x0 .t4), (0x6000eb2c#32, 4, .AND .a2 .a6 .t4),
  (0x6000eb30#32, 4, .MULHU .s0 .a2 .s5), (0x6000eb34#32, 4, .ADD .t0 .s0 .a5),
  (0x6000eb38#32, 4, .MULHU .s0 .a2 .s3), (0x6000eb3c#32, 2, .ADD .s2 .s2 .s0),
  (0x6000eb3e#32, 4, .MULHU .s0 .a2 .t2), (0x6000eb42#32, 2, .ADD .s4 .s4 .s0),
  (0x6000eb44#32, 4, .MULHU .s0 .a2 .s11), (0x6000eb48#32, 2, .ADD .s10 .s10 .s0),
  (0x6000eb4a#32, 4, .MULHU .s0 .a2 .s7), (0x6000eb4e#32, 4, .LW .t3 ⟨.sp, (.int64 264)⟩),
  (0x6000eb52#32, 2, .ADD .t3 .t3 .s0), (0x6000eb54#32, 4, .SRLI .a5 .a2 12),
  (0x6000eb58#32, 2, .ADD .a5 .a5 .s8), (0x6000eb5a#32, 4, .SUB .a4 .s9 .t1),
  (0x6000eb5e#32, 2, .SLLI .a6 .a6 20), (0x6000eb60#32, 2, .ADD .a6 .a6 .a4),
  (0x6000eb62#32, 4, .SW .a6 ⟨.sp, (.int64 348)⟩), (0x6000eb66#32, 4, .SLTU .a6 .a6 .a4),
  (0x6000eb6a#32, 2, .ADD .a6 .a6 .a5), (0x6000eb6c#32, 4, .MUL .a4 .a2 .s5),
  (0x6000eb70#32, 2, .ADD .t4 .x0 .s5), (0x6000eb72#32, 2, .ADD .t5 .t5 .a4),
  (0x6000eb74#32, 4, .SLTU .a4 .t5 .a4), (0x6000eb78#32, 2, .ADD .t0 .t0 .a4),
  (0x6000eb7a#32, 4, .MUL .a5 .a2 .s3), (0x6000eb7e#32, 2, .ADD .t1 .x0 .s3),
  (0x6000eb80#32, 2, .ADD .a5 .a5 .a3), (0x6000eb82#32, 4, .SLTU .a3 .a5 .a3),
  (0x6000eb86#32, 2, .ADD .a3 .a3 .s2), (0x6000eb88#32, 4, .MUL .s0 .a2 .t2),
  (0x6000eb8c#32, 2, .ADD .s0 .s0 .s1), (0x6000eb8e#32, 4, .SLTU .s1 .s0 .s1),
  (0x6000eb92#32, 2, .ADD .s4 .s4 .s1), (0x6000eb94#32, 4, .MUL .s1 .a2 .s11),
  (0x6000eb98#32, 2, .ADD .s1 .s1 .a7), (0x6000eb9a#32, 4, .SLTU .a0 .s1 .a7),
  (0x6000eb9e#32, 2, .ADD .s10 .s10 .a0), (0x6000eba0#32, 4, .MUL .a2 .a2 .s7),
  (0x6000eba4#32, 4, .LW .a0 ⟨.sp, (.int64 292)⟩), (0x6000eba8#32, 4, .ADD .a7 .a0 .a2),
  (0x6000ebac#32, 4, .SLTU .a0 .a7 .a0), (0x6000ebb0#32, 2, .ADD .t3 .t3 .a0),
  (0x6000ebb2#32, 4, .SRLI .a1 .t5 29), (0x6000ebb6#32, 4, .SLLI .a4 .t0 3),
  (0x6000ebba#32, 2, .OR .a1 .a1 .a4), (0x6000ebbc#32, 4, .SRLI .a4 .t0 29),
  (0x6000ebc0#32, 2, .ADD .a3 .a3 .a4), (0x6000ebc2#32, 2, .ADD .a1 .a1 .a5),
  (0x6000ebc4#32, 4, .SLTU .a4 .a1 .a5), (0x6000ebc8#32, 2, .ADD .a3 .a3 .a4)
] -- 54 insns

private noncomputable def tr_sp2b_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ebca#32, 4, .MUL .a4 .a1 .s6), (0x6000ebce#32, 4, .AND .a2 .a4 .t6),
  (0x6000ebd2#32, 4, .MULHU .a0 .a2 .s5), (0x6000ebd6#32, 2, .ADD .a0 .a0 .a3),
  (0x6000ebd8#32, 4, .MULHU .a3 .a2 .s3), (0x6000ebdc#32, 2, .ADD .s4 .s4 .a3),
  (0x6000ebde#32, 4, .MULHU .a3 .a2 .t2), (0x6000ebe2#32, 2, .ADD .s10 .s10 .a3),
  (0x6000ebe4#32, 4, .MULHU .a3 .a2 .s11), (0x6000ebe8#32, 2, .ADD .t3 .t3 .a3),
  (0x6000ebea#32, 4, .ADDI .t5 .x0 (.int64 333)), (0x6000ebee#32, 4, .MULHU .a3 .a2 .t5),
  (0x6000ebf2#32, 4, .LW .t0 ⟨.sp, (.int64 356)⟩), (0x6000ebf6#32, 2, .ADD .t0 .t0 .a3),
  (0x6000ebf8#32, 4, .SRLI .a5 .a2 12), (0x6000ebfc#32, 4, .LW .a3 ⟨.sp, (.int64 312)⟩),
  (0x6000ec00#32, 2, .ADD .a5 .a5 .a3), (0x6000ec02#32, 2, .SLLI .a4 .a4 20),
  (0x6000ec04#32, 2, .ADD .a4 .a4 .ra), (0x6000ec06#32, 4, .SW .a4 ⟨.sp, (.int64 356)⟩),
  (0x6000ec0a#32, 4, .SLTU .s3 .a4 .ra), (0x6000ec0e#32, 2, .ADD .s3 .s3 .a5),
  (0x6000ec10#32, 4, .MUL .a4 .a2 .s5), (0x6000ec14#32, 4, .ADD .a5 .a4 .a1),
  (0x6000ec18#32, 4, .SLTU .a1 .a5 .a4), (0x6000ec1c#32, 4, .ADD .a3 .a0 .a1),
  (0x6000ec20#32, 4, .MUL .a0 .a2 .t1), (0x6000ec24#32, 2, .ADD .a0 .a0 .s0),
  (0x6000ec26#32, 4, .SLTU .a1 .a0 .s0), (0x6000ec2a#32, 2, .ADD .s4 .s4 .a1),
  (0x6000ec2c#32, 4, .MUL .s0 .a2 .t2), (0x6000ec30#32, 2, .ADD .s0 .s0 .s1),
  (0x6000ec32#32, 4, .SLTU .a1 .s0 .s1), (0x6000ec36#32, 2, .ADD .s10 .s10 .a1),
  (0x6000ec38#32, 4, .MUL .a1 .a2 .s11), (0x6000ec3c#32, 2, .ADD .a1 .a1 .a7),
  (0x6000ec3e#32, 4, .SLTU .s1 .a1 .a7), (0x6000ec42#32, 2, .ADD .t3 .t3 .s1),
  (0x6000ec44#32, 4, .MUL .a2 .a2 .t5), (0x6000ec48#32, 4, .ADDI .ra .x0 (.int64 333)),
  (0x6000ec4c#32, 4, .LW .a4 ⟨.sp, (.int64 300)⟩), (0x6000ec50#32, 4, .ADD .a7 .a4 .a2),
  (0x6000ec54#32, 4, .SLTU .s1 .a7 .a4), (0x6000ec58#32, 2, .ADD .t0 .t0 .s1),
  (0x6000ec5a#32, 2, .SRLI .a5 .a5 29), (0x6000ec5c#32, 4, .SLLI .a4 .a3 3),
  (0x6000ec60#32, 2, .OR .a4 .a4 .a5), (0x6000ec62#32, 2, .SRLI .a3 .a3 29),
  (0x6000ec64#32, 2, .ADD .a3 .a3 .s4), (0x6000ec66#32, 2, .ADD .a4 .a4 .a0),
  (0x6000ec68#32, 4, .SLTU .a0 .a4 .a0), (0x6000ec6c#32, 2, .ADD .a0 .a0 .a3)
] -- 52 insns

private noncomputable def tr_sp2b_4 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ec6e#32, 4, .MUL .a3 .a4 .s6), (0x6000ec72#32, 4, .AND .a2 .a3 .t6),
  (0x6000ec76#32, 4, .MULHU .a5 .a2 .s5), (0x6000ec7a#32, 2, .ADD .a0 .a0 .a5),
  (0x6000ec7c#32, 4, .MULHU .a5 .a2 .t1), (0x6000ec80#32, 2, .ADD .s10 .s10 .a5),
  (0x6000ec82#32, 4, .MULHU .a5 .a2 .t2), (0x6000ec86#32, 2, .ADD .t3 .t3 .a5),
  (0x6000ec88#32, 4, .MULHU .a5 .a2 .s11), (0x6000ec8c#32, 2, .ADD .t0 .t0 .a5),
  (0x6000ec8e#32, 4, .MULHU .a5 .a2 .ra), (0x6000ec92#32, 4, .LW .s5 ⟨.sp, (.int64 316)⟩),
  (0x6000ec96#32, 2, .ADD .s5 .s5 .a5), (0x6000ec98#32, 4, .SRLI .s1 .a2 12),
  (0x6000ec9c#32, 4, .LW .a5 ⟨.sp, (.int64 304)⟩), (0x6000eca0#32, 2, .ADD .s1 .s1 .a5),
  (0x6000eca2#32, 2, .SLLI .a3 .a3 20), (0x6000eca4#32, 4, .LW .a5 ⟨.sp, (.int64 320)⟩),
  (0x6000eca8#32, 4, .ADD .s4 .a5 .a3), (0x6000ecac#32, 4, .SLTU .s2 .s4 .a5),
  (0x6000ecb0#32, 2, .ADD .s2 .s2 .s1), (0x6000ecb2#32, 4, .MUL .a3 .a2 .t4),
  (0x6000ecb6#32, 2, .ADD .a4 .a4 .a3), (0x6000ecb8#32, 4, .SLTU .a3 .a4 .a3),
  (0x6000ecbc#32, 4, .ADD .a5 .a0 .a3), (0x6000ecc0#32, 4, .MUL .a0 .a2 .t1),
  (0x6000ecc4#32, 4, .ADD .s1 .s0 .a0), (0x6000ecc8#32, 4, .SLTU .a0 .s1 .s0),
  (0x6000eccc#32, 2, .ADD .s10 .s10 .a0), (0x6000ecce#32, 4, .MUL .a0 .a2 .t2),
  (0x6000ecd2#32, 4, .ADD .s8 .a1 .a0), (0x6000ecd6#32, 4, .SLTU .a1 .s8 .a1),
  (0x6000ecda#32, 2, .ADD .t3 .t3 .a1), (0x6000ecdc#32, 4, .MUL .a1 .a2 .s11),
  (0x6000ece0#32, 2, .ADD .a1 .a1 .a7), (0x6000ece2#32, 4, .SLTU .s0 .a1 .a7),
  (0x6000ece6#32, 2, .ADD .t0 .t0 .s0), (0x6000ece8#32, 4, .LW .t5 ⟨.sp, (.int64 364)⟩),
  (0x6000ecec#32, 4, .LW .a0 ⟨.sp, (.int64 324)⟩), (0x6000ecf0#32, 4, .SUB .s0 .a0 .t5),
  (0x6000ecf4#32, 4, .MUL .a2 .a2 .ra), (0x6000ecf8#32, 4, .ADD .s9 .s0 .a2),
  (0x6000ecfc#32, 4, .SLTU .s0 .s9 .s0), (0x6000ed00#32, 2, .ADD .s5 .s5 .s0),
  (0x6000ed02#32, 2, .SRLI .a4 .a4 29), (0x6000ed04#32, 4, .SLLI .a3 .a5 3),
  (0x6000ed08#32, 2, .OR .a3 .a3 .a4), (0x6000ed0a#32, 2, .SRLI .a5 .a5 29),
  (0x6000ed0c#32, 2, .ADD .a5 .a5 .s10), (0x6000ed0e#32, 2, .ADD .a3 .a3 .s1),
  (0x6000ed10#32, 4, .SLTU .a4 .a3 .s1), (0x6000ed14#32, 2, .ADD .a4 .a4 .a5)
] -- 52 insns

private noncomputable def tr_sp2b_5 : List (BitVec 32 × Nat × Operation) := [
  (0x6000ed16#32, 4, .MUL .a5 .a3 .s6), (0x6000ed1a#32, 4, .AND .a0 .a5 .t6),
  (0x6000ed1e#32, 4, .MULHU .s0 .a0 .t4), (0x6000ed22#32, 2, .ADD .a4 .a4 .s0),
  (0x6000ed24#32, 4, .MULHU .s0 .a0 .t1), (0x6000ed28#32, 2, .ADD .t3 .t3 .s0),
  (0x6000ed2a#32, 4, .MULHU .s0 .a0 .t2), (0x6000ed2e#32, 2, .ADD .t0 .t0 .s0),
  (0x6000ed30#32, 4, .MULHU .s0 .a0 .s11), (0x6000ed34#32, 2, .ADD .s5 .s5 .s0),
  (0x6000ed36#32, 4, .MULHU .s0 .a0 .ra), (0x6000ed3a#32, 4, .LW .s7 ⟨.sp, (.int64 340)⟩),
  (0x6000ed3e#32, 2, .ADD .s7 .s7 .s0), (0x6000ed40#32, 4, .SRLI .s1 .a0 12),
  (0x6000ed44#32, 4, .LW .a7 ⟨.sp, (.int64 368)⟩), (0x6000ed48#32, 2, .ADD .a7 .a7 .s1),
  (0x6000ed4a#32, 2, .SLLI .a5 .a5 20), (0x6000ed4c#32, 4, .ADD .s10 .a5 .t5),
  (0x6000ed50#32, 4, .SLTU .a5 .s10 .a5), (0x6000ed54#32, 2, .ADD .a5 .a5 .a7),
  (0x6000ed56#32, 4, .SW .a5 ⟨.sp, (.int64 368)⟩), (0x6000ed5a#32, 4, .MUL .a5 .a0 .t4),
  (0x6000ed5e#32, 2, .ADD .a3 .a3 .a5), (0x6000ed60#32, 4, .SLTU .a5 .a3 .a5),
  (0x6000ed64#32, 4, .ADD .a2 .a4 .a5), (0x6000ed68#32, 4, .MUL .a5 .a0 .t1),
  (0x6000ed6c#32, 2, .ADD .a5 .a5 .s8), (0x6000ed6e#32, 4, .SLTU .s1 .a5 .s8),
  (0x6000ed72#32, 2, .ADD .t3 .t3 .s1), (0x6000ed74#32, 4, .MUL .s1 .a0 .t2),
  (0x6000ed78#32, 2, .ADD .s1 .s1 .a1), (0x6000ed7a#32, 4, .SLTU .a1 .s1 .a1),
  (0x6000ed7e#32, 2, .ADD .t0 .t0 .a1), (0x6000ed80#32, 4, .MUL .s0 .a0 .s11),
  (0x6000ed84#32, 4, .ADD .s8 .s9 .s0), (0x6000ed88#32, 4, .SLTU .s0 .s8 .s9),
  (0x6000ed8c#32, 2, .ADD .s5 .s5 .s0), (0x6000ed8e#32, 4, .LW .ra ⟨.sp, (.int64 372)⟩),
  (0x6000ed92#32, 4, .LW .a1 ⟨.sp, (.int64 344)⟩), (0x6000ed96#32, 4, .SUB .a1 .a1 .ra),
  (0x6000ed9a#32, 4, .ADDI .a7 .x0 (.int64 333)), (0x6000ed9e#32, 4, .MUL .a0 .a0 .a7),
  (0x6000eda2#32, 2, .ADD .a0 .a0 .a1), (0x6000eda4#32, 4, .SLTU .a1 .a0 .a1),
  (0x6000eda8#32, 2, .ADD .s7 .s7 .a1), (0x6000edaa#32, 2, .SRLI .a3 .a3 29),
  (0x6000edac#32, 4, .SLLI .a4 .a2 3), (0x6000edb0#32, 2, .OR .a3 .a3 .a4),
  (0x6000edb2#32, 2, .SRLI .a2 .a2 29), (0x6000edb4#32, 2, .ADD .a2 .a2 .t3),
  (0x6000edb6#32, 2, .ADD .a3 .a3 .a5), (0x6000edb8#32, 4, .SLTU .a4 .a3 .a5),
  (0x6000edbc#32, 2, .ADD .a2 .a2 .a4)
] -- 53 insns

private theorem chk_sp2b_1 : boot0CheckTrace tr_sp2b_1 := by decide
private theorem chk_sp2b_2 : boot0CheckTrace tr_sp2b_2 := by decide
private theorem chk_sp2b_3 : boot0CheckTrace tr_sp2b_3 := by decide
private theorem chk_sp2b_4 : boot0CheckTrace tr_sp2b_4 := by decide
private theorem chk_sp2b_5 : boot0CheckTrace tr_sp2b_5 := by decide

/-! ## 2. Cut Register Layouts (`Cut1..Cut5`) & Segment Theorems (`seg 1..5`) -/

private noncomputable def cut0RegsZ (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) :
    Scalar717Regs :=
  {
    r_a1 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))),
    r_a6 := (s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))) - s64Hi (z (f17 13))),
    r_ra := s64Lo (z (f17 11)),
    r_s10 := s64Hi (z (f17 5)),
    r_s11 := edL29 (f9 3),
    r_s2 := s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4))),
    r_s4 := s64Hi (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))),
    r_s6 := s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3))),
    r_s7 := s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4))),
    r_s8 := s64Hi (z (f17 10)),
    r_s9 := s64Lo ((z (f17 10) + z (f17 15))),
    r_t0 := s64Lo (z (f17 5)),
    r_t1 := s64Lo (z (f17 15)),
    r_t3 := s64Hi ((P (f65 45) + P (f65 61) - z (f17 4))),
    r_t5 := s64Lo (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))),
    r_t6 := SCALAR_LFACTOR }

private structure Cut1Regs where
  r_a3 : BitVec 32
  r_a5 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s7 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut1Canon (z : Fin 17 → BitVec 64) : Cut1Regs :=
  {
    r_a3 := s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))),
    r_a5 := s64Hi (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9
      1))),
    r_a7 := s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4))),
    r_ra := s64Lo (z (f17 11)),
    r_s1 := s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))),
    r_s10 := s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4))),
    r_s11 := edL29 (f9 3),
    r_s2 := s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))),
    r_s3 := edL29 (f9 1),
    r_s4 := s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))),
    r_s5 := edL29 (f9 0),
    r_s7 := edL29 (f9 4),
    r_s8 := s64Hi (z (f17 10)),
    r_s9 := s64Lo ((z (f17 10) + z (f17 15))),
    r_t1 := s64Lo (z (f17 15)),
    r_t2 := edL29 (f9 2),
    r_t4 := SCALAR_M29,
    r_t5 := s64Lo (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9
      1))),
    r_t6 := SCALAR_LFACTOR }

private structure Cut2Regs where
  r_a1 : BitVec 32
  r_a3 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut2Canon (z : Fin 17 → BitVec 64) : Cut2Regs :=
  {
    r_a1 := s64Lo (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) +
      mL64 (montP2 z).2 (f9 1))),
    r_a3 := s64Hi (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) +
      mL64 (montP2 z).2 (f9 1))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4))),
    r_ra := s64Lo (z (f17 11)),
    r_s0 := s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2
      z).2 (f9 2))),
    r_s1 := s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))),
    r_s10 := s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))),
    r_s11 := edL29 (f9 3),
    r_s3 := edL29 (f9 1),
    r_s4 := s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2
      z).2 (f9 2))),
    r_s5 := edL29 (f9 0),
    r_s6 := SCALAR_LFACTOR,
    r_t1 := edL29 (f9 1),
    r_t2 := edL29 (f9 2),
    r_t3 := s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4))),
    r_t4 := edL29 (f9 0),
    r_t6 := SCALAR_M29 }

private structure Cut3Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a4 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s3 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut3Canon (z : Fin 17 → BitVec 64) : Cut3Regs :=
  {
    r_a0 := s64Hi (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
      mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))),
    r_a1 := s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))),
    r_a4 := s64Lo (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
      mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4))),
    r_ra := edL29 (f9 4),
    r_s0 := s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3
      z).2 (f9 2))),
    r_s10 := s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3
      z).2 (f9 2))),
    r_s11 := edL29 (f9 3),
    r_s3 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s5 := edL29 (f9 0),
    r_s6 := SCALAR_LFACTOR,
    r_t0 := s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4))),
    r_t1 := edL29 (f9 1),
    r_t2 := edL29 (f9 2),
    r_t3 := s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))),
    r_t4 := edL29 (f9 0),
    r_t6 := SCALAR_M29 }

private structure Cut4Regs where
  r_a1 : BitVec 32
  r_a3 : BitVec 32
  r_a4 : BitVec 32
  r_a6 : BitVec 32
  r_ra : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def cut4Canon (z : Fin 17 → BitVec 64) : Cut4Regs :=
  {
    r_a1 := s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))),
    r_a3 := s64Lo (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
      mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))),
    r_a4 := s64Hi (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
      mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_ra := edL29 (f9 4),
    r_s11 := edL29 (f9 3),
    r_s2 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s3 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s4 := s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s5 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))),
    r_s6 := SCALAR_LFACTOR,
    r_s8 := s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4
      z).2 (f9 2))),
    r_s9 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))),
    r_t0 := s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))),
    r_t1 := edL29 (f9 1),
    r_t2 := edL29 (f9 2),
    r_t3 := s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4
      z).2 (f9 2))),
    r_t4 := edL29 (f9 0),
    r_t5 := s64Lo (z (f17 13)),
    r_t6 := SCALAR_M29 }

structure Cut5Regs where
  r_a0 : BitVec 32
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s7 : BitVec 32
  r_s8 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t4 : BitVec 32
  r_t6 : BitVec 32

@[expose] def cut5Canon (z : Fin 17 → BitVec 64) : Cut5Regs :=
  {
    r_a0 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))),
    r_a2 := s64Hi (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
      mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))),
    r_a3 := s64Lo (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
      mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := edL29 (f9 4),
    r_ra := s64Lo (z (f17 14)),
    r_s1 := s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5
      z).2 (f9 2))),
    r_s10 := s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_s11 := edL29 (f9 3),
    r_s2 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s3 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s4 := s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s5 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3))),
    r_s6 := SCALAR_LFACTOR,
    r_s7 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))),
    r_s8 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3))),
    r_t0 := s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5
      z).2 (f9 2))),
    r_t1 := edL29 (f9 1),
    r_t2 := edL29 (f9 2),
    r_t4 := edL29 (f9 0),
    r_t6 := SCALAR_M29 }

private noncomputable def seg1_out (rIn : Scalar717Regs) (w : Nat → BitVec 32) :
    Cut1Regs × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v0 := rIn.r_t5 * rIn.r_t6; let v1 := v0 &&& w 46; let v2 := rvMulhu (v1) (w 55)
  let v3 := v2 + rIn.r_s4; let v4 := rvMulhu (v1) (w 45); let v5 := v4 + w 60
  let v6 := rvMulhu (v1) (w 54); let v7 := v6 + rIn.r_s6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_s2 + v8; let v10 := rvMulhu (v1) (0x0000014d#32); let v11 := rIn.r_s10 + v10
  let v12 := if (rIn.r_a1).ult (w 91) then 1#32 else 0#32; let v13 := rIn.r_a6 - v12
  let v14 := (v1).ushiftRight 12; let v15 := v14 + rIn.r_t3; let v16 := v0 <<< 20
  let v17 := w 57 + v16; let v18 := if (v17).ult (w 57) then 1#32 else 0#32; let v19 := v18 + v15
  let v20 := v1 * w 55; let v21 := rIn.r_t5 + v20; let v22 := if (v21).ult (v20) then 1#32 else 0#32
  let v23 := v3 + v22; let v24 := v1 * w 45; let v25 := v24 + w 63
  let v26 := if (v25).ult (w 63) then 1#32 else 0#32; let v27 := v5 + v26; let v28 := v1 * w 54
  let v29 := v28 + w 61; let v30 := if (v29).ult (w 61) then 1#32 else 0#32; let v31 := v7 + v30
  let v32 := v1 * rIn.r_s11; let v33 := v32 + rIn.r_s7
  let v34 := if (v33).ult (rIn.r_s7) then 1#32 else 0#32; let v35 := v9 + v34
  let v36 := v1 * 0x0000014d#32; let v37 := rIn.r_t0 + v36
  let v38 := if (v37).ult (rIn.r_t0) then 1#32 else 0#32; let v39 := v11 + v38
  let v40 := v19 + w 83; let v41 := w 82 + v17; let v42 := if (v41).ult (v17) then 1#32 else 0#32
  let v43 := v42 + w 85; let v44 := v40 + v43; let v45 := w 86 + v41
  let v46 := if (v45).ult (v41) then 1#32 else 0#32; let v47 := v46 + w 84
  let v48 := (v21).ushiftRight 29; let v49 := v23 <<< 3; let v50 := v49 ||| v48
  let v51 := (v23).ushiftRight 29; let v52 := v51 + v27; let v53 := v47 + v44; let v54 := w 87 + v45
  let v55 := if (v54).ult (v45) then 1#32 else 0#32; let v56 := v55 - w 94; let v57 := v53 + v56
  let v58 := if (v54).ult (w 93) then 1#32 else 0#32; let v59 := v57 - v58; let v60 := v25 + v50
  let v61 := if (v60).ult (v25) then 1#32 else 0#32; let v62 := v52 + v61
  let outR : Cut1Regs :=
    { r_a3 := v29, r_a5 := v62, r_a7 := v37, r_ra := rIn.r_ra, r_s1 := v33, r_s10 := v39,
      r_s11 := rIn.r_s11, r_s2 := v31, r_s3 := w 45, r_s4 := v35, r_s5 := w 55,
      r_s7 := 0x0000014d#32, r_s8 := rIn.r_s8, r_s9 := rIn.r_s9, r_t1 := rIn.r_t1, r_t2 := w 54,
      r_t4 := w 46, r_t5 := v60, r_t6 := rIn.r_t6 }
  (outR, v13, v54, v59)

private theorem seg1_out_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (rIn : Scalar717Regs)
    (w : Nat → BitVec 32)
    (hZ9 : z (f17 9) = (P (f65 45) + P (f65 49) + P (f65 53) + P (f65 57) + P (f65 61)) -
      z (f17 4) - z (f17 14))
    (hR : rIn = cut0RegsZ P z)
    (h_w45 : w 45 = edL29 (f9 1))
    (h_w46 : w 46 = SCALAR_M29)
    (h_w54 : w 54 = edL29 (f9 2))
    (h_w55 : w 55 = edL29 (f9 0))
    (h_w57 : w 57 = s64Lo ((P (f65 45) + P (f65 61) - z (f17 4))))
    (h_w60 : w 60 = s64Hi ((z (f17 2) + mL64 (montP0 z).2 (f9 2))))
    (h_w61 : w 61 = s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3))))
    (h_w63 : w 63 = s64Lo ((z (f17 2) + mL64 (montP0 z).2 (f9 2))))
    (h_w82 : w 82 = s64Lo (P (f65 53)))
    (h_w83 : w 83 = s64Hi (P (f65 53)))
    (h_w84 : w 84 = s64Hi (P (f65 57)))
    (h_w85 : w 85 = s64Hi (P (f65 49)))
    (h_w86 : w 86 = s64Lo (P (f65 49)))
    (h_w87 : w 87 = s64Lo (P (f65 57)))
    (h_w91 : w 91 = s64Lo (z (f17 13)))
    (h_w93 : w 93 = s64Lo (z (f17 14)))
    (h_w94 : w 94 = s64Hi (z (f17 14)))
    :
    seg1_out rIn w = (cut1Canon z, s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))), s64Lo ((z (f17 9)
      + mL64 (montP1 z).2 (f9 8) + z (f17 14))), s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8)))) :=
      by
  have h_r_a1 : rIn.r_a1 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))) := congrArg
    Scalar717Regs.r_a1 hR
  have h_r_a6 : rIn.r_a6 = (s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))) - s64Hi (z
    (f17 13))) := congrArg Scalar717Regs.r_a6 hR
  have h_r_ra : rIn.r_ra = s64Lo (z (f17 11)) := congrArg Scalar717Regs.r_ra hR
  have h_r_s10 : rIn.r_s10 = s64Hi (z (f17 5)) := congrArg Scalar717Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Scalar717Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4))) := congrArg
    Scalar717Regs.r_s2 hR
  have h_r_s4 : rIn.r_s4 = s64Hi (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))) := congrArg
    Scalar717Regs.r_s4 hR
  have h_r_s6 : rIn.r_s6 = s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3))) := congrArg
    Scalar717Regs.r_s6 hR
  have h_r_s7 : rIn.r_s7 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4))) := congrArg
    Scalar717Regs.r_s7 hR
  have h_r_s8 : rIn.r_s8 = s64Hi (z (f17 10)) := congrArg Scalar717Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = s64Lo ((z (f17 10) + z (f17 15))) := congrArg Scalar717Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Lo (z (f17 5)) := congrArg Scalar717Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Lo (z (f17 15)) := congrArg Scalar717Regs.r_t1 hR
  have h_r_t3 : rIn.r_t3 = s64Hi ((P (f65 45) + P (f65 61) - z (f17 4))) := congrArg
    Scalar717Regs.r_t3 hR
  have h_r_t5 : rIn.r_t5 = s64Lo (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))) := congrArg
    Scalar717Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_LFACTOR := congrArg Scalar717Regs.r_t6 hR
  let x0 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13)); let x1 := z (f17 13)
  let x2 := z (f17 11); let x3 := z (f17 5); let x4 := (z (f17 4) + mL64 (montP0 z).2 (f9 4))
  let x5 := ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))
  let x6 := (z (f17 3) + mL64 (montP0 z).2 (f9 3)); let x7 := z (f17 10)
  let x8 := (z (f17 10) + z (f17 15)); let x9 := z (f17 15)
  let x10 := (P (f65 45) + P (f65 61) - z (f17 4))
  let x11 := (z (f17 2) + mL64 (montP0 z).2 (f9 2)); let x12 := P (f65 53); let x13 := P (f65 57)
  let x14 := P (f65 49); let x15 := z (f17 14); let x16 := mL64 (montP1 z).2 (f9 0)
  let x17 := mL64 (montP1 z).2 (f9 1); let x18 := mL64 (montP1 z).2 (f9 2)
  let x19 := mL64 (montP1 z).2 (f9 3); let x20 := mL64 (montP1 z).2 (f9 4); let x21 := (x0 - x1)
  let x22 := mL64 (montP1 z).2 (f9 8); let x23 := (x10 + x22); let x24 := (x5 + x16)
  let x25 := (x17 + x11); let x26 := (x18 + x6); let x27 := (x19 + x4); let x28 := (x3 + x20)
  let x29 := (x12 + x23); let x30 := (x14 + x29); let x31 := (montP1 z).1; let x32 := (x13 + x30)
  let x33 := (x32 - x15); let x34 := (x25 + x31)
  let v0 := rIn.r_t5 * rIn.r_t6; let v1 := v0 &&& w 46; let v2 := rvMulhu (v1) (w 55)
  let v3 := v2 + rIn.r_s4; let v4 := rvMulhu (v1) (w 45); let v5 := v4 + w 60
  let v6 := rvMulhu (v1) (w 54); let v7 := v6 + rIn.r_s6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_s2 + v8; let v10 := rvMulhu (v1) (0x0000014d#32); let v11 := rIn.r_s10 + v10
  let v12 := if (rIn.r_a1).ult (w 91) then 1#32 else 0#32; let v13 := rIn.r_a6 - v12
  let v14 := (v1).ushiftRight 12; let v15 := v14 + rIn.r_t3; let v16 := v0 <<< 20
  let v17 := w 57 + v16; let v18 := if (v17).ult (w 57) then 1#32 else 0#32; let v19 := v18 + v15
  let v20 := v1 * w 55; let v21 := rIn.r_t5 + v20; let v22 := if (v21).ult (v20) then 1#32 else 0#32
  let v23 := v3 + v22; let v24 := v1 * w 45; let v25 := v24 + w 63
  let v26 := if (v25).ult (w 63) then 1#32 else 0#32; let v27 := v5 + v26; let v28 := v1 * w 54
  let v29 := v28 + w 61; let v30 := if (v29).ult (w 61) then 1#32 else 0#32; let v31 := v7 + v30
  let v32 := v1 * rIn.r_s11; let v33 := v32 + rIn.r_s7
  let v34 := if (v33).ult (rIn.r_s7) then 1#32 else 0#32; let v35 := v9 + v34
  let v36 := v1 * 0x0000014d#32; let v37 := rIn.r_t0 + v36
  let v38 := if (v37).ult (rIn.r_t0) then 1#32 else 0#32; let v39 := v11 + v38
  let v40 := v19 + w 83; let v41 := w 82 + v17; let v42 := if (v41).ult (v17) then 1#32 else 0#32
  let v43 := v42 + w 85; let v44 := v40 + v43; let v45 := w 86 + v41
  let v46 := if (v45).ult (v41) then 1#32 else 0#32; let v47 := v46 + w 84
  let v48 := (v21).ushiftRight 29; let v49 := v23 <<< 3; let v50 := v49 ||| v48
  let v51 := (v23).ushiftRight 29; let v52 := v51 + v27; let v53 := v47 + v44; let v54 := w 87 + v45
  let v55 := if (v54).ult (v45) then 1#32 else 0#32; let v56 := v55 - w 94; let v57 := v53 + v56
  let v58 := if (v54).ult (w 93) then 1#32 else 0#32; let v59 := v57 - v58; let v60 := v25 + v50
  let v61 := if (v60).ult (v25) then 1#32 else 0#32; let v62 := v52 + v61
  have h_v0 : v0 = s64Lo ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR :=
    congrArg2 (· * ·) (h_r_t5) h_r_t6
  have h_v1 : v1 = (montP1 z).2 := (congrArg2 (· &&& ·) h_v0 h_w46).trans (montP1_snd_eq z).symm
  have h_v2 : v2 = s64Hi x16 := (congrArg2 rvMulhu h_v1 h_w55).trans (u64_mul_hi_s (montP1 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_v2 h_r_s4
  have h_v4 : v4 = s64Hi x17 := (congrArg2 rvMulhu h_v1 h_w45).trans (u64_mul_hi_s (montP1 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x11 + s64Hi x17)) rfl h_v4 h_w60 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x17]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x18 := (congrArg2 rvMulhu h_v1 h_w54).trans (u64_mul_hi_s (montP1 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add v7 rfl h_v6 h_r_s6
  have h_v8 : v8 = s64Hi x19 := (congrArg2 rvMulhu h_v1 h_r_s11).trans (u64_mul_hi_s (montP1 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add_to v9 ((s64Hi x19 + s64Hi x4)) rfl h_r_s2 h_v8 (bv_expr_eq (bvEnv [s64Hi x19,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x20 := (congrArg2 rvMulhu h_v1 edL29_4_eq).trans (u64_mul_hi_s (montP1
    z).2 (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x20 + s64Hi x3)) rfl h_r_s10 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x20, s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 := sltu_hi v12 x0 x1 x21 rfl h_r_a1 h_w91 rfl
  have h_v13 := hi_sub_to v13 (s64Hi x21) rfl h_r_a6 h_v12 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x1,
    s64Hi x21]) (.m (.m (.a 0) (.a 1)) (.m (.m (.a 0) (.a 1)) (.a 2))) (.a 2) rfl)
  have h_v14 : v14 = s64Hi x22 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p1 z)
  have h_v15 := hi_add_to v15 ((s64Hi x10 + s64Hi x22)) rfl h_v14 h_r_t3 (bv_expr_eq (bvEnv [s64Hi
    x10, s64Hi x22]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v16 : v16 = s64Lo x22 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p1 z)
  have h_v17 := lo_add v17 x23 rfl h_w57 h_v16 rfl
  have h_v18 := sltu_hi v18 x23 x10 x22 rfl h_v17 h_w57 (bv64_add_sub_left x10 x22)
  have h_v19 := hi_add_to v19 (s64Hi x23) rfl h_v18 h_v15 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x22,
    s64Hi x23]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v20 : v20 = s64Lo x16 := (congrArg2 (· * ·) h_v1 h_w55).trans (u64_mul_lo_s (montP1 z).2
    (edL29 (f9 0)))
  have h_v21 := lo_add v21 x24 rfl h_r_t5 h_v20 rfl
  have h_v22 := sltu_hi v22 x24 x16 x5 rfl h_v21 h_v20 (bv64_add_sub_right x5 x16)
  have h_v23 := hi_add_to v23 (s64Hi x24) rfl h_v3 h_v22 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x24,
    s64Hi x5]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v24 : v24 = s64Lo x17 := (congrArg2 (· * ·) h_v1 h_w45).trans (u64_mul_lo_s (montP1 z).2
    (edL29 (f9 1)))
  have h_v25 := lo_add v25 x25 rfl h_v24 h_w63 rfl
  have h_v26 := sltu_hi v26 x25 x11 x17 rfl h_v25 h_w63 (bv64_add_sub_right x17 x11)
  have h_v27 := hi_add_to v27 (s64Hi x25) rfl h_v5 h_v26 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x17,
    s64Hi x25]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v28 : v28 = s64Lo x18 := (congrArg2 (· * ·) h_v1 h_w54).trans (u64_mul_lo_s (montP1 z).2
    (edL29 (f9 2)))
  have h_v29 := lo_add v29 x26 rfl h_v28 h_w61 rfl
  have h_v30 := sltu_hi v30 x26 x6 x18 rfl h_v29 h_w61 (bv64_add_sub_right x18 x6)
  have h_v31 := hi_add_to v31 (s64Hi x26) rfl h_v7 h_v30 (bv_expr_eq (bvEnv [s64Hi x18, s64Hi x26,
    s64Hi x6]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v32 : v32 = s64Lo x19 := (congrArg2 (· * ·) h_v1 h_r_s11).trans (u64_mul_lo_s (montP1 z).2
    (edL29 (f9 3)))
  have h_v33 := lo_add v33 x27 rfl h_v32 h_r_s7 rfl
  have h_v34 := sltu_hi v34 x27 x4 x19 rfl h_v33 h_r_s7 (bv64_add_sub_right x19 x4)
  have h_v35 := hi_add_to v35 (s64Hi x27) rfl h_v9 h_v34 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x27,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v36 : v36 = s64Lo x20 := (congrArg2 (· * ·) h_v1 edL29_4_eq).trans (u64_mul_lo_s (montP1
    z).2 (edL29 (f9 4)))
  have h_v37 := lo_add v37 x28 rfl h_r_t0 h_v36 rfl
  have h_v38 := sltu_hi v38 x28 x3 x20 rfl h_v37 h_r_t0 (bv64_add_sub_left x3 x20)
  have h_v39 := hi_add_to v39 (s64Hi x28) rfl h_v11 h_v38 (bv_expr_eq (bvEnv [s64Hi x20, s64Hi x28,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v40 := hi_add_to v40 ((s64Hi x12 + s64Hi x23)) rfl h_v19 h_w83 (bv_expr_eq (bvEnv [s64Hi
    x12, s64Hi x23]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v41 := lo_add v41 x29 rfl h_w82 h_v17 rfl
  have h_v42 := sltu_hi v42 x29 x23 x12 rfl h_v41 h_v17 (bv64_add_sub_right x12 x23)
  have h_v43 := hi_add_to v43 ((((s64Hi x14 + s64Hi x29) - s64Hi x12) - s64Hi x23)) rfl h_v42 h_w85
    (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x14, s64Hi x23, s64Hi x29]) (.p (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v44 := hi_add_to v44 ((s64Hi x14 + s64Hi x29)) rfl h_v40 h_v43 (bv_expr_eq (bvEnv [s64Hi
    x12, s64Hi x14, s64Hi x23, s64Hi x29]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a 3)) (.a 0))
    (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v45 := lo_add v45 x30 rfl h_w86 h_v41 rfl
  have h_v46 := sltu_hi v46 x30 x29 x14 rfl h_v45 h_v41 (bv64_add_sub_right x14 x29)
  have h_v47 := hi_add_to v47 ((((s64Hi x13 + s64Hi x30) - s64Hi x14) - s64Hi x29)) rfl h_v46 h_w84
    (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x14, s64Hi x29, s64Hi x30]) (.p (.m (.m (.a 3) (.a 2)) (.a
    1)) (.a 0)) (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl)
  have h_v48 : v48 = (s64Lo x24).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v21
  have h_v49 : v49 = s64Hi x24 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v23
  have h_v50 : v50 = s64Lo x31 := ((congrArg2 (· ||| ·) h_v49 h_v48).trans (u64_shr29_lo_hl
    x24)).trans (congrArg s64Lo (montP1_fst_eq z))
  have h_v51 : v51 = s64Hi x31 := ((congrArg (·.ushiftRight 29) h_v23).trans (u64_shr29_hi
    x24)).trans (congrArg s64Hi (montP1_fst_eq z))
  have h_v52 := hi_add_to v52 ((s64Hi x25 + s64Hi x31)) rfl h_v51 h_v27 (bv_expr_eq (bvEnv [s64Hi
    x25, s64Hi x31]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v53 := hi_add_to v53 ((s64Hi x13 + s64Hi x30)) rfl h_v47 h_v44 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x14, s64Hi x29, s64Hi x30]) (.p (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) (.p (.a 1)
    (.a 2))) (.p (.a 0) (.a 3)) rfl)
  have h_v54 := lo_add v54 x32 rfl h_w87 h_v45 rfl
  have h_v55 := sltu_hi v55 x32 x30 x13 rfl h_v54 h_v45 (bv64_add_sub_right x13 x30)
  have h_v56 := hi_sub_to v56 ((((s64Hi x32 - s64Hi x13) - s64Hi x15) - s64Hi x30)) rfl h_v55 h_w94
    (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x15, s64Hi x30, s64Hi x32]) (.m (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl)
  have h_v57 := hi_add_to v57 ((s64Hi x32 - s64Hi x15)) rfl h_v53 h_v56 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x15, s64Hi x30, s64Hi x32]) (.p (.p (.a 0) (.a 2)) (.m (.m (.m (.a 3) (.a 0)) (.a 1))
    (.a 2))) (.m (.a 3) (.a 1)) rfl)
  have h_v58 := sltu_hi v58 x32 x15 x33 rfl h_v54 h_w93 rfl
  have h_v59 := hi_sub_to v59 (s64Hi x33) rfl h_v57 h_v58 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x32,
    s64Hi x33]) (.m (.m (.a 1) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 2) rfl)
  have h_v60 := lo_add v60 x34 rfl h_v25 h_v50 rfl
  have h_v61 := sltu_hi v61 x34 x25 x31 rfl h_v60 h_v25 (bv64_add_sub_left x25 x31)
  have h_v62 := hi_add_to v62 (s64Hi x34) rfl h_v52 h_v61 (bv_expr_eq (bvEnv [s64Hi x25, s64Hi x31,
    s64Hi x34]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : Cut1Regs :=
    { r_a3 := v29, r_a5 := v62, r_a7 := v37, r_ra := rIn.r_ra, r_s1 := v33, r_s10 := v39,
      r_s11 := rIn.r_s11, r_s2 := v31, r_s3 := w 45, r_s4 := v35, r_s5 := w 55,
      r_s7 := 0x0000014d#32, r_s8 := rIn.r_s8, r_s9 := rIn.r_s9, r_t1 := rIn.r_t1, r_t2 := w 54,
      r_t4 := w 46, r_t5 := v60, r_t6 := rIn.r_t6 }
  have h_or0 : v29 = s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))) :=
    h_v29.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9
    2), z (f17 3)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or1 : v62 = s64Hi (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2
    (f9 1))) := h_v62.trans (congrArg s64Hi (bv_expr_eq (bvEnv [(montP1 z).1, mL64 (montP0 z).2 (f9
    2), mL64 (montP1 z).2 (f9 1), z (f17 2)]) (.p (.p (.a 2) (.p (.a 3) (.a 1))) (.a 0)) (.p (.p (.p
    (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl))
  have h_or2 : v37 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := h_v37
  have h_or3 : rIn.r_ra = s64Lo (z (f17 11)) := h_r_ra
  have h_or4 : v33 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))) :=
    h_v33.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9
    3), z (f17 4)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or5 : v39 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := h_v39
  have h_or6 : rIn.r_s11 = edL29 (f9 3) := h_r_s11
  have h_or7 : v31 = s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))) :=
    h_v31.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9
    2), z (f17 3)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or8 : w 45 = edL29 (f9 1) := h_w45
  have h_or9 : v35 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))) :=
    h_v35.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9
    3), z (f17 4)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or10 : w 55 = edL29 (f9 0) := h_w55
  have h_or11 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or12 : rIn.r_s8 = s64Hi (z (f17 10)) := h_r_s8
  have h_or13 : rIn.r_s9 = s64Lo ((z (f17 10) + z (f17 15))) := h_r_s9
  have h_or14 : rIn.r_t1 = s64Lo (z (f17 15)) := h_r_t1; have h_or15 : w 54 = edL29 (f9 2) := h_w54
  have h_or16 : w 46 = SCALAR_M29 := h_w46
  have h_or17 : v60 = s64Lo (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1
    z).2 (f9 1))) := h_v60.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP1 z).1, mL64 (montP0 z).2
    (f9 2), mL64 (montP1 z).2 (f9 1), z (f17 2)]) (.p (.p (.a 2) (.p (.a 3) (.a 1))) (.a 0)) (.p (.p
    (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl))
  have h_or18 : rIn.r_t6 = SCALAR_LFACTOR := h_r_t6
  have h_sw0 : v13 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))) := h_v13.trans (congrArg s64Hi
      (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 8), z (f17 8), z (f17 13)]) (.m (.p (.p (.a 1) (.a
      0)) (.a 2)) (.a 2)) (.p (.a 1) (.a 0)) rfl))
  have h_sw1 : v54 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14))) := by
    rw [hZ9]
    exact h_v54.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 45), P (f65 49), P (f65 53), P (f65
      57), P (f65 61), mL64 (montP1 z).2 (f9 8), z (f17 4), z (f17 14)]) (.p (.a 3) (.p (.a 1) (.p
      (.a 2) (.p (.m (.p (.a 0) (.a 4)) (.a 6)) (.a 5))))) (.p (.p (.m (.m (.p (.p (.p (.p (.a 0)
      (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 6)) (.a 7)) (.a 5)) (.a 7)) rfl))
  have h_sw2 : v59 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := by
    rw [hZ9]
    exact h_v59.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 45), P (f65 49), P (f65 53), P (f65
      57), P (f65 61), mL64 (montP1 z).2 (f9 8), z (f17 4), z (f17 14)]) (.m (.p (.a 3) (.p (.a 1)
      (.p (.a 2) (.p (.m (.p (.a 0) (.a 4)) (.a 6)) (.a 5))))) (.a 7)) (.p (.m (.m (.p (.p (.p (.p
      (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 6)) (.a 7)) (.a 5)) rfl))
  change (outR, v13, v54, v59) = _
  dsimp only [outR, cut1Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_sw0, h_sw1, h_sw2]

private theorem scalar29_mmul_seg1 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (P : Fin 65 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000ea12#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a1 := st0.mach.data.regs.get .a1, r_a6 := st0.mach.data.regs.get .a6,
        r_ra := st0.mach.data.regs.get .ra, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
        r_s4 := st0.mach.data.regs.get .s4, r_s6 := st0.mach.data.regs.get .s6,
        r_s7 := st0.mach.data.regs.get .s7, r_s8 := st0.mach.data.regs.get .s8,
        r_s9 := st0.mach.data.regs.get .s9, r_t0 := st0.mach.data.regs.get .t0,
        r_t1 := st0.mach.data.regs.get .t1, r_t3 := st0.mach.data.regs.get .t3,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : Scalar717Regs } = (scalarP2ACanon P 0#32).regs)
    (h_w45 : w 45 = edL29 (f9 1))
    (h_w46 : w 46 = SCALAR_M29)
    (h_w54 : w 54 = edL29 (f9 2))
    (h_w55 : w 55 = edL29 (f9 0))
    (h_w57 : w 57 = s64Lo ((P (f65 45) + P (f65 61) - (scalarKaratsubaRecombine P) (f17 4))))
    (h_w60 : w 60 = s64Hi (((scalarKaratsubaRecombine P) (f17 2) + mL64 (montP0
      (scalarKaratsubaRecombine P)).2 (f9 2))))
    (h_w61 : w 61 = s64Lo (((scalarKaratsubaRecombine P) (f17 3) + mL64 (montP0
      (scalarKaratsubaRecombine P)).2 (f9 3))))
    (h_w63 : w 63 = s64Lo (((scalarKaratsubaRecombine P) (f17 2) + mL64 (montP0
      (scalarKaratsubaRecombine P)).2 (f9 2))))
    (h_w82 : w 82 = s64Lo (P (f65 53)))
    (h_w83 : w 83 = s64Hi (P (f65 53)))
    (h_w84 : w 84 = s64Hi (P (f65 57)))
    (h_w85 : w 85 = s64Hi (P (f65 49)))
    (h_w86 : w 86 = s64Lo (P (f65 49)))
    (h_w87 : w 87 = s64Lo (P (f65 57)))
    (h_w91 : w 91 = s64Lo ((scalarKaratsubaRecombine P) (f17 13)))
    (h_w93 : w 93 = s64Lo ((scalarKaratsubaRecombine P) (f17 14)))
    (h_w94 : w 94 = s64Hi ((scalarKaratsubaRecombine P) (f17 14)))
    :
    let z := scalarKaratsubaRecombine P
    let wOut : Nat → BitVec 32 := (wUpd (wUpd (wUpd w 79 (s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9
      8))))) 86 (s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14))))) 85 (s64Hi ((z (f17 9)
      + mL64 (montP1 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 85 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000eb24#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a3 := st1.mach.data.regs.get .a3, r_a5 := st1.mach.data.regs.get .a5,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s1 := st1.mach.data.regs.get .s1, r_s10 := st1.mach.data.regs.get .s10,
        r_s11 := st1.mach.data.regs.get .s11, r_s2 := st1.mach.data.regs.get .s2,
        r_s3 := st1.mach.data.regs.get .s3, r_s4 := st1.mach.data.regs.get .s4,
        r_s5 := st1.mach.data.regs.get .s5, r_s7 := st1.mach.data.regs.get .s7,
        r_s8 := st1.mach.data.regs.get .s8, r_s9 := st1.mach.data.regs.get .s9,
        r_t1 := st1.mach.data.regs.get .t1, r_t2 := st1.mach.data.regs.get .t2,
        r_t4 := st1.mach.data.regs.get .t4, r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : Cut1Regs } = cut1Canon z := by
  intro z wOut
  let rIn : Scalar717Regs :=
    { r_a1 := st0.mach.data.regs.get .a1, r_a6 := st0.mach.data.regs.get .a6,
      r_ra := st0.mach.data.regs.get .ra, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
      r_s4 := st0.mach.data.regs.get .s4, r_s6 := st0.mach.data.regs.get .s6,
      r_s7 := st0.mach.data.regs.get .s7, r_s8 := st0.mach.data.regs.get .s8,
      r_s9 := st0.mach.data.regs.get .s9, r_t0 := st0.mach.data.regs.get .t0,
      r_t1 := st0.mach.data.regs.get .t1, r_t3 := st0.mach.data.regs.get .t3,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a1, .val rIn.r_a1), (.a6,
    .val rIn.r_a6), (.ra, .val rIn.r_ra), (.s10, .val rIn.r_s10), (.s11, .val rIn.r_s11), (.s2, .val
    rIn.r_s2), (.s4, .val rIn.r_s4), (.s6, .val rIn.r_s6), (.s7, .val rIn.r_s7), (.s8, .val
    rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val rIn.r_t1), (.t3, .val
    rIn.r_t3), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg1_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut1Regs × CryptoMemV2 :=
    let rO : Cut1Regs :=
      { r_a3 := (s.regs.get .a3).eval, r_a5 := (s.regs.get .a5).eval, r_a7 := (s.regs.get .a7).eval,
        r_ra := (s.regs.get .ra).eval, r_s1 := (s.regs.get .s1).eval,
        r_s10 := (s.regs.get .s10).eval, r_s11 := (s.regs.get .s11).eval,
        r_s2 := (s.regs.get .s2).eval, r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval,
        r_s5 := (s.regs.get .s5).eval, r_s7 := (s.regs.get .s7).eval, r_s8 := (s.regs.get .s8).eval,
        r_s9 := (s.regs.get .s9).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut1Regs × CryptoMemV2 := (0x6000eb24#32, mulSp + 0#32, o.1,
    ⟨.word mulSp 120 (wUpd (wUpd (wUpd w 79 (o.2.1)) 86 (o.2.2.1)) 85 (o.2.2.2)), .empty, .empty,
    .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_1 chk_sp2b_1 ⟨0x6000ea12#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg1_out_eq P z rIn w rfl hRegs h_w45 h_w46 h_w54 h_w55 h_w57 h_w60 h_w61 h_w63 h_w82
    h_w83 h_w84 h_w85 h_w86 h_w87 h_w91 h_w93 h_w94
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd (wUpd (wUpd w 79 (o.2.1)) 86 (o.2.2.1)) 85 (o.2.2.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut1Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a3).1, (hAg1 .a5).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1 .s1).1, (hAg1 .s10).1, (hAg1
      .s11).1, (hAg1 .s2).1, (hAg1 .s3).1, (hAg1 .s4).1, (hAg1 .s5).1, (hAg1 .s7).1, (hAg1 .s8).1,
      (hAg1 .s9).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def seg2_out (rIn : Cut1Regs) (w : Nat → BitVec 32) :
    Cut2Regs × BitVec 32 :=
  let v0 := rIn.r_t5 * rIn.r_t6; let v1 := 0#32 + rIn.r_t6; let v2 := 0#32 + rIn.r_t4
  let v3 := v0 &&& rIn.r_t4; let v4 := rvMulhu (v3) (rIn.r_s5); let v5 := v4 + rIn.r_a5
  let v6 := rvMulhu (v3) (rIn.r_s3); let v7 := rIn.r_s2 + v6; let v8 := rvMulhu (v3) (rIn.r_t2)
  let v9 := rIn.r_s4 + v8; let v10 := rvMulhu (v3) (rIn.r_s11); let v11 := rIn.r_s10 + v10
  let v12 := rvMulhu (v3) (rIn.r_s7); let v13 := w 66 + v12; let v14 := (v3).ushiftRight 12
  let v15 := v14 + rIn.r_s8; let v16 := rIn.r_s9 - rIn.r_t1; let v17 := v0 <<< 20
  let v18 := v17 + v16; let v19 := if (v18).ult (v16) then 1#32 else 0#32; let v20 := v19 + v15
  let v21 := v3 * rIn.r_s5; let v22 := 0#32 + rIn.r_s5; let v23 := rIn.r_t5 + v21
  let v24 := if (v23).ult (v21) then 1#32 else 0#32; let v25 := v5 + v24; let v26 := v3 * rIn.r_s3
  let v27 := 0#32 + rIn.r_s3; let v28 := v26 + rIn.r_a3
  let v29 := if (v28).ult (rIn.r_a3) then 1#32 else 0#32; let v30 := v29 + v7
  let v31 := v3 * rIn.r_t2; let v32 := v31 + rIn.r_s1
  let v33 := if (v32).ult (rIn.r_s1) then 1#32 else 0#32; let v34 := v9 + v33
  let v35 := v3 * rIn.r_s11; let v36 := v35 + rIn.r_a7
  let v37 := if (v36).ult (rIn.r_a7) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := v3 * rIn.r_s7; let v40 := w 73 + v39
  let v41 := if (v40).ult (w 73) then 1#32 else 0#32; let v42 := v13 + v41
  let v43 := (v23).ushiftRight 29; let v44 := v25 <<< 3; let v45 := v43 ||| v44
  let v46 := (v25).ushiftRight 29; let v47 := v30 + v46; let v48 := v45 + v28
  let v49 := if (v48).ult (v28) then 1#32 else 0#32; let v50 := v47 + v49
  let outR : Cut2Regs :=
    { r_a1 := v48, r_a3 := v50, r_a6 := v20, r_a7 := v40, r_ra := rIn.r_ra, r_s0 := v32,
      r_s1 := v36, r_s10 := v38, r_s11 := rIn.r_s11, r_s3 := rIn.r_s3, r_s4 := v34,
      r_s5 := rIn.r_s5, r_s6 := v1, r_t1 := v27, r_t2 := rIn.r_t2, r_t3 := v42, r_t4 := v22,
      r_t6 := v2 }
  (outR, v18)

private theorem seg2_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut1Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut1Canon z)
    (h_w66 : w 66 = s64Hi (z (f17 6)))
    (h_w73 : w 73 = s64Lo (z (f17 6)))
    :
    seg2_out rIn w = (cut2Canon z, s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8)))) := by
  have h_r_a3 : rIn.r_a3 = s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2)))
    := congrArg Cut1Regs.r_a3 hR
  have h_r_a5 : rIn.r_a5 = s64Hi (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64
    (montP1 z).2 (f9 1))) := congrArg Cut1Regs.r_a5 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := congrArg Cut1Regs.r_a7
    hR
  have h_r_ra : rIn.r_ra = s64Lo (z (f17 11)) := congrArg Cut1Regs.r_ra hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3)))
    := congrArg Cut1Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := congrArg
    Cut1Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut1Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2)))
    := congrArg Cut1Regs.r_s2 hR
  have h_r_s3 : rIn.r_s3 = edL29 (f9 1) := congrArg Cut1Regs.r_s3 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3)))
    := congrArg Cut1Regs.r_s4 hR
  have h_r_s5 : rIn.r_s5 = edL29 (f9 0) := congrArg Cut1Regs.r_s5 hR
  have h_r_s7 : rIn.r_s7 = edL29 (f9 4) := congrArg Cut1Regs.r_s7 hR
  have h_r_s8 : rIn.r_s8 = s64Hi (z (f17 10)) := congrArg Cut1Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = s64Lo ((z (f17 10) + z (f17 15))) := congrArg Cut1Regs.r_s9 hR
  have h_r_t1 : rIn.r_t1 = s64Lo (z (f17 15)) := congrArg Cut1Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut1Regs.r_t2 hR
  have h_r_t4 : rIn.r_t4 = SCALAR_M29 := congrArg Cut1Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = s64Lo (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64
    (montP1 z).2 (f9 1))) := congrArg Cut1Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_LFACTOR := congrArg Cut1Regs.r_t6 hR
  let x0 := (z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))
  let x1 := ((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1))
  let x2 := (z (f17 5) + mL64 (montP1 z).2 (f9 4)); let x3 := z (f17 11)
  let x4 := (z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3)); let x5 := z (f17 10)
  let x6 := (z (f17 10) + z (f17 15)); let x7 := z (f17 15); let x8 := z (f17 6)
  let x9 := mL64 (montP2 z).2 (f9 0); let x10 := mL64 (montP2 z).2 (f9 1)
  let x11 := mL64 (montP2 z).2 (f9 2); let x12 := mL64 (montP2 z).2 (f9 3)
  let x13 := mL64 (montP2 z).2 (f9 4); let x14 := mL64 (montP2 z).2 (f9 8); let x15 := (x14 + x5)
  let x16 := (x1 + x9); let x17 := (x10 + x0); let x18 := (x11 + x4); let x19 := (x12 + x2)
  let x20 := (x8 + x13); let x21 := (montP2 z).1; let x22 := (x21 + x17)
  let v0 := rIn.r_t5 * rIn.r_t6; let v1 := 0#32 + rIn.r_t6; let v2 := 0#32 + rIn.r_t4
  let v3 := v0 &&& rIn.r_t4; let v4 := rvMulhu (v3) (rIn.r_s5); let v5 := v4 + rIn.r_a5
  let v6 := rvMulhu (v3) (rIn.r_s3); let v7 := rIn.r_s2 + v6; let v8 := rvMulhu (v3) (rIn.r_t2)
  let v9 := rIn.r_s4 + v8; let v10 := rvMulhu (v3) (rIn.r_s11); let v11 := rIn.r_s10 + v10
  let v12 := rvMulhu (v3) (rIn.r_s7); let v13 := w 66 + v12; let v14 := (v3).ushiftRight 12
  let v15 := v14 + rIn.r_s8; let v16 := rIn.r_s9 - rIn.r_t1; let v17 := v0 <<< 20
  let v18 := v17 + v16; let v19 := if (v18).ult (v16) then 1#32 else 0#32; let v20 := v19 + v15
  let v21 := v3 * rIn.r_s5; let v22 := 0#32 + rIn.r_s5; let v23 := rIn.r_t5 + v21
  let v24 := if (v23).ult (v21) then 1#32 else 0#32; let v25 := v5 + v24; let v26 := v3 * rIn.r_s3
  let v27 := 0#32 + rIn.r_s3; let v28 := v26 + rIn.r_a3
  let v29 := if (v28).ult (rIn.r_a3) then 1#32 else 0#32; let v30 := v29 + v7
  let v31 := v3 * rIn.r_t2; let v32 := v31 + rIn.r_s1
  let v33 := if (v32).ult (rIn.r_s1) then 1#32 else 0#32; let v34 := v9 + v33
  let v35 := v3 * rIn.r_s11; let v36 := v35 + rIn.r_a7
  let v37 := if (v36).ult (rIn.r_a7) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := v3 * rIn.r_s7; let v40 := w 73 + v39
  let v41 := if (v40).ult (w 73) then 1#32 else 0#32; let v42 := v13 + v41
  let v43 := (v23).ushiftRight 29; let v44 := v25 <<< 3; let v45 := v43 ||| v44
  let v46 := (v25).ushiftRight 29; let v47 := v30 + v46; let v48 := v45 + v28
  let v49 := if (v48).ult (v28) then 1#32 else 0#32; let v50 := v47 + v49
  have h_v0 : v0 = s64Lo ((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2
    (f9 1)) * SCALAR_LFACTOR := congrArg2 (· * ·) (h_r_t5) h_r_t6
  have h_v1 := hi_zadd v1 rfl h_r_t6; have h_v2 := hi_zadd v2 rfl h_r_t4
  have h_v3 : v3 = (montP2 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t4).trans (montP2_snd_eq z).symm
  have h_v4 : v4 = s64Hi x9 := (congrArg2 rvMulhu h_v3 h_r_s5).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 0)))
  have h_v5 := hi_add_to v5 ((s64Hi x1 + s64Hi x9)) rfl h_v4 h_r_a5 (bv_expr_eq (bvEnv [s64Hi x1,
    s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x10 := (congrArg2 rvMulhu h_v3 h_r_s3).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 1)))
  have h_v7 := hi_add v7 rfl h_r_s2 h_v6
  have h_v8 : v8 = s64Hi x11 := (congrArg2 rvMulhu h_v3 h_r_t2).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 2)))
  have h_v9 := hi_add_to v9 ((s64Hi x11 + s64Hi x4)) rfl h_r_s4 h_v8 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x12 := (congrArg2 rvMulhu h_v3 h_r_s11).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 3)))
  have h_v11 := hi_add_to v11 ((s64Hi x12 + s64Hi x2)) rfl h_r_s10 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x12, s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x13 := (congrArg2 rvMulhu h_v3 h_r_s7).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 4)))
  have h_v13 := hi_add_to v13 ((s64Hi x13 + s64Hi x8)) rfl h_w66 h_v12 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v14 : v14 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v3).trans (u64_mul_L8_hi_p2 z)
  have h_v15 := hi_add v15 rfl h_v14 h_r_s8
  have h_v16 := lo_sub v16 x5 rfl h_r_s9 h_r_t1 (show (x6 - x7) = x5 from bv_expr_eq (bvEnv [z (f17
    10), z (f17 15)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v17 : v17 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p2 z)
  have h_v18 := lo_add v18 x15 rfl h_v17 h_v16 rfl
  have h_v19 := sltu_hi v19 x15 x5 x14 rfl h_v18 h_v16 (bv64_add_sub_right x14 x5)
  have h_v20 := hi_add_to v20 (s64Hi x15) rfl h_v19 h_v15 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x5]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v21 : v21 = s64Lo x9 := (congrArg2 (· * ·) h_v3 h_r_s5).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 0)))
  have h_v22 := hi_zadd v22 rfl h_r_s5; have h_v23 := lo_add v23 x16 rfl h_r_t5 h_v21 rfl
  have h_v24 := sltu_hi v24 x16 x9 x1 rfl h_v23 h_v21 (bv64_add_sub_right x1 x9)
  have h_v25 := hi_add_to v25 (s64Hi x16) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x10 := (congrArg2 (· * ·) h_v3 h_r_s3).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 1)))
  have h_v27 := hi_zadd v27 rfl h_r_s3; have h_v28 := lo_add v28 x17 rfl h_v26 h_r_a3 rfl
  have h_v29 := sltu_hi v29 x17 x0 x10 rfl h_v28 h_r_a3 (bv64_add_sub_right x10 x0)
  have h_v30 := hi_add_to v30 (s64Hi x17) rfl h_v29 h_v7 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x10,
    s64Hi x17]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v31 : v31 = s64Lo x11 := (congrArg2 (· * ·) h_v3 h_r_t2).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 2)))
  have h_v32 := lo_add v32 x18 rfl h_v31 h_r_s1 rfl
  have h_v33 := sltu_hi v33 x18 x4 x11 rfl h_v32 h_r_s1 (bv64_add_sub_right x11 x4)
  have h_v34 := hi_add_to v34 (s64Hi x18) rfl h_v9 h_v33 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v35 : v35 = s64Lo x12 := (congrArg2 (· * ·) h_v3 h_r_s11).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 3)))
  have h_v36 := lo_add v36 x19 rfl h_v35 h_r_a7 rfl
  have h_v37 := sltu_hi v37 x19 x2 x12 rfl h_v36 h_r_a7 (bv64_add_sub_right x12 x2)
  have h_v38 := hi_add_to v38 (s64Hi x19) rfl h_v11 h_v37 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x19,
    s64Hi x2]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v39 : v39 = s64Lo x13 := (congrArg2 (· * ·) h_v3 h_r_s7).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 4)))
  have h_v40 := lo_add v40 x20 rfl h_w73 h_v39 rfl
  have h_v41 := sltu_hi v41 x20 x8 x13 rfl h_v40 h_w73 (bv64_add_sub_left x8 x13)
  have h_v42 := hi_add_to v42 (s64Hi x20) rfl h_v13 h_v41 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v43 : v43 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v23
  have h_v44 : v44 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v25
  have h_v45 : v45 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v43 h_v44).trans (u64_shr29_lo_lh
    x16)).trans (congrArg s64Lo (montP2_fst_eq z))
  have h_v46 : v46 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v25).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP2_fst_eq z))
  have h_v47 := hi_add v47 rfl h_v30 h_v46; have h_v48 := lo_add v48 x22 rfl h_v45 h_v28 rfl
  have h_v49 := sltu_hi v49 x22 x17 x21 rfl h_v48 h_v28 (bv64_add_sub_right x21 x17)
  have h_v50 := hi_add_to v50 (s64Hi x22) rfl h_v47 h_v49 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : Cut2Regs :=
    { r_a1 := v48, r_a3 := v50, r_a6 := v20, r_a7 := v40, r_ra := rIn.r_ra, r_s0 := v32,
      r_s1 := v36, r_s10 := v38, r_s11 := rIn.r_s11, r_s3 := rIn.r_s3, r_s4 := v34,
      r_s5 := rIn.r_s5, r_s6 := v1, r_t1 := v27, r_t2 := rIn.r_t2, r_t3 := v42, r_t4 := v22,
      r_t6 := v2 }
  have h_or0 : v48 = s64Lo (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2
    (f9 2) + mL64 (montP2 z).2 (f9 1))) := h_v48.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP2
    z).1, mL64 (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9 2), mL64 (montP2 z).2 (f9 1), z (f17 3)])
    (.p (.a 0) (.p (.a 3) (.p (.p (.a 4) (.a 1)) (.a 2)))) (.p (.p (.p (.p (.a 0) (.a 4)) (.a 1))
    (.a 2)) (.a 3)) rfl))
  have h_or1 : v50 = s64Hi (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2
    (f9 2) + mL64 (montP2 z).2 (f9 1))) := h_v50.trans (congrArg s64Hi (bv_expr_eq (bvEnv [(montP2
    z).1, mL64 (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9 2), mL64 (montP2 z).2 (f9 1), z (f17 3)])
    (.p (.a 0) (.p (.a 3) (.p (.p (.a 4) (.a 1)) (.a 2)))) (.p (.p (.p (.p (.a 0) (.a 4)) (.a 1))
    (.a 2)) (.a 3)) rfl))
  have h_or2 : v20 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_v20.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), z (f17 10)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or3 : v40 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := h_v40
  have h_or4 : rIn.r_ra = s64Lo (z (f17 11)) := h_r_ra
  have h_or5 : v32 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64
    (montP2 z).2 (f9 2))) := h_v32.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9
    4), mL64 (montP1 z).2 (f9 3), mL64 (montP2 z).2 (f9 2), z (f17 4)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or6 : v36 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))) :=
    h_v36.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9 4), mL64 (montP2 z).2 (f9
    3), z (f17 5)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or7 : v38 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))) :=
    h_v38.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9 4), mL64 (montP2 z).2 (f9
    3), z (f17 5)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or8 : rIn.r_s11 = edL29 (f9 3) := h_r_s11; have h_or9 : rIn.r_s3 = edL29 (f9 1) := h_r_s3
  have h_or10 : v34 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64
    (montP2 z).2 (f9 2))) := h_v34.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9
    4), mL64 (montP1 z).2 (f9 3), mL64 (montP2 z).2 (f9 2), z (f17 4)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or11 : rIn.r_s5 = edL29 (f9 0) := h_r_s5; have h_or12 : v1 = SCALAR_LFACTOR := h_v1
  have h_or13 : v27 = edL29 (f9 1) := h_v27; have h_or14 : rIn.r_t2 = edL29 (f9 2) := h_r_t2
  have h_or15 : v42 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := h_v42
  have h_or16 : v22 = edL29 (f9 0) := h_v22; have h_or17 : v2 = SCALAR_M29 := h_v2
  have h_sw0 : v18 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_v18.trans (congrArg s64Lo
      (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), z (f17 10)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a
      0)) rfl))
  change (outR, v18) = _
  dsimp only [outR, cut2Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_sw0]

private theorem scalar29_mmul_seg2 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000eb24#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a3 := st0.mach.data.regs.get .a3, r_a5 := st0.mach.data.regs.get .a5,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
        r_s3 := st0.mach.data.regs.get .s3, r_s4 := st0.mach.data.regs.get .s4,
        r_s5 := st0.mach.data.regs.get .s5, r_s7 := st0.mach.data.regs.get .s7,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t1 := st0.mach.data.regs.get .t1, r_t2 := st0.mach.data.regs.get .t2,
        r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : Cut1Regs } = cut1Canon z)
    (h_w66 : w 66 = s64Hi (z (f17 6)))
    (h_w73 : w 73 = s64Lo (z (f17 6)))
    :
    let wOut : Nat → BitVec 32 := (wUpd w 87 (s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 54 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000ebca#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a1 := st1.mach.data.regs.get .a1, r_a3 := st1.mach.data.regs.get .a3,
        r_a6 := st1.mach.data.regs.get .a6, r_a7 := st1.mach.data.regs.get .a7,
        r_ra := st1.mach.data.regs.get .ra, r_s0 := st1.mach.data.regs.get .s0,
        r_s1 := st1.mach.data.regs.get .s1, r_s10 := st1.mach.data.regs.get .s10,
        r_s11 := st1.mach.data.regs.get .s11, r_s3 := st1.mach.data.regs.get .s3,
        r_s4 := st1.mach.data.regs.get .s4, r_s5 := st1.mach.data.regs.get .s5,
        r_s6 := st1.mach.data.regs.get .s6, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t3 := st1.mach.data.regs.get .t3,
        r_t4 := st1.mach.data.regs.get .t4,
        r_t6 := st1.mach.data.regs.get .t6 : Cut2Regs } = cut2Canon z := by
  intro wOut
  let rIn : Cut1Regs :=
    { r_a3 := st0.mach.data.regs.get .a3, r_a5 := st0.mach.data.regs.get .a5,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
      r_s3 := st0.mach.data.regs.get .s3, r_s4 := st0.mach.data.regs.get .s4,
      r_s5 := st0.mach.data.regs.get .s5, r_s7 := st0.mach.data.regs.get .s7,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t1 := st0.mach.data.regs.get .t1, r_t2 := st0.mach.data.regs.get .t2,
      r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a3, .val rIn.r_a3), (.a5,
    .val rIn.r_a5), (.a7, .val rIn.r_a7), (.ra, .val rIn.r_ra), (.s1, .val rIn.r_s1), (.s10, .val
    rIn.r_s10), (.s11, .val rIn.r_s11), (.s2, .val rIn.r_s2), (.s3, .val rIn.r_s3), (.s4, .val
    rIn.r_s4), (.s5, .val rIn.r_s5), (.s7, .val rIn.r_s7), (.s8, .val rIn.r_s8), (.s9, .val
    rIn.r_s9), (.t1, .val rIn.r_t1), (.t2, .val rIn.r_t2), (.t4, .val rIn.r_t4), (.t5, .val
    rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg2_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut2Regs × CryptoMemV2 :=
    let rO : Cut2Regs :=
      { r_a1 := (s.regs.get .a1).eval, r_a3 := (s.regs.get .a3).eval, r_a6 := (s.regs.get .a6).eval,
        r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval, r_s0 := (s.regs.get .s0).eval,
        r_s1 := (s.regs.get .s1).eval, r_s10 := (s.regs.get .s10).eval,
        r_s11 := (s.regs.get .s11).eval, r_s3 := (s.regs.get .s3).eval,
        r_s4 := (s.regs.get .s4).eval, r_s5 := (s.regs.get .s5).eval, r_s6 := (s.regs.get .s6).eval,
        r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval, r_t3 := (s.regs.get .t3).eval,
        r_t4 := (s.regs.get .t4).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut2Regs × CryptoMemV2 := (0x6000ebca#32, mulSp + 0#32, o.1,
    ⟨.word mulSp 120 (wUpd w 87 (o.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_2 chk_sp2b_2 ⟨0x6000eb24#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg2_out_eq z rIn w hRegs h_w66 h_w73
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd w 87 (o.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut2Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a1).1, (hAg1 .a3).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1 .s0).1, (hAg1
      .s1).1, (hAg1 .s10).1, (hAg1 .s11).1, (hAg1 .s3).1, (hAg1 .s4).1, (hAg1 .s5).1, (hAg1 .s6).1,
      (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t3).1, (hAg1 .t4).1, (hAg1 .t6).1]

private noncomputable def seg3_out (rIn : Cut2Regs) (w : Nat → BitVec 32) :
    Cut3Regs × BitVec 32 :=
  let v0 := rIn.r_a1 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_s5)
  let v3 := v2 + rIn.r_a3; let v4 := rvMulhu (v1) (rIn.r_s3); let v5 := rIn.r_s4 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_s10 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_t3 + v8; let v10 := rvMulhu (v1) (0x0000014d#32); let v11 := w 89 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 78; let v14 := v0 <<< 20
  let v15 := v14 + rIn.r_ra; let v16 := if (v15).ult (rIn.r_ra) then 1#32 else 0#32
  let v17 := v16 + v13; let v18 := v1 * rIn.r_s5; let v19 := v18 + rIn.r_a1
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t1
  let v23 := v22 + rIn.r_s0; let v24 := if (v23).ult (rIn.r_s0) then 1#32 else 0#32
  let v25 := v5 + v24; let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_s1
  let v28 := if (v27).ult (rIn.r_s1) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_a7
  let v32 := if (v31).ult (rIn.r_a7) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * 0x0000014d#32; let v35 := w 75 + v34
  let v36 := if (v35).ult (w 75) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v39 ||| v38
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v44 + v42
  let outR : Cut3Regs :=
    { r_a0 := v45, r_a1 := v31, r_a4 := v43, r_a6 := rIn.r_a6, r_a7 := v35, r_ra := 0x0000014d#32,
      r_s0 := v27, r_s10 := v29, r_s11 := rIn.r_s11, r_s3 := v17, r_s5 := rIn.r_s5,
      r_s6 := rIn.r_s6, r_t0 := v37, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t3 := v33,
      r_t4 := rIn.r_t4, r_t6 := rIn.r_t6 }
  (outR, v15)

private theorem seg3_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut2Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut2Canon z)
    (h_w75 : w 75 = s64Lo (z (f17 7)))
    (h_w78 : w 78 = s64Hi (z (f17 11)))
    (h_w89 : w 89 = s64Hi (z (f17 7)))
    :
    seg3_out rIn w = (cut3Canon z, s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8)))) := by
  have h_r_a1 : rIn.r_a1 = s64Lo (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64
    (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1))) := congrArg Cut2Regs.r_a1 hR
  have h_r_a3 : rIn.r_a3 = s64Hi (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64
    (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1))) := congrArg Cut2Regs.r_a3 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg Cut2Regs.r_a6
    hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := congrArg Cut2Regs.r_a7
    hR
  have h_r_ra : rIn.r_ra = s64Lo (z (f17 11)) := congrArg Cut2Regs.r_ra hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
    mL64 (montP2 z).2 (f9 2))) := congrArg Cut2Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3)))
    := congrArg Cut2Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9
    3))) := congrArg Cut2Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut2Regs.r_s11 hR
  have h_r_s3 : rIn.r_s3 = edL29 (f9 1) := congrArg Cut2Regs.r_s3 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
    mL64 (montP2 z).2 (f9 2))) := congrArg Cut2Regs.r_s4 hR
  have h_r_s5 : rIn.r_s5 = edL29 (f9 0) := congrArg Cut2Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = SCALAR_LFACTOR := congrArg Cut2Regs.r_s6 hR
  have h_r_t1 : rIn.r_t1 = edL29 (f9 1) := congrArg Cut2Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut2Regs.r_t2 hR
  have h_r_t3 : rIn.r_t3 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := congrArg Cut2Regs.r_t3
    hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 0) := congrArg Cut2Regs.r_t4 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut2Regs.r_t6 hR
  let x0 := ((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) + mL64
    (montP2 z).2 (f9 1))
  let x1 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x2 := (z (f17 6) + mL64 (montP2 z).2 (f9 4)); let x3 := z (f17 11)
  let x4 := (z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9
    2))
  let x5 := (z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3)); let x6 := z (f17 7)
  let x7 := mL64 (montP3 z).2 (f9 0); let x8 := mL64 (montP3 z).2 (f9 1)
  let x9 := mL64 (montP3 z).2 (f9 2); let x10 := mL64 (montP3 z).2 (f9 3)
  let x11 := mL64 (montP3 z).2 (f9 4); let x12 := mL64 (montP3 z).2 (f9 8); let x13 := (x12 + x3)
  let x14 := (x7 + x0); let x15 := (x8 + x4); let x16 := (x9 + x5); let x17 := (x10 + x2)
  let x18 := (x6 + x11); let x19 := (montP3 z).1; let x20 := (x19 + x15)
  let v0 := rIn.r_a1 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_s5)
  let v3 := v2 + rIn.r_a3; let v4 := rvMulhu (v1) (rIn.r_s3); let v5 := rIn.r_s4 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_s10 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_t3 + v8; let v10 := rvMulhu (v1) (0x0000014d#32); let v11 := w 89 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 78; let v14 := v0 <<< 20
  let v15 := v14 + rIn.r_ra; let v16 := if (v15).ult (rIn.r_ra) then 1#32 else 0#32
  let v17 := v16 + v13; let v18 := v1 * rIn.r_s5; let v19 := v18 + rIn.r_a1
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t1
  let v23 := v22 + rIn.r_s0; let v24 := if (v23).ult (rIn.r_s0) then 1#32 else 0#32
  let v25 := v5 + v24; let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_s1
  let v28 := if (v27).ult (rIn.r_s1) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_a7
  let v32 := if (v31).ult (rIn.r_a7) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * 0x0000014d#32; let v35 := w 75 + v34
  let v36 := if (v35).ult (w 75) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v39 ||| v38
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v44 + v42
  have h_v0 : v0 = s64Lo ((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2
    (f9 2) + mL64 (montP2 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· * ·) (h_r_a1) h_r_s6
  have h_v1 : v1 = (montP3 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t6).trans (montP3_snd_eq z).symm
  have h_v2 : v2 = s64Hi x7 := (congrArg2 rvMulhu h_v1 h_r_s5).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add_to v3 ((s64Hi x0 + s64Hi x7)) rfl h_v2 h_r_a3 (bv_expr_eq (bvEnv [s64Hi x0,
    s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v4 : v4 = s64Hi x8 := (congrArg2 rvMulhu h_v1 h_r_s3).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add v5 rfl h_r_s4 h_v4
  have h_v6 : v6 = s64Hi x9 := (congrArg2 rvMulhu h_v1 h_r_t2).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add v7 rfl h_r_s10 h_v6
  have h_v8 : v8 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_s11).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add_to v9 ((s64Hi x10 + s64Hi x2)) rfl h_r_t3 h_v8 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x11 := (congrArg2 rvMulhu h_v1 edL29_4_eq).trans (u64_mul_hi_s (montP3
    z).2 (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x11 + s64Hi x6)) rfl h_w89 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x11, s64Hi x6]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x12 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p3 z)
  have h_v13 := hi_add v13 rfl h_v12 h_w78
  have h_v14 : v14 = s64Lo x12 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p3 z)
  have h_v15 := lo_add v15 x13 rfl h_v14 h_r_ra rfl
  have h_v16 := sltu_hi v16 x13 x3 x12 rfl h_v15 h_r_ra (bv64_add_sub_right x12 x3)
  have h_v17 := hi_add_to v17 (s64Hi x13) rfl h_v16 h_v13 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x13,
    s64Hi x3]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x7 := (congrArg2 (· * ·) h_v1 h_r_s5).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x14 rfl h_v18 h_r_a1 rfl
  have h_v20 := sltu_hi v20 x14 x7 x0 rfl h_v19 h_v18 (bv64_add_sub_left x7 x0)
  have h_v21 := hi_add_to v21 (s64Hi x14) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x14,
    s64Hi x7]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v22 : v22 = s64Lo x8 := (congrArg2 (· * ·) h_v1 h_r_t1).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x15 rfl h_v22 h_r_s0 rfl
  have h_v24 := sltu_hi v24 x15 x4 x8 rfl h_v23 h_r_s0 (bv64_add_sub_right x8 x4)
  have h_v25 := hi_add_to v25 (s64Hi x15) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x4,
    s64Hi x8]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 1)) (.a 2))) (.a 0) rfl)
  have h_v26 : v26 = s64Lo x9 := (congrArg2 (· * ·) h_v1 h_r_t2).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x16 rfl h_v26 h_r_s1 rfl
  have h_v28 := sltu_hi v28 x16 x5 x9 rfl h_v27 h_r_s1 (bv64_add_sub_right x9 x5)
  have h_v29 := hi_add_to v29 (s64Hi x16) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x5,
    s64Hi x9]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 1)) (.a 2))) (.a 0) rfl)
  have h_v30 : v30 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_s11).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x17 rfl h_v30 h_r_a7 rfl
  have h_v32 := sltu_hi v32 x17 x2 x10 rfl h_v31 h_r_a7 (bv64_add_sub_right x10 x2)
  have h_v33 := hi_add_to v33 (s64Hi x17) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x2]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v34 : v34 = s64Lo x11 := (congrArg2 (· * ·) h_v1 edL29_4_eq).trans (u64_mul_lo_s (montP3
    z).2 (edL29 (f9 4)))
  have h_v35 := lo_add v35 x18 rfl h_w75 h_v34 rfl
  have h_v36 := sltu_hi v36 x18 x6 x11 rfl h_v35 h_w75 (bv64_add_sub_left x6 x11)
  have h_v37 := hi_add_to v37 (s64Hi x18) rfl h_v11 h_v36 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x6]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v38 : v38 = (s64Lo x14).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v39 : v39 = s64Hi x14 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v40 : v40 = s64Lo x19 := ((congrArg2 (· ||| ·) h_v39 h_v38).trans (u64_shr29_lo_hl
    x14)).trans (congrArg s64Lo (shr29_eq_of (BitVec.add_comm x7 x0) (montP3_fst_eq z)))
  have h_v41 : v41 = s64Hi x19 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x14)).trans (congrArg s64Hi (shr29_eq_of (BitVec.add_comm x7 x0) (montP3_fst_eq z)))
  have h_v42 := hi_add_to v42 ((s64Hi x15 + s64Hi x19)) rfl h_v41 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x15, s64Hi x19]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v43 := lo_add v43 x20 rfl h_v40 h_v23 rfl
  have h_v44 := sltu_hi v44 x20 x15 x19 rfl h_v43 h_v23 (bv64_add_sub_right x19 x15)
  have h_v45 := hi_add_to v45 (s64Hi x20) rfl h_v44 h_v42 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x19,
    s64Hi x20]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  let outR : Cut3Regs :=
    { r_a0 := v45, r_a1 := v31, r_a4 := v43, r_a6 := rIn.r_a6, r_a7 := v35, r_ra := 0x0000014d#32,
      r_s0 := v27, r_s10 := v29, r_s11 := rIn.r_s11, r_s3 := v17, r_s5 := rIn.r_s5,
      r_s6 := rIn.r_s6, r_t0 := v37, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t3 := v33,
      r_t4 := rIn.r_t4, r_t6 := rIn.r_t6 }
  have h_or0 : v45 = s64Hi (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2
    (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := h_v45.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP3 z).1, mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9 3), mL64
    (montP2 z).2 (f9 2), mL64 (montP3 z).2 (f9 1), z (f17 4)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or1 : v31 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))) :=
    h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 4), mL64 (montP3 z).2 (f9
    3), z (f17 6)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or2 : v43 = s64Lo (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2
    (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := h_v43.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP3 z).1, mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9 3), mL64
    (montP2 z).2 (f9 2), mL64 (montP3 z).2 (f9 1), z (f17 4)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or3 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a6
  have h_or4 : v35 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := h_v35
  have h_or5 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or6 : v27 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64
    (montP3 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    4), mL64 (montP2 z).2 (f9 3), mL64 (montP3 z).2 (f9 2), z (f17 5)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or7 : v29 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64
    (montP3 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    4), mL64 (montP2 z).2 (f9 3), mL64 (montP3 z).2 (f9 2), z (f17 5)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or8 : rIn.r_s11 = edL29 (f9 3) := h_r_s11
  have h_or9 : v17 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_v17.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), z (f17 11)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or10 : rIn.r_s5 = edL29 (f9 0) := h_r_s5; have h_or11 : rIn.r_s6 = SCALAR_LFACTOR := h_r_s6
  have h_or12 : v37 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := h_v37
  have h_or13 : rIn.r_t1 = edL29 (f9 1) := h_r_t1; have h_or14 : rIn.r_t2 = edL29 (f9 2) := h_r_t2
  have h_or15 : v33 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))) :=
    h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 4), mL64 (montP3 z).2 (f9
    3), z (f17 6)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or16 : rIn.r_t4 = edL29 (f9 0) := h_r_t4; have h_or17 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  have h_sw0 : v15 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_v15.trans (congrArg s64Lo
      (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), z (f17 11)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a
      0)) rfl))
  change (outR, v15) = _
  dsimp only [outR, cut3Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_sw0]

private theorem scalar29_mmul_seg3 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000ebca#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a1 := st0.mach.data.regs.get .a1, r_a3 := st0.mach.data.regs.get .a3,
        r_a6 := st0.mach.data.regs.get .a6, r_a7 := st0.mach.data.regs.get .a7,
        r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
        r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s3 := st0.mach.data.regs.get .s3,
        r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
        r_s6 := st0.mach.data.regs.get .s6, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
        r_t4 := st0.mach.data.regs.get .t4,
        r_t6 := st0.mach.data.regs.get .t6 : Cut2Regs } = cut2Canon z)
    (h_w75 : w 75 = s64Lo (z (f17 7)))
    (h_w78 : w 78 = s64Hi (z (f17 11)))
    (h_w89 : w 89 = s64Hi (z (f17 7)))
    :
    let wOut : Nat → BitVec 32 := (wUpd w 89 (s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 52 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000ec6e#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a4 := st1.mach.data.regs.get .a4, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s0 := st1.mach.data.regs.get .s0, r_s10 := st1.mach.data.regs.get .s10,
        r_s11 := st1.mach.data.regs.get .s11, r_s3 := st1.mach.data.regs.get .s3,
        r_s5 := st1.mach.data.regs.get .s5, r_s6 := st1.mach.data.regs.get .s6,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t3 := st1.mach.data.regs.get .t3,
        r_t4 := st1.mach.data.regs.get .t4,
        r_t6 := st1.mach.data.regs.get .t6 : Cut3Regs } = cut3Canon z := by
  intro wOut
  let rIn : Cut2Regs :=
    { r_a1 := st0.mach.data.regs.get .a1, r_a3 := st0.mach.data.regs.get .a3,
      r_a6 := st0.mach.data.regs.get .a6, r_a7 := st0.mach.data.regs.get .a7,
      r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
      r_s1 := st0.mach.data.regs.get .s1, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s3 := st0.mach.data.regs.get .s3,
      r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
      r_s6 := st0.mach.data.regs.get .s6, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
      r_t4 := st0.mach.data.regs.get .t4, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a1, .val rIn.r_a1), (.a3,
    .val rIn.r_a3), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val rIn.r_ra), (.s0, .val
    rIn.r_s0), (.s1, .val rIn.r_s1), (.s10, .val rIn.r_s10), (.s11, .val rIn.r_s11), (.s3, .val
    rIn.r_s3), (.s4, .val rIn.r_s4), (.s5, .val rIn.r_s5), (.s6, .val rIn.r_s6), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t3, .val rIn.r_t3), (.t4, .val rIn.r_t4), (.t6, .val
    rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg3_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut3Regs × CryptoMemV2 :=
    let rO : Cut3Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a4 := (s.regs.get .a4).eval,
        r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval,
        r_s0 := (s.regs.get .s0).eval, r_s10 := (s.regs.get .s10).eval,
        r_s11 := (s.regs.get .s11).eval, r_s3 := (s.regs.get .s3).eval,
        r_s5 := (s.regs.get .s5).eval, r_s6 := (s.regs.get .s6).eval, r_t0 := (s.regs.get .t0).eval,
        r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval, r_t3 := (s.regs.get .t3).eval,
        r_t4 := (s.regs.get .t4).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut3Regs × CryptoMemV2 := (0x6000ec6e#32, mulSp + 0#32, o.1,
    ⟨.word mulSp 120 (wUpd w 89 (o.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_3 chk_sp2b_3 ⟨0x6000ebca#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg3_out_eq z rIn w hRegs h_w75 h_w78 h_w89
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd w 89 (o.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut3Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a4).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1
      .s0).1, (hAg1 .s10).1, (hAg1 .s11).1, (hAg1 .s3).1, (hAg1 .s5).1, (hAg1 .s6).1, (hAg1 .t0).1,
      (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t3).1, (hAg1 .t4).1, (hAg1 .t6).1]

private noncomputable def seg4_out (rIn : Cut3Regs) (w : Nat → BitVec 32) :
    Cut4Regs :=
  let v0 := rIn.r_a4 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_s5)
  let v3 := rIn.r_a0 + v2; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_s10 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_t3 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_t0 + v8; let v10 := rvMulhu (v1) (rIn.r_ra); let v11 := w 79 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 76; let v14 := v0 <<< 20; let v15 := w 80 + v14
  let v16 := if (v15).ult (w 80) then 1#32 else 0#32; let v17 := v16 + v13; let v18 := v1 * rIn.r_t4
  let v19 := rIn.r_a4 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t1; let v23 := rIn.r_s0 + v22
  let v24 := if (v23).ult (rIn.r_s0) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_t2; let v27 := rIn.r_a1 + v26
  let v28 := if (v27).ult (rIn.r_a1) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_a7
  let v32 := if (v31).ult (rIn.r_a7) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := w 81 - w 91; let v35 := v1 * rIn.r_ra; let v36 := v34 + v35
  let v37 := if (v36).ult (v34) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := (v19).ushiftRight 29; let v40 := v21 <<< 3; let v41 := v40 ||| v39
  let v42 := (v21).ushiftRight 29; let v43 := v42 + v25; let v44 := v41 + v23
  let v45 := if (v44).ult (v23) then 1#32 else 0#32; let v46 := v45 + v43
  let outR : Cut4Regs :=
    { r_a1 := v31, r_a3 := v44, r_a4 := v46, r_a6 := rIn.r_a6, r_ra := rIn.r_ra, r_s11 := rIn.r_s11,
      r_s2 := v17, r_s3 := rIn.r_s3, r_s4 := v15, r_s5 := v38, r_s6 := rIn.r_s6, r_s8 := v27,
      r_s9 := v36, r_t0 := v33, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t3 := v29, r_t4 := rIn.r_t4,
      r_t5 := w 91, r_t6 := rIn.r_t6 }
  outR

private theorem seg4_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut3Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut3Canon z)
    (h_w76 : w 76 = s64Hi (z (f17 12)))
    (h_w79 : w 79 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))))
    (h_w80 : w 80 = s64Lo (z (f17 12)))
    (h_w81 : w 81 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))))
    (h_w91 : w 91 = s64Lo (z (f17 13)))
    :
    seg4_out rIn w = cut4Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Hi (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64
    (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := congrArg
    Cut3Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3)))
    := congrArg Cut3Regs.r_a1 hR
  have h_r_a4 : rIn.r_a4 = s64Lo (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64
    (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := congrArg
    Cut3Regs.r_a4 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg Cut3Regs.r_a6
    hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := congrArg Cut3Regs.r_a7
    hR
  have h_r_ra : rIn.r_ra = edL29 (f9 4) := congrArg Cut3Regs.r_ra hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
    mL64 (montP3 z).2 (f9 2))) := congrArg Cut3Regs.r_s0 hR
  have h_r_s10 : rIn.r_s10 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3)
    + mL64 (montP3 z).2 (f9 2))) := congrArg Cut3Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut3Regs.r_s11 hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg Cut3Regs.r_s3
    hR
  have h_r_s5 : rIn.r_s5 = edL29 (f9 0) := congrArg Cut3Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = SCALAR_LFACTOR := congrArg Cut3Regs.r_s6 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := congrArg Cut3Regs.r_t0
    hR
  have h_r_t1 : rIn.r_t1 = edL29 (f9 1) := congrArg Cut3Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut3Regs.r_t2 hR
  have h_r_t3 : rIn.r_t3 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3)))
    := congrArg Cut3Regs.r_t3 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 0) := congrArg Cut3Regs.r_t4 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut3Regs.r_t6 hR
  let x0 := ((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64
    (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))
  let x1 := (z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x3 := (z (f17 7) + mL64 (montP3 z).2 (f9 4))
  let x4 := (z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9
    2))
  let x5 := (z (f17 11) + mL64 (montP3 z).2 (f9 8)); let x6 := z (f17 12)
  let x7 := (z (f17 8) + mL64 (montP0 z).2 (f9 8))
  let x8 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13)); let x9 := z (f17 13)
  let x10 := mL64 (montP4 z).2 (f9 0); let x11 := mL64 (montP4 z).2 (f9 1)
  let x12 := mL64 (montP4 z).2 (f9 2); let x13 := mL64 (montP4 z).2 (f9 3)
  let x14 := mL64 (montP4 z).2 (f9 4); let x15 := mL64 (montP4 z).2 (f9 8); let x16 := (x6 + x15)
  let x17 := (x0 + x10); let x18 := (x4 + x11); let x19 := (x1 + x12); let x20 := (x13 + x3)
  let x21 := (x7 + x14); let x22 := (montP4 z).1; let x23 := (x22 + x18)
  let v0 := rIn.r_a4 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_s5)
  let v3 := rIn.r_a0 + v2; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_s10 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_t3 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_t0 + v8; let v10 := rvMulhu (v1) (rIn.r_ra); let v11 := w 79 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 76; let v14 := v0 <<< 20; let v15 := w 80 + v14
  let v16 := if (v15).ult (w 80) then 1#32 else 0#32; let v17 := v16 + v13; let v18 := v1 * rIn.r_t4
  let v19 := rIn.r_a4 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t1; let v23 := rIn.r_s0 + v22
  let v24 := if (v23).ult (rIn.r_s0) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_t2; let v27 := rIn.r_a1 + v26
  let v28 := if (v27).ult (rIn.r_a1) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := v30 + rIn.r_a7
  let v32 := if (v31).ult (rIn.r_a7) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := w 81 - w 91; let v35 := v1 * rIn.r_ra; let v36 := v34 + v35
  let v37 := if (v36).ult (v34) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := (v19).ushiftRight 29; let v40 := v21 <<< 3; let v41 := v40 ||| v39
  let v42 := (v21).ushiftRight 29; let v43 := v42 + v25; let v44 := v41 + v23
  let v45 := if (v44).ult (v23) then 1#32 else 0#32; let v46 := v45 + v43
  have h_v0 : v0 = s64Lo ((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2
    (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a4) h_r_s6
  have h_v1 : v1 = (montP4 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t6).trans (montP4_snd_eq z).symm
  have h_v2 : v2 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_s5).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_r_a0 h_v2
  have h_v4 : v4 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_t1).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x11 + s64Hi x4)) rfl h_r_s10 h_v4 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_t2).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add v7 rfl h_r_t3 h_v6
  have h_v8 : v8 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_s11).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add_to v9 ((s64Hi x13 + s64Hi x3)) rfl h_r_t0 h_v8 (bv_expr_eq (bvEnv [s64Hi x13,
    s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x14 := (congrArg2 rvMulhu h_v1 h_r_ra).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x14 + s64Hi x7)) rfl h_w79 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x14, s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x15 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p4 z)
  have h_v13 := hi_add v13 rfl h_v12 h_w76
  have h_v14 : v14 = s64Lo x15 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p4 z)
  have h_v15 := lo_add v15 x16 rfl h_w80 h_v14 rfl
  have h_v16 := sltu_hi v16 x16 x6 x15 rfl h_v15 h_w80 (bv64_add_sub_left x6 x15)
  have h_v17 := hi_add_to v17 (s64Hi x16) rfl h_v16 h_v13 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x16,
    s64Hi x6]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_t4).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x17 rfl h_r_a4 h_v18 rfl
  have h_v20 := sltu_hi v20 x17 x10 x0 rfl h_v19 h_v18 (bv64_add_sub_right x0 x10)
  have h_v21 := hi_add_to v21 (s64Hi x17) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x10,
    s64Hi x17]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v22 : v22 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_t1).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x18 rfl h_r_s0 h_v22 rfl
  have h_v24 := sltu_hi v24 x18 x4 x11 rfl h_v23 h_r_s0 (bv64_add_sub_left x4 x11)
  have h_v25 := hi_add_to v25 (s64Hi x18) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_t2).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x19 rfl h_r_a1 h_v26 rfl
  have h_v28 := sltu_hi v28 x19 x1 x12 rfl h_v27 h_r_a1 (bv64_add_sub_left x1 x12)
  have h_v29 := hi_add_to v29 (s64Hi x19) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x12,
    s64Hi x19]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v30 : v30 = s64Lo x13 := (congrArg2 (· * ·) h_v1 h_r_s11).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x20 rfl h_v30 h_r_a7 rfl
  have h_v32 := sltu_hi v32 x20 x3 x13 rfl h_v31 h_r_a7 (bv64_add_sub_right x13 x3)
  have h_v33 := hi_add_to v33 (s64Hi x20) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v34 := lo_sub v34 x7 rfl h_w81 h_w91 (show (x8 - x9) = x7 from bv_expr_eq (bvEnv [mL64
    (montP0 z).2 (f9 8), z (f17 8), z (f17 13)]) (.m (.p (.p (.a 1) (.a 0)) (.a 2)) (.a 2)) (.p (.a
    1) (.a 0)) rfl)
  have h_v35 : v35 = s64Lo x14 := (congrArg2 (· * ·) h_v1 h_r_ra).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 4)))
  have h_v36 := lo_add v36 x21 rfl h_v34 h_v35 rfl
  have h_v37 := sltu_hi v37 x21 x7 x14 rfl h_v36 h_v34 (bv64_add_sub_left x7 x14)
  have h_v38 := hi_add_to v38 (s64Hi x21) rfl h_v11 h_v37 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x21,
    s64Hi x7]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v39 : v39 = (s64Lo x17).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v40 : v40 = s64Hi x17 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v41 : v41 = s64Lo x22 := ((congrArg2 (· ||| ·) h_v40 h_v39).trans (u64_shr29_lo_hl
    x17)).trans (congrArg s64Lo (montP4_fst_eq z))
  have h_v42 : v42 = s64Hi x22 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x17)).trans (congrArg s64Hi (montP4_fst_eq z))
  have h_v43 := hi_add_to v43 ((s64Hi x18 + s64Hi x22)) rfl h_v42 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x18, s64Hi x22]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v44 := lo_add v44 x23 rfl h_v41 h_v23 rfl
  have h_v45 := sltu_hi v45 x23 x18 x22 rfl h_v44 h_v23 (bv64_add_sub_right x22 x18)
  have h_v46 := hi_add_to v46 (s64Hi x23) rfl h_v45 h_v43 (bv_expr_eq (bvEnv [s64Hi x18, s64Hi x22,
    s64Hi x23]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  let outR : Cut4Regs :=
    { r_a1 := v31, r_a3 := v44, r_a4 := v46, r_a6 := rIn.r_a6, r_ra := rIn.r_ra, r_s11 := rIn.r_s11,
      r_s2 := v17, r_s3 := rIn.r_s3, r_s4 := v15, r_s5 := v38, r_s6 := rIn.r_s6, r_s8 := v27,
      r_s9 := v36, r_t0 := v33, r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t3 := v29, r_t4 := rIn.r_t4,
      r_t5 := w 91, r_t6 := rIn.r_t6 }
  have h_or0 : v31 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))) :=
    h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 4), mL64 (montP4 z).2 (f9
    3), z (f17 7)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or1 : v44 = s64Lo (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2
    (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := h_v44.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP4 z).1, mL64 (montP1 z).2 (f9 4), mL64 (montP2 z).2 (f9 3), mL64
    (montP3 z).2 (f9 2), mL64 (montP4 z).2 (f9 1), z (f17 5)]) (.p (.a 0) (.p (.p (.p (.p (.a 5) (.a
    1)) (.a 2)) (.a 3)) (.a 4))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or2 : v46 = s64Hi (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2
    (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := h_v46.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP4 z).1, mL64 (montP1 z).2 (f9 4), mL64 (montP2 z).2 (f9 3), mL64
    (montP3 z).2 (f9 2), mL64 (montP4 z).2 (f9 1), z (f17 5)]) (.p (.a 0) (.p (.p (.p (.p (.a 5) (.a
    1)) (.a 2)) (.a 3)) (.a 4))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or3 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a6
  have h_or4 : rIn.r_ra = edL29 (f9 4) := h_r_ra; have h_or5 : rIn.r_s11 = edL29 (f9 3) := h_r_s11
  have h_or6 : v17 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_v17
  have h_or7 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_r_s3
  have h_or8 : v15 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_v15
  have h_or9 : v38 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))) :=
    h_v38
  have h_or10 : rIn.r_s6 = SCALAR_LFACTOR := h_r_s6
  have h_or11 : v27 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64
    (montP4 z).2 (f9 2))) := h_v27
  have h_or12 : v36 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))) :=
    h_v36
  have h_or13 : v33 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))) :=
    h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 4), mL64 (montP4 z).2 (f9
    3), z (f17 7)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or14 : rIn.r_t1 = edL29 (f9 1) := h_r_t1; have h_or15 : rIn.r_t2 = edL29 (f9 2) := h_r_t2
  have h_or16 : v29 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64
    (montP4 z).2 (f9 2))) := h_v29
  have h_or17 : rIn.r_t4 = edL29 (f9 0) := h_r_t4; have h_or18 : w 91 = s64Lo (z (f17 13)) := h_w91
  have h_or19 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  change outR = _
  dsimp only [outR, cut4Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19]

private theorem scalar29_mmul_seg4 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000ec6e#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a4 := st0.mach.data.regs.get .a4, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s0 := st0.mach.data.regs.get .s0, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s3 := st0.mach.data.regs.get .s3,
        r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
        r_t4 := st0.mach.data.regs.get .t4,
        r_t6 := st0.mach.data.regs.get .t6 : Cut3Regs } = cut3Canon z)
    (h_w76 : w 76 = s64Hi (z (f17 12)))
    (h_w79 : w 79 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))))
    (h_w80 : w 80 = s64Lo (z (f17 12)))
    (h_w81 : w 81 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))))
    (h_w91 : w 91 = s64Lo (z (f17 13)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 52 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000ed16#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a1 := st1.mach.data.regs.get .a1, r_a3 := st1.mach.data.regs.get .a3,
        r_a4 := st1.mach.data.regs.get .a4, r_a6 := st1.mach.data.regs.get .a6,
        r_ra := st1.mach.data.regs.get .ra, r_s11 := st1.mach.data.regs.get .s11,
        r_s2 := st1.mach.data.regs.get .s2, r_s3 := st1.mach.data.regs.get .s3,
        r_s4 := st1.mach.data.regs.get .s4, r_s5 := st1.mach.data.regs.get .s5,
        r_s6 := st1.mach.data.regs.get .s6, r_s8 := st1.mach.data.regs.get .s8,
        r_s9 := st1.mach.data.regs.get .s9, r_t0 := st1.mach.data.regs.get .t0,
        r_t1 := st1.mach.data.regs.get .t1, r_t2 := st1.mach.data.regs.get .t2,
        r_t3 := st1.mach.data.regs.get .t3, r_t4 := st1.mach.data.regs.get .t4,
        r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : Cut4Regs } = cut4Canon z := by
  intro wOut
  let rIn : Cut3Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a4 := st0.mach.data.regs.get .a4, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s0 := st0.mach.data.regs.get .s0, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s3 := st0.mach.data.regs.get .s3,
      r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t3 := st0.mach.data.regs.get .t3,
      r_t4 := st0.mach.data.regs.get .t4, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a4, .val rIn.r_a4), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val
    rIn.r_ra), (.s0, .val rIn.r_s0), (.s10, .val rIn.r_s10), (.s11, .val rIn.r_s11), (.s3, .val
    rIn.r_s3), (.s5, .val rIn.r_s5), (.s6, .val rIn.r_s6), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t3, .val rIn.r_t3), (.t4, .val rIn.r_t4), (.t6, .val
    rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg4_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut4Regs × CryptoMemV2 :=
    let rO : Cut4Regs :=
      { r_a1 := (s.regs.get .a1).eval, r_a3 := (s.regs.get .a3).eval, r_a4 := (s.regs.get .a4).eval,
        r_a6 := (s.regs.get .a6).eval, r_ra := (s.regs.get .ra).eval,
        r_s11 := (s.regs.get .s11).eval, r_s2 := (s.regs.get .s2).eval,
        r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval, r_s5 := (s.regs.get .s5).eval,
        r_s6 := (s.regs.get .s6).eval, r_s8 := (s.regs.get .s8).eval, r_s9 := (s.regs.get .s9).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t3 := (s.regs.get .t3).eval, r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut4Regs × CryptoMemV2 := (0x6000ed16#32, mulSp + 0#32, o,
    ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_4 chk_sp2b_4 ⟨0x6000ec6e#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg4_out_eq z rIn w hRegs h_w76 h_w79 h_w80 h_w81 h_w91
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut4Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a1).1, (hAg1 .a3).1, (hAg1 .a4).1, (hAg1 .a6).1, (hAg1 .ra).1, (hAg1 .s11).1, (hAg1
      .s2).1, (hAg1 .s3).1, (hAg1 .s4).1, (hAg1 .s5).1, (hAg1 .s6).1, (hAg1 .s8).1, (hAg1 .s9).1,
      (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t3).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1
      .t6).1]

private noncomputable def seg5_out (rIn : Cut4Regs) (w : Nat → BitVec 32) :
    Cut5Regs × BitVec 32 :=
  let v0 := rIn.r_a3 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_t4)
  let v3 := rIn.r_a4 + v2; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_t3 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_t0 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_s5 + v8; let v10 := rvMulhu (v1) (rIn.r_ra); let v11 := w 85 + v10
  let v12 := (v1).ushiftRight 12; let v13 := w 92 + v12; let v14 := v0 <<< 20
  let v15 := v14 + rIn.r_t5; let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v16 + v13
  let v18 := v1 * rIn.r_t4; let v19 := rIn.r_a3 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t1
  let v23 := v22 + rIn.r_s8; let v24 := if (v23).ult (rIn.r_s8) then 1#32 else 0#32
  let v25 := v5 + v24; let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_a1
  let v28 := if (v27).ult (rIn.r_a1) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := rIn.r_s9 + v30
  let v32 := if (v31).ult (rIn.r_s9) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := w 86 - w 93; let v35 := v1 * 0x0000014d#32; let v36 := v35 + v34
  let v37 := if (v36).ult (v34) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := (v19).ushiftRight 29; let v40 := v21 <<< 3; let v41 := v39 ||| v40
  let v42 := (v21).ushiftRight 29; let v43 := v42 + v25; let v44 := v41 + v23
  let v45 := if (v44).ult (v23) then 1#32 else 0#32; let v46 := v43 + v45
  let outR : Cut5Regs :=
    { r_a0 := v36, r_a2 := v46, r_a3 := v44, r_a6 := rIn.r_a6, r_a7 := 0x0000014d#32, r_ra := w 93,
      r_s1 := v27, r_s10 := v15, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s3 := rIn.r_s3,
      r_s4 := rIn.r_s4, r_s5 := v33, r_s6 := rIn.r_s6, r_s7 := v38, r_s8 := v31, r_t0 := v29,
      r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t4 := rIn.r_t4, r_t6 := rIn.r_t6 }
  (outR, v17)

private theorem seg5_out_eq (z : Fin 17 → BitVec 64) (rIn : Cut4Regs) (w : Nat → BitVec 32)
    (hR : rIn = cut4Canon z)
    (h_w85 : w 85 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))))
    (h_w86 : w 86 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14))))
    (h_w92 : w 92 = s64Hi (z (f17 13)))
    (h_w93 : w 93 = s64Lo (z (f17 14)))
    :
    seg5_out rIn w = (cut5Canon z, s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))) := by
  have h_r_a1 : rIn.r_a1 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3)))
    := congrArg Cut4Regs.r_a1 hR
  have h_r_a3 : rIn.r_a3 = s64Lo (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64
    (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := congrArg
    Cut4Regs.r_a3 hR
  have h_r_a4 : rIn.r_a4 = s64Hi (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64
    (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := congrArg
    Cut4Regs.r_a4 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg Cut4Regs.r_a6
    hR
  have h_r_ra : rIn.r_ra = edL29 (f9 4) := congrArg Cut4Regs.r_ra hR
  have h_r_s11 : rIn.r_s11 = edL29 (f9 3) := congrArg Cut4Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut4Regs.r_s2
    hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg Cut4Regs.r_s3
    hR
  have h_r_s4 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg Cut4Regs.r_s4
    hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4)))
    := congrArg Cut4Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = SCALAR_LFACTOR := congrArg Cut4Regs.r_s6 hR
  have h_r_s8 : rIn.r_s8 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
    mL64 (montP4 z).2 (f9 2))) := congrArg Cut4Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4)))
    := congrArg Cut4Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3)))
    := congrArg Cut4Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = edL29 (f9 1) := congrArg Cut4Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 2) := congrArg Cut4Regs.r_t2 hR
  have h_r_t3 : rIn.r_t3 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
    mL64 (montP4 z).2 (f9 2))) := congrArg Cut4Regs.r_t3 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 0) := congrArg Cut4Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = s64Lo (z (f17 13)) := congrArg Cut4Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = SCALAR_M29 := congrArg Cut4Regs.r_t6 hR
  let x0 := (z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))
  let x1 := ((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64
    (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x3 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x4 := (z (f17 11) + mL64 (montP3 z).2 (f9 8))
  let x5 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))
  let x6 := (z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9
    2))
  let x7 := z (f17 13); let x8 := (z (f17 9) + mL64 (montP1 z).2 (f9 8))
  let x9 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14)); let x10 := z (f17 14)
  let x11 := mL64 (montP5 z).2 (f9 0); let x12 := mL64 (montP5 z).2 (f9 1)
  let x13 := mL64 (montP5 z).2 (f9 2); let x14 := mL64 (montP5 z).2 (f9 3)
  let x15 := mL64 (montP5 z).2 (f9 4); let x16 := mL64 (montP5 z).2 (f9 8); let x17 := (x16 + x7)
  let x18 := (x1 + x11); let x19 := (x12 + x6); let x20 := (x13 + x0); let x21 := (x5 + x14)
  let x22 := (x15 + x8); let x23 := (montP5 z).1; let x24 := (x23 + x19)
  let v0 := rIn.r_a3 * rIn.r_s6; let v1 := v0 &&& rIn.r_t6; let v2 := rvMulhu (v1) (rIn.r_t4)
  let v3 := rIn.r_a4 + v2; let v4 := rvMulhu (v1) (rIn.r_t1); let v5 := rIn.r_t3 + v4
  let v6 := rvMulhu (v1) (rIn.r_t2); let v7 := rIn.r_t0 + v6; let v8 := rvMulhu (v1) (rIn.r_s11)
  let v9 := rIn.r_s5 + v8; let v10 := rvMulhu (v1) (rIn.r_ra); let v11 := w 85 + v10
  let v12 := (v1).ushiftRight 12; let v13 := w 92 + v12; let v14 := v0 <<< 20
  let v15 := v14 + rIn.r_t5; let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v16 + v13
  let v18 := v1 * rIn.r_t4; let v19 := rIn.r_a3 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t1
  let v23 := v22 + rIn.r_s8; let v24 := if (v23).ult (rIn.r_s8) then 1#32 else 0#32
  let v25 := v5 + v24; let v26 := v1 * rIn.r_t2; let v27 := v26 + rIn.r_a1
  let v28 := if (v27).ult (rIn.r_a1) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s11; let v31 := rIn.r_s9 + v30
  let v32 := if (v31).ult (rIn.r_s9) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := w 86 - w 93; let v35 := v1 * 0x0000014d#32; let v36 := v35 + v34
  let v37 := if (v36).ult (v34) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := (v19).ushiftRight 29; let v40 := v21 <<< 3; let v41 := v39 ||| v40
  let v42 := (v21).ushiftRight 29; let v43 := v42 + v25; let v44 := v41 + v23
  let v45 := if (v44).ult (v23) then 1#32 else 0#32; let v46 := v43 + v45
  have h_v0 : v0 = s64Lo ((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2
    (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a3) h_r_s6
  have h_v1 : v1 = (montP5 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t6).trans (montP5_snd_eq z).symm
  have h_v2 : v2 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_t4).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_r_a4 h_v2
  have h_v4 : v4 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_t1).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x12 + s64Hi x6)) rfl h_r_t3 h_v4 (bv_expr_eq (bvEnv [s64Hi x12,
    s64Hi x6]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_t2).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add v7 rfl h_r_t0 h_v6
  have h_v8 : v8 = s64Hi x14 := (congrArg2 rvMulhu h_v1 h_r_s11).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add_to v9 ((s64Hi x14 + s64Hi x5)) rfl h_r_s5 h_v8 (bv_expr_eq (bvEnv [s64Hi x14,
    s64Hi x5]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x15 := (congrArg2 rvMulhu h_v1 h_r_ra).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x15 + s64Hi x8)) rfl h_w85 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x15, s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x16 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p5 z)
  have h_v13 := hi_add_to v13 ((s64Hi x16 + s64Hi x7)) rfl h_w92 h_v12 (bv_expr_eq (bvEnv [s64Hi
    x16, s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v14 : v14 = s64Lo x16 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p5 z)
  have h_v15 := lo_add v15 x17 rfl h_v14 h_r_t5 rfl
  have h_v16 := sltu_hi v16 x17 x16 x7 rfl h_v15 h_v14 (bv64_add_sub_left x16 x7)
  have h_v17 := hi_add_to v17 (s64Hi x17) rfl h_v16 h_v13 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x17,
    s64Hi x7]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_t4).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x18 rfl h_r_a3 h_v18 rfl
  have h_v20 := sltu_hi v20 x18 x11 x1 rfl h_v19 h_v18 (bv64_add_sub_right x1 x11)
  have h_v21 := hi_add_to v21 (s64Hi x18) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x11,
    s64Hi x18]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v22 : v22 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_t1).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x19 rfl h_v22 h_r_s8 rfl
  have h_v24 := sltu_hi v24 x19 x6 x12 rfl h_v23 h_r_s8 (bv64_add_sub_right x12 x6)
  have h_v25 := hi_add_to v25 (s64Hi x19) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x19,
    s64Hi x6]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x13 := (congrArg2 (· * ·) h_v1 h_r_t2).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x20 rfl h_v26 h_r_a1 rfl
  have h_v28 := sltu_hi v28 x20 x0 x13 rfl h_v27 h_r_a1 (bv64_add_sub_right x13 x0)
  have h_v29 := hi_add_to v29 (s64Hi x20) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x13,
    s64Hi x20]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v30 : v30 = s64Lo x14 := (congrArg2 (· * ·) h_v1 h_r_s11).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x21 rfl h_r_s9 h_v30 rfl
  have h_v32 := sltu_hi v32 x21 x5 x14 rfl h_v31 h_r_s9 (bv64_add_sub_left x5 x14)
  have h_v33 := hi_add_to v33 (s64Hi x21) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x21,
    s64Hi x5]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v34 := lo_sub v34 x8 rfl h_w86 h_w93 (show (x9 - x10) = x8 from bv_expr_eq (bvEnv [mL64
    (montP1 z).2 (f9 8), z (f17 9), z (f17 14)]) (.m (.p (.p (.a 1) (.a 0)) (.a 2)) (.a 2)) (.p (.a
    1) (.a 0)) rfl)
  have h_v35 : v35 = s64Lo x15 := (congrArg2 (· * ·) h_v1 edL29_4_eq).trans (u64_mul_lo_s (montP5
    z).2 (edL29 (f9 4)))
  have h_v36 := lo_add v36 x22 rfl h_v35 h_v34 rfl
  have h_v37 := sltu_hi v37 x22 x8 x15 rfl h_v36 h_v34 (bv64_add_sub_right x15 x8)
  have h_v38 := hi_add_to v38 (s64Hi x22) rfl h_v11 h_v37 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x22,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v39 : v39 = (s64Lo x18).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v40 : v40 = s64Hi x18 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v41 : v41 = s64Lo x23 := ((congrArg2 (· ||| ·) h_v39 h_v40).trans (u64_shr29_lo_lh
    x18)).trans (congrArg s64Lo (montP5_fst_eq z))
  have h_v42 : v42 = s64Hi x23 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x18)).trans (congrArg s64Hi (montP5_fst_eq z))
  have h_v43 := hi_add_to v43 ((s64Hi x19 + s64Hi x23)) rfl h_v42 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x19, s64Hi x23]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v44 := lo_add v44 x24 rfl h_v41 h_v23 rfl
  have h_v45 := sltu_hi v45 x24 x19 x23 rfl h_v44 h_v23 (bv64_add_sub_right x23 x19)
  have h_v46 := hi_add_to v46 (s64Hi x24) rfl h_v43 h_v45 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x23,
    s64Hi x24]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : Cut5Regs :=
    { r_a0 := v36, r_a2 := v46, r_a3 := v44, r_a6 := rIn.r_a6, r_a7 := 0x0000014d#32, r_ra := w 93,
      r_s1 := v27, r_s10 := v15, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s3 := rIn.r_s3,
      r_s4 := rIn.r_s4, r_s5 := v33, r_s6 := rIn.r_s6, r_s7 := v38, r_s8 := v31, r_t0 := v29,
      r_t1 := rIn.r_t1, r_t2 := rIn.r_t2, r_t4 := rIn.r_t4, r_t6 := rIn.r_t6 }
  have h_or0 : v36 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))) :=
    h_v36.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9
    4), z (f17 9)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or1 : v46 = s64Hi (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2
    (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := h_v46.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP5 z).1, mL64 (montP2 z).2 (f9 4), mL64 (montP3 z).2 (f9 3), mL64
    (montP4 z).2 (f9 2), mL64 (montP5 z).2 (f9 1), z (f17 6)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or2 : v44 = s64Lo (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2
    (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := h_v44.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP5 z).1, mL64 (montP2 z).2 (f9 4), mL64 (montP3 z).2 (f9 3), mL64
    (montP4 z).2 (f9 2), mL64 (montP5 z).2 (f9 1), z (f17 6)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or3 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a6
  have h_or4 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or5 : w 93 = s64Lo (z (f17 14)) := h_w93
  have h_or6 : v27 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64
    (montP5 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9
    4), mL64 (montP4 z).2 (f9 3), mL64 (montP5 z).2 (f9 2), z (f17 7)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or7 : v15 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_v15.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), z (f17 13)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or8 : rIn.r_s11 = edL29 (f9 3) := h_r_s11
  have h_or9 : rIn.r_s2 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s2
  have h_or10 : rIn.r_s3 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_r_s3
  have h_or11 : rIn.r_s4 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s4
  have h_or12 : v33 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3))) := h_v33
  have h_or13 : rIn.r_s6 = SCALAR_LFACTOR := h_r_s6
  have h_or14 : v38 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))) :=
    h_v38.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9
    4), z (f17 9)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or15 : v31 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3))) := h_v31
  have h_or16 : v29 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64
    (montP5 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9
    4), mL64 (montP4 z).2 (f9 3), mL64 (montP5 z).2 (f9 2), z (f17 7)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or17 : rIn.r_t1 = edL29 (f9 1) := h_r_t1; have h_or18 : rIn.r_t2 = edL29 (f9 2) := h_r_t2
  have h_or19 : rIn.r_t4 = edL29 (f9 0) := h_r_t4; have h_or20 : rIn.r_t6 = SCALAR_M29 := h_r_t6
  have h_sw0 : v17 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_v17.trans (congrArg s64Hi
      (bv_expr_eq (bvEnv [mL64 (montP5 z).2 (f9 8), z (f17 13)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a
      0)) rfl))
  change (outR, v17) = _
  dsimp only [outR, cut5Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19, h_or20, h_sw0]

private theorem scalar29_mmul_seg5 (env : MmioEnv 32) (st0 : MmioState 32) (frame : Mem 32 → Prop)
    (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6000ed16#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 120 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w).asSep ⋆ frame)
    (hRegs :
      { r_a1 := st0.mach.data.regs.get .a1, r_a3 := st0.mach.data.regs.get .a3,
        r_a4 := st0.mach.data.regs.get .a4, r_a6 := st0.mach.data.regs.get .a6,
        r_ra := st0.mach.data.regs.get .ra, r_s11 := st0.mach.data.regs.get .s11,
        r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
        r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
        r_s6 := st0.mach.data.regs.get .s6, r_s8 := st0.mach.data.regs.get .s8,
        r_s9 := st0.mach.data.regs.get .s9, r_t0 := st0.mach.data.regs.get .t0,
        r_t1 := st0.mach.data.regs.get .t1, r_t2 := st0.mach.data.regs.get .t2,
        r_t3 := st0.mach.data.regs.get .t3, r_t4 := st0.mach.data.regs.get .t4,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : Cut4Regs } = cut4Canon z)
    (h_w85 : w 85 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))))
    (h_w86 : w 86 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14))))
    (h_w92 : w 92 = s64Hi (z (f17 13)))
    (h_w93 : w 93 = s64Lo (z (f17 14)))
    :
    let wOut : Nat → BitVec 32 := (wUpd w 92 (s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 53 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6000edbe#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a2 := st1.mach.data.regs.get .a2,
        r_a3 := st1.mach.data.regs.get .a3, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s1 := st1.mach.data.regs.get .s1, r_s10 := st1.mach.data.regs.get .s10,
        r_s11 := st1.mach.data.regs.get .s11, r_s2 := st1.mach.data.regs.get .s2,
        r_s3 := st1.mach.data.regs.get .s3, r_s4 := st1.mach.data.regs.get .s4,
        r_s5 := st1.mach.data.regs.get .s5, r_s6 := st1.mach.data.regs.get .s6,
        r_s7 := st1.mach.data.regs.get .s7, r_s8 := st1.mach.data.regs.get .s8,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t4 := st1.mach.data.regs.get .t4,
        r_t6 := st1.mach.data.regs.get .t6 : Cut5Regs } = cut5Canon z := by
  intro wOut
  let rIn : Cut4Regs :=
    { r_a1 := st0.mach.data.regs.get .a1, r_a3 := st0.mach.data.regs.get .a3,
      r_a4 := st0.mach.data.regs.get .a4, r_a6 := st0.mach.data.regs.get .a6,
      r_ra := st0.mach.data.regs.get .ra, r_s11 := st0.mach.data.regs.get .s11,
      r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
      r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
      r_s6 := st0.mach.data.regs.get .s6, r_s8 := st0.mach.data.regs.get .s8,
      r_s9 := st0.mach.data.regs.get .s9, r_t0 := st0.mach.data.regs.get .t0,
      r_t1 := st0.mach.data.regs.get .t1, r_t2 := st0.mach.data.regs.get .t2,
      r_t3 := st0.mach.data.regs.get .t3, r_t4 := st0.mach.data.regs.get .t4,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 120 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a1, .val rIn.r_a1), (.a3,
    .val rIn.r_a3), (.a4, .val rIn.r_a4), (.a6, .val rIn.r_a6), (.ra, .val rIn.r_ra), (.s11, .val
    rIn.r_s11), (.s2, .val rIn.r_s2), (.s3, .val rIn.r_s3), (.s4, .val rIn.r_s4), (.s5, .val
    rIn.r_s5), (.s6, .val rIn.r_s6), (.s8, .val rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val
    rIn.r_t0), (.t1, .val rIn.r_t1), (.t2, .val rIn.r_t2), (.t3, .val rIn.r_t3), (.t4, .val
    rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := seg5_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × Cut5Regs × CryptoMemV2 :=
    let rO : Cut5Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a2 := (s.regs.get .a2).eval, r_a3 := (s.regs.get .a3).eval,
        r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval,
        r_s1 := (s.regs.get .s1).eval, r_s10 := (s.regs.get .s10).eval,
        r_s11 := (s.regs.get .s11).eval, r_s2 := (s.regs.get .s2).eval,
        r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval, r_s5 := (s.regs.get .s5).eval,
        r_s6 := (s.regs.get .s6).eval, r_s7 := (s.regs.get .s7).eval, r_s8 := (s.regs.get .s8).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t4 := (s.regs.get .t4).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × Cut5Regs × CryptoMemV2 := (0x6000edbe#32, mulSp + 0#32, o.1,
    ⟨.word mulSp 120 (wUpd w 92 (o.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_sp2b_5 chk_sp2b_5 ⟨0x6000ed16#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := seg5_out_eq z rIn w hRegs h_w85 h_w86 h_w92 h_w93
  have hMemEq : cs1.mem = exp.2.2.2 := congrArg (fun x => x.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd w 92 (o.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.1 = cut5Canon z := by
    exact (congrArg (fun x => x.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a2).1, (hAg1 .a3).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1
      .s1).1, (hAg1 .s10).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s3).1, (hAg1 .s4).1, (hAg1 .s5).1,
      (hAg1 .s6).1, (hAg1 .s7).1, (hAg1 .s8).1, (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1
      .t4).1, (hAg1 .t6).1]

/-! ## 3. Chained Stage-2B Theorem (`0x6000_ea12..0x6000edbe`, `296` `Boot0Steps`) -/

/-- Exact flat-stack function after Stage 2B (`seg 1..5`, `6` stack writes on `w717`). -/
@[expose] def scalarW1013 (z : Fin 17 → BitVec 64) (w717 : Nat → BitVec 32) :
    Nat → BitVec 32 :=
  (wUpd (wUpd (wUpd (wUpd (wUpd (wUpd w717 79 (s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))))) 86
    (s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14))))) 85 (s64Hi ((z (f17 9) + mL64
    (montP1 z).2 (f9 8))))) 87 (s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))))) 89 (s64Lo ((z (f17
    11) + mL64 (montP3 z).2 (f9 8))))) 92 (s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))))

/-- **Stage-2B Machine-Code Theorem (`scalar29_mmul_phase2b_correct`, `296` `Boot0Steps`):**
Executes `0x6000_ea12..0x6000edbe` (`seg 1..5`, Montgomery steps `n_1..n_5`) directly on
`bao1x-boot0.img`, leaving flat stack `scalarW1013 z w717` and all `21` live registers in
`cut5Canon z`! -/
theorem scalar29_mmul_phase2b_correct (env : MmioEnv 32) (st717 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp pOut : BitVec 32) (w717 : Nat → BitVec 32)
    (P : Fin 65 → BitVec 64)
    (hPc717 : st717.mach.pc = pc64 0x6000_ea12#32)
    (hSp717 : st717.mach.data.regs.get .sp = mulSp)
    (hWV717 : (CryptoRegionV2.word mulSp 120 w717).Valid)
    (hMem717 : st717.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w717).asSep ⋆ frame)
    (hRegs717 :
      { r_a1 := st717.mach.data.regs.get .a1, r_a6 := st717.mach.data.regs.get .a6,
        r_ra := st717.mach.data.regs.get .ra, r_s10 := st717.mach.data.regs.get .s10,
        r_s11 := st717.mach.data.regs.get .s11, r_s2 := st717.mach.data.regs.get .s2,
        r_s4 := st717.mach.data.regs.get .s4, r_s6 := st717.mach.data.regs.get .s6,
        r_s7 := st717.mach.data.regs.get .s7, r_s8 := st717.mach.data.regs.get .s8,
        r_s9 := st717.mach.data.regs.get .s9, r_t0 := st717.mach.data.regs.get .t0,
        r_t1 := st717.mach.data.regs.get .t1, r_t3 := st717.mach.data.regs.get .t3,
        r_t5 := st717.mach.data.regs.get .t5, r_t6 := st717.mach.data.regs.get .t6
        : Scalar717Regs } = (scalarP2ACanon P pOut).regs)
    (hSpA717 :
      { w_45 := w717 45, w_46 := w717 46, w_54 := w717 54, w_55 := w717 55,
        w_57 := w717 57, w_60 := w717 60, w_61 := w717 61, w_63 := w717 63,
        w_66 := w717 66, w_73 := w717 73, w_75 := w717 75, w_76 := w717 76,
        w_78 := w717 78, w_80 := w717 80, w_81 := w717 81, w_82 := w717 82
        : Scalar717SpA } = (scalarP2ACanon P pOut).spA)
    (hSpB717 :
      { w_83 := w717 83, w_84 := w717 84, w_85 := w717 85, w_86 := w717 86,
        w_87 := w717 87, w_88 := w717 88, w_89 := w717 89, w_90 := w717 90,
        w_91 := w717 91, w_92 := w717 92, w_93 := w717 93, w_94 := w717 94,
        w_95 := w717 95, w_96 := w717 96, w_97 := w717 97
        : Scalar717SpB } = (scalarP2ACanon P pOut).spB) :
    let z := scalarKaratsubaRecombine P
    ∃ st1013 : MmioState 32,
      Boot0Steps env 296 st717 st1013 ∧ st1013.mmioLog = st717.mmioLog ∧
      st1013.mach.pc = pc64 0x6000edbe#32 ∧ st1013.mach.data.regs.get .sp = mulSp ∧
      (st1013.mach.data.dmem =⋆
        (CryptoRegionV2.word mulSp 120 (scalarW1013 z w717)).asSep ⋆ frame) ∧
      { r_a0 := st1013.mach.data.regs.get .a0, r_a2 := st1013.mach.data.regs.get .a2,
        r_a3 := st1013.mach.data.regs.get .a3, r_a6 := st1013.mach.data.regs.get .a6,
        r_a7 := st1013.mach.data.regs.get .a7, r_ra := st1013.mach.data.regs.get .ra,
        r_s1 := st1013.mach.data.regs.get .s1, r_s10 := st1013.mach.data.regs.get .s10,
        r_s11 := st1013.mach.data.regs.get .s11, r_s2 := st1013.mach.data.regs.get .s2,
        r_s3 := st1013.mach.data.regs.get .s3, r_s4 := st1013.mach.data.regs.get .s4,
        r_s5 := st1013.mach.data.regs.get .s5, r_s6 := st1013.mach.data.regs.get .s6,
        r_s7 := st1013.mach.data.regs.get .s7, r_s8 := st1013.mach.data.regs.get .s8,
        r_t0 := st1013.mach.data.regs.get .t0, r_t1 := st1013.mach.data.regs.get .t1,
        r_t2 := st1013.mach.data.regs.get .t2, r_t4 := st1013.mach.data.regs.get .t4,
        r_t6 := st1013.mach.data.regs.get .t6 : Cut5Regs } = cut5Canon z := by
  intro z
  obtain ⟨stS1, hBS1, hLS1, hPcS1, hSpS1, hMemS1, hRegS1⟩ :=
    scalar29_mmul_seg1 env st717 frame mulSp w717 P hPc717 hSp717 hWV717 hMem717 hRegs717 (congrArg
      Scalar717SpA.w_45 hSpA717) (congrArg Scalar717SpA.w_46 hSpA717) (congrArg Scalar717SpA.w_54
      hSpA717) (congrArg Scalar717SpA.w_55 hSpA717) (congrArg Scalar717SpA.w_57 hSpA717) (congrArg
      Scalar717SpA.w_60 hSpA717) (congrArg Scalar717SpA.w_61 hSpA717) (congrArg Scalar717SpA.w_63
      hSpA717) (congrArg Scalar717SpA.w_82 hSpA717) (congrArg Scalar717SpB.w_83 hSpB717) (congrArg
      Scalar717SpB.w_84 hSpB717) (congrArg Scalar717SpB.w_85 hSpB717) (congrArg Scalar717SpB.w_86
      hSpB717) (congrArg Scalar717SpB.w_87 hSpB717) (congrArg Scalar717SpB.w_91 hSpB717) (congrArg
      Scalar717SpB.w_93 hSpB717) (congrArg Scalar717SpB.w_94 hSpB717)
  let wS1 : Nat → BitVec 32 := (wUpd (wUpd (wUpd w717 79 (s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9
    8))))) 86 (s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + z (f17 14))))) 85 (s64Hi ((z (f17 9) +
    mL64 (montP1 z).2 (f9 8)))))
  obtain ⟨stS2, hBS2, hLS2, hPcS2, hSpS2, hMemS2, hRegS2⟩ :=
    scalar29_mmul_seg2 env stS1 frame mulSp wS1 z hPcS1 hSpS1 hWV717 hMemS1 hRegS1 (congrArg
      Scalar717SpA.w_66 hSpA717) (congrArg Scalar717SpA.w_73 hSpA717)
  let wS2 : Nat → BitVec 32 := (wUpd wS1 87 (s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8)))))
  obtain ⟨stS3, hBS3, hLS3, hPcS3, hSpS3, hMemS3, hRegS3⟩ :=
    scalar29_mmul_seg3 env stS2 frame mulSp wS2 z hPcS2 hSpS2 hWV717 hMemS2 hRegS2 (congrArg
      Scalar717SpA.w_75 hSpA717) (congrArg Scalar717SpA.w_78 hSpA717) (congrArg Scalar717SpB.w_89
      hSpB717)
  let wS3 : Nat → BitVec 32 := (wUpd wS2 89 (s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8)))))
  obtain ⟨stS4, hBS4, hLS4, hPcS4, hSpS4, hMemS4, hRegS4⟩ :=
    scalar29_mmul_seg4 env stS3 frame mulSp wS3 z hPcS3 hSpS3 hWV717 hMemS3 hRegS3 (congrArg
      Scalar717SpA.w_76 hSpA717) rfl (congrArg Scalar717SpA.w_80 hSpA717) (congrArg
      Scalar717SpA.w_81 hSpA717) (congrArg Scalar717SpB.w_91 hSpB717)
  let wS4 := wS3
  obtain ⟨stS5, hBS5, hLS5, hPcS5, hSpS5, hMemS5, hRegS5⟩ :=
    scalar29_mmul_seg5 env stS4 frame mulSp wS4 z hPcS4 hSpS4 hWV717 hMemS4 hRegS4 rfl rfl (congrArg
      Scalar717SpB.w_92 hSpB717) (congrArg Scalar717SpB.w_93 hSpB717)
  let wS5 : Nat → BitVec 32 := (wUpd wS4 92 (s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))))
  exact ⟨stS5, (((hBS1.trans hBS2).trans hBS3).trans hBS4).trans hBS5,
    by rw [hLS5, hLS4, hLS3, hLS2, hLS1], hPcS5, hSpS5, hMemS5, hRegS5⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.scalar29_mmul_phase2b_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar29_mmul_phase2b_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
