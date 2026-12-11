/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase2A

/-!
# Phase-2B Tier 2D (Part 3): `InternalSignature::try_from` Stage 2B (`0x6001_26ce..0x600129fe`,
`260` insns = Montgomery Steps `n_2..n_6`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase2B`)
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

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

private noncomputable def tr_stf_p2b_1 : List (BitVec 32 × Nat × Operation) := [
  (0x600126ce#32, 4, .MUL .a7 .a0 .s11), (0x600126d2#32, 2, .ADD .t3 .x0 .t5),
  (0x600126d4#32, 4, .AND .s0 .a7 .t5), (0x600126d8#32, 4, .LW .t6 ⟨.sp, (.int64 316)⟩),
  (0x600126dc#32, 4, .MULHU .a1 .s0 .t6), (0x600126e0#32, 4, .ADD .s4 .a1 .a3),
  (0x600126e4#32, 2, .ADD .t5 .x0 .t2), (0x600126e6#32, 4, .MULHU .a3 .s0 .t2),
  (0x600126ea#32, 2, .ADD .s10 .s10 .a3), (0x600126ec#32, 4, .MULHU .a3 .s0 .ra),
  (0x600126f0#32, 2, .ADD .s3 .s3 .a3), (0x600126f2#32, 4, .MULHU .a3 .s0 .s9),
  (0x600126f6#32, 2, .ADD .t1 .t1 .a3), (0x600126f8#32, 4, .ADDI .a3 .x0 (.int64 333)),
  (0x600126fc#32, 4, .MULHU .a3 .s0 .a3), (0x60012700#32, 2, .LW .t4 ⟨.sp, (.int64 200)⟩),
  (0x60012702#32, 2, .ADD .t4 .t4 .a3), (0x60012704#32, 4, .SRLI .s1 .s0 12),
  (0x60012708#32, 4, .LW .a6 ⟨.sp, (.int64 292)⟩), (0x6001270c#32, 2, .ADD .a6 .a6 .s1),
  (0x6001270e#32, 4, .SUB .a5 .s6 .t0), (0x60012712#32, 2, .SLLI .a7 .a7 20),
  (0x60012714#32, 2, .ADD .a7 .a7 .a5), (0x60012716#32, 4, .SLTU .a5 .a7 .a5),
  (0x6001271a#32, 2, .ADD .a6 .a6 .a5), (0x6001271c#32, 4, .MUL .a5 .s0 .t6),
  (0x60012720#32, 2, .ADD .a0 .a0 .a5), (0x60012722#32, 4, .SLTU .a5 .a0 .a5),
  (0x60012726#32, 4, .ADD .t2 .s4 .a5), (0x6001272a#32, 4, .MUL .a5 .s0 .t5),
  (0x6001272e#32, 2, .ADD .a5 .a5 .a2), (0x60012730#32, 4, .SLTU .a2 .a5 .a2),
  (0x60012734#32, 2, .ADD .a2 .a2 .s10), (0x60012736#32, 4, .MUL .s1 .s0 .ra),
  (0x6001273a#32, 2, .ADD .s1 .s1 .a4), (0x6001273c#32, 4, .SLTU .a4 .s1 .a4),
  (0x60012740#32, 2, .ADD .s3 .s3 .a4), (0x60012742#32, 4, .MUL .a3 .s0 .s9),
  (0x60012746#32, 4, .ADD .s6 .s2 .a3), (0x6001274a#32, 4, .SLTU .a4 .s6 .s2),
  (0x6001274e#32, 2, .ADD .t1 .t1 .a4), (0x60012750#32, 4, .ADDI .t0 .x0 (.int64 333)),
  (0x60012754#32, 4, .MUL .s0 .s0 .t0), (0x60012758#32, 2, .LW .a1 ⟨.sp, (.int64 204)⟩),
  (0x6001275a#32, 2, .ADD .s0 .s0 .a1), (0x6001275c#32, 4, .SLTU .a4 .s0 .a1),
  (0x60012760#32, 2, .ADD .t4 .t4 .a4), (0x60012762#32, 2, .SRLI .a0 .a0 29),
  (0x60012764#32, 4, .SLLI .a1 .t2 3), (0x60012768#32, 2, .OR .a0 .a0 .a1),
  (0x6001276a#32, 4, .SRLI .a1 .t2 29), (0x6001276e#32, 2, .ADD .a1 .a1 .a2),
  (0x60012770#32, 2, .ADD .a0 .a0 .a5), (0x60012772#32, 4, .SLTU .a2 .a0 .a5),
  (0x60012776#32, 2, .ADD .a1 .a1 .a2)
] -- 55 insns

private noncomputable def tr_stf_p2b_2 : List (BitVec 32 × Nat × Operation) := [
  (0x60012778#32, 4, .MUL .a2 .a0 .s11), (0x6001277c#32, 2, .ADD .s2 .x0 .t3),
  (0x6001277e#32, 4, .AND .a3 .a2 .t3), (0x60012782#32, 4, .MULHU .a4 .a3 .t6),
  (0x60012786#32, 2, .ADD .a1 .a1 .a4), (0x60012788#32, 4, .MULHU .a4 .a3 .t5),
  (0x6001278c#32, 2, .ADD .s3 .s3 .a4), (0x6001278e#32, 4, .MULHU .a4 .a3 .ra),
  (0x60012792#32, 2, .ADD .t1 .t1 .a4), (0x60012794#32, 4, .MULHU .a4 .a3 .s9),
  (0x60012798#32, 2, .ADD .t4 .t4 .a4), (0x6001279a#32, 4, .MULHU .a4 .a3 .t0),
  (0x6001279e#32, 4, .ADDI .t0 .x0 (.int64 333)), (0x600127a2#32, 4, .LW .a5 ⟨.sp, (.int64 320)⟩),
  (0x600127a6#32, 4, .ADD .t3 .a5 .a4), (0x600127aa#32, 4, .SRLI .a5 .a3 12),
  (0x600127ae#32, 4, .LW .a4 ⟨.sp, (.int64 264)⟩), (0x600127b2#32, 2, .ADD .a5 .a5 .a4),
  (0x600127b4#32, 2, .SLLI .a2 .a2 20), (0x600127b6#32, 4, .LW .a4 ⟨.sp, (.int64 268)⟩),
  (0x600127ba#32, 2, .ADD .a2 .a2 .a4), (0x600127bc#32, 4, .SW .a2 ⟨.sp, (.int64 320)⟩),
  (0x600127c0#32, 4, .SLTU .s4 .a2 .a4), (0x600127c4#32, 2, .ADD .s4 .s4 .a5),
  (0x600127c6#32, 4, .MUL .a5 .a3 .t6), (0x600127ca#32, 2, .ADD .a0 .a0 .a5),
  (0x600127cc#32, 4, .SLTU .a5 .a0 .a5), (0x600127d0#32, 2, .ADD .a1 .a1 .a5),
  (0x600127d2#32, 4, .MUL .a5 .a3 .t5), (0x600127d6#32, 2, .ADD .a5 .a5 .s1),
  (0x600127d8#32, 4, .SLTU .a2 .a5 .s1), (0x600127dc#32, 2, .ADD .s3 .s3 .a2),
  (0x600127de#32, 4, .MUL .s1 .a3 .ra), (0x600127e2#32, 2, .ADD .s1 .s1 .s6),
  (0x600127e4#32, 4, .SLTU .a2 .s1 .s6), (0x600127e8#32, 2, .ADD .t1 .t1 .a2),
  (0x600127ea#32, 4, .MUL .a2 .a3 .s9), (0x600127ee#32, 4, .ADD .t2 .s0 .a2),
  (0x600127f2#32, 4, .SLTU .s0 .t2 .s0), (0x600127f6#32, 2, .ADD .t4 .t4 .s0),
  (0x600127f8#32, 4, .MUL .s0 .a3 .t0), (0x600127fc#32, 2, .LW .a2 ⟨.sp, (.int64 240)⟩),
  (0x600127fe#32, 2, .ADD .s0 .s0 .a2), (0x60012800#32, 4, .SLTU .a3 .s0 .a2),
  (0x60012804#32, 2, .ADD .a3 .a3 .t3), (0x60012806#32, 2, .SRLI .a0 .a0 29),
  (0x60012808#32, 4, .SLLI .a4 .a1 3), (0x6001280c#32, 2, .OR .a0 .a0 .a4),
  (0x6001280e#32, 2, .SRLI .a1 .a1 29), (0x60012810#32, 2, .ADD .a1 .a1 .s3),
  (0x60012812#32, 2, .ADD .a0 .a0 .a5), (0x60012814#32, 4, .SLTU .a4 .a0 .a5),
  (0x60012818#32, 2, .ADD .a1 .a1 .a4)
] -- 53 insns

private noncomputable def tr_stf_p2b_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6001281a#32, 4, .MUL .a4 .a0 .s11), (0x6001281e#32, 4, .AND .a5 .a4 .s2),
  (0x60012822#32, 4, .MULHU .a2 .a5 .t6), (0x60012826#32, 2, .ADD .a1 .a1 .a2),
  (0x60012828#32, 4, .MULHU .a2 .a5 .t5), (0x6001282c#32, 2, .ADD .t1 .t1 .a2),
  (0x6001282e#32, 4, .MULHU .a2 .a5 .ra), (0x60012832#32, 2, .ADD .t4 .t4 .a2),
  (0x60012834#32, 4, .MULHU .a2 .a5 .s9), (0x60012838#32, 4, .ADD .t3 .a3 .a2),
  (0x6001283c#32, 4, .MULHU .a3 .a5 .t0), (0x60012840#32, 4, .LW .t0 ⟨.sp, (.int64 304)⟩),
  (0x60012844#32, 2, .ADD .t0 .t0 .a3), (0x60012846#32, 4, .SRLI .a3 .a5 12),
  (0x6001284a#32, 4, .LW .a2 ⟨.sp, (.int64 284)⟩), (0x6001284e#32, 2, .ADD .a3 .a3 .a2),
  (0x60012850#32, 2, .SLLI .a4 .a4 20), (0x60012852#32, 4, .LW .a2 ⟨.sp, (.int64 272)⟩),
  (0x60012856#32, 2, .ADD .a4 .a4 .a2), (0x60012858#32, 4, .SW .a4 ⟨.sp, (.int64 304)⟩),
  (0x6001285c#32, 4, .SLTU .s5 .a4 .a2), (0x60012860#32, 2, .ADD .s5 .s5 .a3),
  (0x60012862#32, 4, .MUL .a3 .a5 .t6), (0x60012866#32, 4, .ADD .a4 .a3 .a0),
  (0x6001286a#32, 4, .SLTU .a0 .a4 .a3), (0x6001286e#32, 4, .ADD .s3 .a1 .a0),
  (0x60012872#32, 4, .MUL .a1 .a5 .t5), (0x60012876#32, 2, .ADD .a1 .a1 .s1),
  (0x60012878#32, 4, .SLTU .a3 .a1 .s1), (0x6001287c#32, 2, .ADD .t1 .t1 .a3),
  (0x6001287e#32, 4, .MUL .s1 .a5 .ra), (0x60012882#32, 2, .ADD .s1 .s1 .t2),
  (0x60012884#32, 4, .SLTU .a3 .s1 .t2), (0x60012888#32, 2, .ADD .t4 .t4 .a3),
  (0x6001288a#32, 4, .MUL .a3 .a5 .s9), (0x6001288e#32, 4, .ADD .s6 .s0 .a3),
  (0x60012892#32, 4, .SLTU .s0 .s6 .s0), (0x60012896#32, 4, .ADD .t2 .t3 .s0),
  (0x6001289a#32, 4, .LW .s10 ⟨.sp, (.int64 336)⟩), (0x6001289e#32, 4, .LW .a0 ⟨.sp, (.int64 296)⟩),
  (0x600128a2#32, 4, .SUB .a2 .a0 .s10), (0x600128a6#32, 4, .ADDI .s0 .x0 (.int64 333)),
  (0x600128aa#32, 4, .MUL .a5 .a5 .s0), (0x600128ae#32, 2, .ADD .a5 .a5 .a2),
  (0x600128b0#32, 4, .SLTU .a2 .a5 .a2), (0x600128b4#32, 2, .ADD .t0 .t0 .a2),
  (0x600128b6#32, 2, .SRLI .a4 .a4 29), (0x600128b8#32, 4, .SLLI .a0 .s3 3),
  (0x600128bc#32, 2, .OR .a0 .a0 .a4), (0x600128be#32, 4, .SRLI .a4 .s3 29),
  (0x600128c2#32, 2, .ADD .a4 .a4 .t1), (0x600128c4#32, 2, .ADD .a0 .a0 .a1),
  (0x600128c6#32, 4, .SLTU .a1 .a0 .a1), (0x600128ca#32, 2, .ADD .a1 .a1 .a4)
] -- 54 insns

private noncomputable def tr_stf_p2b_4 : List (BitVec 32 × Nat × Operation) := [
  (0x600128cc#32, 4, .MUL .a4 .a0 .s11), (0x600128d0#32, 4, .AND .a3 .a4 .s2),
  (0x600128d4#32, 4, .MULHU .a2 .a3 .t6), (0x600128d8#32, 2, .ADD .a1 .a1 .a2),
  (0x600128da#32, 4, .MULHU .a2 .a3 .t5), (0x600128de#32, 4, .ADD .s3 .t4 .a2),
  (0x600128e2#32, 4, .MULHU .a2 .a3 .ra), (0x600128e6#32, 2, .ADD .t2 .t2 .a2),
  (0x600128e8#32, 4, .MULHU .a2 .a3 .s9), (0x600128ec#32, 2, .ADD .t0 .t0 .a2),
  (0x600128ee#32, 4, .MULHU .a2 .a3 .s0), (0x600128f2#32, 4, .ADDI .t4 .x0 (.int64 333)),
  (0x600128f6#32, 2, .ADD .s8 .s8 .a2), (0x600128f8#32, 4, .SRLI .s0 .a3 12),
  (0x600128fc#32, 4, .LW .t1 ⟨.sp, (.int64 352)⟩), (0x60012900#32, 2, .ADD .t1 .t1 .s0),
  (0x60012902#32, 2, .SLLI .a4 .a4 20), (0x60012904#32, 2, .ADD .s10 .s10 .a4),
  (0x60012906#32, 4, .SW .s10 ⟨.sp, (.int64 352)⟩), (0x6001290a#32, 4, .SLTU .a4 .s10 .a4),
  (0x6001290e#32, 2, .ADD .t1 .t1 .a4), (0x60012910#32, 4, .MUL .a4 .a3 .t6),
  (0x60012914#32, 2, .ADD .a0 .a0 .a4), (0x60012916#32, 4, .SLTU .a4 .a0 .a4),
  (0x6001291a#32, 4, .ADD .s10 .a1 .a4), (0x6001291e#32, 4, .MUL .a4 .a3 .t5),
  (0x60012922#32, 2, .ADD .a4 .a4 .s1), (0x60012924#32, 4, .SLTU .s0 .a4 .s1),
  (0x60012928#32, 2, .ADD .s0 .s0 .s3), (0x6001292a#32, 4, .MUL .s1 .a3 .ra),
  (0x6001292e#32, 2, .ADD .s1 .s1 .s6), (0x60012930#32, 4, .SLTU .a2 .s1 .s6),
  (0x60012934#32, 2, .ADD .t2 .t2 .a2), (0x60012936#32, 4, .MUL .a2 .a3 .s9),
  (0x6001293a#32, 4, .ADD .s3 .a5 .a2), (0x6001293e#32, 4, .SLTU .a5 .s3 .a5),
  (0x60012942#32, 2, .ADD .t0 .t0 .a5), (0x60012944#32, 4, .MUL .a3 .a3 .t4),
  (0x60012948#32, 4, .LW .a1 ⟨.sp, (.int64 300)⟩), (0x6001294c#32, 2, .ADD .a3 .a3 .a1),
  (0x6001294e#32, 4, .SLTU .a5 .a3 .a1), (0x60012952#32, 2, .ADD .s8 .s8 .a5),
  (0x60012954#32, 2, .SRLI .a0 .a0 29), (0x60012956#32, 4, .SLLI .a1 .s10 3),
  (0x6001295a#32, 2, .OR .a0 .a0 .a1), (0x6001295c#32, 4, .SRLI .a1 .s10 29),
  (0x60012960#32, 2, .ADD .a1 .a1 .s0), (0x60012962#32, 2, .ADD .a0 .a0 .a4),
  (0x60012964#32, 4, .SLTU .a4 .a0 .a4), (0x60012968#32, 2, .ADD .a1 .a1 .a4)
] -- 50 insns

private noncomputable def tr_stf_p2b_5 : List (BitVec 32 × Nat × Operation) := [
  (0x6001296a#32, 4, .MUL .a4 .a0 .s11), (0x6001296e#32, 4, .AND .a2 .a4 .s2),
  (0x60012972#32, 4, .MULHU .a5 .a2 .t6), (0x60012976#32, 2, .ADD .a1 .a1 .a5),
  (0x60012978#32, 4, .MULHU .a5 .a2 .t5), (0x6001297c#32, 2, .ADD .t2 .t2 .a5),
  (0x6001297e#32, 4, .MULHU .a5 .a2 .ra), (0x60012982#32, 4, .ADD .t3 .t0 .a5),
  (0x60012986#32, 4, .MULHU .a5 .a2 .s9), (0x6001298a#32, 2, .ADD .s8 .s8 .a5),
  (0x6001298c#32, 4, .MULHU .a5 .a2 .t4), (0x60012990#32, 2, .ADD .a6 .a6 .a5),
  (0x60012992#32, 4, .SRLI .s0 .a2 12), (0x60012996#32, 4, .LW .t0 ⟨.sp, (.int64 340)⟩),
  (0x6001299a#32, 2, .ADD .t0 .t0 .s0), (0x6001299c#32, 2, .SLLI .a4 .a4 20),
  (0x6001299e#32, 4, .LW .s6 ⟨.sp, (.int64 328)⟩), (0x600129a2#32, 2, .ADD .s6 .s6 .a4),
  (0x600129a4#32, 4, .SLTU .a4 .s6 .a4), (0x600129a8#32, 2, .ADD .t0 .t0 .a4),
  (0x600129aa#32, 4, .MUL .a4 .a2 .t6), (0x600129ae#32, 2, .ADD .a0 .a0 .a4),
  (0x600129b0#32, 4, .SLTU .a4 .a0 .a4), (0x600129b4#32, 4, .ADD .s10 .a1 .a4),
  (0x600129b8#32, 4, .MUL .a4 .a2 .t5), (0x600129bc#32, 2, .ADD .a4 .a4 .s1),
  (0x600129be#32, 4, .SLTU .s1 .a4 .s1), (0x600129c2#32, 2, .ADD .t2 .t2 .s1),
  (0x600129c4#32, 4, .MUL .s1 .a2 .ra), (0x600129c8#32, 2, .ADD .s1 .s1 .s3),
  (0x600129ca#32, 4, .SLTU .s0 .s1 .s3), (0x600129ce#32, 2, .ADD .t3 .t3 .s0),
  (0x600129d0#32, 4, .MUL .s0 .a2 .s9), (0x600129d4#32, 2, .ADD .s0 .s0 .a3),
  (0x600129d6#32, 4, .SLTU .a3 .s0 .a3), (0x600129da#32, 2, .ADD .s8 .s8 .a3),
  (0x600129dc#32, 4, .MUL .a2 .a2 .t4), (0x600129e0#32, 2, .ADD .a2 .a2 .a7),
  (0x600129e2#32, 4, .SLTU .a5 .a2 .a7), (0x600129e6#32, 2, .ADD .a6 .a6 .a5),
  (0x600129e8#32, 2, .SRLI .a0 .a0 29), (0x600129ea#32, 4, .SLLI .a1 .s10 3),
  (0x600129ee#32, 2, .OR .a0 .a0 .a1), (0x600129f0#32, 4, .SRLI .a1 .s10 29),
  (0x600129f4#32, 2, .ADD .a1 .a1 .t2), (0x600129f6#32, 2, .ADD .a0 .a0 .a4),
  (0x600129f8#32, 4, .SLTU .a4 .a0 .a4), (0x600129fc#32, 2, .ADD .a1 .a1 .a4)
] -- 48 insns

private theorem chk_stf_p2b_1 : boot0CheckTrace tr_stf_p2b_1 := by decide
private theorem chk_stf_p2b_2 : boot0CheckTrace tr_stf_p2b_2 := by decide
private theorem chk_stf_p2b_3 : boot0CheckTrace tr_stf_p2b_3 := by decide
private theorem chk_stf_p2b_4 : boot0CheckTrace tr_stf_p2b_4 := by decide
private theorem chk_stf_p2b_5 : boot0CheckTrace tr_stf_p2b_5 := by decide

private structure SigCut1Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s1 : BitVec 32
  r_s11 : BitVec 32
  r_s3 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def sigCut1Canon (z : Fin 17 → BitVec 64) : SigCut1Regs :=
  {
    r_a0 := s64Lo (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) +
      mL64 (montP2 z).2 (f9 1))),
    r_a1 := s64Hi (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) +
      mL64 (montP2 z).2 (f9 1))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_ra := edL29 (f9 2),
    r_s0 := s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4))),
    r_s1 := s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2
      z).2 (f9 2))),
    r_s11 := SCALAR_LFACTOR,
    r_s3 := s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2
      z).2 (f9 2))),
    r_s6 := s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))),
    r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))),
    r_s9 := edL29 (f9 3),
    r_t0 := edL29 (f9 4),
    r_t1 := s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))),
    r_t3 := SCALAR_M29,
    r_t4 := s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4))),
    r_t5 := edL29 (f9 1),
    r_t6 := edL29 (f9 0) }

private structure SigCut2Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a3 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s1 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s4 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def sigCut2Canon (z : Fin 17 → BitVec 64) : SigCut2Regs :=
  {
    r_a0 := s64Lo (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
      mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))),
    r_a1 := s64Hi (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
      mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))),
    r_a3 := s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_ra := edL29 (f9 2),
    r_s0 := s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4))),
    r_s1 := s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3
      z).2 (f9 2))),
    r_s11 := SCALAR_LFACTOR,
    r_s2 := SCALAR_M29,
    r_s4 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))),
    r_s9 := edL29 (f9 3),
    r_t0 := edL29 (f9 4),
    r_t1 := s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3
      z).2 (f9 2))),
    r_t2 := s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))),
    r_t4 := s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))),
    r_t5 := edL29 (f9 1),
    r_t6 := edL29 (f9 0) }

private structure SigCut3Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s1 : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t2 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def sigCut3Canon (z : Fin 17 → BitVec 64) : SigCut3Regs :=
  {
    r_a0 := s64Lo (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
      mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))),
    r_a1 := s64Hi (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
      mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))),
    r_a5 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_ra := edL29 (f9 2),
    r_s0 := edL29 (f9 4),
    r_s1 := s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4
      z).2 (f9 2))),
    r_s10 := s64Lo (z (f17 13)),
    r_s11 := SCALAR_LFACTOR,
    r_s2 := SCALAR_M29,
    r_s4 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s5 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s6 := s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))),
    r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))),
    r_s9 := edL29 (f9 3),
    r_t0 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))),
    r_t2 := s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))),
    r_t4 := s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4
      z).2 (f9 2))),
    r_t5 := edL29 (f9 1),
    r_t6 := edL29 (f9 0) }

private structure SigCut4Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a3 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s1 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private noncomputable def sigCut4Canon (z : Fin 17 → BitVec 64) : SigCut4Regs :=
  {
    r_a0 := s64Lo (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
      mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))),
    r_a1 := s64Hi (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
      mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))),
    r_a3 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_a7 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))),
    r_ra := edL29 (f9 2),
    r_s1 := s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5
      z).2 (f9 2))),
    r_s11 := SCALAR_LFACTOR,
    r_s2 := SCALAR_M29,
    r_s3 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3))),
    r_s4 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s5 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))),
    r_s9 := edL29 (f9 3),
    r_t0 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3))),
    r_t1 := s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_t2 := s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5
      z).2 (f9 2))),
    r_t4 := edL29 (f9 4),
    r_t5 := edL29 (f9 1),
    r_t6 := edL29 (f9 0) }

structure SigCut5Regs where
  r_a0 : BitVec 32
  r_a1 : BitVec 32
  r_a2 : BitVec 32
  r_a6 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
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
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

@[expose] def sigCut5Canon (z : Fin 17 → BitVec 64) : SigCut5Regs :=
  {
    r_a0 := s64Lo (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
      mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))),
    r_a1 := s64Hi (((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
      mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))),
    r_a2 := s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))),
    r_a6 := s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))),
    r_ra := edL29 (f9 2),
    r_s0 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3))),
    r_s1 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))),
    r_s11 := SCALAR_LFACTOR,
    r_s2 := SCALAR_M29,
    r_s4 := s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))),
    r_s5 := s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))),
    r_s6 := s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64 (montP6
      z).2 (f9 3))),
    r_s9 := edL29 (f9 3),
    r_t0 := s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))),
    r_t1 := s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))),
    r_t3 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5
      z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))),
    r_t4 := edL29 (f9 4),
    r_t5 := edL29 (f9 1),
    r_t6 := edL29 (f9 0) }

private noncomputable def stf_seg1_out (rIn : Sig873Regs) (w : Nat → BitVec 32) :
    SigCut1Regs :=
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := 0#32 + rIn.r_t5; let v2 := v0 &&& rIn.r_t5
  let v3 := rvMulhu (v2) (w 79); let v4 := v3 + rIn.r_a3; let v5 := 0#32 + rIn.r_t2
  let v6 := rvMulhu (v2) (rIn.r_t2); let v7 := rIn.r_s10 + v6; let v8 := rvMulhu (v2) (rIn.r_ra)
  let v9 := rIn.r_s3 + v8; let v10 := rvMulhu (v2) (rIn.r_s9); let v11 := rIn.r_t1 + v10
  let v12 := rvMulhu (v2) (0x0000014d#32); let v13 := w 50 + v12; let v14 := (v2).ushiftRight 12
  let v15 := w 73 + v14; let v16 := rIn.r_s6 - rIn.r_t0; let v17 := v0 <<< 20; let v18 := v17 + v16
  let v19 := if (v18).ult (v16) then 1#32 else 0#32; let v20 := v15 + v19; let v21 := v2 * w 79
  let v22 := rIn.r_a0 + v21; let v23 := if (v22).ult (v21) then 1#32 else 0#32; let v24 := v4 + v23
  let v25 := v2 * v5; let v26 := v25 + rIn.r_a2
  let v27 := if (v26).ult (rIn.r_a2) then 1#32 else 0#32; let v28 := v27 + v7
  let v29 := v2 * rIn.r_ra; let v30 := v29 + rIn.r_a4
  let v31 := if (v30).ult (rIn.r_a4) then 1#32 else 0#32; let v32 := v9 + v31
  let v33 := v2 * rIn.r_s9; let v34 := rIn.r_s2 + v33
  let v35 := if (v34).ult (rIn.r_s2) then 1#32 else 0#32; let v36 := v11 + v35
  let v37 := v2 * 0x0000014d#32; let v38 := v37 + w 51
  let v39 := if (v38).ult (w 51) then 1#32 else 0#32; let v40 := v13 + v39
  let v41 := (v22).ushiftRight 29; let v42 := v24 <<< 3; let v43 := v41 ||| v42
  let v44 := (v24).ushiftRight 29; let v45 := v44 + v28; let v46 := v43 + v26
  let v47 := if (v46).ult (v26) then 1#32 else 0#32; let v48 := v45 + v47
  let outR : SigCut1Regs :=
    { r_a0 := v46, r_a1 := v48, r_a6 := v20, r_a7 := v18, r_ra := rIn.r_ra, r_s0 := v38,
      r_s1 := v30, r_s11 := rIn.r_s11, r_s3 := v32, r_s6 := v34, r_s8 := rIn.r_s8, r_s9 := rIn.r_s9,
      r_t0 := 0x0000014d#32, r_t1 := v36, r_t3 := v1, r_t4 := v40, r_t5 := v5, r_t6 := w 79 }
  outR

private theorem stf_seg1_out_eq (z : Fin 17 → BitVec 64) (rIn : Sig873Regs) (w : Nat → BitVec 32)
    (hR : rIn = (sigP2ACanon z).regs)
    (h_w50 : w 50 = s64Hi (z (f17 6)))
    (h_w51 : w 51 = s64Lo (z (f17 6)))
    (h_w73 : w 73 = s64Hi (z (f17 10)))
    (h_w79 : w 79 = edL29 (f9 0))
    :
    stf_seg1_out rIn w = sigCut1Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64
    (montP1 z).2 (f9 1))) := congrArg Sig873Regs.r_a0 hR
  have h_r_a2 : rIn.r_a2 = s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2)))
    := congrArg Sig873Regs.r_a2 hR
  have h_r_a3 : rIn.r_a3 = s64Hi (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64
    (montP1 z).2 (f9 1))) := congrArg Sig873Regs.r_a3 hR
  have h_r_a4 : rIn.r_a4 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3)))
    := congrArg Sig873Regs.r_a4 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg Sig873Regs.r_ra hR
  have h_r_s10 : rIn.r_s10 = s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9
    2))) := congrArg Sig873Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg Sig873Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := congrArg
    Sig873Regs.r_s2 hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3)))
    := congrArg Sig873Regs.r_s3 hR
  have h_r_s6 : rIn.r_s6 = s64Lo ((z (f17 10) + z (f17 15))) := congrArg Sig873Regs.r_s6 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := congrArg
    Sig873Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg Sig873Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Lo (z (f17 15)) := congrArg Sig873Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := congrArg
    Sig873Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = edL29 (f9 1) := congrArg Sig873Regs.r_t2 hR
  have h_r_t5 : rIn.r_t5 = SCALAR_M29 := congrArg Sig873Regs.r_t5 hR
  let x0 := ((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1))
  let x1 := (z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))
  let x2 := (z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))
  let x3 := (z (f17 5) + mL64 (montP1 z).2 (f9 4)); let x4 := (z (f17 10) + z (f17 15))
  let x5 := (z (f17 9) + mL64 (montP1 z).2 (f9 8)); let x6 := z (f17 15); let x7 := z (f17 6)
  let x8 := z (f17 10); let x9 := mL64 (montP2 z).2 (f9 0); let x10 := mL64 (montP2 z).2 (f9 1)
  let x11 := mL64 (montP2 z).2 (f9 2); let x12 := mL64 (montP2 z).2 (f9 3)
  let x13 := mL64 (montP2 z).2 (f9 4); let x14 := mL64 (montP2 z).2 (f9 8); let x15 := (x14 + x8)
  let x16 := (x0 + x9); let x17 := (x10 + x1); let x18 := (x11 + x2); let x19 := (x3 + x12)
  let x20 := (x13 + x7); let x21 := (montP2 z).1; let x22 := (x21 + x17)
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := 0#32 + rIn.r_t5; let v2 := v0 &&& rIn.r_t5
  let v3 := rvMulhu (v2) (w 79); let v4 := v3 + rIn.r_a3; let v5 := 0#32 + rIn.r_t2
  let v6 := rvMulhu (v2) (rIn.r_t2); let v7 := rIn.r_s10 + v6; let v8 := rvMulhu (v2) (rIn.r_ra)
  let v9 := rIn.r_s3 + v8; let v10 := rvMulhu (v2) (rIn.r_s9); let v11 := rIn.r_t1 + v10
  let v12 := rvMulhu (v2) (0x0000014d#32); let v13 := w 50 + v12; let v14 := (v2).ushiftRight 12
  let v15 := w 73 + v14; let v16 := rIn.r_s6 - rIn.r_t0; let v17 := v0 <<< 20; let v18 := v17 + v16
  let v19 := if (v18).ult (v16) then 1#32 else 0#32; let v20 := v15 + v19; let v21 := v2 * w 79
  let v22 := rIn.r_a0 + v21; let v23 := if (v22).ult (v21) then 1#32 else 0#32; let v24 := v4 + v23
  let v25 := v2 * v5; let v26 := v25 + rIn.r_a2
  let v27 := if (v26).ult (rIn.r_a2) then 1#32 else 0#32; let v28 := v27 + v7
  let v29 := v2 * rIn.r_ra; let v30 := v29 + rIn.r_a4
  let v31 := if (v30).ult (rIn.r_a4) then 1#32 else 0#32; let v32 := v9 + v31
  let v33 := v2 * rIn.r_s9; let v34 := rIn.r_s2 + v33
  let v35 := if (v34).ult (rIn.r_s2) then 1#32 else 0#32; let v36 := v11 + v35
  let v37 := v2 * 0x0000014d#32; let v38 := v37 + w 51
  let v39 := if (v38).ult (w 51) then 1#32 else 0#32; let v40 := v13 + v39
  let v41 := (v22).ushiftRight 29; let v42 := v24 <<< 3; let v43 := v41 ||| v42
  let v44 := (v24).ushiftRight 29; let v45 := v44 + v28; let v46 := v43 + v26
  let v47 := if (v46).ult (v26) then 1#32 else 0#32; let v48 := v45 + v47
  have h_v0 : v0 = s64Lo ((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2
    (f9 1)) * SCALAR_LFACTOR := congrArg2 (· * ·) (h_r_a0) h_r_s11
  have h_v1 := hi_zadd v1 rfl h_r_t5
  have h_v2 : v2 = (montP2 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t5).trans (montP2_snd_eq z).symm
  have h_v3 : v3 = s64Hi x9 := (congrArg2 rvMulhu h_v2 h_w79).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 0)))
  have h_v4 := hi_add_to v4 ((s64Hi x0 + s64Hi x9)) rfl h_v3 h_r_a3 (bv_expr_eq (bvEnv [s64Hi x0,
    s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v5 := hi_zadd v5 rfl h_r_t2
  have h_v6 : v6 = s64Hi x10 := (congrArg2 rvMulhu h_v2 h_r_t2).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 1)))
  have h_v7 := hi_add v7 rfl h_r_s10 h_v6
  have h_v8 : v8 = s64Hi x11 := (congrArg2 rvMulhu h_v2 h_r_ra).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 2)))
  have h_v9 := hi_add_to v9 ((s64Hi x11 + s64Hi x2)) rfl h_r_s3 h_v8 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v10 : v10 = s64Hi x12 := (congrArg2 rvMulhu h_v2 h_r_s9).trans (u64_mul_hi_s (montP2 z).2
    (edL29 (f9 3)))
  have h_v11 := hi_add_to v11 ((s64Hi x12 + s64Hi x3)) rfl h_r_t1 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x12, s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x13 := (congrArg2 rvMulhu h_v2 edL29_4_eq).trans (u64_mul_hi_s (montP2
    z).2 (edL29 (f9 4)))
  have h_v13 := hi_add_to v13 ((s64Hi x13 + s64Hi x7)) rfl h_w50 h_v12 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v14 : v14 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v2).trans (u64_mul_L8_hi_p2 z)
  have h_v15 := hi_add_to v15 ((s64Hi x14 + s64Hi x8)) rfl h_w73 h_v14 (bv_expr_eq (bvEnv [s64Hi
    x14, s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v16 := lo_sub v16 x8 rfl h_r_s6 h_r_t0 (show (x4 - x6) = x8 from bv_expr_eq (bvEnv [z (f17
    10), z (f17 15)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v17 : v17 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p2 z)
  have h_v18 := lo_add v18 x15 rfl h_v17 h_v16 rfl
  have h_v19 := sltu_hi v19 x15 x8 x14 rfl h_v18 h_v16 (bv64_add_sub_right x14 x8)
  have h_v20 := hi_add_to v20 (s64Hi x15) rfl h_v15 h_v19 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v21 : v21 = s64Lo x9 := (congrArg2 (· * ·) h_v2 h_w79).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 0)))
  have h_v22 := lo_add v22 x16 rfl h_r_a0 h_v21 rfl
  have h_v23 := sltu_hi v23 x16 x9 x0 rfl h_v22 h_v21 (bv64_add_sub_right x0 x9)
  have h_v24 := hi_add_to v24 (s64Hi x16) rfl h_v4 h_v23 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v25 : v25 = s64Lo x10 := (congrArg2 (· * ·) h_v2 h_v5).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 1)))
  have h_v26 := lo_add v26 x17 rfl h_v25 h_r_a2 rfl
  have h_v27 := sltu_hi v27 x17 x1 x10 rfl h_v26 h_r_a2 (bv64_add_sub_right x10 x1)
  have h_v28 := hi_add_to v28 (s64Hi x17) rfl h_v27 h_v7 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x10,
    s64Hi x17]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v29 : v29 = s64Lo x11 := (congrArg2 (· * ·) h_v2 h_r_ra).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 2)))
  have h_v30 := lo_add v30 x18 rfl h_v29 h_r_a4 rfl
  have h_v31 := sltu_hi v31 x18 x2 x11 rfl h_v30 h_r_a4 (bv64_add_sub_right x11 x2)
  have h_v32 := hi_add_to v32 (s64Hi x18) rfl h_v9 h_v31 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x2]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v33 : v33 = s64Lo x12 := (congrArg2 (· * ·) h_v2 h_r_s9).trans (u64_mul_lo_s (montP2 z).2
    (edL29 (f9 3)))
  have h_v34 := lo_add v34 x19 rfl h_r_s2 h_v33 rfl
  have h_v35 := sltu_hi v35 x19 x3 x12 rfl h_v34 h_r_s2 (bv64_add_sub_left x3 x12)
  have h_v36 := hi_add_to v36 (s64Hi x19) rfl h_v11 h_v35 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x19,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v37 : v37 = s64Lo x13 := (congrArg2 (· * ·) h_v2 edL29_4_eq).trans (u64_mul_lo_s (montP2
    z).2 (edL29 (f9 4)))
  have h_v38 := lo_add v38 x20 rfl h_v37 h_w51 rfl
  have h_v39 := sltu_hi v39 x20 x7 x13 rfl h_v38 h_w51 (bv64_add_sub_right x13 x7)
  have h_v40 := hi_add_to v40 (s64Hi x20) rfl h_v13 h_v39 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x7]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v41 : v41 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v22
  have h_v42 : v42 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v24
  have h_v43 : v43 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v41 h_v42).trans (u64_shr29_lo_lh
    x16)).trans (congrArg s64Lo (montP2_fst_eq z))
  have h_v44 : v44 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v24).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP2_fst_eq z))
  have h_v45 := hi_add_to v45 ((s64Hi x17 + s64Hi x21)) rfl h_v44 h_v28 (bv_expr_eq (bvEnv [s64Hi
    x17, s64Hi x21]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v46 := lo_add v46 x22 rfl h_v43 h_v26 rfl
  have h_v47 := sltu_hi v47 x22 x17 x21 rfl h_v46 h_v26 (bv64_add_sub_right x21 x17)
  have h_v48 := hi_add_to v48 (s64Hi x22) rfl h_v45 h_v47 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : SigCut1Regs :=
    { r_a0 := v46, r_a1 := v48, r_a6 := v20, r_a7 := v18, r_ra := rIn.r_ra, r_s0 := v38,
      r_s1 := v30, r_s11 := rIn.r_s11, r_s3 := v32, r_s6 := v34, r_s8 := rIn.r_s8, r_s9 := rIn.r_s9,
      r_t0 := 0x0000014d#32, r_t1 := v36, r_t3 := v1, r_t4 := v40, r_t5 := v5, r_t6 := w 79 }
  have h_or0 : v46 = s64Lo (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2
    (f9 2) + mL64 (montP2 z).2 (f9 1))) := h_v46.trans (congrArg s64Lo (bv_expr_eq (bvEnv [(montP2
    z).1, mL64 (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9 2), mL64 (montP2 z).2 (f9 1), z (f17 3)])
    (.p (.a 0) (.p (.a 3) (.p (.p (.a 4) (.a 1)) (.a 2)))) (.p (.p (.p (.p (.a 0) (.a 4)) (.a 1))
    (.a 2)) (.a 3)) rfl))
  have h_or1 : v48 = s64Hi (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2
    (f9 2) + mL64 (montP2 z).2 (f9 1))) := h_v48.trans (congrArg s64Hi (bv_expr_eq (bvEnv [(montP2
    z).1, mL64 (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9 2), mL64 (montP2 z).2 (f9 1), z (f17 3)])
    (.p (.a 0) (.p (.a 3) (.p (.p (.a 4) (.a 1)) (.a 2)))) (.p (.p (.p (.p (.a 0) (.a 4)) (.a 1))
    (.a 2)) (.a 3)) rfl))
  have h_or2 : v20 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_v20.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), z (f17 10)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or3 : v18 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_v18.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), z (f17 10)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or4 : rIn.r_ra = edL29 (f9 2) := h_r_ra
  have h_or5 : v38 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := h_v38.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 4), z (f17 6)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or6 : v30 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64
    (montP2 z).2 (f9 2))) := h_v30.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9
    4), mL64 (montP1 z).2 (f9 3), mL64 (montP2 z).2 (f9 2), z (f17 4)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or7 : rIn.r_s11 = SCALAR_LFACTOR := h_r_s11
  have h_or8 : v32 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64
    (montP2 z).2 (f9 2))) := h_v32.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9
    4), mL64 (montP1 z).2 (f9 3), mL64 (montP2 z).2 (f9 2), z (f17 4)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or9 : v34 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))) :=
    h_v34
  have h_or10 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := h_r_s8
  have h_or11 : rIn.r_s9 = edL29 (f9 3) := h_r_s9
  have h_or12 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or13 : v36 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))) :=
    h_v36
  have h_or14 : v1 = SCALAR_M29 := h_v1
  have h_or15 : v40 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := h_v40.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 4), z (f17 6)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or16 : v5 = edL29 (f9 1) := h_v5; have h_or17 : w 79 = edL29 (f9 0) := h_w79
  change outR = _
  dsimp only [outR, sigCut1Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17]

private theorem sigTryFrom_seg1 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x600126ce#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a2 := st0.mach.data.regs.get .a2,
        r_a3 := st0.mach.data.regs.get .a3, r_a4 := st0.mach.data.regs.get .a4,
        r_ra := st0.mach.data.regs.get .ra, r_s10 := st0.mach.data.regs.get .s10,
        r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
        r_s3 := st0.mach.data.regs.get .s3, r_s6 := st0.mach.data.regs.get .s6,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2,
        r_t5 := st0.mach.data.regs.get .t5 : Sig873Regs } = (sigP2ACanon z).regs)
    (h_w50 : w 50 = s64Hi (z (f17 6)))
    (h_w51 : w 51 = s64Lo (z (f17 6)))
    (h_w73 : w 73 = s64Hi (z (f17 10)))
    (h_w79 : w 79 = edL29 (f9 0))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 55 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x60012778#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a6 := st1.mach.data.regs.get .a6, r_a7 := st1.mach.data.regs.get .a7,
        r_ra := st1.mach.data.regs.get .ra, r_s0 := st1.mach.data.regs.get .s0,
        r_s1 := st1.mach.data.regs.get .s1, r_s11 := st1.mach.data.regs.get .s11,
        r_s3 := st1.mach.data.regs.get .s3, r_s6 := st1.mach.data.regs.get .s6,
        r_s8 := st1.mach.data.regs.get .s8, r_s9 := st1.mach.data.regs.get .s9,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t3 := st1.mach.data.regs.get .t3, r_t4 := st1.mach.data.regs.get .t4,
        r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut1Regs } = sigCut1Canon z := by
  intro wOut
  let rIn : Sig873Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a2 := st0.mach.data.regs.get .a2,
      r_a3 := st0.mach.data.regs.get .a3, r_a4 := st0.mach.data.regs.get .a4,
      r_ra := st0.mach.data.regs.get .ra, r_s10 := st0.mach.data.regs.get .s10,
      r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
      r_s3 := st0.mach.data.regs.get .s3, r_s6 := st0.mach.data.regs.get .s6,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t5 := st0.mach.data.regs.get .t5 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a2,
    .val rIn.r_a2), (.a3, .val rIn.r_a3), (.a4, .val rIn.r_a4), (.ra, .val rIn.r_ra), (.s10, .val
    rIn.r_s10), (.s11, .val rIn.r_s11), (.s2, .val rIn.r_s2), (.s3, .val rIn.r_s3), (.s6, .val
    rIn.r_s6), (.s8, .val rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t2, .val rIn.r_t2), (.t5, .val rIn.r_t5)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg1_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut1Regs × CryptoMemV2
    :=
    let rO : SigCut1Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a6 := (s.regs.get .a6).eval,
        r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval, r_s0 := (s.regs.get .s0).eval,
        r_s1 := (s.regs.get .s1).eval, r_s11 := (s.regs.get .s11).eval,
        r_s3 := (s.regs.get .s3).eval, r_s6 := (s.regs.get .s6).eval, r_s8 := (s.regs.get .s8).eval,
        r_s9 := (s.regs.get .s9).eval, r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval,
        r_t3 := (s.regs.get .t3).eval, r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut1Regs × CryptoMemV2 :=
    (0x60012778#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o, ⟨.word mulSp 99 w, .empty, .empty,
      .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_1 chk_stf_p2b_1 ⟨0x600126ce#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg1_out_eq z rIn w hRegs h_w50 h_w51 h_w73 h_w79
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut1Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1 .s0).1, (hAg1
      .s1).1, (hAg1 .s11).1, (hAg1 .s3).1, (hAg1 .s6).1, (hAg1 .s8).1, (hAg1 .s9).1, (hAg1 .t0).1,
      (hAg1 .t1).1, (hAg1 .t3).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def stf_seg2_out (rIn : SigCut1Regs) (w : Nat → BitVec 32) :
    SigCut2Regs × BitVec 32 :=
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := 0#32 + rIn.r_t3; let v2 := v0 &&& rIn.r_t3
  let v3 := rvMulhu (v2) (rIn.r_t6); let v4 := rIn.r_a1 + v3; let v5 := rvMulhu (v2) (rIn.r_t5)
  let v6 := rIn.r_s3 + v5; let v7 := rvMulhu (v2) (rIn.r_ra); let v8 := rIn.r_t1 + v7
  let v9 := rvMulhu (v2) (rIn.r_s9); let v10 := rIn.r_t4 + v9; let v11 := rvMulhu (v2) (rIn.r_t0)
  let v12 := w 80 + v11; let v13 := (v2).ushiftRight 12; let v14 := v13 + w 66; let v15 := v0 <<< 20
  let v16 := v15 + w 67; let v17 := if (v16).ult (w 67) then 1#32 else 0#32; let v18 := v17 + v14
  let v19 := v2 * rIn.r_t6; let v20 := rIn.r_a0 + v19
  let v21 := if (v20).ult (v19) then 1#32 else 0#32; let v22 := v4 + v21; let v23 := v2 * rIn.r_t5
  let v24 := v23 + rIn.r_s1; let v25 := if (v24).ult (rIn.r_s1) then 1#32 else 0#32
  let v26 := v6 + v25; let v27 := v2 * rIn.r_ra; let v28 := v27 + rIn.r_s6
  let v29 := if (v28).ult (rIn.r_s6) then 1#32 else 0#32; let v30 := v8 + v29
  let v31 := v2 * rIn.r_s9; let v32 := rIn.r_s0 + v31
  let v33 := if (v32).ult (rIn.r_s0) then 1#32 else 0#32; let v34 := v10 + v33
  let v35 := v2 * 0x0000014d#32; let v36 := v35 + w 60
  let v37 := if (v36).ult (w 60) then 1#32 else 0#32; let v38 := v37 + v12
  let v39 := (v20).ushiftRight 29; let v40 := v22 <<< 3; let v41 := v39 ||| v40
  let v42 := (v22).ushiftRight 29; let v43 := v42 + v26; let v44 := v41 + v24
  let v45 := if (v44).ult (v24) then 1#32 else 0#32; let v46 := v43 + v45
  let outR : SigCut2Regs :=
    { r_a0 := v44, r_a1 := v46, r_a3 := v38, r_a6 := rIn.r_a6, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s0 := v36, r_s1 := v28, r_s11 := rIn.r_s11, r_s2 := v1, r_s4 := v18, r_s8 := rIn.r_s8,
      r_s9 := rIn.r_s9, r_t0 := 0x0000014d#32, r_t1 := v30, r_t2 := v32, r_t4 := v34,
      r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  (outR, v16)

private theorem stf_seg2_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut1Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut1Canon z)
    (h_w60 : w 60 = s64Lo (z (f17 7)))
    (h_w66 : w 66 = s64Hi (z (f17 11)))
    (h_w67 : w 67 = s64Lo (z (f17 11)))
    (h_w80 : w 80 = s64Hi (z (f17 7)))
    :
    stf_seg2_out rIn w = (sigCut2Canon z, s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8)))) := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64
    (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1))) := congrArg SigCut1Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi (((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64
    (montP1 z).2 (f9 2) + mL64 (montP2 z).2 (f9 1))) := congrArg SigCut1Regs.r_a1 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut1Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut1Regs.r_a7 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg SigCut1Regs.r_ra hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := congrArg
    SigCut1Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
    mL64 (montP2 z).2 (f9 2))) := congrArg SigCut1Regs.r_s1 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg SigCut1Regs.r_s11 hR
  have h_r_s3 : rIn.r_s3 = s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
    mL64 (montP2 z).2 (f9 2))) := congrArg SigCut1Regs.r_s3 hR
  have h_r_s6 : rIn.r_s6 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3)))
    := congrArg SigCut1Regs.r_s6 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := congrArg
    SigCut1Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg SigCut1Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = edL29 (f9 4) := congrArg SigCut1Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3)))
    := congrArg SigCut1Regs.r_t1 hR
  have h_r_t3 : rIn.r_t3 = SCALAR_M29 := congrArg SigCut1Regs.r_t3 hR
  have h_r_t4 : rIn.r_t4 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4))) := congrArg
    SigCut1Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 1) := congrArg SigCut1Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = edL29 (f9 0) := congrArg SigCut1Regs.r_t6 hR
  let x0 := ((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) + mL64
    (montP2 z).2 (f9 1))
  let x1 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x2 := (z (f17 6) + mL64 (montP2 z).2 (f9 4))
  let x3 := (z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9
    2))
  let x4 := (z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3))
  let x5 := (z (f17 9) + mL64 (montP1 z).2 (f9 8)); let x6 := z (f17 7); let x7 := z (f17 11)
  let x8 := mL64 (montP3 z).2 (f9 0); let x9 := mL64 (montP3 z).2 (f9 1)
  let x10 := mL64 (montP3 z).2 (f9 2); let x11 := mL64 (montP3 z).2 (f9 3)
  let x12 := mL64 (montP3 z).2 (f9 4); let x13 := mL64 (montP3 z).2 (f9 8); let x14 := (x13 + x7)
  let x15 := (x0 + x8); let x16 := (x9 + x3); let x17 := (x10 + x4); let x18 := (x2 + x11)
  let x19 := (x12 + x6); let x20 := (montP3 z).1; let x21 := (x20 + x16)
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := 0#32 + rIn.r_t3; let v2 := v0 &&& rIn.r_t3
  let v3 := rvMulhu (v2) (rIn.r_t6); let v4 := rIn.r_a1 + v3; let v5 := rvMulhu (v2) (rIn.r_t5)
  let v6 := rIn.r_s3 + v5; let v7 := rvMulhu (v2) (rIn.r_ra); let v8 := rIn.r_t1 + v7
  let v9 := rvMulhu (v2) (rIn.r_s9); let v10 := rIn.r_t4 + v9; let v11 := rvMulhu (v2) (rIn.r_t0)
  let v12 := w 80 + v11; let v13 := (v2).ushiftRight 12; let v14 := v13 + w 66; let v15 := v0 <<< 20
  let v16 := v15 + w 67; let v17 := if (v16).ult (w 67) then 1#32 else 0#32; let v18 := v17 + v14
  let v19 := v2 * rIn.r_t6; let v20 := rIn.r_a0 + v19
  let v21 := if (v20).ult (v19) then 1#32 else 0#32; let v22 := v4 + v21; let v23 := v2 * rIn.r_t5
  let v24 := v23 + rIn.r_s1; let v25 := if (v24).ult (rIn.r_s1) then 1#32 else 0#32
  let v26 := v6 + v25; let v27 := v2 * rIn.r_ra; let v28 := v27 + rIn.r_s6
  let v29 := if (v28).ult (rIn.r_s6) then 1#32 else 0#32; let v30 := v8 + v29
  let v31 := v2 * rIn.r_s9; let v32 := rIn.r_s0 + v31
  let v33 := if (v32).ult (rIn.r_s0) then 1#32 else 0#32; let v34 := v10 + v33
  let v35 := v2 * 0x0000014d#32; let v36 := v35 + w 60
  let v37 := if (v36).ult (w 60) then 1#32 else 0#32; let v38 := v37 + v12
  let v39 := (v20).ushiftRight 29; let v40 := v22 <<< 3; let v41 := v39 ||| v40
  let v42 := (v22).ushiftRight 29; let v43 := v42 + v26; let v44 := v41 + v24
  let v45 := if (v44).ult (v24) then 1#32 else 0#32; let v46 := v43 + v45
  have h_v0 : v0 = s64Lo ((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2
    (f9 2) + mL64 (montP2 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· * ·) (h_r_a0) h_r_s11
  have h_v1 := hi_zadd v1 rfl h_r_t3
  have h_v2 : v2 = (montP3 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_t3).trans (montP3_snd_eq z).symm
  have h_v3 : v3 = s64Hi x8 := (congrArg2 rvMulhu h_v2 h_r_t6).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 0)))
  have h_v4 := hi_add v4 rfl h_r_a1 h_v3
  have h_v5 : v5 = s64Hi x9 := (congrArg2 rvMulhu h_v2 h_r_t5).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 1)))
  have h_v6 := hi_add v6 rfl h_r_s3 h_v5
  have h_v7 : v7 = s64Hi x10 := (congrArg2 rvMulhu h_v2 h_r_ra).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 2)))
  have h_v8 := hi_add_to v8 ((s64Hi x10 + s64Hi x4)) rfl h_r_t1 h_v7 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v9 : v9 = s64Hi x11 := (congrArg2 rvMulhu h_v2 h_r_s9).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 3)))
  have h_v10 := hi_add_to v10 ((s64Hi x11 + s64Hi x2)) rfl h_r_t4 h_v9 (bv_expr_eq (bvEnv [s64Hi
    x11, s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v11 : v11 = s64Hi x12 := (congrArg2 rvMulhu h_v2 h_r_t0).trans (u64_mul_hi_s (montP3 z).2
    (edL29 (f9 4)))
  have h_v12 := hi_add_to v12 ((s64Hi x12 + s64Hi x6)) rfl h_w80 h_v11 (bv_expr_eq (bvEnv [s64Hi
    x12, s64Hi x6]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v13 : v13 = s64Hi x13 := (congrArg (·.ushiftRight 12) h_v2).trans (u64_mul_L8_hi_p3 z)
  have h_v14 := hi_add v14 rfl h_v13 h_w66
  have h_v15 : v15 = s64Lo x13 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p3 z)
  have h_v16 := lo_add v16 x14 rfl h_v15 h_w67 rfl
  have h_v17 := sltu_hi v17 x14 x7 x13 rfl h_v16 h_w67 (bv64_add_sub_right x13 x7)
  have h_v18 := hi_add_to v18 (s64Hi x14) rfl h_v17 h_v14 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x14,
    s64Hi x7]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v19 : v19 = s64Lo x8 := (congrArg2 (· * ·) h_v2 h_r_t6).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 0)))
  have h_v20 := lo_add v20 x15 rfl h_r_a0 h_v19 rfl
  have h_v21 := sltu_hi v21 x15 x8 x0 rfl h_v20 h_v19 (bv64_add_sub_right x0 x8)
  have h_v22 := hi_add_to v22 (s64Hi x15) rfl h_v4 h_v21 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x15,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v23 : v23 = s64Lo x9 := (congrArg2 (· * ·) h_v2 h_r_t5).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 1)))
  have h_v24 := lo_add v24 x16 rfl h_v23 h_r_s1 rfl
  have h_v25 := sltu_hi v25 x16 x3 x9 rfl h_v24 h_r_s1 (bv64_add_sub_right x9 x3)
  have h_v26 := hi_add_to v26 (s64Hi x16) rfl h_v6 h_v25 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x3,
    s64Hi x9]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 1)) (.a 2))) (.a 0) rfl)
  have h_v27 : v27 = s64Lo x10 := (congrArg2 (· * ·) h_v2 h_r_ra).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 2)))
  have h_v28 := lo_add v28 x17 rfl h_v27 h_r_s6 rfl
  have h_v29 := sltu_hi v29 x17 x4 x10 rfl h_v28 h_r_s6 (bv64_add_sub_right x10 x4)
  have h_v30 := hi_add_to v30 (s64Hi x17) rfl h_v8 h_v29 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v31 : v31 = s64Lo x11 := (congrArg2 (· * ·) h_v2 h_r_s9).trans (u64_mul_lo_s (montP3 z).2
    (edL29 (f9 3)))
  have h_v32 := lo_add v32 x18 rfl h_r_s0 h_v31 rfl
  have h_v33 := sltu_hi v33 x18 x2 x11 rfl h_v32 h_r_s0 (bv64_add_sub_left x2 x11)
  have h_v34 := hi_add_to v34 (s64Hi x18) rfl h_v10 h_v33 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x2]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v35 : v35 = s64Lo x12 := (congrArg2 (· * ·) h_v2 edL29_4_eq).trans (u64_mul_lo_s (montP3
    z).2 (edL29 (f9 4)))
  have h_v36 := lo_add v36 x19 rfl h_v35 h_w60 rfl
  have h_v37 := sltu_hi v37 x19 x6 x12 rfl h_v36 h_w60 (bv64_add_sub_right x12 x6)
  have h_v38 := hi_add_to v38 (s64Hi x19) rfl h_v37 h_v12 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x19,
    s64Hi x6]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v39 : v39 = (s64Lo x15).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v20
  have h_v40 : v40 = s64Hi x15 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v22
  have h_v41 : v41 = s64Lo x20 := ((congrArg2 (· ||| ·) h_v39 h_v40).trans (u64_shr29_lo_lh
    x15)).trans (congrArg s64Lo (montP3_fst_eq z))
  have h_v42 : v42 = s64Hi x20 := ((congrArg (·.ushiftRight 29) h_v22).trans (u64_shr29_hi
    x15)).trans (congrArg s64Hi (montP3_fst_eq z))
  have h_v43 := hi_add_to v43 ((s64Hi x16 + s64Hi x20)) rfl h_v42 h_v26 (bv_expr_eq (bvEnv [s64Hi
    x16, s64Hi x20]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v44 := lo_add v44 x21 rfl h_v41 h_v24 rfl
  have h_v45 := sltu_hi v45 x21 x16 x20 rfl h_v44 h_v24 (bv64_add_sub_right x20 x16)
  have h_v46 := hi_add_to v46 (s64Hi x21) rfl h_v43 h_v45 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x20,
    s64Hi x21]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : SigCut2Regs :=
    { r_a0 := v44, r_a1 := v46, r_a3 := v38, r_a6 := rIn.r_a6, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s0 := v36, r_s1 := v28, r_s11 := rIn.r_s11, r_s2 := v1, r_s4 := v18, r_s8 := rIn.r_s8,
      r_s9 := rIn.r_s9, r_t0 := 0x0000014d#32, r_t1 := v30, r_t2 := v32, r_t4 := v34,
      r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  have h_or0 : v44 = s64Lo (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2
    (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := h_v44.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP3 z).1, mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9 3), mL64
    (montP2 z).2 (f9 2), mL64 (montP3 z).2 (f9 1), z (f17 4)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or1 : v46 = s64Hi (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2
    (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := h_v46.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP3 z).1, mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9 3), mL64
    (montP2 z).2 (f9 2), mL64 (montP3 z).2 (f9 1), z (f17 4)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or2 : v38 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := h_v38.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 4), z (f17 7)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or3 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a6
  have h_or4 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a7
  have h_or5 : rIn.r_ra = edL29 (f9 2) := h_r_ra
  have h_or6 : v36 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := h_v36.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 4), z (f17 7)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or7 : v28 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64
    (montP3 z).2 (f9 2))) := h_v28.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    4), mL64 (montP2 z).2 (f9 3), mL64 (montP3 z).2 (f9 2), z (f17 5)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or8 : rIn.r_s11 = SCALAR_LFACTOR := h_r_s11; have h_or9 : v1 = SCALAR_M29 := h_v1
  have h_or10 : v18 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_v18.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), z (f17 11)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or11 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := h_r_s8
  have h_or12 : rIn.r_s9 = edL29 (f9 3) := h_r_s9
  have h_or13 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or14 : v30 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64
    (montP3 z).2 (f9 2))) := h_v30.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    4), mL64 (montP2 z).2 (f9 3), mL64 (montP3 z).2 (f9 2), z (f17 5)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or15 : v32 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))) :=
    h_v32
  have h_or16 : v34 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3))) :=
    h_v34
  have h_or17 : rIn.r_t5 = edL29 (f9 1) := h_r_t5; have h_or18 : rIn.r_t6 = edL29 (f9 0) := h_r_t6
  have h_sw0 : v16 = s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_v16.trans (congrArg s64Lo
      (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9 8), z (f17 11)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a
      0)) rfl))
  change (outR, v16) = _
  dsimp only [outR, sigCut2Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_sw0]

private theorem sigTryFrom_seg2 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x60012778#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a6 := st0.mach.data.regs.get .a6, r_a7 := st0.mach.data.regs.get .a7,
        r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
        r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
        r_s3 := st0.mach.data.regs.get .s3, r_s6 := st0.mach.data.regs.get .s6,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t3 := st0.mach.data.regs.get .t3, r_t4 := st0.mach.data.regs.get .t4,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut1Regs } = sigCut1Canon z)
    (h_w60 : w 60 = s64Lo (z (f17 7)))
    (h_w66 : w 66 = s64Hi (z (f17 11)))
    (h_w67 : w 67 = s64Lo (z (f17 11)))
    (h_w80 : w 80 = s64Hi (z (f17 7)))
    :
    let wOut : Nat → BitVec 32 := (wUpd w 80 (s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 53 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6001281a#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a3 := st1.mach.data.regs.get .a3, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s0 := st1.mach.data.regs.get .s0, r_s1 := st1.mach.data.regs.get .s1,
        r_s11 := st1.mach.data.regs.get .s11, r_s2 := st1.mach.data.regs.get .s2,
        r_s4 := st1.mach.data.regs.get .s4, r_s8 := st1.mach.data.regs.get .s8,
        r_s9 := st1.mach.data.regs.get .s9, r_t0 := st1.mach.data.regs.get .t0,
        r_t1 := st1.mach.data.regs.get .t1, r_t2 := st1.mach.data.regs.get .t2,
        r_t4 := st1.mach.data.regs.get .t4, r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut2Regs } = sigCut2Canon z := by
  intro wOut
  let rIn : SigCut1Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a6 := st0.mach.data.regs.get .a6, r_a7 := st0.mach.data.regs.get .a7,
      r_ra := st0.mach.data.regs.get .ra, r_s0 := st0.mach.data.regs.get .s0,
      r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
      r_s3 := st0.mach.data.regs.get .s3, r_s6 := st0.mach.data.regs.get .s6,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t3 := st0.mach.data.regs.get .t3, r_t4 := st0.mach.data.regs.get .t4,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val rIn.r_ra), (.s0, .val
    rIn.r_s0), (.s1, .val rIn.r_s1), (.s11, .val rIn.r_s11), (.s3, .val rIn.r_s3), (.s6, .val
    rIn.r_s6), (.s8, .val rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val
    rIn.r_t1), (.t3, .val rIn.r_t3), (.t4, .val rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val
    rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg2_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut2Regs × CryptoMemV2
    :=
    let rO : SigCut2Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a3 := (s.regs.get .a3).eval,
        r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval,
        r_s0 := (s.regs.get .s0).eval, r_s1 := (s.regs.get .s1).eval,
        r_s11 := (s.regs.get .s11).eval, r_s2 := (s.regs.get .s2).eval,
        r_s4 := (s.regs.get .s4).eval, r_s8 := (s.regs.get .s8).eval, r_s9 := (s.regs.get .s9).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut2Regs × CryptoMemV2 :=
    (0x6001281a#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o.1, ⟨.word mulSp 99 (wUpd w 80
      (o.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_2 chk_stf_p2b_2 ⟨0x60012778#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg2_out_eq z rIn w hRegs h_w60 h_w66 h_w67 h_w80
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd w 80 (o.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut2Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a3).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1
      .s0).1, (hAg1 .s1).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s4).1, (hAg1 .s8).1, (hAg1 .s9).1,
      (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1 .t6).1]

private noncomputable def stf_seg3_out (rIn : SigCut2Regs) (w : Nat → BitVec 32) :
    SigCut3Regs × BitVec 32 :=
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := rIn.r_a1 + v2; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t1 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_t4 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_a3 + v8; let v10 := rvMulhu (v1) (rIn.r_t0); let v11 := w 76 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 71; let v14 := v0 <<< 20; let v15 := v14 + w 68
  let v16 := if (v15).ult (w 68) then 1#32 else 0#32; let v17 := v16 + v13; let v18 := v1 * rIn.r_t6
  let v19 := v18 + rIn.r_a0; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t5; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_t2
  let v28 := if (v27).ult (rIn.r_t2) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := rIn.r_s0 + v30
  let v32 := if (v31).ult (rIn.r_s0) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := w 74 - w 84; let v35 := v1 * 0x0000014d#32; let v36 := v35 + v34
  let v37 := if (v36).ult (v34) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := (v19).ushiftRight 29; let v40 := v21 <<< 3; let v41 := v40 ||| v39
  let v42 := (v21).ushiftRight 29; let v43 := v42 + v25; let v44 := v41 + v23
  let v45 := if (v44).ult (v23) then 1#32 else 0#32; let v46 := v45 + v43
  let outR : SigCut3Regs :=
    { r_a0 := v44, r_a1 := v46, r_a5 := v36, r_a6 := rIn.r_a6, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s0 := 0x0000014d#32, r_s1 := v27, r_s10 := w 84, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2,
      r_s4 := rIn.r_s4, r_s5 := v17, r_s6 := v31, r_s8 := rIn.r_s8, r_s9 := rIn.r_s9, r_t0 := v38,
      r_t2 := v33, r_t4 := v29, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  (outR, v15)

private theorem stf_seg3_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut2Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut2Canon z)
    (h_w68 : w 68 = s64Lo (z (f17 12)))
    (h_w71 : w 71 = s64Hi (z (f17 12)))
    (h_w74 : w 74 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))))
    (h_w76 : w 76 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))))
    (h_w84 : w 84 = s64Lo (z (f17 13)))
    :
    stf_seg3_out rIn w = (sigCut3Canon z, s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8)))) := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64
    (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := congrArg
    SigCut2Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi (((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64
    (montP1 z).2 (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))) := congrArg
    SigCut2Regs.r_a1 hR
  have h_r_a3 : rIn.r_a3 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := congrArg
    SigCut2Regs.r_a3 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut2Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut2Regs.r_a7 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg SigCut2Regs.r_ra hR
  have h_r_s0 : rIn.r_s0 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4))) := congrArg
    SigCut2Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
    mL64 (montP3 z).2 (f9 2))) := congrArg SigCut2Regs.r_s1 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg SigCut2Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut2Regs.r_s2 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg
    SigCut2Regs.r_s4 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := congrArg
    SigCut2Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg SigCut2Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = edL29 (f9 4) := congrArg SigCut2Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
    mL64 (montP3 z).2 (f9 2))) := congrArg SigCut2Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3)))
    := congrArg SigCut2Regs.r_t2 hR
  have h_r_t4 : rIn.r_t4 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3)))
    := congrArg SigCut2Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 1) := congrArg SigCut2Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = edL29 (f9 0) := congrArg SigCut2Regs.r_t6 hR
  let x0 := ((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) + mL64
    (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))
  let x1 := (z (f17 7) + mL64 (montP3 z).2 (f9 4))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x3 := (z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9
    2))
  let x4 := (z (f17 11) + mL64 (montP3 z).2 (f9 8))
  let x5 := (z (f17 9) + mL64 (montP1 z).2 (f9 8))
  let x6 := (z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3)); let x7 := z (f17 12)
  let x8 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))
  let x9 := (z (f17 8) + mL64 (montP0 z).2 (f9 8)); let x10 := z (f17 13)
  let x11 := mL64 (montP4 z).2 (f9 0); let x12 := mL64 (montP4 z).2 (f9 1)
  let x13 := mL64 (montP4 z).2 (f9 2); let x14 := mL64 (montP4 z).2 (f9 3)
  let x15 := mL64 (montP4 z).2 (f9 4); let x16 := mL64 (montP4 z).2 (f9 8); let x17 := (x16 + x7)
  let x18 := (x11 + x0); let x19 := (x12 + x3); let x20 := (x13 + x6); let x21 := (x1 + x14)
  let x22 := (x15 + x9); let x23 := (montP4 z).1; let x24 := (x23 + x19)
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := rIn.r_a1 + v2; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t1 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_t4 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_a3 + v8; let v10 := rvMulhu (v1) (rIn.r_t0); let v11 := w 76 + v10
  let v12 := (v1).ushiftRight 12; let v13 := v12 + w 71; let v14 := v0 <<< 20; let v15 := v14 + w 68
  let v16 := if (v15).ult (w 68) then 1#32 else 0#32; let v17 := v16 + v13; let v18 := v1 * rIn.r_t6
  let v19 := v18 + rIn.r_a0; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t5; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_t2
  let v28 := if (v27).ult (rIn.r_t2) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := rIn.r_s0 + v30
  let v32 := if (v31).ult (rIn.r_s0) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := w 74 - w 84; let v35 := v1 * 0x0000014d#32; let v36 := v35 + v34
  let v37 := if (v36).ult (v34) then 1#32 else 0#32; let v38 := v11 + v37
  let v39 := (v19).ushiftRight 29; let v40 := v21 <<< 3; let v41 := v40 ||| v39
  let v42 := (v21).ushiftRight 29; let v43 := v42 + v25; let v44 := v41 + v23
  let v45 := if (v44).ult (v23) then 1#32 else 0#32; let v46 := v45 + v43
  have h_v0 : v0 = s64Lo ((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2
    (f9 3) + mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a0) h_r_s11
  have h_v1 : v1 = (montP4 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_s2).trans (montP4_snd_eq z).symm
  have h_v2 : v2 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_t6).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_r_a1 h_v2
  have h_v4 : v4 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_t5).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x12 + s64Hi x3)) rfl h_r_t1 h_v4 (bv_expr_eq (bvEnv [s64Hi x12,
    s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_ra).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add_to v7 ((s64Hi x13 + s64Hi x6)) rfl h_r_t4 h_v6 (bv_expr_eq (bvEnv [s64Hi x13,
    s64Hi x6]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x14 := (congrArg2 rvMulhu h_v1 h_r_s9).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add v9 rfl h_r_a3 h_v8
  have h_v10 : v10 = s64Hi x15 := (congrArg2 rvMulhu h_v1 h_r_t0).trans (u64_mul_hi_s (montP4 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x15 + s64Hi x9)) rfl h_w76 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x15, s64Hi x9]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x16 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p4 z)
  have h_v13 := hi_add v13 rfl h_v12 h_w71
  have h_v14 : v14 = s64Lo x16 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p4 z)
  have h_v15 := lo_add v15 x17 rfl h_v14 h_w68 rfl
  have h_v16 := sltu_hi v16 x17 x7 x16 rfl h_v15 h_w68 (bv64_add_sub_right x16 x7)
  have h_v17 := hi_add_to v17 (s64Hi x17) rfl h_v16 h_v13 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x17,
    s64Hi x7]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_t6).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x18 rfl h_v18 h_r_a0 rfl
  have h_v20 := sltu_hi v20 x18 x11 x0 rfl h_v19 h_v18 (bv64_add_sub_left x11 x0)
  have h_v21 := hi_add_to v21 (s64Hi x18) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x11,
    s64Hi x18]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v22 : v22 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_t5).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x19 rfl h_v22 h_r_s1 rfl
  have h_v24 := sltu_hi v24 x19 x3 x12 rfl h_v23 h_r_s1 (bv64_add_sub_right x12 x3)
  have h_v25 := hi_add_to v25 (s64Hi x19) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x19,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x13 := (congrArg2 (· * ·) h_v1 h_r_ra).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x20 rfl h_v26 h_r_t2 rfl
  have h_v28 := sltu_hi v28 x20 x6 x13 rfl h_v27 h_r_t2 (bv64_add_sub_right x13 x6)
  have h_v29 := hi_add_to v29 (s64Hi x20) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x6]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v30 : v30 = s64Lo x14 := (congrArg2 (· * ·) h_v1 h_r_s9).trans (u64_mul_lo_s (montP4 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x21 rfl h_r_s0 h_v30 rfl
  have h_v32 := sltu_hi v32 x21 x1 x14 rfl h_v31 h_r_s0 (bv64_add_sub_left x1 x14)
  have h_v33 := hi_add_to v33 (s64Hi x21) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x14,
    s64Hi x21]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v34 := lo_sub v34 x9 rfl h_w74 h_w84 (show (x8 - x10) = x9 from bv_expr_eq (bvEnv [mL64
    (montP0 z).2 (f9 8), z (f17 8), z (f17 13)]) (.m (.p (.p (.a 1) (.a 0)) (.a 2)) (.a 2)) (.p (.a
    1) (.a 0)) rfl)
  have h_v35 : v35 = s64Lo x15 := (congrArg2 (· * ·) h_v1 edL29_4_eq).trans (u64_mul_lo_s (montP4
    z).2 (edL29 (f9 4)))
  have h_v36 := lo_add v36 x22 rfl h_v35 h_v34 rfl
  have h_v37 := sltu_hi v37 x22 x9 x15 rfl h_v36 h_v34 (bv64_add_sub_right x15 x9)
  have h_v38 := hi_add_to v38 (s64Hi x22) rfl h_v11 h_v37 (bv_expr_eq (bvEnv [s64Hi x15, s64Hi x22,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v39 : v39 = (s64Lo x18).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v40 : v40 = s64Hi x18 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v41 : v41 = s64Lo x23 := ((congrArg2 (· ||| ·) h_v40 h_v39).trans (u64_shr29_lo_hl
    x18)).trans (congrArg s64Lo (shr29_eq_of (BitVec.add_comm x11 x0) (montP4_fst_eq z)))
  have h_v42 : v42 = s64Hi x23 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x18)).trans (congrArg s64Hi (shr29_eq_of (BitVec.add_comm x11 x0) (montP4_fst_eq z)))
  have h_v43 := hi_add_to v43 ((s64Hi x19 + s64Hi x23)) rfl h_v42 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x19, s64Hi x23]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v44 := lo_add v44 x24 rfl h_v41 h_v23 rfl
  have h_v45 := sltu_hi v45 x24 x19 x23 rfl h_v44 h_v23 (bv64_add_sub_right x23 x19)
  have h_v46 := hi_add_to v46 (s64Hi x24) rfl h_v45 h_v43 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x23,
    s64Hi x24]) (.p (.m (.m (.a 2) (.a 0)) (.a 1)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  let outR : SigCut3Regs :=
    { r_a0 := v44, r_a1 := v46, r_a5 := v36, r_a6 := rIn.r_a6, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s0 := 0x0000014d#32, r_s1 := v27, r_s10 := w 84, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2,
      r_s4 := rIn.r_s4, r_s5 := v17, r_s6 := v31, r_s8 := rIn.r_s8, r_s9 := rIn.r_s9, r_t0 := v38,
      r_t2 := v33, r_t4 := v29, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  have h_or0 : v44 = s64Lo (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2
    (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := h_v44.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP4 z).1, mL64 (montP1 z).2 (f9 4), mL64 (montP2 z).2 (f9 3), mL64
    (montP3 z).2 (f9 2), mL64 (montP4 z).2 (f9 1), z (f17 5)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or1 : v46 = s64Hi (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2
    (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := h_v46.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP4 z).1, mL64 (montP1 z).2 (f9 4), mL64 (montP2 z).2 (f9 3), mL64
    (montP3 z).2 (f9 2), mL64 (montP4 z).2 (f9 1), z (f17 5)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or2 : v36 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))) :=
    h_v36.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9
    4), z (f17 8)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or3 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a6
  have h_or4 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a7
  have h_or5 : rIn.r_ra = edL29 (f9 2) := h_r_ra
  have h_or6 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or7 : v27 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64
    (montP4 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9
    4), mL64 (montP3 z).2 (f9 3), mL64 (montP4 z).2 (f9 2), z (f17 6)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or8 : w 84 = s64Lo (z (f17 13)) := h_w84
  have h_or9 : rIn.r_s11 = SCALAR_LFACTOR := h_r_s11; have h_or10 : rIn.r_s2 = SCALAR_M29 := h_r_s2
  have h_or11 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_r_s4
  have h_or12 : v17 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_v17.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), z (f17 12)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a 0))
    rfl))
  have h_or13 : v31 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))) :=
    h_v31
  have h_or14 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := h_r_s8
  have h_or15 : rIn.r_s9 = edL29 (f9 3) := h_r_s9
  have h_or16 : v38 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))) :=
    h_v38.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9
    4), z (f17 8)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or17 : v33 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))) :=
    h_v33
  have h_or18 : v29 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64
    (montP4 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9
    4), mL64 (montP3 z).2 (f9 3), mL64 (montP4 z).2 (f9 2), z (f17 6)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or19 : rIn.r_t5 = edL29 (f9 1) := h_r_t5; have h_or20 : rIn.r_t6 = edL29 (f9 0) := h_r_t6
  have h_sw0 : v15 = s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_v15.trans (congrArg s64Lo
      (bv_expr_eq (bvEnv [mL64 (montP4 z).2 (f9 8), z (f17 12)]) (.p (.a 0) (.a 1)) (.p (.a 1) (.a
      0)) rfl))
  change (outR, v15) = _
  dsimp only [outR, sigCut3Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19, h_or20, h_sw0]

private theorem sigTryFrom_seg3 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6001281a#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a3 := st0.mach.data.regs.get .a3, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s0 := st0.mach.data.regs.get .s0, r_s1 := st0.mach.data.regs.get .s1,
        r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
        r_s4 := st0.mach.data.regs.get .s4, r_s8 := st0.mach.data.regs.get .s8,
        r_s9 := st0.mach.data.regs.get .s9, r_t0 := st0.mach.data.regs.get .t0,
        r_t1 := st0.mach.data.regs.get .t1, r_t2 := st0.mach.data.regs.get .t2,
        r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut2Regs } = sigCut2Canon z)
    (h_w68 : w 68 = s64Lo (z (f17 12)))
    (h_w71 : w 71 = s64Hi (z (f17 12)))
    (h_w74 : w 74 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))))
    (h_w76 : w 76 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))))
    (h_w84 : w 84 = s64Lo (z (f17 13)))
    :
    let wOut : Nat → BitVec 32 := (wUpd w 76 (s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 54 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x600128cc#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a5 := st1.mach.data.regs.get .a5, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s0 := st1.mach.data.regs.get .s0, r_s1 := st1.mach.data.regs.get .s1,
        r_s10 := st1.mach.data.regs.get .s10, r_s11 := st1.mach.data.regs.get .s11,
        r_s2 := st1.mach.data.regs.get .s2, r_s4 := st1.mach.data.regs.get .s4,
        r_s5 := st1.mach.data.regs.get .s5, r_s6 := st1.mach.data.regs.get .s6,
        r_s8 := st1.mach.data.regs.get .s8, r_s9 := st1.mach.data.regs.get .s9,
        r_t0 := st1.mach.data.regs.get .t0, r_t2 := st1.mach.data.regs.get .t2,
        r_t4 := st1.mach.data.regs.get .t4, r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut3Regs } = sigCut3Canon z := by
  intro wOut
  let rIn : SigCut2Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a3 := st0.mach.data.regs.get .a3, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s0 := st0.mach.data.regs.get .s0, r_s1 := st0.mach.data.regs.get .s1,
      r_s11 := st0.mach.data.regs.get .s11, r_s2 := st0.mach.data.regs.get .s2,
      r_s4 := st0.mach.data.regs.get .s4, r_s8 := st0.mach.data.regs.get .s8,
      r_s9 := st0.mach.data.regs.get .s9, r_t0 := st0.mach.data.regs.get .t0,
      r_t1 := st0.mach.data.regs.get .t1, r_t2 := st0.mach.data.regs.get .t2,
      r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a3, .val rIn.r_a3), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val
    rIn.r_ra), (.s0, .val rIn.r_s0), (.s1, .val rIn.r_s1), (.s11, .val rIn.r_s11), (.s2, .val
    rIn.r_s2), (.s4, .val rIn.r_s4), (.s8, .val rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val
    rIn.r_t0), (.t1, .val rIn.r_t1), (.t2, .val rIn.r_t2), (.t4, .val rIn.r_t4), (.t5, .val
    rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg3_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut3Regs × CryptoMemV2
    :=
    let rO : SigCut3Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a5 := (s.regs.get .a5).eval,
        r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval,
        r_s0 := (s.regs.get .s0).eval, r_s1 := (s.regs.get .s1).eval,
        r_s10 := (s.regs.get .s10).eval, r_s11 := (s.regs.get .s11).eval,
        r_s2 := (s.regs.get .s2).eval, r_s4 := (s.regs.get .s4).eval, r_s5 := (s.regs.get .s5).eval,
        r_s6 := (s.regs.get .s6).eval, r_s8 := (s.regs.get .s8).eval, r_s9 := (s.regs.get .s9).eval,
        r_t0 := (s.regs.get .t0).eval, r_t2 := (s.regs.get .t2).eval, r_t4 := (s.regs.get .t4).eval,
        r_t5 := (s.regs.get .t5).eval, r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut3Regs × CryptoMemV2 :=
    (0x600128cc#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o.1, ⟨.word mulSp 99 (wUpd w 76
      (o.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_3 chk_stf_p2b_3 ⟨0x6001281a#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg3_out_eq z rIn w hRegs h_w68 h_w71 h_w74 h_w76 h_w84
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd w 76 (o.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut3Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a5).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1
      .s0).1, (hAg1 .s1).1, (hAg1 .s10).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s4).1, (hAg1 .s5).1,
      (hAg1 .s6).1, (hAg1 .s8).1, (hAg1 .s9).1, (hAg1 .t0).1, (hAg1 .t2).1, (hAg1 .t4).1, (hAg1
      .t5).1, (hAg1 .t6).1]

private noncomputable def stf_seg4_out (rIn : SigCut3Regs) (w : Nat → BitVec 32) :
    SigCut4Regs × BitVec 32 :=
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := rIn.r_a1 + v2; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t4 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_t2 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_t0 + v8; let v10 := rvMulhu (v1) (rIn.r_s0); let v11 := rIn.r_s8 + v10
  let v12 := (v1).ushiftRight 12; let v13 := w 88 + v12; let v14 := v0 <<< 20
  let v15 := rIn.r_s10 + v14; let v16 := if (v15).ult (v14) then 1#32 else 0#32
  let v17 := v13 + v16; let v18 := v1 * rIn.r_t6; let v19 := rIn.r_a0 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t5
  let v23 := v22 + rIn.r_s1; let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32
  let v25 := v24 + v5; let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_s6
  let v28 := if (v27).ult (rIn.r_s6) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := rIn.r_a5 + v30
  let v32 := if (v31).ult (rIn.r_a5) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * 0x0000014d#32; let v35 := v34 + w 75
  let v36 := if (v35).ult (w 75) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v38 ||| v39
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v42 + v44
  let outR : SigCut4Regs :=
    { r_a0 := v43, r_a1 := v45, r_a3 := v35, r_a6 := rIn.r_a6, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s1 := v27, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s3 := v31, r_s4 := rIn.r_s4,
      r_s5 := rIn.r_s5, r_s8 := v37, r_s9 := rIn.r_s9, r_t0 := v33, r_t1 := v17, r_t2 := v29,
      r_t4 := 0x0000014d#32, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  (outR, v15)

private theorem stf_seg4_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut3Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut3Canon z)
    (h_w75 : w 75 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8))))
    (h_w88 : w 88 = s64Hi (z (f17 13)))
    :
    stf_seg4_out rIn w = (sigCut4Canon z, s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))) := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64
    (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := congrArg
    SigCut3Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi (((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64
    (montP2 z).2 (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))) := congrArg
    SigCut3Regs.r_a1 hR
  have h_r_a5 : rIn.r_a5 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4)))
    := congrArg SigCut3Regs.r_a5 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut3Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut3Regs.r_a7 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg SigCut3Regs.r_ra hR
  have h_r_s0 : rIn.r_s0 = edL29 (f9 4) := congrArg SigCut3Regs.r_s0 hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
    mL64 (montP4 z).2 (f9 2))) := congrArg SigCut3Regs.r_s1 hR
  have h_r_s10 : rIn.r_s10 = s64Lo (z (f17 13)) := congrArg SigCut3Regs.r_s10 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg SigCut3Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut3Regs.r_s2 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg
    SigCut3Regs.r_s4 hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg
    SigCut3Regs.r_s5 hR
  have h_r_s6 : rIn.r_s6 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3)))
    := congrArg SigCut3Regs.r_s6 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := congrArg
    SigCut3Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg SigCut3Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4)))
    := congrArg SigCut3Regs.r_t0 hR
  have h_r_t2 : rIn.r_t2 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3)))
    := congrArg SigCut3Regs.r_t2 hR
  have h_r_t4 : rIn.r_t4 = s64Hi ((z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
    mL64 (montP4 z).2 (f9 2))) := congrArg SigCut3Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 1) := congrArg SigCut3Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = edL29 (f9 0) := congrArg SigCut3Regs.r_t6 hR
  let x0 := ((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) + mL64
    (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))
  let x1 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x3 := (z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9
    2))
  let x4 := z (f17 13); let x5 := (z (f17 11) + mL64 (montP3 z).2 (f9 8))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x7 := (z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3))
  let x8 := (z (f17 9) + mL64 (montP1 z).2 (f9 8)); let x9 := mL64 (montP5 z).2 (f9 0)
  let x10 := mL64 (montP5 z).2 (f9 1); let x11 := mL64 (montP5 z).2 (f9 2)
  let x12 := mL64 (montP5 z).2 (f9 3); let x13 := mL64 (montP5 z).2 (f9 4)
  let x14 := mL64 (montP5 z).2 (f9 8); let x15 := (x4 + x14); let x16 := (x0 + x9)
  let x17 := (x10 + x3); let x18 := (x11 + x7); let x19 := (x1 + x12); let x20 := (x13 + x8)
  let x21 := (montP5 z).1; let x22 := (x21 + x17)
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := rIn.r_a1 + v2; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t4 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_t2 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_t0 + v8; let v10 := rvMulhu (v1) (rIn.r_s0); let v11 := rIn.r_s8 + v10
  let v12 := (v1).ushiftRight 12; let v13 := w 88 + v12; let v14 := v0 <<< 20
  let v15 := rIn.r_s10 + v14; let v16 := if (v15).ult (v14) then 1#32 else 0#32
  let v17 := v13 + v16; let v18 := v1 * rIn.r_t6; let v19 := rIn.r_a0 + v18
  let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20; let v22 := v1 * rIn.r_t5
  let v23 := v22 + rIn.r_s1; let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32
  let v25 := v24 + v5; let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_s6
  let v28 := if (v27).ult (rIn.r_s6) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := rIn.r_a5 + v30
  let v32 := if (v31).ult (rIn.r_a5) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * 0x0000014d#32; let v35 := v34 + w 75
  let v36 := if (v35).ult (w 75) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v38 ||| v39
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v42 + v44
  have h_v0 : v0 = s64Lo ((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2
    (f9 3) + mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a0) h_r_s11
  have h_v1 : v1 = (montP5 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_s2).trans (montP5_snd_eq z).symm
  have h_v2 : v2 = s64Hi x9 := (congrArg2 rvMulhu h_v1 h_r_t6).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_r_a1 h_v2
  have h_v4 : v4 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_t5).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x10 + s64Hi x3)) rfl h_r_t4 h_v4 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_ra).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add_to v7 ((s64Hi x11 + s64Hi x7)) rfl h_r_t2 h_v6 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x7]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_s9).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add v9 rfl h_r_t0 h_v8
  have h_v10 : v10 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_s0).trans (u64_mul_hi_s (montP5 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x13 + s64Hi x8)) rfl h_r_s8 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p5 z)
  have h_v13 := hi_add_to v13 ((s64Hi x14 + s64Hi x4)) rfl h_w88 h_v12 (bv_expr_eq (bvEnv [s64Hi
    x14, s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v14 : v14 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p5 z)
  have h_v15 := lo_add v15 x15 rfl h_r_s10 h_v14 rfl
  have h_v16 := sltu_hi v16 x15 x14 x4 rfl h_v15 h_v14 (bv64_add_sub_right x4 x14)
  have h_v17 := hi_add_to v17 (s64Hi x15) rfl h_v13 h_v16 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x9 := (congrArg2 (· * ·) h_v1 h_r_t6).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x16 rfl h_r_a0 h_v18 rfl
  have h_v20 := sltu_hi v20 x16 x9 x0 rfl h_v19 h_v18 (bv64_add_sub_right x0 x9)
  have h_v21 := hi_add_to v21 (s64Hi x16) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v22 : v22 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_t5).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x17 rfl h_v22 h_r_s1 rfl
  have h_v24 := sltu_hi v24 x17 x3 x10 rfl h_v23 h_r_s1 (bv64_add_sub_right x10 x3)
  have h_v25 := hi_add_to v25 (s64Hi x17) rfl h_v24 h_v5 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x3]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_ra).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x18 rfl h_v26 h_r_s6 rfl
  have h_v28 := sltu_hi v28 x18 x7 x11 rfl h_v27 h_r_s6 (bv64_add_sub_right x11 x7)
  have h_v29 := hi_add_to v29 (s64Hi x18) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x7]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v30 : v30 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_s9).trans (u64_mul_lo_s (montP5 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x19 rfl h_r_a5 h_v30 rfl
  have h_v32 := sltu_hi v32 x19 x1 x12 rfl h_v31 h_r_a5 (bv64_add_sub_left x1 x12)
  have h_v33 := hi_add_to v33 (s64Hi x19) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x12,
    s64Hi x19]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v34 : v34 = s64Lo x13 := (congrArg2 (· * ·) h_v1 edL29_4_eq).trans (u64_mul_lo_s (montP5
    z).2 (edL29 (f9 4)))
  have h_v35 := lo_add v35 x20 rfl h_v34 h_w75 rfl
  have h_v36 := sltu_hi v36 x20 x8 x13 rfl h_v35 h_w75 (bv64_add_sub_right x13 x8)
  have h_v37 := hi_add_to v37 (s64Hi x20) rfl h_v11 h_v36 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x20,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v38 : v38 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v39 : v39 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v40 : v40 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v38 h_v39).trans (u64_shr29_lo_lh
    x16)).trans (congrArg s64Lo (montP5_fst_eq z))
  have h_v41 : v41 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP5_fst_eq z))
  have h_v42 := hi_add_to v42 ((s64Hi x17 + s64Hi x21)) rfl h_v41 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x17, s64Hi x21]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v43 := lo_add v43 x22 rfl h_v40 h_v23 rfl
  have h_v44 := sltu_hi v44 x22 x17 x21 rfl h_v43 h_v23 (bv64_add_sub_right x21 x17)
  have h_v45 := hi_add_to v45 (s64Hi x22) rfl h_v42 h_v44 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : SigCut4Regs :=
    { r_a0 := v43, r_a1 := v45, r_a3 := v35, r_a6 := rIn.r_a6, r_a7 := rIn.r_a7, r_ra := rIn.r_ra,
      r_s1 := v27, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s3 := v31, r_s4 := rIn.r_s4,
      r_s5 := rIn.r_s5, r_s8 := v37, r_s9 := rIn.r_s9, r_t0 := v33, r_t1 := v17, r_t2 := v29,
      r_t4 := 0x0000014d#32, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  have h_or0 : v43 = s64Lo (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2
    (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := h_v43.trans (congrArg s64Lo
    (bv_expr_eq (bvEnv [(montP5 z).1, mL64 (montP2 z).2 (f9 4), mL64 (montP3 z).2 (f9 3), mL64
    (montP4 z).2 (f9 2), mL64 (montP5 z).2 (f9 1), z (f17 6)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or1 : v45 = s64Hi (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2
    (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := h_v45.trans (congrArg s64Hi
    (bv_expr_eq (bvEnv [(montP5 z).1, mL64 (montP2 z).2 (f9 4), mL64 (montP3 z).2 (f9 3), mL64
    (montP4 z).2 (f9 2), mL64 (montP5 z).2 (f9 1), z (f17 6)]) (.p (.a 0) (.p (.a 4) (.p (.p (.p (.a
    5) (.a 1)) (.a 2)) (.a 3)))) (.p (.p (.p (.p (.p (.a 0) (.a 5)) (.a 1)) (.a 2)) (.a 3)) (.a 4))
    rfl))
  have h_or2 : v35 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))) :=
    h_v35.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9
    4), z (f17 9)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or3 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a6
  have h_or4 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := h_r_a7
  have h_or5 : rIn.r_ra = edL29 (f9 2) := h_r_ra
  have h_or6 : v27 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64
    (montP5 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9
    4), mL64 (montP4 z).2 (f9 3), mL64 (montP5 z).2 (f9 2), z (f17 7)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or7 : rIn.r_s11 = SCALAR_LFACTOR := h_r_s11; have h_or8 : rIn.r_s2 = SCALAR_M29 := h_r_s2
  have h_or9 : v31 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3))) := h_v31
  have h_or10 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_r_s4
  have h_or11 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s5
  have h_or12 : v37 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))) :=
    h_v37.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9 8), mL64 (montP5 z).2 (f9
    4), z (f17 9)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or13 : rIn.r_s9 = edL29 (f9 3) := h_r_s9
  have h_or14 : v33 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3))) := h_v33
  have h_or15 : v17 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_v17
  have h_or16 : v29 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64
    (montP5 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP3 z).2 (f9
    4), mL64 (montP4 z).2 (f9 3), mL64 (montP5 z).2 (f9 2), z (f17 7)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or17 : 0x0000014d#32 = edL29 (f9 4) := edL29_4_eq
  have h_or18 : rIn.r_t5 = edL29 (f9 1) := h_r_t5; have h_or19 : rIn.r_t6 = edL29 (f9 0) := h_r_t6
  have h_sw0 : v15 = s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_v15
  change (outR, v15) = _
  dsimp only [outR, sigCut4Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19, h_sw0]

private theorem sigTryFrom_seg4 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x600128cc#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a5 := st0.mach.data.regs.get .a5, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s0 := st0.mach.data.regs.get .s0, r_s1 := st0.mach.data.regs.get .s1,
        r_s10 := st0.mach.data.regs.get .s10, r_s11 := st0.mach.data.regs.get .s11,
        r_s2 := st0.mach.data.regs.get .s2, r_s4 := st0.mach.data.regs.get .s4,
        r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t2 := st0.mach.data.regs.get .t2,
        r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut3Regs } = sigCut3Canon z)
    (h_w75 : w 75 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8))))
    (h_w88 : w 88 = s64Hi (z (f17 13)))
    :
    let wOut : Nat → BitVec 32 := (wUpd w 88 (s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))))
    ∃ st1 : MmioState 32,
      Boot0Steps env 50 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x6001296a#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a3 := st1.mach.data.regs.get .a3, r_a6 := st1.mach.data.regs.get .a6,
        r_a7 := st1.mach.data.regs.get .a7, r_ra := st1.mach.data.regs.get .ra,
        r_s1 := st1.mach.data.regs.get .s1, r_s11 := st1.mach.data.regs.get .s11,
        r_s2 := st1.mach.data.regs.get .s2, r_s3 := st1.mach.data.regs.get .s3,
        r_s4 := st1.mach.data.regs.get .s4, r_s5 := st1.mach.data.regs.get .s5,
        r_s8 := st1.mach.data.regs.get .s8, r_s9 := st1.mach.data.regs.get .s9,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t2 := st1.mach.data.regs.get .t2, r_t4 := st1.mach.data.regs.get .t4,
        r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut4Regs } = sigCut4Canon z := by
  intro wOut
  let rIn : SigCut3Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a5 := st0.mach.data.regs.get .a5, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s0 := st0.mach.data.regs.get .s0, r_s1 := st0.mach.data.regs.get .s1,
      r_s10 := st0.mach.data.regs.get .s10, r_s11 := st0.mach.data.regs.get .s11,
      r_s2 := st0.mach.data.regs.get .s2, r_s4 := st0.mach.data.regs.get .s4,
      r_s5 := st0.mach.data.regs.get .s5, r_s6 := st0.mach.data.regs.get .s6,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t2 := st0.mach.data.regs.get .t2,
      r_t4 := st0.mach.data.regs.get .t4, r_t5 := st0.mach.data.regs.get .t5,
      r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a5, .val rIn.r_a5), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val
    rIn.r_ra), (.s0, .val rIn.r_s0), (.s1, .val rIn.r_s1), (.s10, .val rIn.r_s10), (.s11, .val
    rIn.r_s11), (.s2, .val rIn.r_s2), (.s4, .val rIn.r_s4), (.s5, .val rIn.r_s5), (.s6, .val
    rIn.r_s6), (.s8, .val rIn.r_s8), (.s9, .val rIn.r_s9), (.t0, .val rIn.r_t0), (.t2, .val
    rIn.r_t2), (.t4, .val rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg4_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut4Regs × CryptoMemV2
    :=
    let rO : SigCut4Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a3 := (s.regs.get .a3).eval,
        r_a6 := (s.regs.get .a6).eval, r_a7 := (s.regs.get .a7).eval, r_ra := (s.regs.get .ra).eval,
        r_s1 := (s.regs.get .s1).eval, r_s11 := (s.regs.get .s11).eval,
        r_s2 := (s.regs.get .s2).eval, r_s3 := (s.regs.get .s3).eval, r_s4 := (s.regs.get .s4).eval,
        r_s5 := (s.regs.get .s5).eval, r_s8 := (s.regs.get .s8).eval, r_s9 := (s.regs.get .s9).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t2 := (s.regs.get .t2).eval,
        r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut4Regs × CryptoMemV2 :=
    (0x6001296a#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o.1, ⟨.word mulSp 99 (wUpd w 88
      (o.2)), .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_4 chk_stf_p2b_4 ⟨0x600128cc#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg4_out_eq z rIn w hRegs h_w75 h_w88
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  have hWOutEq : (wUpd w 88 (o.2)) = wOut := by
    dsimp only [wOut, o]; rw [hOEq]
  rw [hWOutEq] at hSep1
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut4Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans (congrArg Prod.fst hOEq)
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a3).1, (hAg1 .a6).1, (hAg1 .a7).1, (hAg1 .ra).1, (hAg1
      .s1).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s3).1, (hAg1 .s4).1, (hAg1 .s5).1, (hAg1 .s8).1,
      (hAg1 .s9).1, (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t2).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1
      .t6).1]

private noncomputable def stf_seg5_out (rIn : SigCut4Regs) (w : Nat → BitVec 32) :
    SigCut5Regs :=
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := rIn.r_a1 + v2; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t2 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_t0 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_s8 + v8; let v10 := rvMulhu (v1) (rIn.r_t4); let v11 := rIn.r_a6 + v10
  let v12 := (v1).ushiftRight 12; let v13 := w 85 + v12; let v14 := v0 <<< 20; let v15 := w 82 + v14
  let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v13 + v16; let v18 := v1 * rIn.r_t6
  let v19 := rIn.r_a0 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t5; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_s3
  let v28 := if (v27).ult (rIn.r_s3) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := v30 + rIn.r_a3
  let v32 := if (v31).ult (rIn.r_a3) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * rIn.r_t4; let v35 := v34 + rIn.r_a7
  let v36 := if (v35).ult (rIn.r_a7) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v38 ||| v39
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v42 + v44
  let outR : SigCut5Regs :=
    { r_a0 := v43, r_a1 := v45, r_a2 := v35, r_a6 := v37, r_ra := rIn.r_ra, r_s0 := v31,
      r_s1 := v27, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s4 := rIn.r_s4, r_s5 := rIn.r_s5,
      r_s6 := v15, r_s8 := v33, r_s9 := rIn.r_s9, r_t0 := v17, r_t1 := rIn.r_t1, r_t3 := v29,
      r_t4 := rIn.r_t4, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
  outR

private theorem stf_seg5_out_eq (z : Fin 17 → BitVec 64) (rIn : SigCut4Regs) (w : Nat → BitVec 32)
    (hR : rIn = sigCut4Canon z)
    (h_w82 : w 82 = s64Lo (z (f17 14)))
    (h_w85 : w 85 = s64Hi (z (f17 14)))
    :
    stf_seg5_out rIn w = sigCut5Canon z := by
  have h_r_a0 : rIn.r_a0 = s64Lo (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64
    (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := congrArg
    SigCut4Regs.r_a0 hR
  have h_r_a1 : rIn.r_a1 = s64Hi (((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64
    (montP3 z).2 (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))) := congrArg
    SigCut4Regs.r_a1 hR
  have h_r_a3 : rIn.r_a3 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4)))
    := congrArg SigCut4Regs.r_a3 hR
  have h_r_a6 : rIn.r_a6 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut4Regs.r_a6 hR
  have h_r_a7 : rIn.r_a7 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8))) := congrArg
    SigCut4Regs.r_a7 hR
  have h_r_ra : rIn.r_ra = edL29 (f9 2) := congrArg SigCut4Regs.r_ra hR
  have h_r_s1 : rIn.r_s1 = s64Lo ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
    mL64 (montP5 z).2 (f9 2))) := congrArg SigCut4Regs.r_s1 hR
  have h_r_s11 : rIn.r_s11 = SCALAR_LFACTOR := congrArg SigCut4Regs.r_s11 hR
  have h_r_s2 : rIn.r_s2 = SCALAR_M29 := congrArg SigCut4Regs.r_s2 hR
  have h_r_s3 : rIn.r_s3 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3))) := congrArg SigCut4Regs.r_s3 hR
  have h_r_s4 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := congrArg
    SigCut4Regs.r_s4 hR
  have h_r_s5 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := congrArg
    SigCut4Regs.r_s5 hR
  have h_r_s8 : rIn.r_s8 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4)))
    := congrArg SigCut4Regs.r_s8 hR
  have h_r_s9 : rIn.r_s9 = edL29 (f9 3) := congrArg SigCut4Regs.r_s9 hR
  have h_r_t0 : rIn.r_t0 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
    mL64 (montP5 z).2 (f9 3))) := congrArg SigCut4Regs.r_t0 hR
  have h_r_t1 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := congrArg
    SigCut4Regs.r_t1 hR
  have h_r_t2 : rIn.r_t2 = s64Hi ((z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
    mL64 (montP5 z).2 (f9 2))) := congrArg SigCut4Regs.r_t2 hR
  have h_r_t4 : rIn.r_t4 = edL29 (f9 4) := congrArg SigCut4Regs.r_t4 hR
  have h_r_t5 : rIn.r_t5 = edL29 (f9 1) := congrArg SigCut4Regs.r_t5 hR
  have h_r_t6 : rIn.r_t6 = edL29 (f9 0) := congrArg SigCut4Regs.r_t6 hR
  let x0 := ((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) + mL64
    (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))
  let x1 := (z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4))
  let x2 := (z (f17 10) + mL64 (montP2 z).2 (f9 8))
  let x3 := (z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) + mL64 (montP5 z).2 (f9
    2))
  let x4 := (z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64 (montP5 z).2 (f9
    3))
  let x5 := (z (f17 11) + mL64 (montP3 z).2 (f9 8))
  let x6 := (z (f17 12) + mL64 (montP4 z).2 (f9 8))
  let x7 := (z (f17 13) + mL64 (montP5 z).2 (f9 8)); let x8 := z (f17 14)
  let x9 := mL64 (montP6 z).2 (f9 0); let x10 := mL64 (montP6 z).2 (f9 1)
  let x11 := mL64 (montP6 z).2 (f9 2); let x12 := mL64 (montP6 z).2 (f9 3)
  let x13 := mL64 (montP6 z).2 (f9 4); let x14 := mL64 (montP6 z).2 (f9 8); let x15 := (x8 + x14)
  let x16 := (x0 + x9); let x17 := (x10 + x3); let x18 := (x11 + x4); let x19 := (x12 + x1)
  let x20 := (x13 + x2); let x21 := (montP6 z).1; let x22 := (x21 + x17)
  let v0 := rIn.r_a0 * rIn.r_s11; let v1 := v0 &&& rIn.r_s2; let v2 := rvMulhu (v1) (rIn.r_t6)
  let v3 := rIn.r_a1 + v2; let v4 := rvMulhu (v1) (rIn.r_t5); let v5 := rIn.r_t2 + v4
  let v6 := rvMulhu (v1) (rIn.r_ra); let v7 := rIn.r_t0 + v6; let v8 := rvMulhu (v1) (rIn.r_s9)
  let v9 := rIn.r_s8 + v8; let v10 := rvMulhu (v1) (rIn.r_t4); let v11 := rIn.r_a6 + v10
  let v12 := (v1).ushiftRight 12; let v13 := w 85 + v12; let v14 := v0 <<< 20; let v15 := w 82 + v14
  let v16 := if (v15).ult (v14) then 1#32 else 0#32; let v17 := v13 + v16; let v18 := v1 * rIn.r_t6
  let v19 := rIn.r_a0 + v18; let v20 := if (v19).ult (v18) then 1#32 else 0#32; let v21 := v3 + v20
  let v22 := v1 * rIn.r_t5; let v23 := v22 + rIn.r_s1
  let v24 := if (v23).ult (rIn.r_s1) then 1#32 else 0#32; let v25 := v5 + v24
  let v26 := v1 * rIn.r_ra; let v27 := v26 + rIn.r_s3
  let v28 := if (v27).ult (rIn.r_s3) then 1#32 else 0#32; let v29 := v7 + v28
  let v30 := v1 * rIn.r_s9; let v31 := v30 + rIn.r_a3
  let v32 := if (v31).ult (rIn.r_a3) then 1#32 else 0#32; let v33 := v9 + v32
  let v34 := v1 * rIn.r_t4; let v35 := v34 + rIn.r_a7
  let v36 := if (v35).ult (rIn.r_a7) then 1#32 else 0#32; let v37 := v11 + v36
  let v38 := (v19).ushiftRight 29; let v39 := v21 <<< 3; let v40 := v38 ||| v39
  let v41 := (v21).ushiftRight 29; let v42 := v41 + v25; let v43 := v40 + v23
  let v44 := if (v43).ult (v23) then 1#32 else 0#32; let v45 := v42 + v44
  have h_v0 : v0 = s64Lo ((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2
    (f9 3) + mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1)) * SCALAR_LFACTOR := congrArg2 (· *
    ·) (h_r_a0) h_r_s11
  have h_v1 : v1 = (montP6 z).2 := (congrArg2 (· &&& ·) h_v0 h_r_s2).trans (montP6_snd_eq z).symm
  have h_v2 : v2 = s64Hi x9 := (congrArg2 rvMulhu h_v1 h_r_t6).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 0)))
  have h_v3 := hi_add v3 rfl h_r_a1 h_v2
  have h_v4 : v4 = s64Hi x10 := (congrArg2 rvMulhu h_v1 h_r_t5).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 1)))
  have h_v5 := hi_add_to v5 ((s64Hi x10 + s64Hi x3)) rfl h_r_t2 h_v4 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x3]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v6 : v6 = s64Hi x11 := (congrArg2 rvMulhu h_v1 h_r_ra).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 2)))
  have h_v7 := hi_add_to v7 ((s64Hi x11 + s64Hi x4)) rfl h_r_t0 h_v6 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x4]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v8 : v8 = s64Hi x12 := (congrArg2 rvMulhu h_v1 h_r_s9).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 3)))
  have h_v9 := hi_add v9 rfl h_r_s8 h_v8
  have h_v10 : v10 = s64Hi x13 := (congrArg2 rvMulhu h_v1 h_r_t4).trans (u64_mul_hi_s (montP6 z).2
    (edL29 (f9 4)))
  have h_v11 := hi_add_to v11 ((s64Hi x13 + s64Hi x2)) rfl h_r_a6 h_v10 (bv_expr_eq (bvEnv [s64Hi
    x13, s64Hi x2]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v12 : v12 = s64Hi x14 := (congrArg (·.ushiftRight 12) h_v1).trans (u64_mul_L8_hi_p6 z)
  have h_v13 := hi_add_to v13 ((s64Hi x14 + s64Hi x8)) rfl h_w85 h_v12 (bv_expr_eq (bvEnv [s64Hi
    x14, s64Hi x8]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v14 : v14 = s64Lo x14 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v0).trans
    (u64_mul_L8_lo_p6 z)
  have h_v15 := lo_add v15 x15 rfl h_w82 h_v14 rfl
  have h_v16 := sltu_hi v16 x15 x14 x8 rfl h_v15 h_v14 (bv64_add_sub_right x8 x14)
  have h_v17 := hi_add_to v17 (s64Hi x15) rfl h_v13 h_v16 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x15,
    s64Hi x8]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v18 : v18 = s64Lo x9 := (congrArg2 (· * ·) h_v1 h_r_t6).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 0)))
  have h_v19 := lo_add v19 x16 rfl h_r_a0 h_v18 rfl
  have h_v20 := sltu_hi v20 x16 x9 x0 rfl h_v19 h_v18 (bv64_add_sub_right x0 x9)
  have h_v21 := hi_add_to v21 (s64Hi x16) rfl h_v3 h_v20 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x16,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v22 : v22 = s64Lo x10 := (congrArg2 (· * ·) h_v1 h_r_t5).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 1)))
  have h_v23 := lo_add v23 x17 rfl h_v22 h_r_s1 rfl
  have h_v24 := sltu_hi v24 x17 x3 x10 rfl h_v23 h_r_s1 (bv64_add_sub_right x10 x3)
  have h_v25 := hi_add_to v25 (s64Hi x17) rfl h_v5 h_v24 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x17,
    s64Hi x3]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v26 : v26 = s64Lo x11 := (congrArg2 (· * ·) h_v1 h_r_ra).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 2)))
  have h_v27 := lo_add v27 x18 rfl h_v26 h_r_s3 rfl
  have h_v28 := sltu_hi v28 x18 x4 x11 rfl h_v27 h_r_s3 (bv64_add_sub_right x11 x4)
  have h_v29 := hi_add_to v29 (s64Hi x18) rfl h_v7 h_v28 (bv_expr_eq (bvEnv [s64Hi x11, s64Hi x18,
    s64Hi x4]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v30 : v30 = s64Lo x12 := (congrArg2 (· * ·) h_v1 h_r_s9).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 3)))
  have h_v31 := lo_add v31 x19 rfl h_v30 h_r_a3 rfl
  have h_v32 := sltu_hi v32 x19 x1 x12 rfl h_v31 h_r_a3 (bv64_add_sub_right x12 x1)
  have h_v33 := hi_add_to v33 (s64Hi x19) rfl h_v9 h_v32 (bv_expr_eq (bvEnv [s64Hi x1, s64Hi x12,
    s64Hi x19]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v34 : v34 = s64Lo x13 := (congrArg2 (· * ·) h_v1 h_r_t4).trans (u64_mul_lo_s (montP6 z).2
    (edL29 (f9 4)))
  have h_v35 := lo_add v35 x20 rfl h_v34 h_r_a7 rfl
  have h_v36 := sltu_hi v36 x20 x2 x13 rfl h_v35 h_r_a7 (bv64_add_sub_right x13 x2)
  have h_v37 := hi_add_to v37 (s64Hi x20) rfl h_v11 h_v36 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x2,
    s64Hi x20]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v38 : v38 = (s64Lo x16).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v19
  have h_v39 : v39 = s64Hi x16 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v21
  have h_v40 : v40 = s64Lo x21 := ((congrArg2 (· ||| ·) h_v38 h_v39).trans (u64_shr29_lo_lh
    x16)).trans (congrArg s64Lo (montP6_fst_eq z))
  have h_v41 : v41 = s64Hi x21 := ((congrArg (·.ushiftRight 29) h_v21).trans (u64_shr29_hi
    x16)).trans (congrArg s64Hi (montP6_fst_eq z))
  have h_v42 := hi_add_to v42 ((s64Hi x17 + s64Hi x21)) rfl h_v41 h_v25 (bv_expr_eq (bvEnv [s64Hi
    x17, s64Hi x21]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v43 := lo_add v43 x22 rfl h_v40 h_v23 rfl
  have h_v44 := sltu_hi v44 x22 x17 x21 rfl h_v43 h_v23 (bv64_add_sub_right x21 x17)
  have h_v45 := hi_add_to v45 (s64Hi x22) rfl h_v42 h_v44 (bv_expr_eq (bvEnv [s64Hi x17, s64Hi x21,
    s64Hi x22]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  let outR : SigCut5Regs :=
    { r_a0 := v43, r_a1 := v45, r_a2 := v35, r_a6 := v37, r_ra := rIn.r_ra, r_s0 := v31,
      r_s1 := v27, r_s11 := rIn.r_s11, r_s2 := rIn.r_s2, r_s4 := rIn.r_s4, r_s5 := rIn.r_s5,
      r_s6 := v15, r_s8 := v33, r_s9 := rIn.r_s9, r_t0 := v17, r_t1 := rIn.r_t1, r_t3 := v29,
      r_t4 := rIn.r_t4, r_t5 := rIn.r_t5, r_t6 := rIn.r_t6 }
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
  have h_or2 : v35 = s64Lo ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))) :=
    h_v35.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9
    4), z (f17 10)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or3 : v37 = s64Hi ((z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4))) :=
    h_v37.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP2 z).2 (f9 8), mL64 (montP6 z).2 (f9
    4), z (f17 10)]) (.p (.a 1) (.p (.a 2) (.a 0))) (.p (.p (.a 2) (.a 0)) (.a 1)) rfl))
  have h_or4 : rIn.r_ra = edL29 (f9 2) := h_r_ra
  have h_or5 : v31 = s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3))) := h_v31.trans (congrArg s64Lo (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), z (f17 9)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or6 : v27 = s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := h_v27.trans (congrArg s64Lo (bv_expr_eq
    (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64
    (montP6 z).2 (f9 2), z (f17 8)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or7 : rIn.r_s11 = SCALAR_LFACTOR := h_r_s11; have h_or8 : rIn.r_s2 = SCALAR_M29 := h_r_s2
  have h_or9 : rIn.r_s4 = s64Hi ((z (f17 11) + mL64 (montP3 z).2 (f9 8))) := h_r_s4
  have h_or10 : rIn.r_s5 = s64Hi ((z (f17 12) + mL64 (montP4 z).2 (f9 8))) := h_r_s5
  have h_or11 : v15 = s64Lo ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_v15
  have h_or12 : v33 = s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) + mL64
    (montP6 z).2 (f9 3))) := h_v33.trans (congrArg s64Hi (bv_expr_eq (bvEnv [mL64 (montP1 z).2 (f9
    8), mL64 (montP5 z).2 (f9 4), mL64 (montP6 z).2 (f9 3), z (f17 9)]) (.p (.a 2) (.p (.p (.a 3)
    (.a 0)) (.a 1))) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl))
  have h_or13 : rIn.r_s9 = edL29 (f9 3) := h_r_s9
  have h_or14 : v17 = s64Hi ((z (f17 14) + mL64 (montP6 z).2 (f9 8))) := h_v17
  have h_or15 : rIn.r_t1 = s64Hi ((z (f17 13) + mL64 (montP5 z).2 (f9 8))) := h_r_t1
  have h_or16 : v29 = s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) + mL64
    (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2))) := h_v29.trans (congrArg s64Hi (bv_expr_eq
    (bvEnv [mL64 (montP0 z).2 (f9 8), mL64 (montP4 z).2 (f9 4), mL64 (montP5 z).2 (f9 3), mL64
    (montP6 z).2 (f9 2), z (f17 8)]) (.p (.a 3) (.p (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2))) (.p (.p
    (.p (.p (.a 4) (.a 0)) (.a 1)) (.a 2)) (.a 3)) rfl))
  have h_or17 : rIn.r_t4 = edL29 (f9 4) := h_r_t4; have h_or18 : rIn.r_t5 = edL29 (f9 1) := h_r_t5
  have h_or19 : rIn.r_t6 = edL29 (f9 0) := h_r_t6
  change outR = _
  dsimp only [outR, sigCut5Canon]
  rw [h_or0, h_or1, h_or2, h_or3, h_or4, h_or5, h_or6, h_or7, h_or8, h_or9, h_or10, h_or11, h_or12,
      h_or13, h_or14, h_or15, h_or16, h_or17, h_or18, h_or19]

private theorem sigTryFrom_seg5 (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32) (z : Fin 17 → BitVec 64)
    (hPc : st0.mach.pc = pc64 0x6001296a#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp)
    (hWV : (CryptoRegionV2.word mulSp 99 w).Valid)
    (hMem : st0.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w).asSep ⋆ frame)
    (hRegs :
      { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
        r_a3 := st0.mach.data.regs.get .a3, r_a6 := st0.mach.data.regs.get .a6,
        r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
        r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
        r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
        r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
        r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
        r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
        r_t2 := st0.mach.data.regs.get .t2, r_t4 := st0.mach.data.regs.get .t4,
        r_t5 := st0.mach.data.regs.get .t5,
        r_t6 := st0.mach.data.regs.get .t6 : SigCut4Regs } = sigCut4Canon z)
    (h_w82 : w 82 = s64Lo (z (f17 14)))
    (h_w85 : w 85 = s64Hi (z (f17 14)))
    :
    let wOut : Nat → BitVec 32 := w
    ∃ st1 : MmioState 32,
      Boot0Steps env 48 st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 0x600129fe#32 ∧ st1.mach.data.regs.get .sp = mulSp ∧
      st1.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (st1.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wOut).asSep ⋆ frame) ∧
      { r_a0 := st1.mach.data.regs.get .a0, r_a1 := st1.mach.data.regs.get .a1,
        r_a2 := st1.mach.data.regs.get .a2, r_a6 := st1.mach.data.regs.get .a6,
        r_ra := st1.mach.data.regs.get .ra, r_s0 := st1.mach.data.regs.get .s0,
        r_s1 := st1.mach.data.regs.get .s1, r_s11 := st1.mach.data.regs.get .s11,
        r_s2 := st1.mach.data.regs.get .s2, r_s4 := st1.mach.data.regs.get .s4,
        r_s5 := st1.mach.data.regs.get .s5, r_s6 := st1.mach.data.regs.get .s6,
        r_s8 := st1.mach.data.regs.get .s8, r_s9 := st1.mach.data.regs.get .s9,
        r_t0 := st1.mach.data.regs.get .t0, r_t1 := st1.mach.data.regs.get .t1,
        r_t3 := st1.mach.data.regs.get .t3, r_t4 := st1.mach.data.regs.get .t4,
        r_t5 := st1.mach.data.regs.get .t5,
        r_t6 := st1.mach.data.regs.get .t6 : SigCut5Regs } = sigCut5Canon z := by
  intro wOut
  let rIn : SigCut4Regs :=
    { r_a0 := st0.mach.data.regs.get .a0, r_a1 := st0.mach.data.regs.get .a1,
      r_a3 := st0.mach.data.regs.get .a3, r_a6 := st0.mach.data.regs.get .a6,
      r_a7 := st0.mach.data.regs.get .a7, r_ra := st0.mach.data.regs.get .ra,
      r_s1 := st0.mach.data.regs.get .s1, r_s11 := st0.mach.data.regs.get .s11,
      r_s2 := st0.mach.data.regs.get .s2, r_s3 := st0.mach.data.regs.get .s3,
      r_s4 := st0.mach.data.regs.get .s4, r_s5 := st0.mach.data.regs.get .s5,
      r_s8 := st0.mach.data.regs.get .s8, r_s9 := st0.mach.data.regs.get .s9,
      r_t0 := st0.mach.data.regs.get .t0, r_t1 := st0.mach.data.regs.get .t1,
      r_t2 := st0.mach.data.regs.get .t2, r_t4 := st0.mach.data.regs.get .t4,
      r_t5 := st0.mach.data.regs.get .t5, r_t6 := st0.mach.data.regs.get .t6 }
  let m0 : CryptoMemV2 := ⟨.word mulSp 99 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rIn.r_a0), (.a1,
    .val rIn.r_a1), (.a3, .val rIn.r_a3), (.a6, .val rIn.r_a6), (.a7, .val rIn.r_a7), (.ra, .val
    rIn.r_ra), (.s1, .val rIn.r_s1), (.s11, .val rIn.r_s11), (.s2, .val rIn.r_s2), (.s3, .val
    rIn.r_s3), (.s4, .val rIn.r_s4), (.s5, .val rIn.r_s5), (.s8, .val rIn.r_s8), (.s9, .val
    rIn.r_s9), (.t0, .val rIn.r_t0), (.t1, .val rIn.r_t1), (.t2, .val rIn.r_t2), (.t4, .val
    rIn.r_t4), (.t5, .val rIn.r_t5), (.t6, .val rIn.r_t6)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSp, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let o := stf_seg5_out rIn w
  let getOut (s : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × SigCut5Regs × CryptoMemV2
    :=
    let rO : SigCut5Regs :=
      { r_a0 := (s.regs.get .a0).eval, r_a1 := (s.regs.get .a1).eval, r_a2 := (s.regs.get .a2).eval,
        r_a6 := (s.regs.get .a6).eval, r_ra := (s.regs.get .ra).eval, r_s0 := (s.regs.get .s0).eval,
        r_s1 := (s.regs.get .s1).eval, r_s11 := (s.regs.get .s11).eval,
        r_s2 := (s.regs.get .s2).eval, r_s4 := (s.regs.get .s4).eval, r_s5 := (s.regs.get .s5).eval,
        r_s6 := (s.regs.get .s6).eval, r_s8 := (s.regs.get .s8).eval, r_s9 := (s.regs.get .s9).eval,
        r_t0 := (s.regs.get .t0).eval, r_t1 := (s.regs.get .t1).eval, r_t3 := (s.regs.get .t3).eval,
        r_t4 := (s.regs.get .t4).eval, r_t5 := (s.regs.get .t5).eval,
        r_t6 := (s.regs.get .t6).eval }
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .s7).eval, rO, s.mem)
  let exp : BitVec 32 × BitVec 32 × BitVec 32 × SigCut5Regs × CryptoMemV2 :=
    (0x600129fe#32, mulSp + 0#32, st0.mach.data.regs.get .s7, o, ⟨.word mulSp 99 w, .empty, .empty,
      .empty, .empty, .empty⟩)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_stf_p2b_5 chk_stf_p2b_5 ⟨0x6001296a#32, r0, m0⟩ frame st0
      getOut exp ⟨hPc, hAg0, cryptoMemV2_mk1_matches hWV hMem⟩ rfl
  have hOEq := stf_seg5_out_eq z rIn w hRegs h_w82 h_w85
  have hMemEq : cs1.mem = exp.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk1
  rw [hMemEq] at hMem1
  have hSep1 := (cryptoMemV2_mk1_unmatch hMem1).2
  refine ⟨st1, hB1, hL1,
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1)),
    ((hAg1 .sp).1.trans (congrArg (fun x => x.2.1) hCk1)).trans (BitVec.add_zero mulSp),
    (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk1), hSep1, ?_⟩
  have hROut : (getOut cs1).2.2.2.1 = sigCut5Canon z := by
    exact (congrArg (fun x => x.2.2.2.1) hCk1).trans hOEq
  rw [← hROut]; dsimp only [getOut]
  rw [(hAg1 .a0).1, (hAg1 .a1).1, (hAg1 .a2).1, (hAg1 .a6).1, (hAg1 .ra).1, (hAg1 .s0).1, (hAg1
      .s1).1, (hAg1 .s11).1, (hAg1 .s2).1, (hAg1 .s4).1, (hAg1 .s5).1, (hAg1 .s6).1, (hAg1 .s8).1,
      (hAg1 .s9).1, (hAg1 .t0).1, (hAg1 .t1).1, (hAg1 .t3).1, (hAg1 .t4).1, (hAg1 .t5).1, (hAg1
      .t6).1]

@[expose] def sigW1133 (z : Fin 17 → BitVec 64) (w873 : Nat → BitVec 32) :
    Nat → BitVec 32 :=
  (wUpd (wUpd (wUpd w873 80 (s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8))))) 76 (s64Lo ((z (f17
    12) + mL64 (montP4 z).2 (f9 8))))) 88 (s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))))

/-- **Stage-2B Machine-Code Theorem (`sigTryFrom_phase2b_correct`, `260` `Boot0Steps`, `<= std3`):**
Executes `0x6001_26ce..0x600129fe` (`seg 1..5`, Montgomery steps `n_2..n_6`) directly on
`bao1x-boot0.img`, preserving `.s7`, updating stack to `sigW1133 z w873`, and leaving all live
registers in `sigCut5Canon z`! -/
theorem sigTryFrom_phase2b_correct (env : MmioEnv 32) (st873 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w873 : Nat → BitVec 32)
    (z : Fin 17 → BitVec 64)
    (hPc873 : st873.mach.pc = pc64 0x6001_26ce#32)
    (hSp873 : st873.mach.data.regs.get .sp = mulSp)
    (hWV873 : (CryptoRegionV2.word mulSp 99 w873).Valid)
    (hMem873 : st873.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w873).asSep ⋆ frame)
    (hRegs873 :
      { r_a0 := st873.mach.data.regs.get .a0, r_a2 := st873.mach.data.regs.get .a2,
        r_a3 := st873.mach.data.regs.get .a3, r_a4 := st873.mach.data.regs.get .a4,
        r_ra := st873.mach.data.regs.get .ra, r_s10 := st873.mach.data.regs.get .s10,
        r_s11 := st873.mach.data.regs.get .s11, r_s2 := st873.mach.data.regs.get .s2,
        r_s3 := st873.mach.data.regs.get .s3, r_s6 := st873.mach.data.regs.get .s6,
        r_s8 := st873.mach.data.regs.get .s8, r_s9 := st873.mach.data.regs.get .s9,
        r_t0 := st873.mach.data.regs.get .t0, r_t1 := st873.mach.data.regs.get .t1,
        r_t2 := st873.mach.data.regs.get .t2,
        r_t5 := st873.mach.data.regs.get .t5 : Sig873Regs } = (sigP2ACanon z).regs)
    (hSpA873 :
      { w_50 := w873 50, w_51 := w873 51, w_60 := w873 60, w_66 := w873 66, w_67 := w873 67,
        w_68 := w873 68, w_71 := w873 71, w_73 := w873 73, w_74 := w873 74, w_75 := w873 75,
        w_76 := w873 76 : Sig873SpA } = (sigP2ACanon z).spA)
    (hSpB873 :
      { w_79 := w873 79, w_80 := w873 80, w_82 := w873 82, w_83 := w873 83, w_84 := w873 84,
        w_85 := w873 85, w_86 := w873 86, w_87 := w873 87, w_88 := w873 88,
        w_89 := w873 89 : Sig873SpB } = (sigP2ACanon z).spB) :
    ∃ st1133 : MmioState 32,
      Boot0Steps env 260 st873 st1133 ∧ st1133.mmioLog = st873.mmioLog ∧
      st1133.mach.pc = pc64 0x600129fe#32 ∧ st1133.mach.data.regs.get .sp = mulSp ∧
      st1133.mach.data.regs.get .s7 = st873.mach.data.regs.get .s7 ∧
      (st1133.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 (sigW1133 z w873)).asSep ⋆ frame) ∧
      { r_a0 := st1133.mach.data.regs.get .a0, r_a1 := st1133.mach.data.regs.get .a1,
        r_a2 := st1133.mach.data.regs.get .a2, r_a6 := st1133.mach.data.regs.get .a6,
        r_ra := st1133.mach.data.regs.get .ra, r_s0 := st1133.mach.data.regs.get .s0,
        r_s1 := st1133.mach.data.regs.get .s1, r_s11 := st1133.mach.data.regs.get .s11,
        r_s2 := st1133.mach.data.regs.get .s2, r_s4 := st1133.mach.data.regs.get .s4,
        r_s5 := st1133.mach.data.regs.get .s5, r_s6 := st1133.mach.data.regs.get .s6,
        r_s8 := st1133.mach.data.regs.get .s8, r_s9 := st1133.mach.data.regs.get .s9,
        r_t0 := st1133.mach.data.regs.get .t0, r_t1 := st1133.mach.data.regs.get .t1,
        r_t3 := st1133.mach.data.regs.get .t3, r_t4 := st1133.mach.data.regs.get .t4,
        r_t5 := st1133.mach.data.regs.get .t5,
        r_t6 := st1133.mach.data.regs.get .t6 : SigCut5Regs } = sigCut5Canon z := by
  obtain ⟨stS1, hBS1, hLS1, hPcS1, hSpS1, hS7S1, hMemS1, hRegS1⟩ :=
    sigTryFrom_seg1 env st873 frame mulSp w873 z hPc873 hSp873 hWV873 hMem873 hRegs873 (congrArg
      Sig873SpA.w_50 hSpA873) (congrArg Sig873SpA.w_51 hSpA873) (congrArg Sig873SpA.w_73 hSpA873)
      (congrArg Sig873SpB.w_79 hSpB873)
  let wS1 := w873
  obtain ⟨stS2, hBS2, hLS2, hPcS2, hSpS2, hS7S2, hMemS2, hRegS2⟩ :=
    sigTryFrom_seg2 env stS1 frame mulSp wS1 z hPcS1 hSpS1 hWV873 hMemS1 hRegS1 (congrArg
      Sig873SpA.w_60 hSpA873) (congrArg Sig873SpA.w_66 hSpA873) (congrArg Sig873SpA.w_67 hSpA873)
      (congrArg Sig873SpB.w_80 hSpB873)
  let wS2 : Nat → BitVec 32 := (wUpd wS1 80 (s64Lo ((z (f17 11) + mL64 (montP3 z).2 (f9 8)))))
  obtain ⟨stS3, hBS3, hLS3, hPcS3, hSpS3, hS7S3, hMemS3, hRegS3⟩ :=
    sigTryFrom_seg3 env stS2 frame mulSp wS2 z hPcS2 hSpS2 hWV873 hMemS2 hRegS2 (congrArg
      Sig873SpA.w_68 hSpA873) (congrArg Sig873SpA.w_71 hSpA873) (congrArg Sig873SpA.w_74 hSpA873)
      (congrArg Sig873SpA.w_76 hSpA873) (congrArg Sig873SpB.w_84 hSpB873)
  let wS3 : Nat → BitVec 32 := (wUpd wS2 76 (s64Lo ((z (f17 12) + mL64 (montP4 z).2 (f9 8)))))
  obtain ⟨stS4, hBS4, hLS4, hPcS4, hSpS4, hS7S4, hMemS4, hRegS4⟩ :=
    sigTryFrom_seg4 env stS3 frame mulSp wS3 z hPcS3 hSpS3 hWV873 hMemS3 hRegS3 (congrArg
      Sig873SpA.w_75 hSpA873) (congrArg Sig873SpB.w_88 hSpB873)
  let wS4 : Nat → BitVec 32 := (wUpd wS3 88 (s64Lo ((z (f17 13) + mL64 (montP5 z).2 (f9 8)))))
  obtain ⟨stS5, hBS5, hLS5, hPcS5, hSpS5, hS7S5, hMemS5, hRegS5⟩ :=
    sigTryFrom_seg5 env stS4 frame mulSp wS4 z hPcS4 hSpS4 hWV873 hMemS4 hRegS4 (congrArg
      Sig873SpB.w_82 hSpB873) (congrArg Sig873SpB.w_85 hSpB873)
  let wS5 := wS4
  exact ⟨stS5, (((hBS1.trans hBS2).trans hBS3).trans hBS4).trans hBS5,
    by rw [hLS5, hLS4, hLS3, hLS2, hLS1], hPcS5, hSpS5,
    by rw [hS7S5, hS7S4, hS7S3, hS7S2, hS7S1], hMemS5, hRegS5⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sigTryFrom_phase2b_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sigTryFrom_phase2b_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
