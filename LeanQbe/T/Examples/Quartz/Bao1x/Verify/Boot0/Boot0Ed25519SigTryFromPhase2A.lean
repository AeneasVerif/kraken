/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase1

/-!
# Phase-2B Tier 2D (Part 2): `InternalSignature::try_from` Inline `montgomery_mul(s, R)` Stage 2A
(`0x6001_207a..0x6001_26ce`, `554` insns = `86` `to405` + `299` `WordTree4` + `169` Flat-Stack
  insns)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SigTryFromPhase2A`)
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Zero-Unfold `montP1` Helpers -/

private theorem hi_drop_zero {a x y : BitVec 32} (h : a = x - y) (hy : y = 0#32) : a = x := by
  rw [h, hy, BitVec.sub_zero]

private theorem montP1_snd_eq (z : Fin 17 → BitVec 64) : (montP1 z).2 =
    (s64Lo ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR) &&& SCALAR_M29 :=
      rfl
private theorem montP1_fst_eq (z : Fin 17 → BitVec 64) :
    (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) + mL64 (montP1 z).2 (f9 0)).ushiftRight
      29 =
      (montP1 z).1 := rfl
private theorem u64_mul_L8_lo_p1 (z : Fin 17 → BitVec 64) :
    (s64Lo ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR) <<< 20 =
      s64Lo (mL64 (montP1 z).2 (f9 8)) := u64_mul_L8_lo_raw _
private theorem u64_mul_L8_hi_p1 (z : Fin 17 → BitVec 64) :
    (montP1 z).2.ushiftRight 12 = s64Hi (mL64 (montP1 z).2 (f9 8)) := u64_mul_L8_hi_masked _

/-! ## 2. Stage-2A Sub-Traces (`299` `WordTree4` + `169` Flat-Stack insns, ZERO `<<< 29`!) -/

private noncomputable def tr_stf_p2a_1 : List (BitVec 32 × Nat × Operation) := [
  (0x60012176#32, 2, .ADD .a2 .a2 .ra), (0x60012178#32, 2, .ADD .ra .ra .s4),
  (0x6001217a#32, 4, .LW .s1 ⟨.sp, (.int64 344)⟩), (0x6001217e#32, 2, .ADD .s1 .s1 .s2),
  (0x60012180#32, 4, .SLTU .t1 .s1 .s2), (0x60012184#32, 4, .SLTU .a3 .s1 .s0),
  (0x60012188#32, 2, .SUB .s1 .s1 .s0), (0x6001218a#32, 2, .SW .s1 ⟨.sp, (.int64 104)⟩),
  (0x6001218c#32, 2, .ADD .s0 .s0 .a0), (0x6001218e#32, 4, .SLTU .t2 .a5 .s0),
  (0x60012192#32, 2, .SUB .a5 .a5 .s0), (0x60012194#32, 4, .SW .a5 ⟨.sp, (.int64 320)⟩),
  (0x60012198#32, 4, .SLTU .a4 .s0 .a0), (0x6001219c#32, 2, .SW .a4 ⟨.sp, (.int64 60)⟩),
  (0x6001219e#32, 4, .ADD .a5 .s8 .a0), (0x600121a2#32, 4, .SLTU .a0 .a5 .s8),
  (0x600121a6#32, 2, .ADD .ra .ra .a0), (0x600121a8#32, 2, .ADD .a1 .a1 .s8),
  (0x600121aa#32, 4, .SW .a1 ⟨.sp, (.int64 332)⟩), (0x600121ae#32, 4, .SLTU .a1 .a1 .s8),
  (0x600121b2#32, 2, .ADD .a1 .a1 .a2), (0x600121b4#32, 4, .SW .a1 ⟨.sp, (.int64 344)⟩),
  (0x600121b8#32, 4, .LW .a0 ⟨.sp, (.int64 352)⟩), (0x600121bc#32, 4, .SLTU .a1 .a0 .s3),
  (0x600121c0#32, 2, .LW .a0 ⟨.sp, (.int64 48)⟩), (0x600121c2#32, 4, .SUB .s8 .a0 .a1),
  (0x600121c6#32, 4, .LW .s0 ⟨.sp, (.int64 316)⟩), (0x600121ca#32, 2, .ADD .s0 .s0 .t0),
  (0x600121cc#32, 4, .SLTU .a1 .s0 .t0), (0x600121d0#32, 2, .ADD .a1 .a1 .s6),
  (0x600121d2#32, 2, .SW .a1 ⟨.sp, (.int64 72)⟩), (0x600121d4#32, 2, .LW .s6 ⟨.sp, (.int64 128)⟩),
  (0x600121d6#32, 2, .ADD .s6 .s6 .s11), (0x600121d8#32, 4, .SLTU .a2 .s6 .s11),
  (0x600121dc#32, 2, .LW .a0 ⟨.sp, (.int64 64)⟩), (0x600121de#32, 2, .ADD .a0 .a0 .a2),
  (0x600121e0#32, 2, .SW .a0 ⟨.sp, (.int64 48)⟩), (0x600121e2#32, 2, .LW .a0 ⟨.sp, (.int64 120)⟩),
  (0x600121e4#32, 2, .ADD .a0 .a0 .a6), (0x600121e6#32, 4, .SLTU .a2 .a0 .a6),
  (0x600121ea#32, 2, .LW .s11 ⟨.sp, (.int64 56)⟩), (0x600121ec#32, 2, .ADD .s11 .s11 .a2),
  (0x600121ee#32, 2, .LW .a2 ⟨.sp, (.int64 124)⟩), (0x600121f0#32, 2, .ADD .a2 .a2 .a7),
  (0x600121f2#32, 4, .SLTU .a4 .a2 .a7), (0x600121f6#32, 2, .LW .a1 ⟨.sp, (.int64 52)⟩),
  (0x600121f8#32, 2, .ADD .a1 .a1 .a4), (0x600121fa#32, 2, .SW .a1 ⟨.sp, (.int64 40)⟩),
  (0x600121fc#32, 2, .ADD .t1 .t1 .s5), (0x600121fe#32, 2, .SW .t1 ⟨.sp, (.int64 52)⟩),
  (0x60012200#32, 4, .LW .a4 ⟨.sp, (.int64 324)⟩), (0x60012204#32, 2, .ADD .a4 .a4 .a2),
  (0x60012206#32, 4, .SLTU .a1 .a4 .a2), (0x6001220a#32, 2, .SW .a1 ⟨.sp, (.int64 36)⟩),
  (0x6001220c#32, 4, .SLTU .a1 .a4 .t4), (0x60012210#32, 2, .SW .a1 ⟨.sp, (.int64 96)⟩),
  (0x60012212#32, 4, .SUB .s5 .a4 .t4), (0x60012216#32, 2, .ADD .a3 .a3 .t5),
  (0x60012218#32, 2, .SW .a3 ⟨.sp, (.int64 8)⟩), (0x6001221a#32, 2, .ADD .t5 .t5 .s4),
  (0x6001221c#32, 2, .SW .t5 ⟨.sp, (.int64 28)⟩), (0x6001221e#32, 2, .LW .a1 ⟨.sp, (.int64 84)⟩),
  (0x60012220#32, 4, .SUB .a1 .a1 .t2), (0x60012224#32, 2, .SW .a1 ⟨.sp, (.int64 64)⟩),
  (0x60012226#32, 4, .ADD .t4 .a5 .s9), (0x6001222a#32, 4, .SLTU .a2 .t4 .a5),
  (0x6001222e#32, 4, .ADD .t2 .a2 .t6), (0x60012232#32, 2, .ADD .s10 .s10 .ra),
  (0x60012234#32, 2, .LW .a1 ⟨.sp, (.int64 44)⟩), (0x60012236#32, 2, .ADD .a1 .a1 .ra),
  (0x60012238#32, 2, .SW .a1 ⟨.sp, (.int64 44)⟩), (0x6001223a#32, 2, .LW .a1 ⟨.sp, (.int64 100)⟩),
  (0x6001223c#32, 2, .LW .a2 ⟨.sp, (.int64 32)⟩), (0x6001223e#32, 4, .ADD .a7 .a2 .a1),
  (0x60012242#32, 4, .SLTU .a2 .a7 .a2)
] -- 75 insns

private noncomputable def tr_stf_p2a_2 : List (BitVec 32 × Nat × Operation) := [
  (0x60012246#32, 2, .SW .a7 ⟨.sp, (.int64 124)⟩), (0x60012248#32, 2, .LW .a1 ⟨.sp, (.int64 24)⟩),
  (0x6001224a#32, 4, .ADD .ra .a1 .a2), (0x6001224e#32, 4, .LUI .a3 (.int64 0x12548)),
  (0x60012252#32, 4, .ADDI .a4 .a3 (.int64 (-485))),
  (0x60012256#32, 4, .SW .a4 ⟨.sp, (.int64 324)⟩), (0x6001225a#32, 4, .LUI .a3 (.int64 0x1cf5d)),
  (0x6001225e#32, 4, .ADDI .a3 .a3 (.int64 1005)), (0x60012262#32, 4, .SW .a3 ⟨.sp, (.int64 316)⟩),
  (0x60012266#32, 2, .LW .s3 ⟨.sp, (.int64 152)⟩), (0x60012268#32, 4, .MUL .a1 .s3 .a4),
  (0x6001226c#32, 2, .SW .a1 ⟨.sp, (.int64 120)⟩), (0x6001226e#32, 4, .AND .a6 .a1 .t3),
  (0x60012272#32, 4, .MULHU .a4 .a6 .a3), (0x60012276#32, 2, .LW .t5 ⟨.sp, (.int64 160)⟩),
  (0x60012278#32, 4, .ADD .t6 .a4 .t5), (0x6001227c#32, 4, .MUL .a4 .a6 .a3),
  (0x60012280#32, 4, .ADD .t1 .a4 .s3), (0x60012284#32, 4, .SLTU .a4 .t1 .a4),
  (0x60012288#32, 2, .ADD .a4 .a4 .t6), (0x6001228a#32, 2, .SW .a4 ⟨.sp, (.int64 56)⟩),
  (0x6001228c#32, 4, .LUI .a4 (.int64 0x932)), (0x60012290#32, 4, .ADDI .a3 .a4 (.int64 (-1838))),
  (0x60012294#32, 4, .MULHU .s1 .a6 .a3), (0x60012298#32, 2, .SW .a3 ⟨.sp, (.int64 128)⟩),
  (0x6001229a#32, 2, .LW .a1 ⟨.sp, (.int64 68)⟩), (0x6001229c#32, 2, .ADD .s1 .s1 .a1),
  (0x6001229e#32, 4, .SUB .s8 .s8 .a1), (0x600122a2#32, 2, .LW .t0 ⟨.sp, (.int64 108)⟩),
  (0x600122a4#32, 4, .SLTU .a4 .t0 .s0), (0x600122a8#32, 2, .LW .a2 ⟨.sp, (.int64 112)⟩),
  (0x600122aa#32, 4, .SUB .a4 .a2 .a4), (0x600122ae#32, 2, .LW .s2 ⟨.sp, (.int64 116)⟩),
  (0x600122b0#32, 2, .LW .a2 ⟨.sp, (.int64 92)⟩), (0x600122b2#32, 4, .ADD .s9 .a2 .s2),
  (0x600122b6#32, 4, .SLTU .a2 .s9 .a2), (0x600122ba#32, 2, .LW .a1 ⟨.sp, (.int64 16)⟩),
  (0x600122bc#32, 2, .ADD .a1 .a1 .a2), (0x600122be#32, 2, .SW .a1 ⟨.sp, (.int64 84)⟩),
  (0x600122c0#32, 4, .LW .s4 ⟨.sp, (.int64 328)⟩), (0x600122c4#32, 2, .LW .a1 ⟨.sp, (.int64 48)⟩),
  (0x600122c6#32, 2, .ADD .s4 .s4 .a1), (0x600122c8#32, 2, .LW .a2 ⟨.sp, (.int64 164)⟩),
  (0x600122ca#32, 2, .ADD .a2 .a2 .s11), (0x600122cc#32, 2, .SW .a2 ⟨.sp, (.int64 68)⟩),
  (0x600122ce#32, 2, .LW .t6 ⟨.sp, (.int64 180)⟩), (0x600122d0#32, 2, .ADD .t6 .t6 .a0),
  (0x600122d2#32, 4, .SLTU .a0 .t6 .a0), (0x600122d6#32, 4, .LW .a2 ⟨.sp, (.int64 340)⟩),
  (0x600122da#32, 4, .ADD .s2 .a0 .a2), (0x600122de#32, 2, .LW .a0 ⟨.sp, (.int64 176)⟩),
  (0x600122e0#32, 2, .LW .s11 ⟨.sp, (.int64 40)⟩), (0x600122e2#32, 2, .ADD .s11 .s11 .a0),
  (0x600122e4#32, 2, .LW .a0 ⟨.sp, (.int64 76)⟩), (0x600122e6#32, 2, .LW .a1 ⟨.sp, (.int64 36)⟩),
  (0x600122e8#32, 4, .SUB .t3 .a1 .a0), (0x600122ec#32, 2, .LW .a0 ⟨.sp, (.int64 52)⟩),
  (0x600122ee#32, 2, .LW .a1 ⟨.sp, (.int64 8)⟩), (0x600122f0#32, 2, .SUB .a0 .a0 .a1),
  (0x600122f2#32, 2, .SW .a0 ⟨.sp, (.int64 100)⟩), (0x600122f4#32, 2, .LW .a2 ⟨.sp, (.int64 60)⟩),
  (0x600122f6#32, 2, .LW .a0 ⟨.sp, (.int64 28)⟩), (0x600122f8#32, 2, .ADD .a2 .a2 .a0),
  (0x600122fa#32, 2, .ADD .s10 .s10 .t2), (0x600122fc#32, 2, .LW .a0 ⟨.sp, (.int64 88)⟩),
  (0x600122fe#32, 2, .ADD .a0 .a0 .a5), (0x60012300#32, 4, .SW .a0 ⟨.sp, (.int64 328)⟩),
  (0x60012304#32, 4, .SLTU .a5 .a0 .a5), (0x60012308#32, 2, .LW .a0 ⟨.sp, (.int64 44)⟩),
  (0x6001230a#32, 2, .ADD .a5 .a5 .a0), (0x6001230c#32, 4, .SW .a5 ⟨.sp, (.int64 340)⟩),
  (0x60012310#32, 4, .LW .a0 ⟨.sp, (.int64 320)⟩), (0x60012314#32, 4, .SLTU .a5 .a7 .a0),
  (0x60012318#32, 4, .SUB .a0 .ra .a5), (0x6001231c#32, 2, .SW .a0 ⟨.sp, (.int64 92)⟩)
] -- 75 insns

private noncomputable def tr_stf_p2a_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6001231e#32, 4, .LW .a0 ⟨.sp, (.int64 352)⟩), (0x60012322#32, 2, .LW .a1 ⟨.sp, (.int64 12)⟩),
  (0x60012324#32, 4, .SUB .ra .a0 .a1), (0x60012328#32, 4, .MUL .a5 .a6 .a3),
  (0x6001232c#32, 2, .ADD .a1 .a1 .a5), (0x6001232e#32, 2, .SW .a1 ⟨.sp, (.int64 112)⟩),
  (0x60012330#32, 4, .SLTU .a5 .a1 .a5), (0x60012334#32, 2, .ADD .a5 .a5 .s1),
  (0x60012336#32, 2, .SW .a5 ⟨.sp, (.int64 116)⟩), (0x60012338#32, 2, .LW .a0 ⟨.sp, (.int64 132)⟩),
  (0x6001233a#32, 4, .ADD .a7 .s8 .a0), (0x6001233e#32, 4, .LUI .a5 (.int64 0x1de73)),
  (0x60012342#32, 4, .ADDI .a3 .a5 (.int64 1430)), (0x60012346#32, 4, .MULHU .s1 .a6 .a3),
  (0x6001234a#32, 2, .SW .a3 ⟨.sp, (.int64 164)⟩), (0x6001234c#32, 2, .LW .a0 ⟨.sp, (.int64 72)⟩),
  (0x6001234e#32, 4, .ADD .t2 .s1 .a0), (0x60012352#32, 4, .SUB .s8 .a4 .a0),
  (0x60012356#32, 4, .LW .s1 ⟨.sp, (.int64 336)⟩), (0x6001235a#32, 2, .ADD .s1 .s1 .s6),
  (0x6001235c#32, 2, .LW .a1 ⟨.sp, (.int64 168)⟩), (0x6001235e#32, 4, .SLTU .a4 .a1 .s1),
  (0x60012362#32, 2, .LW .a5 ⟨.sp, (.int64 172)⟩), (0x60012364#32, 2, .SUB .a5 .a5 .a4),
  (0x60012366#32, 4, .SLTU .a0 .s5 .s3), (0x6001236a#32, 4, .SUB .a4 .s5 .s3),
  (0x6001236e#32, 2, .SW .a4 ⟨.sp, (.int64 152)⟩), (0x60012370#32, 2, .LW .a4 ⟨.sp, (.int64 136)⟩),
  (0x60012372#32, 4, .SLTU .s3 .a4 .s5), (0x60012376#32, 4, .SUB .a4 .a4 .s5),
  (0x6001237a#32, 2, .SW .a4 ⟨.sp, (.int64 136)⟩), (0x6001237c#32, 4, .SLTU .s6 .s1 .s6),
  (0x60012380#32, 2, .ADD .s6 .s6 .s4), (0x60012382#32, 2, .LW .a4 ⟨.sp, (.int64 68)⟩),
  (0x60012384#32, 2, .ADD .s2 .s2 .a4), (0x60012386#32, 2, .SW .s2 ⟨.sp, (.int64 88)⟩),
  (0x60012388#32, 4, .ADD .s5 .s11 .t3), (0x6001238c#32, 2, .LW .a4 ⟨.sp, (.int64 64)⟩),
  (0x6001238e#32, 4, .SUB .s11 .a4 .a2), (0x60012392#32, 2, .LW .a2 ⟨.sp, (.int64 80)⟩),
  (0x60012394#32, 2, .ADD .a2 .a2 .t4), (0x60012396#32, 4, .SW .a2 ⟨.sp, (.int64 336)⟩),
  (0x6001239a#32, 4, .SLTU .a4 .a2 .t4), (0x6001239e#32, 2, .ADD .a4 .a4 .s10),
  (0x600123a0#32, 4, .SW .a4 ⟨.sp, (.int64 352)⟩), (0x600123a4#32, 2, .ADD .t5 .t5 .a0),
  (0x600123a6#32, 4, .SRLI .a4 .t1 29), (0x600123aa#32, 2, .LW .a0 ⟨.sp, (.int64 56)⟩),
  (0x600123ac#32, 2, .SLLI .a0 .a0 3), (0x600123ae#32, 2, .OR .a0 .a0 .a4),
  (0x600123b0#32, 2, .SW .a0 ⟨.sp, (.int64 132)⟩), (0x600123b2#32, 4, .SUB .a0 .t0 .s0),
  (0x600123b6#32, 4, .MUL .a4 .a6 .a3), (0x600123ba#32, 2, .ADD .s0 .s0 .a4),
  (0x600123bc#32, 2, .SW .s0 ⟨.sp, (.int64 180)⟩), (0x600123be#32, 4, .SLTU .a4 .s0 .a4),
  (0x600123c2#32, 2, .ADD .a4 .a4 .t2), (0x600123c4#32, 2, .SW .a4 ⟨.sp, (.int64 172)⟩),
  (0x600123c6#32, 4, .LUI .a4 (.int64 0x1df3c)), (0x600123ca#32, 4, .ADDI .a3 .a4 (.int64 (-699))),
  (0x600123ce#32, 2, .SW .a3 ⟨.sp, (.int64 160)⟩), (0x600123d0#32, 4, .SUB .s2 .a1 .s1),
  (0x600123d4#32, 4, .MUL .a2 .a6 .a3), (0x600123d8#32, 2, .ADD .s1 .s1 .a2),
  (0x600123da#32, 2, .SW .s1 ⟨.sp, (.int64 176)⟩), (0x600123dc#32, 4, .SLTU .a2 .s1 .a2),
  (0x600123e0#32, 4, .MULHU .s1 .a6 .a3), (0x600123e4#32, 4, .ADD .s10 .s1 .a2),
  (0x600123e8#32, 2, .LW .s1 ⟨.sp, (.int64 148)⟩), (0x600123ea#32, 2, .ADD .s1 .s1 .ra),
  (0x600123ec#32, 4, .SLTU .a1 .s1 .ra), (0x600123f0#32, 4, .ADD .s4 .a7 .a1),
  (0x600123f4#32, 2, .LW .a1 ⟨.sp, (.int64 144)⟩), (0x600123f6#32, 2, .ADD .s8 .s8 .a1),
  (0x600123f8#32, 2, .LW .a1 ⟨.sp, (.int64 140)⟩)
] -- 75 insns

private noncomputable def tr_stf_p2a_4 : List (BitVec 32 × Nat × Operation) := [
  (0x600123fa#32, 2, .ADD .a1 .a1 .a0), (0x600123fc#32, 4, .SLTU .a0 .a1 .a0),
  (0x60012400#32, 2, .LW .a7 ⟨.sp, (.int64 156)⟩), (0x60012402#32, 2, .ADD .a7 .a7 .a0),
  (0x60012404#32, 4, .SRLI .a3 .a6 12), (0x60012408#32, 4, .ADD .t1 .a5 .a3),
  (0x6001240c#32, 4, .LW .a3 ⟨.sp, (.int64 284)⟩), (0x60012410#32, 2, .ADD .a3 .a3 .t6),
  (0x60012412#32, 2, .LW .a2 ⟨.sp, (.int64 200)⟩), (0x60012414#32, 4, .SLTU .t2 .a2 .a3),
  (0x60012418#32, 2, .LW .a0 ⟨.sp, (.int64 204)⟩), (0x6001241a#32, 4, .SUB .t2 .a0 .t2),
  (0x6001241e#32, 2, .LW .a0 ⟨.sp, (.int64 196)⟩), (0x60012420#32, 4, .SUB .t3 .a0 .s3),
  (0x60012424#32, 4, .LW .a0 ⟨.sp, (.int64 356)⟩), (0x60012428#32, 2, .LW .a4 ⟨.sp, (.int64 104)⟩),
  (0x6001242a#32, 2, .ADD .a0 .a0 .a4), (0x6001242c#32, 4, .SLTU .t4 .s9 .a0),
  (0x60012430#32, 2, .LW .a5 ⟨.sp, (.int64 84)⟩), (0x60012432#32, 4, .SUB .t4 .a5 .t4),
  (0x60012436#32, 4, .SLTU .a5 .a3 .t6), (0x6001243a#32, 2, .LW .s0 ⟨.sp, (.int64 88)⟩),
  (0x6001243c#32, 2, .ADD .a5 .a5 .s0), (0x6001243e#32, 2, .LW .s0 ⟨.sp, (.int64 96)⟩),
  (0x60012440#32, 4, .SUB .s5 .s5 .s0), (0x60012444#32, 2, .LW .s0 ⟨.sp, (.int64 192)⟩),
  (0x60012446#32, 4, .SUB .t0 .t5 .s0), (0x6001244a#32, 4, .ADDI .s0 .x0 (.int64 333)),
  (0x6001244e#32, 4, .MUL .t6 .a6 .s0), (0x60012452#32, 4, .MULHU .a6 .a6 .s0),
  (0x60012456#32, 2, .SUB .a2 .a2 .a3), (0x60012458#32, 2, .ADD .a3 .a3 .t6),
  (0x6001245a#32, 2, .SW .a3 ⟨.sp, (.int64 196)⟩), (0x6001245c#32, 4, .SLTU .a3 .a3 .t6),
  (0x60012460#32, 4, .ADD .s3 .a6 .a3), (0x60012464#32, 4, .SUB .t6 .s9 .a0),
  (0x60012468#32, 4, .SLTU .a0 .a0 .a4), (0x6001246c#32, 4, .ADD .a3 .s1 .a4),
  (0x60012470#32, 2, .SW .a3 ⟨.sp, (.int64 204)⟩), (0x60012472#32, 4, .SLTU .s1 .a3 .s1),
  (0x60012476#32, 2, .LW .s0 ⟨.sp, (.int64 100)⟩), (0x60012478#32, 2, .ADD .s1 .s1 .s0),
  (0x6001247a#32, 2, .ADD .s1 .s1 .s4), (0x6001247c#32, 2, .SW .s1 ⟨.sp, (.int64 200)⟩),
  (0x6001247e#32, 2, .ADD .a7 .a7 .s8), (0x60012480#32, 2, .LW .s4 ⟨.sp, (.int64 216)⟩),
  (0x60012482#32, 2, .ADD .s4 .s4 .a1), (0x60012484#32, 4, .SLTU .a1 .s4 .a1),
  (0x60012488#32, 2, .LW .a3 ⟨.sp, (.int64 92)⟩), (0x6001248a#32, 4, .SUB .a3 .a3 .s11),
  (0x6001248e#32, 4, .SW .a3 ⟨.sp, (.int64 284)⟩), (0x60012492#32, 2, .ADD .s11 .s11 .a1),
  (0x60012494#32, 4, .ADD .s8 .s10 .s6), (0x60012498#32, 4, .SUB .a1 .t1 .s6),
  (0x6001249c#32, 2, .LW .s1 ⟨.sp, (.int64 120)⟩), (0x6001249e#32, 2, .SLLI .s1 .s1 20),
  (0x600124a0#32, 2, .ADD .s1 .s1 .s2), (0x600124a2#32, 4, .SLTU .a4 .s1 .s2),
  (0x600124a6#32, 2, .LW .a3 ⟨.sp, (.int64 212)⟩), (0x600124a8#32, 2, .ADD .a4 .a4 .a3),
  (0x600124aa#32, 2, .LW .a3 ⟨.sp, (.int64 208)⟩), (0x600124ac#32, 2, .ADD .t2 .t2 .a3),
  (0x600124ae#32, 2, .LW .a3 ⟨.sp, (.int64 188)⟩), (0x600124b0#32, 2, .ADD .t3 .t3 .a3),
  (0x600124b2#32, 4, .LW .a3 ⟨.sp, (.int64 348)⟩), (0x600124b6#32, 2, .ADD .a3 .a3 .s0),
  (0x600124b8#32, 2, .ADD .a0 .a0 .a3), (0x600124ba#32, 2, .LW .a3 ⟨.sp, (.int64 184)⟩),
  (0x600124bc#32, 2, .ADD .t4 .t4 .a3), (0x600124be#32, 2, .ADD .a7 .a7 .s11),
  (0x600124c0#32, 4, .ADD .a6 .a1 .a4), (0x600124c4#32, 2, .LW .a3 ⟨.sp, (.int64 236)⟩),
  (0x600124c6#32, 2, .ADD .a3 .a3 .s1), (0x600124c8#32, 4, .SLTU .a4 .a3 .s1)
] -- 74 insns

private noncomputable def tr_stf_p2a_5 : List (BitVec 32 × Nat × Operation) := [
  (0x600124cc#32, 2, .LW .a1 ⟨.sp, (.int64 224)⟩), (0x600124ce#32, 4, .ADD .s6 .a4 .a1),
  (0x600124d2#32, 2, .ADD .s3 .s3 .a5), (0x600124d4#32, 4, .SUB .t2 .t2 .a5),
  (0x600124d8#32, 2, .LW .s1 ⟨.sp, (.int64 240)⟩), (0x600124da#32, 2, .ADD .s1 .s1 .a2),
  (0x600124dc#32, 4, .SLTU .a2 .s1 .a2), (0x600124e0#32, 2, .LW .a1 ⟨.sp, (.int64 228)⟩),
  (0x600124e2#32, 2, .ADD .a2 .a2 .a1), (0x600124e4#32, 4, .SUB .a1 .s5 .t0),
  (0x600124e8#32, 4, .SUB .t1 .t3 .s5), (0x600124ec#32, 2, .LW .a5 ⟨.sp, (.int64 232)⟩),
  (0x600124ee#32, 2, .LW .a4 ⟨.sp, (.int64 136)⟩), (0x600124f0#32, 2, .ADD .a5 .a5 .a4),
  (0x600124f2#32, 4, .SLTU .s0 .a5 .a4), (0x600124f6#32, 2, .LW .a4 ⟨.sp, (.int64 220)⟩),
  (0x600124f8#32, 2, .ADD .s0 .s0 .a4), (0x600124fa#32, 4, .SUB .s11 .t4 .a0),
  (0x600124fe#32, 4, .LW .t3 ⟨.sp, (.int64 272)⟩), (0x60012502#32, 2, .LW .a0 ⟨.sp, (.int64 152)⟩),
  (0x60012504#32, 2, .ADD .t3 .t3 .a0), (0x60012506#32, 4, .SLTU .a0 .t3 .a0),
  (0x6001250a#32, 4, .ADD .t0 .a1 .a0), (0x6001250e#32, 2, .LW .a0 ⟨.sp, (.int64 112)⟩),
  (0x60012510#32, 2, .LW .t4 ⟨.sp, (.int64 132)⟩), (0x60012512#32, 2, .ADD .t4 .t4 .a0),
  (0x60012514#32, 4, .SLTU .a1 .t4 .a0), (0x60012518#32, 2, .LW .s10 ⟨.sp, (.int64 116)⟩),
  (0x6001251a#32, 2, .ADD .s10 .s10 .a1), (0x6001251c#32, 4, .LW .a1 ⟨.sp, (.int64 320)⟩),
  (0x60012520#32, 2, .LW .a0 ⟨.sp, (.int64 124)⟩), (0x60012522#32, 2, .SUB .a0 .a0 .a1),
  (0x60012524#32, 4, .SW .a0 ⟨.sp, (.int64 272)⟩), (0x60012528#32, 2, .ADD .a1 .a1 .s4),
  (0x6001252a#32, 2, .SW .a1 ⟨.sp, (.int64 240)⟩), (0x6001252c#32, 4, .SLTU .a0 .a1 .s4),
  (0x60012530#32, 2, .ADD .a0 .a0 .a7), (0x60012532#32, 4, .SW .a0 ⟨.sp, (.int64 320)⟩),
  (0x60012536#32, 2, .ADD .s6 .s6 .a6), (0x60012538#32, 4, .LW .a0 ⟨.sp, (.int64 256)⟩),
  (0x6001253c#32, 2, .ADD .a0 .a0 .a3), (0x6001253e#32, 4, .SLTU .a3 .a0 .a3),
  (0x60012542#32, 4, .LW .a1 ⟨.sp, (.int64 268)⟩), (0x60012546#32, 2, .ADD .a3 .a3 .a1),
  (0x60012548#32, 2, .ADD .t2 .t2 .a2), (0x6001254a#32, 4, .LW .a4 ⟨.sp, (.int64 264)⟩),
  (0x6001254e#32, 2, .ADD .a4 .a4 .s1), (0x60012550#32, 4, .SLTU .s1 .a4 .s1),
  (0x60012554#32, 2, .LW .a1 ⟨.sp, (.int64 252)⟩), (0x60012556#32, 2, .ADD .s1 .s1 .a1),
  (0x60012558#32, 2, .ADD .s0 .s0 .t1), (0x6001255a#32, 2, .LW .a2 ⟨.sp, (.int64 248)⟩),
  (0x6001255c#32, 2, .ADD .a2 .a2 .a5), (0x6001255e#32, 4, .SLTU .a5 .a2 .a5),
  (0x60012562#32, 4, .LW .a1 ⟨.sp, (.int64 260)⟩), (0x60012566#32, 2, .ADD .a5 .a5 .a1),
  (0x60012568#32, 2, .LW .s5 ⟨.sp, (.int64 244)⟩), (0x6001256a#32, 2, .ADD .s5 .s5 .t6),
  (0x6001256c#32, 4, .SW .s5 ⟨.sp, (.int64 268)⟩), (0x60012570#32, 4, .SLTU .t6 .s5 .t6),
  (0x60012574#32, 2, .ADD .t6 .t6 .s11), (0x60012576#32, 4, .SW .t6 ⟨.sp, (.int64 264)⟩),
  (0x6001257a#32, 2, .ADD .s6 .s6 .a3), (0x6001257c#32, 4, .LW .a3 ⟨.sp, (.int64 280)⟩),
  (0x60012580#32, 2, .ADD .a3 .a3 .a0), (0x60012582#32, 4, .SLTU .a0 .a3 .a0),
  (0x60012586#32, 4, .LW .a1 ⟨.sp, (.int64 292)⟩), (0x6001258a#32, 2, .ADD .a0 .a0 .a1),
  (0x6001258c#32, 2, .ADD .t2 .t2 .s1), (0x6001258e#32, 4, .LW .s1 ⟨.sp, (.int64 276)⟩),
  (0x60012592#32, 2, .ADD .s1 .s1 .a4), (0x60012594#32, 4, .SLTU .a4 .s1 .a4),
  (0x60012598#32, 4, .LW .a1 ⟨.sp, (.int64 288)⟩), (0x6001259c#32, 2, .ADD .a4 .a4 .a1),
  (0x6001259e#32, 4, .ADD .s11 .s0 .a5), (0x600125a2#32, 4, .LW .a1 ⟨.sp, (.int64 324)⟩),
  (0x600125a6#32, 4, .MUL .s4 .t4 .a1), (0x600125aa#32, 2, .LW .t5 ⟨.sp, (.int64 20)⟩),
  (0x600125ac#32, 4, .AND .s0 .s4 .t5), (0x600125b0#32, 4, .LW .s2 ⟨.sp, (.int64 316)⟩),
  (0x600125b4#32, 4, .MULHU .a1 .s0 .s2), (0x600125b8#32, 4, .ADD .a6 .a1 .s10),
  (0x600125bc#32, 2, .LW .s10 ⟨.sp, (.int64 128)⟩), (0x600125be#32, 4, .MULHU .a1 .s0 .s10),
  (0x600125c2#32, 2, .LW .a7 ⟨.sp, (.int64 172)⟩)
] -- 85 insns

private noncomputable def tr_stf_p2a_6 : List (BitVec 32 × Nat × Operation) := [
  (0x600125c4#32, 2, .ADD .a7 .a7 .a1), (0x600125c6#32, 2, .LW .ra ⟨.sp, (.int64 164)⟩),
  (0x600125c8#32, 4, .MULHU .a1 .s0 .ra), (0x600125cc#32, 2, .ADD .s8 .s8 .a1),
  (0x600125ce#32, 2, .LW .s9 ⟨.sp, (.int64 160)⟩), (0x600125d0#32, 4, .MULHU .a1 .s0 .s9),
  (0x600125d4#32, 2, .ADD .s3 .s3 .a1), (0x600125d6#32, 4, .ADDI .a1 .x0 (.int64 333)),
  (0x600125da#32, 4, .MULHU .a1 .s0 .a1), (0x600125de#32, 4, .ADD .t1 .t0 .a1),
  (0x600125e2#32, 2, .ADD .a0 .a0 .s6), (0x600125e4#32, 2, .ADD .t2 .t2 .a4),
  (0x600125e6#32, 4, .LW .a5 ⟨.sp, (.int64 300)⟩), (0x600125ea#32, 4, .ADD .t6 .s1 .a5),
  (0x600125ee#32, 4, .SRLI .a1 .s0 12), (0x600125f2#32, 4, .LW .a5 ⟨.sp, (.int64 328)⟩),
  (0x600125f6#32, 4, .SLTU .a4 .t6 .a5), (0x600125fa#32, 4, .SUB .s5 .a4 .a1),
  (0x600125fe#32, 4, .LW .s6 ⟨.sp, (.int64 296)⟩), (0x60012602#32, 2, .ADD .s6 .s6 .a2),
  (0x60012604#32, 4, .SLTU .a2 .s6 .a2), (0x60012608#32, 4, .LW .a1 ⟨.sp, (.int64 344)⟩),
  (0x6001260c#32, 2, .SUB .a2 .a2 .a1), (0x6001260e#32, 2, .ADD .a2 .a2 .s11),
  (0x60012610#32, 4, .LW .s11 ⟨.sp, (.int64 304)⟩), (0x60012614#32, 2, .ADD .s11 .s11 .a3),
  (0x60012616#32, 4, .SLTU .a3 .s11 .a3), (0x6001261a#32, 4, .SW .s11 ⟨.sp, (.int64 296)⟩),
  (0x6001261e#32, 4, .LW .a1 ⟨.sp, (.int64 352)⟩), (0x60012622#32, 2, .SUB .a3 .a3 .a1),
  (0x60012624#32, 4, .ADD .a1 .a0 .a3), (0x60012628#32, 4, .SLTU .a3 .t6 .s1),
  (0x6001262c#32, 4, .LW .a0 ⟨.sp, (.int64 340)⟩), (0x60012630#32, 2, .SUB .a3 .a3 .a0),
  (0x60012632#32, 2, .ADD .a3 .a3 .t2), (0x60012634#32, 4, .LW .t0 ⟨.sp, (.int64 332)⟩),
  (0x60012638#32, 4, .SLTU .s1 .s6 .t0), (0x6001263c#32, 2, .SUB .a2 .a2 .s1),
  (0x6001263e#32, 4, .SW .a2 ⟨.sp, (.int64 292)⟩), (0x60012642#32, 4, .MUL .s1 .s0 .s2),
  (0x60012646#32, 2, .ADD .t4 .t4 .s1), (0x60012648#32, 4, .SLTU .s1 .t4 .s1),
  (0x6001264c#32, 2, .ADD .a6 .a6 .s1), (0x6001264e#32, 4, .MUL .s1 .s0 .s10),
  (0x60012652#32, 2, .ADD .t2 .x0 .s10), (0x60012654#32, 2, .LW .a0 ⟨.sp, (.int64 180)⟩),
  (0x60012656#32, 2, .ADD .s1 .s1 .a0), (0x60012658#32, 4, .SLTU .a2 .s1 .a0),
  (0x6001265c#32, 2, .ADD .a7 .a7 .a2), (0x6001265e#32, 4, .MUL .a2 .s0 .ra),
  (0x60012662#32, 2, .LW .a0 ⟨.sp, (.int64 176)⟩), (0x60012664#32, 2, .ADD .a2 .a2 .a0),
  (0x60012666#32, 4, .SLTU .a4 .a2 .a0), (0x6001266a#32, 4, .ADD .s10 .s8 .a4),
  (0x6001266e#32, 4, .MUL .a4 .s0 .s9), (0x60012672#32, 2, .LW .a0 ⟨.sp, (.int64 196)⟩),
  (0x60012674#32, 2, .ADD .a4 .a4 .a0), (0x60012676#32, 4, .SLTU .a0 .a4 .a0),
  (0x6001267a#32, 2, .ADD .s3 .s3 .a0), (0x6001267c#32, 4, .ADDI .a0 .x0 (.int64 333)),
  (0x60012680#32, 4, .MUL .s0 .s0 .a0), (0x60012684#32, 4, .ADD .s2 .t3 .s0),
  (0x60012688#32, 4, .SLTU .a0 .s2 .t3), (0x6001268c#32, 2, .ADD .t1 .t1 .a0),
  (0x6001268e#32, 4, .LW .a0 ⟨.sp, (.int64 336)⟩), (0x60012692#32, 4, .SLTU .a0 .s11 .a0),
  (0x60012696#32, 2, .SUB .a1 .a1 .a0), (0x60012698#32, 4, .SW .a1 ⟨.sp, (.int64 304)⟩),
  (0x6001269c#32, 4, .SUB .s8 .a3 .s5), (0x600126a0#32, 2, .SLLI .s4 .s4 20),
  (0x600126a2#32, 4, .SUB .a0 .t6 .a5), (0x600126a6#32, 2, .ADD .s4 .s4 .a0),
  (0x600126a8#32, 4, .SW .s4 ⟨.sp, (.int64 300)⟩), (0x600126ac#32, 4, .SLTU .a0 .s4 .a0),
  (0x600126b0#32, 2, .ADD .s8 .s8 .a0), (0x600126b2#32, 4, .SRLI .a0 .t4 29),
  (0x600126b6#32, 4, .SLLI .a3 .a6 3), (0x600126ba#32, 2, .OR .a0 .a0 .a3),
  (0x600126bc#32, 4, .SRLI .a3 .a6 29), (0x600126c0#32, 2, .ADD .a3 .a3 .a7),
  (0x600126c2#32, 2, .ADD .a0 .a0 .s1), (0x600126c4#32, 4, .SLTU .a5 .a0 .s1),
  (0x600126c8#32, 2, .ADD .a3 .a3 .a5), (0x600126ca#32, 4, .LW .s11 ⟨.sp, (.int64 324)⟩)
] -- 84 insns

private theorem chk_stf_p2a_1 : boot0CheckTrace tr_stf_p2a_1 := by decide
private theorem chk_stf_p2a_2 : boot0CheckTrace tr_stf_p2a_2 := by decide
private theorem chk_stf_p2a_3 : boot0CheckTrace tr_stf_p2a_3 := by decide
private theorem chk_stf_p2a_4 : boot0CheckTrace tr_stf_p2a_4 := by decide
private theorem chk_stf_p2a_5 : boot0CheckTrace tr_stf_p2a_5 := by decide
private theorem chk_stf_p2a_6 : boot0CheckTrace tr_stf_p2a_6 := by decide

private noncomputable def runStfP2A_4 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_stf_p2a_1 cs0 with
  | none => none
  | some cs1 =>
  match cryptoSymTraceV2 tr_stf_p2a_2 cs1 with
  | none => none
  | some cs2 =>
  match cryptoSymTraceV2 tr_stf_p2a_3 cs2 with
  | none => none
  | some cs3 =>
  cryptoSymTraceV2 tr_stf_p2a_4 cs3

private theorem runStfP2A_4_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runStfP2A_4 cs0).map summary = some exp) :
    ∃ (cs4 : CryptoSymStateV2) (st4 : MmioState 32),
      Boot0Steps env 299 st0 st4 ∧ st4.mmioLog = st0.mmioLog ∧
      cs4.Matches frame st4 ∧ summary cs4 = exp := by
  obtain ⟨cs4, hR, hEq⟩ := option_map_some_exists hRun
  unfold runStfP2A_4 at hR
  cases h1 : cryptoSymTraceV2 tr_stf_p2a_1 cs0 with | none => rw [h1] at hR; cases hR | some cs1 =>
  rw [h1] at hR; dsimp only at hR
  cases h2 : cryptoSymTraceV2 tr_stf_p2a_2 cs1 with | none => rw [h2] at hR; cases hR | some cs2 =>
  rw [h2] at hR; dsimp only at hR
  cases h3 : cryptoSymTraceV2 tr_stf_p2a_3 cs2 with | none => rw [h3] at hR; cases hR | some cs3 =>
  rw [h3] at hR; dsimp only at hR
  obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_stf_p2a_1 chk_stf_p2a_1 hMatch h1
  obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_stf_p2a_2 chk_stf_p2a_2 hM1 h2
  obtain ⟨st3, hB3, hL3, hM3⟩ := cryptoSymTraceV2_sound env tr_stf_p2a_3 chk_stf_p2a_3 hM2 h3
  obtain ⟨st4, hB4, hL4, hM4⟩ := cryptoSymTraceV2_sound env tr_stf_p2a_4 chk_stf_p2a_4 hM3 hR
  exact ⟨cs4, st4, ((hB1.trans hB2).trans hB3).trans hB4,
    by rw [hL4, hL3, hL2, hL1], hM4, hEq⟩

private noncomputable def runStfP2A_2 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_stf_p2a_5 cs0 with
  | none => none
  | some cs1 => cryptoSymTraceV2 tr_stf_p2a_6 cs1

private theorem runStfP2A_2_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runStfP2A_2 cs0).map summary = some exp) :
    ∃ (cs2 : CryptoSymStateV2) (st2 : MmioState 32),
      Boot0Steps env 169 st0 st2 ∧ st2.mmioLog = st0.mmioLog ∧
      cs2.Matches frame st2 ∧ summary cs2 = exp := by
  obtain ⟨cs2, hR, hEq⟩ := option_map_some_exists hRun
  unfold runStfP2A_2 at hR
  cases h1 : cryptoSymTraceV2 tr_stf_p2a_5 cs0 with | none => rw [h1] at hR; cases hR | some cs1 =>
  rw [h1] at hR; dsimp only at hR
  obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_stf_p2a_5 chk_stf_p2a_5 hMatch h1
  obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_stf_p2a_6 chk_stf_p2a_6 hM1 hR
  exact ⟨cs2, st2, hB1.trans hB2, by rw [hL2, hL1], hM2, hEq⟩

/-! ## 3. Shared `n_0, n_1` Prefix & 6 `n_0/n_1`-Dependent Output-Pair Equivalences -/

private structure Seg0P01 where
  n0r : BitVec 32
  n0 : BitVec 32
  c0l : BitVec 32
  n1r : BitVec 32
  n1 : BitVec 32
  c1l : BitVec 32
  c1h : BitVec 32

private noncomputable def seg0P01Canon (z : Fin 17 → BitVec 64) : Seg0P01 :=
  { n0r := s64Lo (z (f17 0)) * SCALAR_LFACTOR, n0 := (montP0 z).2, c0l := s64Lo (montP0 z).1,
    n1r := s64Lo ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR,
    n1 := (montP1 z).2, c1l := s64Lo (montP1 z).1, c1h := s64Hi (montP1 z).1 }

private noncomputable def seg0_p01 (lo hi : Fin 65 → BitVec 32) : Seg0P01 :=
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v71 := lo (f65 0) * 0x12547e1b#32
  let v72 := v71 &&& 0x1fffffff#32; let v73 := rvMulhu (v72) (0x1cf5d3ed#32)
  let v74 := v73 + hi (f65 0); let v75 := v72 * 0x1cf5d3ed#32; let v76 := v75 + lo (f65 0)
  let v77 := if (v76).ult (v75) then 1#32 else 0#32; let v78 := v77 + v74
  let v79 := rvMulhu (v72) (0x009318d2#32); let v80 := v79 + v2; let v103 := v72 * 0x009318d2#32
  let v104 := v0 + v103; let v105 := if (v104).ult (v103) then 1#32 else 0#32
  let v106 := v105 + v80; let v127 := (v76).ushiftRight 29; let v128 := v78 <<< 3
  let v129 := v128 ||| v127; let v208 := v129 + v104
  let v209 := if (v208).ult (v104) then 1#32 else 0#32; let v210 := v106 + v209
  let v239 := v208 * 0x12547e1b#32; let v240 := v239 &&& 0x1fffffff#32
  let v241 := rvMulhu (v240) (0x1cf5d3ed#32); let v242 := v241 + v210
  let v270 := v240 * 0x1cf5d3ed#32; let v271 := v208 + v270
  let v272 := if (v271).ult (v270) then 1#32 else 0#32; let v273 := v242 + v272
  let v298 := (v271).ushiftRight 29; let v299 := v273 <<< 3; let v300 := v298 ||| v299
  let v301 := (v273).ushiftRight 29
  { n0r := v71, n0 := v72, c0l := v129, n1r := v239, n1 := v240, c1l := v300, c1h := v301 }

private theorem seg0_p01_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64)
    (hZ : ZKaratsubaOk P z) :
    seg0_p01 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) = seg0P01Canon z := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k); let hi : Fin 65 → BitVec 32 := fun k => s64Hi
    (P k)
  let x0 := P (f65 5); let x1 := P (f65 1); let x28 := P (f65 0); let x49 := (x0 + x1)
  let x80 := mL64 (montP0 z).2 (f9 0); let x81 := (x80 + x28); let x82 := mL64 (montP0 z).2 (f9 1)
  let x88 := (x49 + x82); let x95 := (montP0 z).1; let x115 := (x95 + x88)
  let x123 := mL64 (montP1 z).2 (f9 0); let x134 := (x115 + x123); let x141 := (montP1 z).1
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v71 := lo (f65 0) * 0x12547e1b#32
  let v72 := v71 &&& 0x1fffffff#32; let v73 := rvMulhu (v72) (0x1cf5d3ed#32)
  let v74 := v73 + hi (f65 0); let v75 := v72 * 0x1cf5d3ed#32; let v76 := v75 + lo (f65 0)
  let v77 := if (v76).ult (v75) then 1#32 else 0#32; let v78 := v77 + v74
  let v79 := rvMulhu (v72) (0x009318d2#32); let v80 := v79 + v2; let v103 := v72 * 0x009318d2#32
  let v104 := v0 + v103; let v105 := if (v104).ult (v103) then 1#32 else 0#32
  let v106 := v105 + v80; let v127 := (v76).ushiftRight 29; let v128 := v78 <<< 3
  let v129 := v128 ||| v127; let v208 := v129 + v104
  let v209 := if (v208).ult (v104) then 1#32 else 0#32; let v210 := v106 + v209
  let v239 := v208 * 0x12547e1b#32; let v240 := v239 &&& 0x1fffffff#32
  let v241 := rvMulhu (v240) (0x1cf5d3ed#32); let v242 := v241 + v210
  let v270 := v240 * 0x1cf5d3ed#32; let v271 := v208 + v270
  let v272 := if (v271).ult (v270) then 1#32 else 0#32; let v273 := v242 + v272
  let v298 := (v271).ushiftRight 29; let v299 := v273 <<< 3; let v300 := v298 ||| v299
  let v301 := (v273).ushiftRight 29
  have h_v0 := lo_add v0 x49 rfl rfl rfl rfl
  have h_v1 := sltu_hi v1 x49 x0 x1 rfl h_v0 rfl (bv64_add_sub_left x0 x1)
  have h_v2 := hi_add_to v2 (s64Hi x49) rfl rfl h_v1 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x1, s64Hi
    x49]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v71 : v71 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := by
    have heq : x28 = (z (f17 0)) := by
      rw [hZ.z0]
    exact congrArg (· * SCALAR_LFACTOR) (rfl.trans (congrArg s64Lo heq))
  have h_v72 : v72 = (montP0 z).2 := (congrArg (· &&& SCALAR_M29) h_v71).trans (montP0_snd_eq
    z).symm
  have h_v73 : v73 = s64Hi x80 := (congrArg2 rvMulhu h_v72 edL29_0_eq).trans (u64_mul_hi_s (montP0
    z).2 (edL29 (f9 0)))
  have h_v74 := hi_add_to v74 ((s64Hi x28 + s64Hi x80)) rfl h_v73 rfl (bv_expr_eq (bvEnv [s64Hi x28,
    s64Hi x80]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v75 : v75 = s64Lo x80 := (congrArg2 (· * ·) h_v72 edL29_0_eq).trans (u64_mul_lo_s (montP0
    z).2 (edL29 (f9 0)))
  have h_v76 := lo_add v76 x81 rfl h_v75 rfl rfl
  have h_v77 := sltu_hi v77 x81 x80 x28 rfl h_v76 h_v75 (bv64_add_sub_left x80 x28)
  have h_v78 := hi_add_to v78 (s64Hi x81) rfl h_v77 h_v74 (bv_expr_eq (bvEnv [s64Hi x28, s64Hi x80,
    s64Hi x81]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v79 : v79 = s64Hi x82 := (congrArg2 rvMulhu h_v72 edL29_1_eq).trans (u64_mul_hi_s (montP0
    z).2 (edL29 (f9 1)))
  have h_v80 := hi_add_to v80 ((s64Hi x49 + s64Hi x82)) rfl h_v79 h_v2 (bv_expr_eq (bvEnv [s64Hi
    x49, s64Hi x82]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v103 : v103 = s64Lo x82 := (congrArg2 (· * ·) h_v72 edL29_1_eq).trans (u64_mul_lo_s (montP0
    z).2 (edL29 (f9 1)))
  have h_v104 := lo_add v104 x88 rfl h_v0 h_v103 rfl
  have h_v105 := sltu_hi v105 x88 x82 x49 rfl h_v104 h_v103 (bv64_add_sub_right x49 x82)
  have h_v106 := hi_add_to v106 (s64Hi x88) rfl h_v105 h_v80 (bv_expr_eq (bvEnv [s64Hi x49, s64Hi
    x82, s64Hi x88]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v127 : v127 = (s64Lo x81).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v76
  have h_v128 : v128 = s64Hi x81 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v78
  have h_v129 : v129 = s64Lo x95 := by
    have heq : x81 = (z (f17 0)) + mL64 (montP0 z).2 (f9 0) := by
      rw [hZ.z0]; exact bv_expr_eq (bvEnv [P (f65 0), mL64 (montP0 z).2 (f9 0)]) (.p (.a 1) (.a 0))
        (.p (.a 0) (.a 1)) rfl
    exact ((congrArg2 (· ||| ·) h_v128 h_v127).trans (u64_shr29_lo_hl x81)).trans (congrArg s64Lo
      (shr29_eq_of heq (montP0_fst_eq z)))
  have h_v208 := lo_add v208 x115 rfl h_v129 h_v104 rfl
  have h_v209 := sltu_hi v209 x115 x88 x95 rfl h_v208 h_v104 (bv64_add_sub_right x95 x88)
  have h_v210 := hi_add_to v210 ((s64Hi x115 - s64Hi x95)) rfl h_v106 h_v209 (bv_expr_eq (bvEnv
    [s64Hi x115, s64Hi x88, s64Hi x95]) (.p (.a 1) (.m (.m (.a 0) (.a 1)) (.a 2))) (.m (.a 0) (.a
    2)) rfl)
  have h_v239 : v239 = s64Lo ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR
    := by
    have heq : x115 = ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) := by
      rw [hZ.z1]; exact bv_expr_eq (bvEnv [P (f65 1), P (f65 5), (montP0 z).1, mL64 (montP0 z).2 (f9
        1)]) (.p (.a 2) (.p (.p (.a 1) (.a 0)) (.a 3))) (.p (.p (.a 2) (.p (.a 0) (.a 1))) (.a 3))
        rfl
    exact congrArg (· * SCALAR_LFACTOR) (h_v208.trans (congrArg s64Lo heq))
  have h_v240 : v240 = (montP1 z).2 := (congrArg (· &&& SCALAR_M29) h_v239).trans (montP1_snd_eq
    z).symm
  have h_v241 : v241 = s64Hi x123 := (congrArg2 rvMulhu h_v240 edL29_0_eq).trans (u64_mul_hi_s
    (montP1 z).2 (edL29 (f9 0)))
  have h_v242 := hi_add_to v242 (((s64Hi x115 + s64Hi x123) - s64Hi x95)) rfl h_v241 h_v210
    (bv_expr_eq (bvEnv [s64Hi x115, s64Hi x123, s64Hi x95]) (.p (.a 1) (.m (.a 0) (.a 2))) (.m (.p
    (.a 0) (.a 1)) (.a 2)) rfl)
  have h_v270 : v270 = s64Lo x123 := (congrArg2 (· * ·) h_v240 edL29_0_eq).trans (u64_mul_lo_s
    (montP1 z).2 (edL29 (f9 0)))
  have h_v271 := lo_add v271 x134 rfl h_v208 h_v270 rfl
  have h_v272 := sltu_hi v272 x134 x123 x115 rfl h_v271 h_v270 (bv64_add_sub_right x115 x123)
  have h_v273 := hi_add_to v273 ((s64Hi x134 - s64Hi x95)) rfl h_v242 h_v272 (bv_expr_eq (bvEnv
    [s64Hi x115, s64Hi x123, s64Hi x134, s64Hi x95]) (.p (.m (.p (.a 0) (.a 1)) (.a 3)) (.m (.m (.a
    2) (.a 1)) (.a 0))) (.m (.a 2) (.a 3)) rfl)
  have h_v298 : v298 = (s64Lo x134).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v271
  have h_v299 : v299 = s64Hi x134 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) (hi_drop_zero
    h_v273 hZ.c0hi)
  have h_v300 : v300 = s64Lo x141 := by
    have heq : x134 = ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) + mL64 (montP1 z).2 (f9
      0) := by
      rw [hZ.z1]; exact bv_expr_eq (bvEnv [P (f65 1), P (f65 5), (montP0 z).1, mL64 (montP0 z).2 (f9
        1), mL64 (montP1 z).2 (f9 0)]) (.p (.p (.a 2) (.p (.p (.a 1) (.a 0)) (.a 3))) (.a 4)) (.p
        (.p (.p (.a 2) (.p (.a 0) (.a 1))) (.a 3)) (.a 4)) rfl
    exact ((congrArg2 (· ||| ·) h_v298 h_v299).trans (u64_shr29_lo_lh x134)).trans (congrArg s64Lo
      (shr29_eq_of heq (montP1_fst_eq z)))
  have h_v301 : v301 = s64Hi x141 := by
    have heq : x134 = ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) + mL64 (montP1 z).2 (f9
      0) := by
      rw [hZ.z1]; exact bv_expr_eq (bvEnv [P (f65 1), P (f65 5), (montP0 z).1, mL64 (montP0 z).2 (f9
        1), mL64 (montP1 z).2 (f9 0)]) (.p (.p (.a 2) (.p (.p (.a 1) (.a 0)) (.a 3))) (.a 4)) (.p
        (.p (.p (.a 2) (.p (.a 0) (.a 1))) (.a 3)) (.a 4)) rfl
    exact ((congrArg (·.ushiftRight 29) (hi_drop_zero h_v273 hZ.c0hi)).trans (u64_shr29_hi
      x134)).trans (congrArg s64Hi (shr29_eq_of heq (montP1_fst_eq z)))
  change { n0r := v71, n0 := v72, c0l := v129, n1r := v239, n1 := v240, c1l := v300, c1h := v301 :
    Seg0P01 } = _
  dsimp only [seg0P01Canon]; rw [h_v71, h_v72, h_v129, h_v239, h_v240, h_v300, h_v301]

private noncomputable def stf0_A8_0 (p01 : Seg0P01) (lo hi : Fin 65 → BitVec 32) : BitVec 32 ×
  BitVec 32 :=
  let v72 := p01.n0; let v71 := p01.n0r
  let v6 := lo (f65 3) + lo (f65 7); let v7 := if (v6).ult (lo (f65 7)) then 1#32 else 0#32
  let v8 := v7 + (hi (f65 11) + (hi (f65 7) + hi (f65 3))); let v26 := hi (f65 37) + hi (f65 33)
  let v35 := lo (f65 37) + lo (f65 33); let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32
  let v37 := v26 + v36; let v46 := lo (f65 11) + v6
  let v47 := if (v46).ult (v6) then 1#32 else 0#32; let v48 := v8 + v47
  let v63 := v35 + lo (f65 28); let v64 := if (v63).ult (v35) then 1#32 else 0#32
  let v65 := v64 + hi (f65 29); let v66 := hi (f65 28) + v37; let v87 := hi (f65 15) + v48
  let v96 := v66 + v65; let v111 := lo (f65 15) + v46
  let v112 := if (lo (f65 24)).ult (v111) then 1#32 else 0#32; let v113 := hi (f65 24) - v112
  let v118 := if (v111).ult (v46) then 1#32 else 0#32; let v119 := v118 + v87
  let v123 := lo (f65 29) + v63; let v124 := if (v123).ult (v63) then 1#32 else 0#32
  let v125 := v124 + v96; let v135 := lo (f65 24) - v111; let v148 := (v72).ushiftRight 12
  let v149 := v113 + v148; let v179 := v149 - v119; let v180 := v71 <<< 20; let v181 := v180 + v135
  let v182 := if (v181).ult (v135) then 1#32 else 0#32; let v183 := v182 + hi (f65 44)
  let v190 := v179 + v183; let v191 := lo (f65 44) + v181
  let v192 := if (v191).ult (v181) then 1#32 else 0#32; let v193 := v192 + hi (f65 48)
  let v215 := v193 + v190; let v216 := lo (f65 48) + v191
  let v217 := if (v216).ult (v191) then 1#32 else 0#32; let v218 := v217 + hi (f65 52)
  let v230 := v215 + v218; let v231 := lo (f65 52) + v216
  let v232 := if (v231).ult (v216) then 1#32 else 0#32; let v233 := v232 + hi (f65 56)
  let v251 := v233 + v230; let v261 := lo (f65 56) + v231
  let v262 := if (v261).ult (v231) then 1#32 else 0#32; let v263 := v262 - v125
  let v264 := v251 + v263; let v290 := if (v261).ult (v123) then 1#32 else 0#32
  let v291 := v264 - v290
  (v261, v291)

private theorem stf0_A8_0_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P
  z) :
    stf0_A8_0 (seg0P01Canon z) (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))), s64Hi ((z (f17 8) + mL64 (montP0
        z).2 (f9 8)))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x12 := P (f65 11); let x13 := P (f65 7); let x14 := P (f65 3); let x31 := P (f65 24)
  let x38 := P (f65 44); let x40 := P (f65 48); let x44 := P (f65 52); let x47 := P (f65 56)
  let x48 := P (f65 15); let x51 := (x14 + x13); let x56 := P (f65 29); let x59 := P (f65 37)
  let x61 := P (f65 33); let x62 := P (f65 28); let x69 := (x59 + x61); let x73 := (x12 + x51)
  let x78 := (x69 + x62); let x90 := (x48 + x73); let x91 := (x31 - x90); let x94 := (x56 + x78)
  let x101 := mL64 (montP0 z).2 (f9 8); let x110 := (x101 + x91); let x111 := (x38 + x110)
  let x117 := (x40 + x111); let x121 := (x44 + x117); let x132 := (x47 + x121)
  let x139 := (x132 - x94)
  let v72 := (seg0P01Canon z).n0; let v71 := (seg0P01Canon z).n0r
  let v6 := lo (f65 3) + lo (f65 7); let v7 := if (v6).ult (lo (f65 7)) then 1#32 else 0#32
  let v8 := v7 + (hi (f65 11) + (hi (f65 7) + hi (f65 3))); let v26 := hi (f65 37) + hi (f65 33)
  let v35 := lo (f65 37) + lo (f65 33); let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32
  let v37 := v26 + v36; let v46 := lo (f65 11) + v6
  let v47 := if (v46).ult (v6) then 1#32 else 0#32; let v48 := v8 + v47
  let v63 := v35 + lo (f65 28); let v64 := if (v63).ult (v35) then 1#32 else 0#32
  let v65 := v64 + hi (f65 29); let v66 := hi (f65 28) + v37; let v87 := hi (f65 15) + v48
  let v96 := v66 + v65; let v111 := lo (f65 15) + v46
  let v112 := if (lo (f65 24)).ult (v111) then 1#32 else 0#32; let v113 := hi (f65 24) - v112
  let v118 := if (v111).ult (v46) then 1#32 else 0#32; let v119 := v118 + v87
  let v123 := lo (f65 29) + v63; let v124 := if (v123).ult (v63) then 1#32 else 0#32
  let v125 := v124 + v96; let v135 := lo (f65 24) - v111; let v148 := (v72).ushiftRight 12
  let v149 := v113 + v148; let v179 := v149 - v119; let v180 := v71 <<< 20; let v181 := v180 + v135
  let v182 := if (v181).ult (v135) then 1#32 else 0#32; let v183 := v182 + hi (f65 44)
  let v190 := v179 + v183; let v191 := lo (f65 44) + v181
  let v192 := if (v191).ult (v181) then 1#32 else 0#32; let v193 := v192 + hi (f65 48)
  let v215 := v193 + v190; let v216 := lo (f65 48) + v191
  let v217 := if (v216).ult (v191) then 1#32 else 0#32; let v218 := v217 + hi (f65 52)
  let v230 := v215 + v218; let v231 := lo (f65 52) + v216
  let v232 := if (v231).ult (v216) then 1#32 else 0#32; let v233 := v232 + hi (f65 56)
  let v251 := v233 + v230; let v261 := lo (f65 56) + v231
  let v262 := if (v261).ult (v231) then 1#32 else 0#32; let v263 := v262 - v125
  let v264 := v251 + v263; let v290 := if (v261).ult (v123) then 1#32 else 0#32
  let v291 := v264 - v290
  have h_v72 : v72 = (montP0 z).2 := rfl
  have h_v71 : v71 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := rfl
  have h_v6 := lo_add v6 x51 rfl rfl rfl rfl
  have h_v7 := sltu_hi v7 x51 x13 x14 rfl h_v6 rfl (bv64_add_sub_right x14 x13)
  have h_v8 := hi_add_to v8 ((s64Hi x12 + s64Hi x51)) rfl h_v7 rfl (bv_expr_eq (bvEnv [s64Hi x12,
    s64Hi x13, s64Hi x14, s64Hi x51]) (.p (.m (.m (.a 3) (.a 1)) (.a 2)) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.a 3)) rfl)
  have h_v26 := hi_add v26 rfl rfl rfl; have h_v35 := lo_add v35 x69 rfl rfl rfl rfl
  have h_v36 := sltu_hi v36 x69 x59 x61 rfl h_v35 rfl (bv64_add_sub_left x59 x61)
  have h_v37 := hi_add_to v37 (s64Hi x69) rfl h_v26 h_v36 (bv_expr_eq (bvEnv [s64Hi x59, s64Hi x61,
    s64Hi x69]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v46 := lo_add v46 x73 rfl rfl h_v6 rfl
  have h_v47 := sltu_hi v47 x73 x51 x12 rfl h_v46 h_v6 (bv64_add_sub_right x12 x51)
  have h_v48 := hi_add_to v48 (s64Hi x73) rfl h_v8 h_v47 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x51,
    s64Hi x73]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v63 := lo_add v63 x78 rfl h_v35 rfl rfl
  have h_v64 := sltu_hi v64 x78 x69 x62 rfl h_v63 h_v35 (bv64_add_sub_left x69 x62)
  have h_v65 := hi_add_to v65 ((((s64Hi x56 + s64Hi x78) - s64Hi x62) - s64Hi x69)) rfl h_v64 rfl
    (bv_expr_eq (bvEnv [s64Hi x56, s64Hi x62, s64Hi x69, s64Hi x78]) (.p (.m (.m (.a 3) (.a 2)) (.a
    1)) (.a 0)) (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl)
  have h_v66 := hi_add v66 rfl rfl h_v37; have h_v87 := hi_add v87 rfl rfl h_v48
  have h_v96 := hi_add_to v96 ((s64Hi x56 + s64Hi x78)) rfl h_v66 h_v65 (bv_expr_eq (bvEnv [s64Hi
    x56, s64Hi x62, s64Hi x69, s64Hi x78]) (.p (.p (.a 1) (.a 2)) (.m (.m (.p (.a 0) (.a 3)) (.a 1))
    (.a 2))) (.p (.a 0) (.a 3)) rfl)
  have h_v111 := lo_add v111 x90 rfl rfl h_v46 rfl
  have h_v112 := sltu_hi v112 x31 x90 x91 rfl rfl h_v111 rfl
  have h_v113 := hi_sub_to v113 ((s64Hi x90 + s64Hi x91)) rfl rfl h_v112 (bv_expr_eq (bvEnv [s64Hi
    x31, s64Hi x90, s64Hi x91]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v118 := sltu_hi v118 x90 x73 x48 rfl h_v111 h_v46 (bv64_add_sub_right x48 x73)
  have h_v119 := hi_add_to v119 (s64Hi x90) rfl h_v118 h_v87 (bv_expr_eq (bvEnv [s64Hi x48, s64Hi
    x73, s64Hi x90]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v123 := lo_add v123 x94 rfl rfl h_v63 rfl
  have h_v124 := sltu_hi v124 x94 x78 x56 rfl h_v123 h_v63 (bv64_add_sub_right x56 x78)
  have h_v125 := hi_add_to v125 (s64Hi x94) rfl h_v124 h_v96 (bv_expr_eq (bvEnv [s64Hi x56, s64Hi
    x78, s64Hi x94]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v135 := lo_sub v135 x91 rfl rfl h_v111 (show (x31 - x90) = x91 from rfl)
  have h_v148 : v148 = s64Hi x101 := (congrArg (·.ushiftRight 12) h_v72).trans (u64_mul_L8_hi_p0 z)
  have h_v149 := hi_add_to v149 (((s64Hi x101 + s64Hi x90) + s64Hi x91)) rfl h_v113 h_v148
    (bv_expr_eq (bvEnv [s64Hi x101, s64Hi x90, s64Hi x91]) (.p (.p (.a 1) (.a 2)) (.a 0)) (.p (.p
    (.a 0) (.a 1)) (.a 2)) rfl)
  have h_v179 := hi_sub_to v179 ((s64Hi x101 + s64Hi x91)) rfl h_v149 h_v119 (bv_expr_eq (bvEnv
    [s64Hi x101, s64Hi x90, s64Hi x91]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 1)) (.p (.a 0) (.a
    2)) rfl)
  have h_v180 : v180 = s64Lo x101 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v71).trans
    (u64_mul_L8_lo_p0 z)
  have h_v181 := lo_add v181 x110 rfl h_v180 h_v135 rfl
  have h_v182 := sltu_hi v182 x110 x91 x101 rfl h_v181 h_v135 (bv64_add_sub_right x101 x91)
  have h_v183 := hi_add_to v183 ((((s64Hi x110 + s64Hi x38) - s64Hi x101) - s64Hi x91)) rfl h_v182
    rfl (bv_expr_eq (bvEnv [s64Hi x101, s64Hi x110, s64Hi x38, s64Hi x91]) (.p (.m (.m (.a 1) (.a
    3)) (.a 0)) (.a 2)) (.m (.m (.p (.a 1) (.a 2)) (.a 0)) (.a 3)) rfl)
  have h_v190 := hi_add_to v190 ((s64Hi x110 + s64Hi x38)) rfl h_v179 h_v183 (bv_expr_eq (bvEnv
    [s64Hi x101, s64Hi x110, s64Hi x38, s64Hi x91]) (.p (.p (.a 0) (.a 3)) (.m (.m (.p (.a 1) (.a
    2)) (.a 0)) (.a 3))) (.p (.a 1) (.a 2)) rfl)
  have h_v191 := lo_add v191 x111 rfl rfl h_v181 rfl
  have h_v192 := sltu_hi v192 x111 x110 x38 rfl h_v191 h_v181 (bv64_add_sub_right x38 x110)
  have h_v193 := hi_add_to v193 ((((s64Hi x111 + s64Hi x40) - s64Hi x110) - s64Hi x38)) rfl h_v192
    rfl (bv_expr_eq (bvEnv [s64Hi x110, s64Hi x111, s64Hi x38, s64Hi x40]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v215 := hi_add_to v215 ((s64Hi x111 + s64Hi x40)) rfl h_v193 h_v190 (bv_expr_eq (bvEnv
    [s64Hi x110, s64Hi x111, s64Hi x38, s64Hi x40]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2))
    (.p (.a 0) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v216 := lo_add v216 x117 rfl rfl h_v191 rfl
  have h_v217 := sltu_hi v217 x117 x111 x40 rfl h_v216 h_v191 (bv64_add_sub_right x40 x111)
  have h_v218 := hi_add_to v218 ((((s64Hi x117 + s64Hi x44) - s64Hi x111) - s64Hi x40)) rfl h_v217
    rfl (bv_expr_eq (bvEnv [s64Hi x111, s64Hi x117, s64Hi x40, s64Hi x44]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v230 := hi_add_to v230 ((s64Hi x117 + s64Hi x44)) rfl h_v215 h_v218 (bv_expr_eq (bvEnv
    [s64Hi x111, s64Hi x117, s64Hi x40, s64Hi x44]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v231 := lo_add v231 x121 rfl rfl h_v216 rfl
  have h_v232 := sltu_hi v232 x121 x117 x44 rfl h_v231 h_v216 (bv64_add_sub_right x44 x117)
  have h_v233 := hi_add_to v233 ((((s64Hi x121 + s64Hi x47) - s64Hi x117) - s64Hi x44)) rfl h_v232
    rfl (bv_expr_eq (bvEnv [s64Hi x117, s64Hi x121, s64Hi x44, s64Hi x47]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v251 := hi_add_to v251 ((s64Hi x121 + s64Hi x47)) rfl h_v233 h_v230 (bv_expr_eq (bvEnv
    [s64Hi x117, s64Hi x121, s64Hi x44, s64Hi x47]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2))
    (.p (.a 0) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v261 := lo_add v261 x132 rfl rfl h_v231 rfl
  have h_v262 := sltu_hi v262 x132 x121 x47 rfl h_v261 h_v231 (bv64_add_sub_right x47 x121)
  have h_v263 := hi_sub v263 rfl h_v262 h_v125
  have h_v264 := hi_add_to v264 ((s64Hi x132 - s64Hi x94)) rfl h_v251 h_v263 (bv_expr_eq (bvEnv
    [s64Hi x121, s64Hi x132, s64Hi x47, s64Hi x94]) (.p (.p (.a 0) (.a 2)) (.m (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3))) (.m (.a 1) (.a 3)) rfl)
  have h_v290 := sltu_hi v290 x132 x94 x139 rfl h_v261 h_v123 rfl
  have h_v291 := hi_sub_to v291 (s64Hi x139) rfl h_v264 h_v290 (bv_expr_eq (bvEnv [s64Hi x132, s64Hi
    x139, s64Hi x94]) (.m (.m (.a 0) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 1) rfl)
  change (v261, v291) = _
  refine Prod.ext ?_ ?_
  · have heq : x132 = ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))) := by
      rw [hZ.z8, hZ.z13]; exact bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P
        (f65 24), P (f65 28), P (f65 29), P (f65 33), P (f65 37), P (f65 44), P (f65 48), P (f65
        52), P (f65 56), mL64 (montP0 z).2 (f9 8)]) (.p (.a 12) (.p (.a 11) (.p (.a 10) (.p (.a 9)
        (.p (.a 13) (.m (.a 4) (.p (.a 3) (.p (.a 2) (.p (.a 0) (.a 1)))))))))) (.p (.p (.p (.a 4)
        (.m (.m (.p (.p (.p (.a 9) (.a 10)) (.a 11)) (.a 12)) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
        3))) (.p (.p (.p (.a 5) (.a 6)) (.a 7)) (.a 8)))) (.a 13)) (.p (.p (.p (.a 5) (.a 6)) (.a
        7)) (.a 8))) rfl
    exact h_v261.trans (congrArg s64Lo heq)
  · have heq : x139 = ((z (f17 8) + mL64 (montP0 z).2 (f9 8))) := by
      rw [hZ.z8]; exact bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P (f65 24),
        P (f65 28), P (f65 29), P (f65 33), P (f65 37), P (f65 44), P (f65 48), P (f65 52), P (f65
        56), mL64 (montP0 z).2 (f9 8)]) (.m (.p (.a 12) (.p (.a 11) (.p (.a 10) (.p (.a 9) (.p (.a
        13) (.m (.a 4) (.p (.a 3) (.p (.a 2) (.p (.a 0) (.a 1)))))))))) (.p (.a 6) (.p (.p (.a 8)
        (.a 7)) (.a 5)))) (.p (.p (.a 4) (.m (.m (.p (.p (.p (.a 9) (.a 10)) (.a 11)) (.a 12)) (.p
        (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.a 5) (.a 6)) (.a 7)) (.a 8)))) (.a
        13)) rfl
    exact h_v291.trans (congrArg s64Hi heq)
private noncomputable def stf0_A9_1 (p01 : Seg0P01) (lo hi : Fin 65 → BitVec 32) : BitVec 32 ×
  BitVec 32 :=
  let v240 := p01.n1; let v239 := p01.n1r
  let v9 := lo (f65 4) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := (hi (f65 12) + (hi (f65 8) + hi (f65 4))) + v10; let v26 := hi (f65 37) + hi (f65 33)
  let v35 := lo (f65 37) + lo (f65 33); let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32
  let v37 := v26 + v36; let v49 := lo (f65 12) + v9
  let v50 := if (v49).ult (v9) then 1#32 else 0#32; let v51 := v11 + v50
  let v67 := hi (f65 32) + v37; let v88 := hi (f65 16) + v51; let v89 := lo (f65 16) + v49
  let v90 := if (v89).ult (v49) then 1#32 else 0#32; let v91 := v90 + hi (f65 20)
  let v97 := lo (f65 32) + v35; let v98 := if (v97).ult (v35) then 1#32 else 0#32
  let v99 := v98 + v67; let v120 := v91 + v88; let v150 := lo (f65 20) + v89
  let v151 := if (lo (f65 61)).ult (v150) then 1#32 else 0#32; let v152 := hi (f65 61) - v151
  let v157 := if (v150).ult (v89) then 1#32 else 0#32; let v158 := v157 + v120
  let v163 := lo (f65 61) - v150; let v184 := v152 + hi (f65 45); let v195 := v184 - v158
  let v196 := lo (f65 45) + v163; let v197 := if (v196).ult (v163) then 1#32 else 0#32
  let v198 := v197 + hi (f65 49); let v219 := v195 + v198; let v220 := lo (f65 49) + v196
  let v221 := if (v220).ult (v196) then 1#32 else 0#32; let v222 := v221 + hi (f65 53)
  let v234 := v219 + v222; let v235 := lo (f65 53) + v220
  let v236 := if (v235).ult (v220) then 1#32 else 0#32; let v237 := v236 + hi (f65 57)
  let v252 := v234 + v237; let v253 := v235 + lo (f65 57); let v254 := (v240).ushiftRight 12
  let v255 := if (v253).ult (v97) then 1#32 else 0#32; let v256 := v255 - v254
  let v265 := if (v253).ult (v235) then 1#32 else 0#32; let v266 := v265 - v99
  let v267 := v266 + v252; let v292 := v267 - v256; let v293 := v239 <<< 20; let v294 := v253 - v97
  let v295 := v293 + v294; let v296 := if (v295).ult (v294) then 1#32 else 0#32
  let v297 := v292 + v296
  (v295, v297)

private theorem stf0_A9_1_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P
  z) :
    stf0_A9_1 (seg0P01Canon z) (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8))), s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9
        8)))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x9 := P (f65 12); let x10 := P (f65 8); let x11 := P (f65 4); let x30 := P (f65 16)
  let x36 := P (f65 61); let x37 := P (f65 45); let x41 := P (f65 49); let x42 := P (f65 53)
  let x45 := P (f65 20); let x46 := P (f65 57); let x52 := (x11 + x10); let x59 := P (f65 37)
  let x61 := P (f65 33); let x63 := P (f65 32); let x69 := (x59 + x61); let x74 := (x9 + x52)
  let x85 := (x30 + x74); let x86 := (x63 + x69); let x102 := (x45 + x85); let x103 := (x36 - x102)
  let x112 := (x37 + x103); let x118 := (x41 + x112); let x122 := (x42 + x118)
  let x128 := (x122 + x46); let x129 := mL64 (montP1 z).2 (f9 8); let x130 := (x128 - x86)
  let x140 := (x129 + x130)
  let v240 := (seg0P01Canon z).n1; let v239 := (seg0P01Canon z).n1r
  let v9 := lo (f65 4) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := (hi (f65 12) + (hi (f65 8) + hi (f65 4))) + v10; let v26 := hi (f65 37) + hi (f65 33)
  let v35 := lo (f65 37) + lo (f65 33); let v36 := if (v35).ult (lo (f65 37)) then 1#32 else 0#32
  let v37 := v26 + v36; let v49 := lo (f65 12) + v9
  let v50 := if (v49).ult (v9) then 1#32 else 0#32; let v51 := v11 + v50
  let v67 := hi (f65 32) + v37; let v88 := hi (f65 16) + v51; let v89 := lo (f65 16) + v49
  let v90 := if (v89).ult (v49) then 1#32 else 0#32; let v91 := v90 + hi (f65 20)
  let v97 := lo (f65 32) + v35; let v98 := if (v97).ult (v35) then 1#32 else 0#32
  let v99 := v98 + v67; let v120 := v91 + v88; let v150 := lo (f65 20) + v89
  let v151 := if (lo (f65 61)).ult (v150) then 1#32 else 0#32; let v152 := hi (f65 61) - v151
  let v157 := if (v150).ult (v89) then 1#32 else 0#32; let v158 := v157 + v120
  let v163 := lo (f65 61) - v150; let v184 := v152 + hi (f65 45); let v195 := v184 - v158
  let v196 := lo (f65 45) + v163; let v197 := if (v196).ult (v163) then 1#32 else 0#32
  let v198 := v197 + hi (f65 49); let v219 := v195 + v198; let v220 := lo (f65 49) + v196
  let v221 := if (v220).ult (v196) then 1#32 else 0#32; let v222 := v221 + hi (f65 53)
  let v234 := v219 + v222; let v235 := lo (f65 53) + v220
  let v236 := if (v235).ult (v220) then 1#32 else 0#32; let v237 := v236 + hi (f65 57)
  let v252 := v234 + v237; let v253 := v235 + lo (f65 57); let v254 := (v240).ushiftRight 12
  let v255 := if (v253).ult (v97) then 1#32 else 0#32; let v256 := v255 - v254
  let v265 := if (v253).ult (v235) then 1#32 else 0#32; let v266 := v265 - v99
  let v267 := v266 + v252; let v292 := v267 - v256; let v293 := v239 <<< 20; let v294 := v253 - v97
  let v295 := v293 + v294; let v296 := if (v295).ult (v294) then 1#32 else 0#32
  let v297 := v292 + v296
  have h_v240 : v240 = (montP1 z).2 := rfl
  have h_v239 : v239 = s64Lo ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1)) * SCALAR_LFACTOR
    := rfl
  have h_v9 := lo_add v9 x52 rfl rfl rfl rfl
  have h_v10 := sltu_hi v10 x52 x10 x11 rfl h_v9 rfl (bv64_add_sub_right x11 x10)
  have h_v11 := hi_add_to v11 ((s64Hi x52 + s64Hi x9)) rfl rfl h_v10 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x11, s64Hi x52, s64Hi x9]) (.p (.p (.a 3) (.p (.a 0) (.a 1))) (.m (.m (.a 2) (.a 0)) (.a
    1))) (.p (.a 2) (.a 3)) rfl)
  have h_v26 := hi_add v26 rfl rfl rfl; have h_v35 := lo_add v35 x69 rfl rfl rfl rfl
  have h_v36 := sltu_hi v36 x69 x59 x61 rfl h_v35 rfl (bv64_add_sub_left x59 x61)
  have h_v37 := hi_add_to v37 (s64Hi x69) rfl h_v26 h_v36 (bv_expr_eq (bvEnv [s64Hi x59, s64Hi x61,
    s64Hi x69]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v49 := lo_add v49 x74 rfl rfl h_v9 rfl
  have h_v50 := sltu_hi v50 x74 x52 x9 rfl h_v49 h_v9 (bv64_add_sub_right x9 x52)
  have h_v51 := hi_add_to v51 (s64Hi x74) rfl h_v11 h_v50 (bv_expr_eq (bvEnv [s64Hi x52, s64Hi x74,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v67 := hi_add v67 rfl rfl h_v37; have h_v88 := hi_add v88 rfl rfl h_v51
  have h_v89 := lo_add v89 x85 rfl rfl h_v49 rfl
  have h_v90 := sltu_hi v90 x85 x74 x30 rfl h_v89 h_v49 (bv64_add_sub_right x30 x74)
  have h_v91 := hi_add_to v91 ((((s64Hi x45 + s64Hi x85) - s64Hi x30) - s64Hi x74)) rfl h_v90 rfl
    (bv_expr_eq (bvEnv [s64Hi x30, s64Hi x45, s64Hi x74, s64Hi x85]) (.p (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v97 := lo_add v97 x86 rfl rfl h_v35 rfl
  have h_v98 := sltu_hi v98 x86 x69 x63 rfl h_v97 h_v35 (bv64_add_sub_right x63 x69)
  have h_v99 := hi_add_to v99 (s64Hi x86) rfl h_v98 h_v67 (bv_expr_eq (bvEnv [s64Hi x63, s64Hi x69,
    s64Hi x86]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v120 := hi_add_to v120 ((s64Hi x45 + s64Hi x85)) rfl h_v91 h_v88 (bv_expr_eq (bvEnv [s64Hi
    x30, s64Hi x45, s64Hi x74, s64Hi x85]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) (.p (.a 0)
    (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v150 := lo_add v150 x102 rfl rfl h_v89 rfl
  have h_v151 := sltu_hi v151 x36 x102 x103 rfl rfl h_v150 rfl
  have h_v152 := hi_sub_to v152 ((s64Hi x102 + s64Hi x103)) rfl rfl h_v151 (bv_expr_eq (bvEnv [s64Hi
    x102, s64Hi x103, s64Hi x36]) (.m (.a 2) (.m (.m (.a 2) (.a 0)) (.a 1))) (.p (.a 0) (.a 1)) rfl)
  have h_v157 := sltu_hi v157 x102 x85 x45 rfl h_v150 h_v89 (bv64_add_sub_right x45 x85)
  have h_v158 := hi_add_to v158 (s64Hi x102) rfl h_v157 h_v120 (bv_expr_eq (bvEnv [s64Hi x102, s64Hi
    x45, s64Hi x85]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.p (.a 1) (.a 2))) (.a 0) rfl)
  have h_v163 := lo_sub v163 x103 rfl rfl h_v150 (show (x36 - x102) = x103 from rfl)
  have h_v184 := hi_add v184 rfl h_v152 rfl
  have h_v195 := hi_sub_to v195 ((s64Hi x103 + s64Hi x37)) rfl h_v184 h_v158 (bv_expr_eq (bvEnv
    [s64Hi x102, s64Hi x103, s64Hi x37]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 0)) (.p (.a 1) (.a
    2)) rfl)
  have h_v196 := lo_add v196 x112 rfl rfl h_v163 rfl
  have h_v197 := sltu_hi v197 x112 x103 x37 rfl h_v196 h_v163 (bv64_add_sub_right x37 x103)
  have h_v198 := hi_add_to v198 ((((s64Hi x112 + s64Hi x41) - s64Hi x103) - s64Hi x37)) rfl h_v197
    rfl (bv_expr_eq (bvEnv [s64Hi x103, s64Hi x112, s64Hi x37, s64Hi x41]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v219 := hi_add_to v219 ((s64Hi x112 + s64Hi x41)) rfl h_v195 h_v198 (bv_expr_eq (bvEnv
    [s64Hi x103, s64Hi x112, s64Hi x37, s64Hi x41]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v220 := lo_add v220 x118 rfl rfl h_v196 rfl
  have h_v221 := sltu_hi v221 x118 x112 x41 rfl h_v220 h_v196 (bv64_add_sub_right x41 x112)
  have h_v222 := hi_add_to v222 ((((s64Hi x118 + s64Hi x42) - s64Hi x112) - s64Hi x41)) rfl h_v221
    rfl (bv_expr_eq (bvEnv [s64Hi x112, s64Hi x118, s64Hi x41, s64Hi x42]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v234 := hi_add_to v234 ((s64Hi x118 + s64Hi x42)) rfl h_v219 h_v222 (bv_expr_eq (bvEnv
    [s64Hi x112, s64Hi x118, s64Hi x41, s64Hi x42]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v235 := lo_add v235 x122 rfl rfl h_v220 rfl
  have h_v236 := sltu_hi v236 x122 x118 x42 rfl h_v235 h_v220 (bv64_add_sub_right x42 x118)
  have h_v237 := hi_add_to v237 ((((s64Hi x122 + s64Hi x46) - s64Hi x118) - s64Hi x42)) rfl h_v236
    rfl (bv_expr_eq (bvEnv [s64Hi x118, s64Hi x122, s64Hi x42, s64Hi x46]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v252 := hi_add_to v252 ((s64Hi x122 + s64Hi x46)) rfl h_v234 h_v237 (bv_expr_eq (bvEnv
    [s64Hi x118, s64Hi x122, s64Hi x42, s64Hi x46]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v253 := lo_add v253 x128 rfl h_v235 rfl rfl
  have h_v254 : v254 = s64Hi x129 := (congrArg (·.ushiftRight 12) h_v240).trans (u64_mul_L8_hi_p1 z)
  have h_v255 := sltu_hi v255 x128 x86 x130 rfl h_v253 h_v97 rfl
  have h_v256 := hi_sub_to v256 ((((s64Hi x128 - s64Hi x129) - s64Hi x130) - s64Hi x86)) rfl h_v255
    h_v254 (bv_expr_eq (bvEnv [s64Hi x128, s64Hi x129, s64Hi x130, s64Hi x86]) (.m (.m (.m (.a 0)
    (.a 3)) (.a 2)) (.a 1)) (.m (.m (.m (.a 0) (.a 1)) (.a 2)) (.a 3)) rfl)
  have h_v265 := sltu_hi v265 x128 x122 x46 rfl h_v253 h_v235 (bv64_add_sub_left x122 x46)
  have h_v266 := hi_sub v266 rfl h_v265 h_v99
  have h_v267 := hi_add_to v267 ((s64Hi x128 - s64Hi x86)) rfl h_v266 h_v252 (bv_expr_eq (bvEnv
    [s64Hi x122, s64Hi x128, s64Hi x46, s64Hi x86]) (.p (.m (.m (.m (.a 1) (.a 0)) (.a 2)) (.a 3))
    (.p (.a 0) (.a 2))) (.m (.a 1) (.a 3)) rfl)
  have h_v292 := hi_sub_to v292 ((s64Hi x129 + s64Hi x130)) rfl h_v267 h_v256 (bv_expr_eq (bvEnv
    [s64Hi x128, s64Hi x129, s64Hi x130, s64Hi x86]) (.m (.m (.a 0) (.a 3)) (.m (.m (.m (.a 0) (.a
    1)) (.a 2)) (.a 3))) (.p (.a 1) (.a 2)) rfl)
  have h_v293 : v293 = s64Lo x129 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v239).trans
    (u64_mul_L8_lo_p1 z)
  have h_v294 := lo_sub v294 x130 rfl h_v253 h_v97 (show (x128 - x86) = x130 from rfl)
  have h_v295 := lo_add v295 x140 rfl h_v293 h_v294 rfl
  have h_v296 := sltu_hi v296 x140 x130 x129 rfl h_v295 h_v294 (bv64_add_sub_right x129 x130)
  have h_v297 := hi_add_to v297 (s64Hi x140) rfl h_v292 h_v296 (bv_expr_eq (bvEnv [s64Hi x129, s64Hi
    x130, s64Hi x140]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  change (v295, v297) = _
  refine Prod.ext ?_ ?_
  · have heq : x140 = ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := by
      rw [hZ.z9]; exact bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20),
        P (f65 32), P (f65 33), P (f65 37), P (f65 45), P (f65 49), P (f65 53), P (f65 57), P (f65
        61), mL64 (montP1 z).2 (f9 8)]) (.p (.a 13) (.m (.p (.p (.a 10) (.p (.a 9) (.p (.a 8) (.m
        (.a 12) (.p (.a 4) (.p (.a 3) (.p (.a 2) (.p (.a 0) (.a 1))))))))) (.a 11)) (.p (.a 5) (.p
        (.a 7) (.a 6))))) (.p (.m (.m (.p (.p (.p (.p (.a 8) (.a 9)) (.a 10)) (.a 11)) (.a 12)) (.p
        (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4))) (.p (.p (.a 5) (.a 6)) (.a 7))) (.a 13))
        rfl
    exact h_v295.trans (congrArg s64Lo heq)
  · have heq : x140 = ((z (f17 9) + mL64 (montP1 z).2 (f9 8))) := by
      rw [hZ.z9]; exact bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20),
        P (f65 32), P (f65 33), P (f65 37), P (f65 45), P (f65 49), P (f65 53), P (f65 57), P (f65
        61), mL64 (montP1 z).2 (f9 8)]) (.p (.a 13) (.m (.p (.p (.a 10) (.p (.a 9) (.p (.a 8) (.m
        (.a 12) (.p (.a 4) (.p (.a 3) (.p (.a 2) (.p (.a 0) (.a 1))))))))) (.a 11)) (.p (.a 5) (.p
        (.a 7) (.a 6))))) (.p (.m (.m (.p (.p (.p (.p (.a 8) (.a 9)) (.a 10)) (.a 11)) (.a 12)) (.p
        (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4))) (.p (.p (.a 5) (.a 6)) (.a 7))) (.a 13))
        rfl
    exact h_v297.trans (congrArg s64Hi heq)
private noncomputable def stf0_A5_1 (p01 : Seg0P01) (lo hi : Fin 65 → BitVec 32) : BitVec 32 ×
  BitVec 32 :=
  let v240 := p01.n1
  let v12 := lo (f65 9) + lo (f65 13); let v13 := if (v12).ult (lo (f65 13)) then 1#32 else 0#32
  let v14 := ((hi (f65 13) + hi (f65 9)) + hi (f65 17)) + v13; let v52 := lo (f65 17) + v12
  let v53 := if (v52).ult (v12) then 1#32 else 0#32; let v54 := v14 + v53
  let v56 := lo (f65 21) + v52; let v57 := if (v56).ult (v52) then 1#32 else 0#32
  let v58 := if (v56).ult (lo (f65 25)) then 1#32 else 0#32; let v59 := v56 - lo (f65 25)
  let v92 := v54 + hi (f65 21); let v93 := v57 - hi (f65 25)
  let v114 := if (v59).ult (lo (f65 0)) then 1#32 else 0#32; let v115 := v59 - lo (f65 0)
  let v121 := v92 + v93; let v126 := hi (f65 0) + v114; let v159 := v121 - v58
  let v160 := v126 - hi (f65 41); let v199 := v159 - v160; let v205 := lo (f65 41) + v115
  let v206 := if (v205).ult (v115) then 1#32 else 0#32; let v207 := v199 + v206
  let v249 := rvMulhu (v240) (0x0000014d#32); let v250 := v207 + v249
  let v286 := v240 * 0x0000014d#32; let v287 := v205 + v286
  let v288 := if (v287).ult (v205) then 1#32 else 0#32; let v289 := v250 + v288
  (v287, v289)

private theorem stf0_A5_1_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P
  z) :
    stf0_A5_1 (seg0P01Canon z) (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4))), s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9
        4)))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x5 := P (f65 9); let x15 := P (f65 13); let x16 := P (f65 17); let x28 := P (f65 0)
  let x32 := P (f65 21); let x35 := P (f65 41); let x53 := (x5 + x15); let x55 := P (f65 25)
  let x75 := (x16 + x53); let x76 := (x32 + x75); let x77 := (x76 - x55); let x92 := (x77 - x28)
  let x114 := (x35 + x92); let x127 := mL64 (montP1 z).2 (f9 4); let x138 := (x114 + x127)
  let v240 := (seg0P01Canon z).n1
  let v12 := lo (f65 9) + lo (f65 13); let v13 := if (v12).ult (lo (f65 13)) then 1#32 else 0#32
  let v14 := ((hi (f65 13) + hi (f65 9)) + hi (f65 17)) + v13; let v52 := lo (f65 17) + v12
  let v53 := if (v52).ult (v12) then 1#32 else 0#32; let v54 := v14 + v53
  let v56 := lo (f65 21) + v52; let v57 := if (v56).ult (v52) then 1#32 else 0#32
  let v58 := if (v56).ult (lo (f65 25)) then 1#32 else 0#32; let v59 := v56 - lo (f65 25)
  let v92 := v54 + hi (f65 21); let v93 := v57 - hi (f65 25)
  let v114 := if (v59).ult (lo (f65 0)) then 1#32 else 0#32; let v115 := v59 - lo (f65 0)
  let v121 := v92 + v93; let v126 := hi (f65 0) + v114; let v159 := v121 - v58
  let v160 := v126 - hi (f65 41); let v199 := v159 - v160; let v205 := lo (f65 41) + v115
  let v206 := if (v205).ult (v115) then 1#32 else 0#32; let v207 := v199 + v206
  let v249 := rvMulhu (v240) (0x0000014d#32); let v250 := v207 + v249
  let v286 := v240 * 0x0000014d#32; let v287 := v205 + v286
  let v288 := if (v287).ult (v205) then 1#32 else 0#32; let v289 := v250 + v288
  have h_v240 : v240 = (montP1 z).2 := rfl
  have h_v12 := lo_add v12 x53 rfl rfl rfl rfl
  have h_v13 := sltu_hi v13 x53 x15 x5 rfl h_v12 rfl (bv64_add_sub_right x5 x15)
  have h_v14 := hi_add_to v14 ((s64Hi x16 + s64Hi x53)) rfl rfl h_v13 (bv_expr_eq (bvEnv [s64Hi x15,
    s64Hi x16, s64Hi x5, s64Hi x53]) (.p (.p (.p (.a 0) (.a 2)) (.a 1)) (.m (.m (.a 3) (.a 0)) (.a
    2))) (.p (.a 1) (.a 3)) rfl)
  have h_v52 := lo_add v52 x75 rfl rfl h_v12 rfl
  have h_v53 := sltu_hi v53 x75 x53 x16 rfl h_v52 h_v12 (bv64_add_sub_right x16 x53)
  have h_v54 := hi_add_to v54 (s64Hi x75) rfl h_v14 h_v53 (bv_expr_eq (bvEnv [s64Hi x16, s64Hi x53,
    s64Hi x75]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v56 := lo_add v56 x76 rfl rfl h_v52 rfl
  have h_v57 := sltu_hi v57 x76 x75 x32 rfl h_v56 h_v52 (bv64_add_sub_right x32 x75)
  have h_v58 := sltu_hi v58 x76 x55 x77 rfl h_v56 rfl rfl
  have h_v59 := lo_sub v59 x77 rfl h_v56 rfl (show (x76 - x55) = x77 from rfl)
  have h_v92 := hi_add_to v92 ((s64Hi x32 + s64Hi x75)) rfl h_v54 rfl (bv_expr_eq (bvEnv [s64Hi x32,
    s64Hi x75]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v93 := hi_sub_to v93 ((((s64Hi x76 - s64Hi x32) - s64Hi x55) - s64Hi x75)) rfl h_v57 rfl
    (bv_expr_eq (bvEnv [s64Hi x32, s64Hi x55, s64Hi x75, s64Hi x76]) (.m (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl)
  have h_v114 := sltu_hi v114 x77 x28 x92 rfl h_v59 rfl rfl
  have h_v115 := lo_sub v115 x92 rfl h_v59 rfl (show (x77 - x28) = x92 from rfl)
  have h_v121 := hi_add_to v121 ((s64Hi x76 - s64Hi x55)) rfl h_v92 h_v93 (bv_expr_eq (bvEnv [s64Hi
    x32, s64Hi x55, s64Hi x75, s64Hi x76]) (.p (.p (.a 0) (.a 2)) (.m (.m (.m (.a 3) (.a 0)) (.a 1))
    (.a 2))) (.m (.a 3) (.a 1)) rfl)
  have h_v126 := hi_add_to v126 ((s64Hi x77 - s64Hi x92)) rfl rfl h_v114 (bv_expr_eq (bvEnv [s64Hi
    x28, s64Hi x77, s64Hi x92]) (.p (.a 0) (.m (.m (.a 1) (.a 0)) (.a 2))) (.m (.a 1) (.a 2)) rfl)
  have h_v159 := hi_sub_to v159 (s64Hi x77) rfl h_v121 h_v58 (bv_expr_eq (bvEnv [s64Hi x55, s64Hi
    x76, s64Hi x77]) (.m (.m (.a 1) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 2) rfl)
  have h_v160 := hi_sub_to v160 (((s64Hi x77 - s64Hi x35) - s64Hi x92)) rfl h_v126 rfl (bv_expr_eq
    (bvEnv [s64Hi x35, s64Hi x77, s64Hi x92]) (.m (.m (.a 1) (.a 2)) (.a 0)) (.m (.m (.a 1) (.a 0))
    (.a 2)) rfl)
  have h_v199 := hi_sub_to v199 ((s64Hi x35 + s64Hi x92)) rfl h_v159 h_v160 (bv_expr_eq (bvEnv
    [s64Hi x35, s64Hi x77, s64Hi x92]) (.m (.a 1) (.m (.m (.a 1) (.a 0)) (.a 2))) (.p (.a 0) (.a 2))
    rfl)
  have h_v205 := lo_add v205 x114 rfl rfl h_v115 rfl
  have h_v206 := sltu_hi v206 x114 x92 x35 rfl h_v205 h_v115 (bv64_add_sub_right x35 x92)
  have h_v207 := hi_add_to v207 (s64Hi x114) rfl h_v199 h_v206 (bv_expr_eq (bvEnv [s64Hi x114, s64Hi
    x35, s64Hi x92]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 0) rfl)
  have h_v249 : v249 = s64Hi x127 := (congrArg2 rvMulhu h_v240 edL29_4_eq).trans (u64_mul_hi_s
    (montP1 z).2 (edL29 (f9 4)))
  have h_v250 := hi_add v250 rfl h_v207 h_v249
  have h_v286 : v286 = s64Lo x127 := (congrArg2 (· * ·) h_v240 edL29_4_eq).trans (u64_mul_lo_s
    (montP1 z).2 (edL29 (f9 4)))
  have h_v287 := lo_add v287 x138 rfl h_v205 h_v286 rfl
  have h_v288 := sltu_hi v288 x138 x114 x127 rfl h_v287 h_v205 (bv64_add_sub_left x114 x127)
  have h_v289 := hi_add_to v289 (s64Hi x138) rfl h_v250 h_v288 (bv_expr_eq (bvEnv [s64Hi x114, s64Hi
    x127, s64Hi x138]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  change (v287, v289) = _
  refine Prod.ext ?_ ?_
  · have heq : x138 = ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := by
      rw [hZ.z5]; exact bv_expr_eq (bvEnv [P (f65 0), P (f65 9), P (f65 13), P (f65 17), P (f65 21),
        P (f65 25), P (f65 41), mL64 (montP1 z).2 (f9 4)]) (.p (.p (.a 6) (.m (.m (.p (.a 4) (.p (.a
        3) (.p (.a 1) (.a 2)))) (.a 5)) (.a 0))) (.a 7)) (.p (.p (.p (.p (.p (.a 1) (.a 2)) (.a 3))
        (.a 4)) (.m (.m (.a 6) (.a 0)) (.a 5))) (.a 7)) rfl
    exact h_v287.trans (congrArg s64Lo heq)
  · have heq : x138 = ((z (f17 5) + mL64 (montP1 z).2 (f9 4))) := by
      rw [hZ.z5]; exact bv_expr_eq (bvEnv [P (f65 0), P (f65 9), P (f65 13), P (f65 17), P (f65 21),
        P (f65 25), P (f65 41), mL64 (montP1 z).2 (f9 4)]) (.p (.p (.a 6) (.m (.m (.p (.a 4) (.p (.a
        3) (.p (.a 1) (.a 2)))) (.a 5)) (.a 0))) (.a 7)) (.p (.p (.p (.p (.p (.a 1) (.a 2)) (.a 3))
        (.a 4)) (.m (.m (.a 6) (.a 0)) (.a 5))) (.a 7)) rfl
    exact h_v289.trans (congrArg s64Hi heq)
private noncomputable def stf0_A4_1 (p01 : Seg0P01) (lo hi : Fin 65 → BitVec 32) : BitVec 32 ×
  BitVec 32 :=
  let v72 := p01.n0; let v240 := p01.n1
  let v9 := lo (f65 4) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := (hi (f65 12) + (hi (f65 8) + hi (f65 4))) + v10; let v49 := lo (f65 12) + v9
  let v50 := if (v49).ult (v9) then 1#32 else 0#32; let v51 := v11 + v50
  let v88 := hi (f65 16) + v51; let v89 := lo (f65 16) + v49
  let v90 := if (v89).ult (v49) then 1#32 else 0#32; let v91 := v90 + hi (f65 20)
  let v120 := v91 + v88; let v150 := lo (f65 20) + v89
  let v157 := if (v150).ult (v89) then 1#32 else 0#32; let v158 := v157 + v120
  let v161 := v72 * 0x0000014d#32; let v162 := rvMulhu (v72) (0x0000014d#32)
  let v164 := v150 + v161; let v165 := if (v164).ult (v161) then 1#32 else 0#32
  let v166 := v162 + v165; let v194 := v166 + v158; let v247 := rvMulhu (v240) (0x1df3bd45#32)
  let v248 := v194 + v247; let v282 := v240 * 0x1df3bd45#32; let v283 := v282 + v164
  let v284 := if (v283).ult (v164) then 1#32 else 0#32; let v285 := v248 + v284
  (v283, v285)

private theorem stf0_A4_1_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P
  z) :
    stf0_A4_1 (seg0P01Canon z) (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))), s64Hi ((z (f17 4)
        + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3)))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x9 := P (f65 12); let x10 := P (f65 8); let x11 := P (f65 4); let x30 := P (f65 16)
  let x45 := P (f65 20); let x52 := (x11 + x10); let x74 := (x9 + x52); let x85 := (x30 + x74)
  let x102 := (x45 + x85); let x106 := mL64 (montP0 z).2 (f9 4); let x107 := (x102 + x106)
  let x126 := mL64 (montP1 z).2 (f9 3); let x137 := (x126 + x107)
  let v72 := (seg0P01Canon z).n0; let v240 := (seg0P01Canon z).n1
  let v9 := lo (f65 4) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := (hi (f65 12) + (hi (f65 8) + hi (f65 4))) + v10; let v49 := lo (f65 12) + v9
  let v50 := if (v49).ult (v9) then 1#32 else 0#32; let v51 := v11 + v50
  let v88 := hi (f65 16) + v51; let v89 := lo (f65 16) + v49
  let v90 := if (v89).ult (v49) then 1#32 else 0#32; let v91 := v90 + hi (f65 20)
  let v120 := v91 + v88; let v150 := lo (f65 20) + v89
  let v157 := if (v150).ult (v89) then 1#32 else 0#32; let v158 := v157 + v120
  let v161 := v72 * 0x0000014d#32; let v162 := rvMulhu (v72) (0x0000014d#32)
  let v164 := v150 + v161; let v165 := if (v164).ult (v161) then 1#32 else 0#32
  let v166 := v162 + v165; let v194 := v166 + v158; let v247 := rvMulhu (v240) (0x1df3bd45#32)
  let v248 := v194 + v247; let v282 := v240 * 0x1df3bd45#32; let v283 := v282 + v164
  let v284 := if (v283).ult (v164) then 1#32 else 0#32; let v285 := v248 + v284
  have h_v72 : v72 = (montP0 z).2 := rfl; have h_v240 : v240 = (montP1 z).2 := rfl
  have h_v9 := lo_add v9 x52 rfl rfl rfl rfl
  have h_v10 := sltu_hi v10 x52 x10 x11 rfl h_v9 rfl (bv64_add_sub_right x11 x10)
  have h_v11 := hi_add_to v11 ((s64Hi x52 + s64Hi x9)) rfl rfl h_v10 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x11, s64Hi x52, s64Hi x9]) (.p (.p (.a 3) (.p (.a 0) (.a 1))) (.m (.m (.a 2) (.a 0)) (.a
    1))) (.p (.a 2) (.a 3)) rfl)
  have h_v49 := lo_add v49 x74 rfl rfl h_v9 rfl
  have h_v50 := sltu_hi v50 x74 x52 x9 rfl h_v49 h_v9 (bv64_add_sub_right x9 x52)
  have h_v51 := hi_add_to v51 (s64Hi x74) rfl h_v11 h_v50 (bv_expr_eq (bvEnv [s64Hi x52, s64Hi x74,
    s64Hi x9]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v88 := hi_add v88 rfl rfl h_v51; have h_v89 := lo_add v89 x85 rfl rfl h_v49 rfl
  have h_v90 := sltu_hi v90 x85 x74 x30 rfl h_v89 h_v49 (bv64_add_sub_right x30 x74)
  have h_v91 := hi_add_to v91 ((((s64Hi x45 + s64Hi x85) - s64Hi x30) - s64Hi x74)) rfl h_v90 rfl
    (bv_expr_eq (bvEnv [s64Hi x30, s64Hi x45, s64Hi x74, s64Hi x85]) (.p (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v120 := hi_add_to v120 ((s64Hi x45 + s64Hi x85)) rfl h_v91 h_v88 (bv_expr_eq (bvEnv [s64Hi
    x30, s64Hi x45, s64Hi x74, s64Hi x85]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) (.p (.a 0)
    (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v150 := lo_add v150 x102 rfl rfl h_v89 rfl
  have h_v157 := sltu_hi v157 x102 x85 x45 rfl h_v150 h_v89 (bv64_add_sub_right x45 x85)
  have h_v158 := hi_add_to v158 (s64Hi x102) rfl h_v157 h_v120 (bv_expr_eq (bvEnv [s64Hi x102, s64Hi
    x45, s64Hi x85]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.p (.a 1) (.a 2))) (.a 0) rfl)
  have h_v161 : v161 = s64Lo x106 := (congrArg2 (· * ·) h_v72 edL29_4_eq).trans (u64_mul_lo_s
    (montP0 z).2 (edL29 (f9 4)))
  have h_v162 : v162 = s64Hi x106 := (congrArg2 rvMulhu h_v72 edL29_4_eq).trans (u64_mul_hi_s
    (montP0 z).2 (edL29 (f9 4)))
  have h_v164 := lo_add v164 x107 rfl h_v150 h_v161 rfl
  have h_v165 := sltu_hi v165 x107 x106 x102 rfl h_v164 h_v161 (bv64_add_sub_right x102 x106)
  have h_v166 := hi_add_to v166 ((s64Hi x107 - s64Hi x102)) rfl h_v162 h_v165 (bv_expr_eq (bvEnv
    [s64Hi x102, s64Hi x106, s64Hi x107]) (.p (.a 1) (.m (.m (.a 2) (.a 1)) (.a 0))) (.m (.a 2) (.a
    0)) rfl)
  have h_v194 := hi_add_to v194 (s64Hi x107) rfl h_v166 h_v158 (bv_expr_eq (bvEnv [s64Hi x102, s64Hi
    x107]) (.p (.m (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v247 : v247 = s64Hi x126 := (congrArg2 rvMulhu h_v240 edL29_3_eq).trans (u64_mul_hi_s
    (montP1 z).2 (edL29 (f9 3)))
  have h_v248 := hi_add v248 rfl h_v194 h_v247
  have h_v282 : v282 = s64Lo x126 := (congrArg2 (· * ·) h_v240 edL29_3_eq).trans (u64_mul_lo_s
    (montP1 z).2 (edL29 (f9 3)))
  have h_v283 := lo_add v283 x137 rfl h_v282 h_v164 rfl
  have h_v284 := sltu_hi v284 x137 x107 x126 rfl h_v283 h_v164 (bv64_add_sub_right x126 x107)
  have h_v285 := hi_add_to v285 (s64Hi x137) rfl h_v248 h_v284 (bv_expr_eq (bvEnv [s64Hi x107, s64Hi
    x126, s64Hi x137]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  change (v283, v285) = _
  refine Prod.ext ?_ ?_
  · have heq : x137 = ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))) := by
      rw [hZ.z4]; exact bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20),
        mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9 3)]) (.p (.a 6) (.p (.p (.a 4) (.p (.a 3)
        (.p (.a 2) (.p (.a 0) (.a 1))))) (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
        3)) (.a 4)) (.a 5)) (.a 6)) rfl
    exact h_v283.trans (congrArg s64Lo heq)
  · have heq : x137 = ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))) := by
      rw [hZ.z4]; exact bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20),
        mL64 (montP0 z).2 (f9 4), mL64 (montP1 z).2 (f9 3)]) (.p (.a 6) (.p (.p (.a 4) (.p (.a 3)
        (.p (.a 2) (.p (.a 0) (.a 1))))) (.a 5))) (.p (.p (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
        3)) (.a 4)) (.a 5)) (.a 6)) rfl
    exact h_v285.trans (congrArg s64Hi heq)
private noncomputable def stf0_A3_1 (p01 : Seg0P01) (lo hi : Fin 65 → BitVec 32) : BitVec 32 ×
  BitVec 32 :=
  let v72 := p01.n0; let v240 := p01.n1
  let v6 := lo (f65 3) + lo (f65 7); let v7 := if (v6).ult (lo (f65 7)) then 1#32 else 0#32
  let v8 := v7 + (hi (f65 11) + (hi (f65 7) + hi (f65 3))); let v46 := lo (f65 11) + v6
  let v47 := if (v46).ult (v6) then 1#32 else 0#32; let v48 := v8 + v47
  let v87 := hi (f65 15) + v48; let v111 := lo (f65 15) + v46
  let v118 := if (v111).ult (v46) then 1#32 else 0#32; let v119 := v118 + v87
  let v136 := v72 * 0x1df3bd45#32; let v137 := v111 + v136
  let v138 := if (v137).ult (v136) then 1#32 else 0#32; let v139 := rvMulhu (v72) (0x1df3bd45#32)
  let v140 := v139 + v138; let v178 := v140 + v119; let v245 := rvMulhu (v240) (0x1de73596#32)
  let v246 := v178 + v245; let v278 := v240 * 0x1de73596#32; let v279 := v278 + v137
  let v280 := if (v279).ult (v137) then 1#32 else 0#32; let v281 := v246 + v280
  (v279, v281)

private theorem stf0_A3_1_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P
  z) :
    stf0_A3_1 (seg0P01Canon z) (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))), s64Hi ((z (f17 3)
        + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2)))) := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x12 := P (f65 11); let x13 := P (f65 7); let x14 := P (f65 3); let x48 := P (f65 15)
  let x51 := (x14 + x13); let x73 := (x12 + x51); let x90 := (x48 + x73)
  let x97 := mL64 (montP0 z).2 (f9 3); let x98 := (x90 + x97); let x125 := mL64 (montP1 z).2 (f9 2)
  let x136 := (x125 + x98)
  let v72 := (seg0P01Canon z).n0; let v240 := (seg0P01Canon z).n1
  let v6 := lo (f65 3) + lo (f65 7); let v7 := if (v6).ult (lo (f65 7)) then 1#32 else 0#32
  let v8 := v7 + (hi (f65 11) + (hi (f65 7) + hi (f65 3))); let v46 := lo (f65 11) + v6
  let v47 := if (v46).ult (v6) then 1#32 else 0#32; let v48 := v8 + v47
  let v87 := hi (f65 15) + v48; let v111 := lo (f65 15) + v46
  let v118 := if (v111).ult (v46) then 1#32 else 0#32; let v119 := v118 + v87
  let v136 := v72 * 0x1df3bd45#32; let v137 := v111 + v136
  let v138 := if (v137).ult (v136) then 1#32 else 0#32; let v139 := rvMulhu (v72) (0x1df3bd45#32)
  let v140 := v139 + v138; let v178 := v140 + v119; let v245 := rvMulhu (v240) (0x1de73596#32)
  let v246 := v178 + v245; let v278 := v240 * 0x1de73596#32; let v279 := v278 + v137
  let v280 := if (v279).ult (v137) then 1#32 else 0#32; let v281 := v246 + v280
  have h_v72 : v72 = (montP0 z).2 := rfl; have h_v240 : v240 = (montP1 z).2 := rfl
  have h_v6 := lo_add v6 x51 rfl rfl rfl rfl
  have h_v7 := sltu_hi v7 x51 x13 x14 rfl h_v6 rfl (bv64_add_sub_right x14 x13)
  have h_v8 := hi_add_to v8 ((s64Hi x12 + s64Hi x51)) rfl h_v7 rfl (bv_expr_eq (bvEnv [s64Hi x12,
    s64Hi x13, s64Hi x14, s64Hi x51]) (.p (.m (.m (.a 3) (.a 1)) (.a 2)) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.a 3)) rfl)
  have h_v46 := lo_add v46 x73 rfl rfl h_v6 rfl
  have h_v47 := sltu_hi v47 x73 x51 x12 rfl h_v46 h_v6 (bv64_add_sub_right x12 x51)
  have h_v48 := hi_add_to v48 (s64Hi x73) rfl h_v8 h_v47 (bv_expr_eq (bvEnv [s64Hi x12, s64Hi x51,
    s64Hi x73]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v87 := hi_add v87 rfl rfl h_v48; have h_v111 := lo_add v111 x90 rfl rfl h_v46 rfl
  have h_v118 := sltu_hi v118 x90 x73 x48 rfl h_v111 h_v46 (bv64_add_sub_right x48 x73)
  have h_v119 := hi_add_to v119 (s64Hi x90) rfl h_v118 h_v87 (bv_expr_eq (bvEnv [s64Hi x48, s64Hi
    x73, s64Hi x90]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v136 : v136 = s64Lo x97 := (congrArg2 (· * ·) h_v72 edL29_3_eq).trans (u64_mul_lo_s (montP0
    z).2 (edL29 (f9 3)))
  have h_v137 := lo_add v137 x98 rfl h_v111 h_v136 rfl
  have h_v138 := sltu_hi v138 x98 x97 x90 rfl h_v137 h_v136 (bv64_add_sub_right x90 x97)
  have h_v139 : v139 = s64Hi x97 := (congrArg2 rvMulhu h_v72 edL29_3_eq).trans (u64_mul_hi_s (montP0
    z).2 (edL29 (f9 3)))
  have h_v140 := hi_add_to v140 ((s64Hi x98 - s64Hi x90)) rfl h_v139 h_v138 (bv_expr_eq (bvEnv
    [s64Hi x90, s64Hi x97, s64Hi x98]) (.p (.a 1) (.m (.m (.a 2) (.a 1)) (.a 0))) (.m (.a 2) (.a 0))
    rfl)
  have h_v178 := hi_add_to v178 (s64Hi x98) rfl h_v140 h_v119 (bv_expr_eq (bvEnv [s64Hi x90, s64Hi
    x98]) (.p (.m (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v245 : v245 = s64Hi x125 := (congrArg2 rvMulhu h_v240 edL29_2_eq).trans (u64_mul_hi_s
    (montP1 z).2 (edL29 (f9 2)))
  have h_v246 := hi_add_to v246 ((s64Hi x125 + s64Hi x98)) rfl h_v178 h_v245 (bv_expr_eq (bvEnv
    [s64Hi x125, s64Hi x98]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v278 : v278 = s64Lo x125 := (congrArg2 (· * ·) h_v240 edL29_2_eq).trans (u64_mul_lo_s
    (montP1 z).2 (edL29 (f9 2)))
  have h_v279 := lo_add v279 x136 rfl h_v278 h_v137 rfl
  have h_v280 := sltu_hi v280 x136 x98 x125 rfl h_v279 h_v137 (bv64_add_sub_right x125 x98)
  have h_v281 := hi_add_to v281 (s64Hi x136) rfl h_v246 h_v280 (bv_expr_eq (bvEnv [s64Hi x125, s64Hi
    x136, s64Hi x98]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  change (v279, v281) = _
  refine Prod.ext ?_ ?_
  · have heq : x136 = ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))) := by
      rw [hZ.z3]; exact bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), mL64
        (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9 2)]) (.p (.a 5) (.p (.p (.a 3) (.p (.a 2) (.p (.a
        0) (.a 1)))) (.a 4))) (.p (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl
    exact h_v279.trans (congrArg s64Lo heq)
  · have heq : x136 = ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))) := by
      rw [hZ.z3]; exact bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), mL64
        (montP0 z).2 (f9 3), mL64 (montP1 z).2 (f9 2)]) (.p (.a 5) (.p (.p (.a 3) (.p (.a 2) (.p (.a
        0) (.a 1)))) (.a 4))) (.p (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl
    exact h_v281.trans (congrArg s64Hi heq)
private noncomputable def stf0_s2 (p01 : Seg0P01) (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec
  32 :=
  let v301 := p01.c1h; let v300 := p01.c1l; let v72 := p01.n0; let v240 := p01.n1
  let v3 := lo (f65 2) + lo (f65 6); let v4 := if (v3).ult (lo (f65 6)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v43 := lo (f65 10) + v3
  let v44 := if (v43).ult (v3) then 1#32 else 0#32; let v45 := v44 + v5
  let v108 := rvMulhu (v72) (0x1de73596#32); let v109 := v108 + v45; let v131 := v72 * 0x1de73596#32
  let v132 := v43 + v131; let v133 := if (v132).ult (v131) then 1#32 else 0#32
  let v134 := v133 + v109; let v243 := rvMulhu (v240) (0x009318d2#32); let v244 := v134 + v243
  let v274 := v240 * 0x009318d2#32; let v275 := v274 + v132
  let v276 := if (v275).ult (v132) then 1#32 else 0#32; let v277 := v244 + v276
  let v302 := v301 + v277; let v303 := v300 + v275
  let v304 := if (v303).ult (v275) then 1#32 else 0#32; let v305 := v302 + v304
  (v303, v305)

private theorem stf0_s2_eq (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64) (hZ : ZKaratsubaOk P z)
  :
    stf0_s2 (seg0P01Canon z) (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1))),
        s64Hi (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1)))) :=
        by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x6 := P (f65 6); let x7 := P (f65 2); let x8 := P (f65 10); let x50 := (x7 + x6)
  let x72 := (x8 + x50); let x89 := mL64 (montP0 z).2 (f9 2); let x96 := (x72 + x89)
  let x124 := mL64 (montP1 z).2 (f9 1); let x135 := (x124 + x96); let x141 := (montP1 z).1
  let x142 := (x141 + x135)
  let v301 := (seg0P01Canon z).c1h; let v300 := (seg0P01Canon z).c1l; let v72 := (seg0P01Canon z).n0
  let v240 := (seg0P01Canon z).n1
  let v3 := lo (f65 2) + lo (f65 6); let v4 := if (v3).ult (lo (f65 6)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v43 := lo (f65 10) + v3
  let v44 := if (v43).ult (v3) then 1#32 else 0#32; let v45 := v44 + v5
  let v108 := rvMulhu (v72) (0x1de73596#32); let v109 := v108 + v45; let v131 := v72 * 0x1de73596#32
  let v132 := v43 + v131; let v133 := if (v132).ult (v131) then 1#32 else 0#32
  let v134 := v133 + v109; let v243 := rvMulhu (v240) (0x009318d2#32); let v244 := v134 + v243
  let v274 := v240 * 0x009318d2#32; let v275 := v274 + v132
  let v276 := if (v275).ult (v132) then 1#32 else 0#32; let v277 := v244 + v276
  let v302 := v301 + v277; let v303 := v300 + v275
  let v304 := if (v303).ult (v275) then 1#32 else 0#32; let v305 := v302 + v304
  have h_v301 : v301 = s64Hi (montP1 z).1 := rfl; have h_v300 : v300 = s64Lo (montP1 z).1 := rfl
  have h_v72 : v72 = (montP0 z).2 := rfl; have h_v240 : v240 = (montP1 z).2 := rfl
  have h_v3 := lo_add v3 x50 rfl rfl rfl rfl
  have h_v4 := sltu_hi v4 x50 x6 x7 rfl h_v3 rfl (bv64_add_sub_right x7 x6)
  have h_v5 := hi_add_to v5 ((s64Hi x50 + s64Hi x8)) rfl rfl h_v4 (bv_expr_eq (bvEnv [s64Hi x50,
    s64Hi x6, s64Hi x7, s64Hi x8]) (.p (.p (.p (.a 1) (.a 2)) (.a 3)) (.m (.m (.a 0) (.a 1)) (.a
    2))) (.p (.a 0) (.a 3)) rfl)
  have h_v43 := lo_add v43 x72 rfl rfl h_v3 rfl
  have h_v44 := sltu_hi v44 x72 x50 x8 rfl h_v43 h_v3 (bv64_add_sub_right x8 x50)
  have h_v45 := hi_add_to v45 (s64Hi x72) rfl h_v44 h_v5 (bv_expr_eq (bvEnv [s64Hi x50, s64Hi x72,
    s64Hi x8]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v108 : v108 = s64Hi x89 := (congrArg2 rvMulhu h_v72 edL29_2_eq).trans (u64_mul_hi_s (montP0
    z).2 (edL29 (f9 2)))
  have h_v109 := hi_add_to v109 ((s64Hi x72 + s64Hi x89)) rfl h_v108 h_v45 (bv_expr_eq (bvEnv [s64Hi
    x72, s64Hi x89]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v131 : v131 = s64Lo x89 := (congrArg2 (· * ·) h_v72 edL29_2_eq).trans (u64_mul_lo_s (montP0
    z).2 (edL29 (f9 2)))
  have h_v132 := lo_add v132 x96 rfl h_v43 h_v131 rfl
  have h_v133 := sltu_hi v133 x96 x89 x72 rfl h_v132 h_v131 (bv64_add_sub_right x72 x89)
  have h_v134 := hi_add_to v134 (s64Hi x96) rfl h_v133 h_v109 (bv_expr_eq (bvEnv [s64Hi x72, s64Hi
    x89, s64Hi x96]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v243 : v243 = s64Hi x124 := (congrArg2 rvMulhu h_v240 edL29_1_eq).trans (u64_mul_hi_s
    (montP1 z).2 (edL29 (f9 1)))
  have h_v244 := hi_add_to v244 ((s64Hi x124 + s64Hi x96)) rfl h_v134 h_v243 (bv_expr_eq (bvEnv
    [s64Hi x124, s64Hi x96]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v274 : v274 = s64Lo x124 := (congrArg2 (· * ·) h_v240 edL29_1_eq).trans (u64_mul_lo_s
    (montP1 z).2 (edL29 (f9 1)))
  have h_v275 := lo_add v275 x135 rfl h_v274 h_v132 rfl
  have h_v276 := sltu_hi v276 x135 x96 x124 rfl h_v275 h_v132 (bv64_add_sub_right x124 x96)
  have h_v277 := hi_add_to v277 (s64Hi x135) rfl h_v244 h_v276 (bv_expr_eq (bvEnv [s64Hi x124, s64Hi
    x135, s64Hi x96]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 2)) (.a 0))) (.a 1) rfl)
  have h_v302 := hi_add_to v302 ((s64Hi x135 + s64Hi x141)) rfl h_v301 h_v277 (bv_expr_eq (bvEnv
    [s64Hi x135, s64Hi x141]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v303 := lo_add v303 x142 rfl h_v300 h_v275 rfl
  have h_v304 := sltu_hi v304 x142 x135 x141 rfl h_v303 h_v275 (bv64_add_sub_right x141 x135)
  have h_v305 := hi_add_to v305 (s64Hi x142) rfl h_v302 h_v304 (bv_expr_eq (bvEnv [s64Hi x135, s64Hi
    x141, s64Hi x142]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  change (v303, v305) = _
  refine Prod.ext ?_ ?_
  · have heq : x142 = (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9
      1))) := by
      rw [hZ.z2]; exact bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), (montP1 z).1, mL64
        (montP0 z).2 (f9 2), mL64 (montP1 z).2 (f9 1)]) (.p (.a 3) (.p (.a 5) (.p (.p (.a 2) (.p (.a
        0) (.a 1))) (.a 4)))) (.p (.p (.p (.a 3) (.p (.p (.a 0) (.a 1)) (.a 2))) (.a 4)) (.a 5)) rfl
    exact h_v303.trans (congrArg s64Lo heq)
  · have heq : x142 = (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9
      1))) := by
      rw [hZ.z2]; exact bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), (montP1 z).1, mL64
        (montP0 z).2 (f9 2), mL64 (montP1 z).2 (f9 1)]) (.p (.a 3) (.p (.a 5) (.p (.p (.a 2) (.p (.a
        0) (.a 1))) (.a 4)))) (.p (.p (.p (.a 3) (.p (.p (.a 0) (.a 1)) (.a 2))) (.a 4)) (.a 5)) rfl
    exact h_v305.trans (congrArg s64Hi heq)

/-! ## 4. Cut-704 Midpoint + Cut-873 Tail & Stage-2A Machine-Code Theorem (`554` `Boot0Steps`) -/

structure Sig873Regs where
  r_a0 : BitVec 32
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a4 : BitVec 32
  r_ra : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t5 : BitVec 32

structure Sig873SpA where
  w_50 : BitVec 32
  w_51 : BitVec 32
  w_60 : BitVec 32
  w_66 : BitVec 32
  w_67 : BitVec 32
  w_68 : BitVec 32
  w_71 : BitVec 32
  w_73 : BitVec 32
  w_74 : BitVec 32
  w_75 : BitVec 32
  w_76 : BitVec 32

structure Sig873SpB where
  w_79 : BitVec 32
  w_80 : BitVec 32
  w_82 : BitVec 32
  w_83 : BitVec 32
  w_84 : BitVec 32
  w_85 : BitVec 32
  w_86 : BitVec 32
  w_87 : BitVec 32
  w_88 : BitVec 32
  w_89 : BitVec 32

structure SigSaved4 where
  w_0 : BitVec 32
  w_1 : BitVec 32
  w_77 : BitVec 32
  w_78 : BitVec 32

structure Sig873Out where
  regs : Sig873Regs
  spA : Sig873SpA
  spB : Sig873SpB

private structure MidCutRegs where
  r_a0 : BitVec 32
  r_a2 : BitVec 32
  r_a3 : BitVec 32
  r_a4 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32
  r_s8 : BitVec 32
  r_t0 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t6 : BitVec 32

private structure MidCutSp where
  w_5 : BitVec 32
  w_28 : BitVec 32
  w_29 : BitVec 32
  w_31 : BitVec 32
  w_32 : BitVec 32
  w_33 : BitVec 32
  w_34 : BitVec 32
  w_38 : BitVec 32
  w_40 : BitVec 32
  w_41 : BitVec 32
  w_43 : BitVec 32
  w_44 : BitVec 32
  w_45 : BitVec 32
  w_49 : BitVec 32
  w_50 : BitVec 32
  w_51 : BitVec 32
  w_55 : BitVec 32
  w_56 : BitVec 32
  w_57 : BitVec 32
  w_58 : BitVec 32
  w_60 : BitVec 32
  w_61 : BitVec 32
  w_62 : BitVec 32
  w_63 : BitVec 32
  w_64 : BitVec 32
  w_65 : BitVec 32
  w_66 : BitVec 32
  w_67 : BitVec 32
  w_68 : BitVec 32
  w_69 : BitVec 32
  w_70 : BitVec 32
  w_71 : BitVec 32
  w_72 : BitVec 32
  w_73 : BitVec 32
  w_74 : BitVec 32
  w_75 : BitVec 32
  w_76 : BitVec 32
  w_79 : BitVec 32
  w_80 : BitVec 32
  w_81 : BitVec 32
  w_82 : BitVec 32
  w_83 : BitVec 32
  w_84 : BitVec 32
  w_85 : BitVec 32
  w_86 : BitVec 32
  w_87 : BitVec 32
  w_88 : BitVec 32
  w_89 : BitVec 32

private structure MidCutCkpt where
  pc : BitVec 32
  sp : BitVec 32
  s7 : BitVec 32
  regs : MidCutRegs
  spW : MidCutSp
  saved : SigSaved4
  r0b : BitVec 32
  r0s : Nat
  r0ok : Bool
  rest : CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2

private structure TailSws where
  w_68 : BitVec 32
  w_60 : BitVec 32
  w_80 : BitVec 32
  w_67 : BitVec 32
  w_66 : BitVec 32
  w_74 : BitVec 32
  w_73 : BitVec 32
  w_76 : BitVec 32
  w_75 : BitVec 32

private noncomputable def midCutSummary (cs : CryptoSymStateV2) : MidCutCkpt :=
  let getW (i : Nat) : BitVec 32 :=
    match cs.mem.r0 with
    | .wordTree _ 4 99 t => t.get 4 i
    | _ => 0#32
  let regs : MidCutRegs :=
    { r_a0 := (cs.regs.get .a0).eval, r_a2 := (cs.regs.get .a2).eval,
      r_a3 := (cs.regs.get .a3).eval, r_a4 := (cs.regs.get .a4).eval,
      r_a5 := (cs.regs.get .a5).eval, r_a6 := (cs.regs.get .a6).eval,
      r_a7 := (cs.regs.get .a7).eval, r_s3 := (cs.regs.get .s3).eval,
      r_s4 := (cs.regs.get .s4).eval, r_s5 := (cs.regs.get .s5).eval,
      r_s8 := (cs.regs.get .s8).eval, r_t0 := (cs.regs.get .t0).eval,
      r_t2 := (cs.regs.get .t2).eval, r_t3 := (cs.regs.get .t3).eval,
      r_t4 := (cs.regs.get .t4).eval, r_t6 := (cs.regs.get .t6).eval }
  let spW : MidCutSp :=
    { w_5 := getW 5, w_28 := getW 28, w_29 := getW 29, w_31 := getW 31, w_32 := getW 32,
      w_33 := getW 33, w_34 := getW 34, w_38 := getW 38, w_40 := getW 40, w_41 := getW 41,
      w_43 := getW 43, w_44 := getW 44, w_45 := getW 45, w_49 := getW 49, w_50 := getW 50,
      w_51 := getW 51, w_55 := getW 55, w_56 := getW 56, w_57 := getW 57, w_58 := getW 58,
      w_60 := getW 60, w_61 := getW 61, w_62 := getW 62, w_63 := getW 63, w_64 := getW 64,
      w_65 := getW 65, w_66 := getW 66, w_67 := getW 67, w_68 := getW 68, w_69 := getW 69,
      w_70 := getW 70, w_71 := getW 71, w_72 := getW 72, w_73 := getW 73, w_74 := getW 74,
      w_75 := getW 75, w_76 := getW 76, w_79 := getW 79, w_80 := getW 80, w_81 := getW 81,
      w_82 := getW 82, w_83 := getW 83, w_84 := getW 84, w_85 := getW 85, w_86 := getW 86,
      w_87 := getW 87, w_88 := getW 88, w_89 := getW 89 }
  ⟨cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .s7).eval, regs, spW,
   ⟨getW 0, getW 1, getW 77, getW 78⟩, cs.mem.r0.base, cs.mem.r0.size,
   match cs.mem.r0 with | .wordTree _ 4 99 _ => true | _ => false,
   (cs.mem.r1, cs.mem.r2, cs.mem.r3, cs.mem.r4, cs.mem.r5)⟩

private noncomputable def midCutExpR1 (lo hi : Fin 65 → BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v6 := lo (f65 3) + lo (f65 7); let v9 := lo (f65 4) + lo (f65 8)
  let v15 := lo (f65 14) + lo (f65 18); let v16 := if (v15).ult (lo (f65 18)) then 1#32 else 0#32
  let v17 := v16 + (hi (f65 22) + (hi (f65 18) + hi (f65 14))); let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v27 := lo (f65 22) + v15
  let v28 := if (v27).ult (v15) then 1#32 else 0#32
  let v29 := if (v27).ult (v19) then 1#32 else 0#32; let v30 := v27 - v19
  let v46 := lo (f65 11) + v6; let v49 := lo (f65 12) + v9; let v55 := v28 + v17
  let v60 := v29 + v21; let v71 := lo (f65 0) * 0x12547e1b#32; let v89 := lo (f65 16) + v49
  let v94 := v55 - v60; let v111 := lo (f65 15) + v46; let v135 := lo (f65 24) - v111
  let v150 := lo (f65 20) + v89; let v154 := lo (f65 40) + v30; let v163 := lo (f65 61) - v150
  let v168 := if (v154).ult (v30) then 1#32 else 0#32; let v180 := v71 <<< 20
  let v181 := v180 + v135; let v186 := hi (f65 40) + v94; let v187 := v168 + v186
  let v191 := lo (f65 44) + v181; let v192 := if (v191).ult (v181) then 1#32 else 0#32
  (v187, v163, v191, v192)

private noncomputable def midCutExpR2 (lo hi : Fin 65 → BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v3 := lo (f65 2) + lo (f65 6); let v4 := if (v3).ult (lo (f65 6)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v6 := lo (f65 3) + lo (f65 7)
  let v7 := if (v6).ult (lo (f65 7)) then 1#32 else 0#32
  let v8 := v7 + (hi (f65 11) + (hi (f65 7) + hi (f65 3))); let v9 := lo (f65 4) + lo (f65 8)
  let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := (hi (f65 12) + (hi (f65 8) + hi (f65 4))) + v10; let v18 := hi (f65 25) + hi (f65 29)
  let v19 := lo (f65 29) + lo (f65 25); let v20 := if (v19).ult (lo (f65 29)) then 1#32 else 0#32
  let v21 := v18 + v20; let v22 := lo (f65 19) + lo (f65 23)
  let v23 := if (v22).ult (lo (f65 23)) then 1#32 else 0#32
  let v24 := (hi (f65 19) + hi (f65 23)) + v23; let v31 := v19 + lo (f65 33)
  let v32 := if (v22).ult (v31) then 1#32 else 0#32
  let v34 := if (v31).ult (lo (f65 33)) then 1#32 else 0#32; let v43 := lo (f65 10) + v3
  let v44 := if (v43).ult (v3) then 1#32 else 0#32; let v45 := v44 + v5; let v46 := lo (f65 11) + v6
  let v47 := if (v46).ult (v6) then 1#32 else 0#32; let v48 := v8 + v47; let v49 := lo (f65 12) + v9
  let v50 := if (v49).ult (v9) then 1#32 else 0#32; let v51 := v11 + v50
  let v61 := v21 + hi (f65 33); let v62 := v24 - v32; let v71 := lo (f65 0) * 0x12547e1b#32
  let v72 := v71 &&& 0x1fffffff#32; let v82 := if (lo (f65 43)).ult (v43) then 1#32 else 0#32
  let v83 := hi (f65 43) - v82; let v87 := hi (f65 15) + v48; let v88 := hi (f65 16) + v51
  let v89 := lo (f65 16) + v49; let v90 := if (v89).ult (v49) then 1#32 else 0#32
  let v91 := v90 + hi (f65 20); let v95 := v34 + v61; let v110 := v83 - v45
  let v111 := lo (f65 15) + v46; let v112 := if (lo (f65 24)).ult (v111) then 1#32 else 0#32
  let v113 := hi (f65 24) - v112; let v118 := if (v111).ult (v46) then 1#32 else 0#32
  let v119 := v118 + v87; let v120 := v91 + v88; let v122 := v62 - v95
  let v130 := lo (f65 43) - v43; let v135 := lo (f65 24) - v111; let v144 := v110 + hi (f65 47)
  let v145 := lo (f65 47) + v130; let v146 := if (v145).ult (v130) then 1#32 else 0#32
  let v147 := hi (f65 51) + v146; let v148 := (v72).ushiftRight 12; let v149 := v113 + v148
  let v150 := lo (f65 20) + v89; let v157 := if (v150).ult (v89) then 1#32 else 0#32
  let v158 := v157 + v120; let v161 := v72 * 0x0000014d#32
  let v162 := rvMulhu (v72) (0x0000014d#32); let v164 := v150 + v161
  let v165 := if (v164).ult (v161) then 1#32 else 0#32; let v166 := v162 + v165
  let v173 := v147 + v144; let v174 := lo (f65 51) + v145
  let v175 := if (v174).ult (v145) then 1#32 else 0#32; let v177 := v122 + v175
  let v179 := v149 - v119; let v180 := v71 <<< 20; let v181 := v180 + v135
  let v182 := if (v181).ult (v135) then 1#32 else 0#32; let v183 := v182 + hi (f65 44)
  let v189 := v173 + v177; let v190 := v179 + v183
  (v158, v190, v189, v166)

private noncomputable def midCutExpR3 (lo hi : Fin 65 → BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v3 := lo (f65 2) + lo (f65 6); let v6 := lo (f65 3) + lo (f65 7)
  let v7 := if (v6).ult (lo (f65 7)) then 1#32 else 0#32
  let v8 := v7 + (hi (f65 11) + (hi (f65 7) + hi (f65 3))); let v12 := lo (f65 9) + lo (f65 13)
  let v13 := if (v12).ult (lo (f65 13)) then 1#32 else 0#32
  let v14 := ((hi (f65 13) + hi (f65 9)) + hi (f65 17)) + v13; let v43 := lo (f65 10) + v3
  let v46 := lo (f65 11) + v6; let v47 := if (v46).ult (v6) then 1#32 else 0#32; let v48 := v8 + v47
  let v52 := lo (f65 17) + v12; let v53 := if (v52).ult (v12) then 1#32 else 0#32
  let v54 := v14 + v53; let v56 := lo (f65 21) + v52
  let v57 := if (v56).ult (v52) then 1#32 else 0#32
  let v58 := if (v56).ult (lo (f65 25)) then 1#32 else 0#32; let v59 := v56 - lo (f65 25)
  let v71 := lo (f65 0) * 0x12547e1b#32; let v72 := v71 &&& 0x1fffffff#32
  let v87 := hi (f65 15) + v48; let v92 := v54 + hi (f65 21); let v93 := v57 - hi (f65 25)
  let v111 := lo (f65 15) + v46; let v114 := if (v59).ult (lo (f65 0)) then 1#32 else 0#32
  let v118 := if (v111).ult (v46) then 1#32 else 0#32; let v119 := v118 + v87; let v121 := v92 + v93
  let v126 := hi (f65 0) + v114; let v130 := lo (f65 43) - v43; let v136 := v72 * 0x1df3bd45#32
  let v137 := v111 + v136; let v138 := if (v137).ult (v136) then 1#32 else 0#32
  let v139 := rvMulhu (v72) (0x1df3bd45#32); let v140 := v139 + v138; let v145 := lo (f65 47) + v130
  let v159 := v121 - v58; let v160 := v126 - hi (f65 41); let v174 := lo (f65 51) + v145
  let v178 := v140 + v119
  (v174, v159, v178, v160)

private noncomputable def midCutExpR4 (lo hi : Fin 65 → BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let v9 := lo (f65 4) + lo (f65 8); let v12 := lo (f65 9) + lo (f65 13)
  let v15 := lo (f65 14) + lo (f65 18); let v19 := lo (f65 29) + lo (f65 25)
  let v27 := lo (f65 22) + v15; let v30 := v27 - v19; let v49 := lo (f65 12) + v9
  let v52 := lo (f65 17) + v12; let v56 := lo (f65 21) + v52; let v59 := v56 - lo (f65 25)
  let v84 := lo (f65 55) + lo (f65 63); let v85 := if (v84).ult (lo (f65 55)) then 1#32 else 0#32
  let v86 := (hi (f65 63) + hi (f65 55)) + v85; let v89 := lo (f65 16) + v49
  let v116 := if (lo (f65 62)).ult (v59) then 1#32 else 0#32; let v150 := lo (f65 20) + v89
  let v151 := if (lo (f65 61)).ult (v150) then 1#32 else 0#32; let v152 := hi (f65 61) - v151
  let v153 := hi (f65 62) - v116; let v154 := lo (f65 40) + v30
  let v155 := if (v84).ult (v154) then 1#32 else 0#32; let v156 := v86 - v155
  let v167 := v84 - v154; let v184 := v152 + hi (f65 45); let v185 := v153 + hi (f65 50)
  let v188 := v156 + hi (f65 59)
  (v184, v185, v188, v167)

private noncomputable def midCutExpW (lo hi : Fin 65 → BitVec 32) : MidCutSp :=
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v3 := lo (f65 2) + lo (f65 6)
  let v4 := if (v3).ult (lo (f65 6)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v6 := lo (f65 3) + lo (f65 7)
  let v9 := lo (f65 4) + lo (f65 8); let v12 := lo (f65 9) + lo (f65 13)
  let v19 := lo (f65 29) + lo (f65 25); let v22 := lo (f65 19) + lo (f65 23)
  let v31 := v19 + lo (f65 33); let v33 := v22 - v31; let v43 := lo (f65 10) + v3
  let v44 := if (v43).ult (v3) then 1#32 else 0#32; let v45 := v44 + v5; let v46 := lo (f65 11) + v6
  let v49 := lo (f65 12) + v9; let v52 := lo (f65 17) + v12; let v56 := lo (f65 21) + v52
  let v59 := v56 - lo (f65 25); let v68 := lo (f65 60) + lo (f65 64)
  let v71 := lo (f65 0) * 0x12547e1b#32; let v72 := v71 &&& 0x1fffffff#32
  let v73 := rvMulhu (v72) (0x1cf5d3ed#32); let v74 := v73 + hi (f65 0)
  let v75 := v72 * 0x1cf5d3ed#32; let v76 := v75 + lo (f65 0)
  let v77 := if (v76).ult (v75) then 1#32 else 0#32; let v78 := v77 + v74
  let v79 := rvMulhu (v72) (0x009318d2#32); let v80 := v79 + v2; let v89 := lo (f65 16) + v49
  let v103 := v72 * 0x009318d2#32; let v104 := v0 + v103
  let v105 := if (v104).ult (v103) then 1#32 else 0#32; let v106 := v105 + v80
  let v108 := rvMulhu (v72) (0x1de73596#32); let v109 := v108 + v45; let v111 := lo (f65 15) + v46
  let v115 := v59 - lo (f65 0); let v117 := lo (f65 62) - v59; let v127 := (v76).ushiftRight 29
  let v128 := v78 <<< 3; let v129 := v128 ||| v127; let v131 := v72 * 0x1de73596#32
  let v132 := v43 + v131; let v133 := if (v132).ult (v131) then 1#32 else 0#32
  let v134 := v133 + v109; let v136 := v72 * 0x1df3bd45#32; let v137 := v111 + v136
  let v150 := lo (f65 20) + v89; let v161 := v72 * 0x0000014d#32; let v164 := v150 + v161
  { w_5 := 0x1fffffff#32, w_28 := v104, w_29 := v106, w_31 := v68, w_32 := 0x009318d2#32,
    w_33 := v129, w_34 := v117, w_38 := v115, w_40 := 0x1df3bd45#32, w_41 := 0x1de73596#32,
    w_43 := v134, w_44 := v137, w_45 := v132, w_49 := v164, w_50 := (stf0_z6 lo hi).2,
    w_51 := (stf0_z6 lo hi).1, w_55 := hi (f65 54), w_56 := hi (f65 48), w_57 := hi (f65 49),
    w_58 := lo (f65 50), w_60 := lo (f65 45), w_61 := lo (f65 59), w_62 := lo (f65 54),
    w_63 := hi (f65 53), w_64 := lo (f65 48), w_65 := hi (f65 58), w_66 := lo (f65 49),
    w_67 := hi (f65 52), w_68 := lo (f65 41), w_69 := lo (f65 53), w_70 := lo (f65 52),
    w_71 := (stf0_z12 lo hi).2, w_72 := hi (f65 57), w_73 := hi (f65 56), w_74 := lo (f65 58),
    w_75 := lo (f65 57), w_76 := lo (f65 56), w_79 := 0x1cf5d3ed#32, w_80 := v33,
    w_81 := 0x12547e1b#32, w_82 := (stf0_z14 lo hi).1, w_83 := (stf0_z15 lo hi).1,
    w_84 := (stf0_z13 lo hi).1, w_85 := (stf0_z14 lo hi).2, w_86 := (stf0_z15 lo hi).2,
    w_87 := (stf0_z16 lo hi).2, w_88 := (stf0_z13 lo hi).2, w_89 := (stf0_z16 lo hi).1 }

private noncomputable def midCutExp (lo hi : Fin 65 → BitVec 32) : MidCutRegs × MidCutSp :=
  (
    { r_a0 := (midCutExpR1 lo hi).1, r_a2 := (midCutExpR1 lo hi).2.1,
      r_a3 := (midCutExpR1 lo hi).2.2.1, r_a4 := (midCutExpR1 lo hi).2.2.2,
      r_a5 := (midCutExpR2 lo hi).1, r_a6 := (midCutExpR2 lo hi).2.1,
      r_a7 := (midCutExpR2 lo hi).2.2.1, r_s3 := (midCutExpR2 lo hi).2.2.2,
      r_s4 := (midCutExpR3 lo hi).1, r_s5 := (midCutExpR3 lo hi).2.1,
      r_s8 := (midCutExpR3 lo hi).2.2.1, r_t0 := (midCutExpR3 lo hi).2.2.2,
      r_t2 := (midCutExpR4 lo hi).1, r_t3 := (midCutExpR4 lo hi).2.1,
      r_t4 := (midCutExpR4 lo hi).2.2.1, r_t6 := (midCutExpR4 lo hi).2.2.2 },
    midCutExpW lo hi)

private noncomputable def tail873Sws (rMid : MidCutRegs) (spMid : MidCutSp) : TailSws :=
  let t0 := rMid.r_a4 + spMid.w_56; let t3 := spMid.w_60 + rMid.r_a2
  let t7 := rMid.r_t3 - rMid.r_s5; let t8 := spMid.w_58 + spMid.w_34
  let t9 := if (t8).ult (spMid.w_34) then 1#32 else 0#32; let t10 := t9 + spMid.w_55
  let t11 := rMid.r_t4 - rMid.r_a0; let t15 := spMid.w_33 + spMid.w_28
  let t18 := spMid.w_31 - spMid.w_80; let t19 := spMid.w_80 + rMid.r_s4
  let t20 := if (t19).ult (rMid.r_s4) then 1#32 else 0#32; let t21 := t20 + rMid.r_a7
  let t22 := t0 + rMid.r_a6; let t23 := spMid.w_64 + rMid.r_a3
  let t24 := if (t23).ult (rMid.r_a3) then 1#32 else 0#32; let t25 := t24 + spMid.w_67
  let t27 := spMid.w_66 + t3; let t30 := t10 + t7; let t31 := spMid.w_62 + t8
  let t32 := if (t31).ult (t8) then 1#32 else 0#32; let t33 := t32 + spMid.w_65
  let t34 := spMid.w_61 + rMid.r_t6; let t35 := if (t34).ult (rMid.r_t6) then 1#32 else 0#32
  let t36 := t35 + t11; let t37 := t22 + t25; let t38 := spMid.w_70 + t23
  let t39 := if (t38).ult (t23) then 1#32 else 0#32; let t40 := t39 + spMid.w_73
  let t42 := spMid.w_69 + t27; let t45 := t30 + t33; let t46 := t15 * spMid.w_81
  let t58 := t40 + t37; let t60 := t42 + spMid.w_75; let t64 := spMid.w_74 + t31
  let t65 := if (t64).ult (t31) then 1#32 else 0#32; let t66 := t65 - spMid.w_86
  let t67 := t66 + t45; let t68 := spMid.w_76 + t38
  let t69 := if (t68).ult (t38) then 1#32 else 0#32; let t70 := t69 - spMid.w_88
  let t71 := t58 + t70; let t75 := if (t64).ult (spMid.w_83) then 1#32 else 0#32
  let t76 := t67 - t75; let t98 := if (t68).ult (spMid.w_84) then 1#32 else 0#32
  let t99 := t71 - t98; let t101 := t46 <<< 20; let t102 := t60 - spMid.w_82
  let t103 := t101 + t102
  { w_68 := t18, w_60 := t19, w_80 := t21, w_67 := t34, w_66 := t36, w_74 := t68, w_73 := t76,
    w_76 := t99, w_75 := t103 }

private noncomputable def tail873R1 (_rMid : MidCutRegs) (spMid : MidCutSp) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let t15 := spMid.w_33 + spMid.w_28; let t16 := if (t15).ult (spMid.w_28) then 1#32 else 0#32
  let t17 := spMid.w_29 + t16; let t46 := t15 * spMid.w_81; let t47 := t46 &&& spMid.w_5
  let t48 := rvMulhu (t47) (spMid.w_79); let t49 := t48 + t17; let t50 := rvMulhu (t47) (spMid.w_32)
  let t51 := spMid.w_43 + t50; let t77 := t47 * spMid.w_79; let t78 := t15 + t77
  let t79 := if (t78).ult (t77) then 1#32 else 0#32; let t80 := t49 + t79
  let t81 := t47 * spMid.w_32; let t83 := t81 + spMid.w_45
  let t84 := if (t83).ult (spMid.w_45) then 1#32 else 0#32; let t85 := t51 + t84
  let t86 := t47 * spMid.w_41; let t87 := t86 + spMid.w_44; let t90 := t47 * spMid.w_40
  let t91 := t90 + spMid.w_49; let t106 := (t78).ushiftRight 29; let t107 := t80 <<< 3
  let t108 := t106 ||| t107; let t109 := (t80).ushiftRight 29; let t110 := t109 + t85
  let t111 := t108 + t83; let t112 := if (t111).ult (t83) then 1#32 else 0#32
  let t113 := t110 + t112
  (t111, t87, t113, t91)

private noncomputable def tail873R2 (rMid : MidCutRegs) (spMid : MidCutSp) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let t12 := spMid.w_68 + spMid.w_38; let t15 := spMid.w_33 + spMid.w_28
  let t46 := t15 * spMid.w_81; let t47 := t46 &&& spMid.w_5; let t52 := rvMulhu (t47) (spMid.w_41)
  let t53 := rMid.r_s8 + t52; let t86 := t47 * spMid.w_41; let t87 := t86 + spMid.w_44
  let t88 := if (t87).ult (spMid.w_44) then 1#32 else 0#32; let t89 := t53 + t88
  let t94 := t47 * 0x0000014d#32; let t95 := t12 + t94
  (spMid.w_41, t89, spMid.w_81, t95)

private noncomputable def tail873R3 (rMid : MidCutRegs) (spMid : MidCutSp) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let t1 := rMid.r_s3 + rMid.r_a5; let t2 := rMid.r_t2 - rMid.r_a5; let t3 := spMid.w_60 + rMid.r_a2
  let t4 := if (t3).ult (rMid.r_a2) then 1#32 else 0#32; let t5 := t4 + spMid.w_57
  let t8 := spMid.w_58 + spMid.w_34; let t15 := spMid.w_33 + spMid.w_28; let t26 := t2 + t5
  let t27 := spMid.w_66 + t3; let t28 := if (t27).ult (t3) then 1#32 else 0#32
  let t29 := t28 + spMid.w_63; let t31 := spMid.w_62 + t8; let t41 := t26 + t29
  let t42 := spMid.w_69 + t27; let t43 := if (t42).ult (t27) then 1#32 else 0#32
  let t44 := t43 + spMid.w_72; let t46 := t15 * spMid.w_81; let t47 := t46 &&& spMid.w_5
  let t54 := rvMulhu (t47) (spMid.w_40); let t55 := t1 + t54; let t59 := t41 + t44
  let t60 := t42 + spMid.w_75; let t61 := (t47).ushiftRight 12
  let t62 := if (t60).ult (spMid.w_82) then 1#32 else 0#32; let t63 := t62 - t61
  let t64 := spMid.w_74 + t31; let t72 := if (t60).ult (t42) then 1#32 else 0#32
  let t73 := t72 - spMid.w_85; let t74 := t73 + t59; let t90 := t47 * spMid.w_40
  let t91 := t90 + spMid.w_49; let t92 := if (t91).ult (spMid.w_49) then 1#32 else 0#32
  let t93 := t55 + t92; let t100 := t74 - t63; let t101 := t46 <<< 20; let t102 := t60 - spMid.w_82
  let t103 := t101 + t102; let t104 := if (t103).ult (t102) then 1#32 else 0#32
  let t105 := t100 + t104
  (t93, t64, t105, spMid.w_40)

private noncomputable def tail873R4 (rMid : MidCutRegs) (spMid : MidCutSp) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let t6 := rMid.r_s5 - rMid.r_t0; let t12 := spMid.w_68 + spMid.w_38
  let t13 := if (t12).ult (spMid.w_38) then 1#32 else 0#32; let t14 := t6 + t13
  let t15 := spMid.w_33 + spMid.w_28; let t46 := t15 * spMid.w_81; let t47 := t46 &&& spMid.w_5
  let t56 := rvMulhu (t47) (0x0000014d#32); let t57 := t14 + t56; let t82 := 0#32 + spMid.w_32
  let t94 := t47 * 0x0000014d#32; let t95 := t12 + t94
  let t96 := if (t95).ult (t12) then 1#32 else 0#32; let t97 := t57 + t96
  (spMid.w_83, t97, t82, spMid.w_5)

private noncomputable def tail873Exp (rMid : MidCutRegs) (spMid : MidCutSp) :
    Sig873Regs × TailSws :=
  (
    { r_a0 := (tail873R1 rMid spMid).1, r_a2 := (tail873R1 rMid spMid).2.1,
      r_a3 := (tail873R1 rMid spMid).2.2.1, r_a4 := (tail873R1 rMid spMid).2.2.2,
      r_ra := (tail873R2 rMid spMid).1, r_s10 := (tail873R2 rMid spMid).2.1,
      r_s11 := (tail873R2 rMid spMid).2.2.1, r_s2 := (tail873R2 rMid spMid).2.2.2,
      r_s3 := (tail873R3 rMid spMid).1, r_s6 := (tail873R3 rMid spMid).2.1,
      r_s8 := (tail873R3 rMid spMid).2.2.1, r_s9 := (tail873R3 rMid spMid).2.2.2,
      r_t0 := (tail873R4 rMid spMid).1, r_t1 := (tail873R4 rMid spMid).2.1,
      r_t2 := (tail873R4 rMid spMid).2.2.1, r_t5 := (tail873R4 rMid spMid).2.2.2 },
    tail873Sws rMid spMid)

private noncomputable def sigP2AExpOut (lo hi : Fin 65 → BitVec 32) : Sig873Out :=
  Sig873Out.mk
    { r_a0 := (stf0_s2 (seg0_p01 lo hi) lo hi).1, r_a2 := (stf0_A3_1 (seg0_p01 lo hi) lo hi).1,
      r_a3 := (stf0_s2 (seg0_p01 lo hi) lo hi).2, r_a4 := (stf0_A4_1 (seg0_p01 lo hi) lo hi).1,
      r_ra := 0x1de73596#32, r_s10 := (stf0_A3_1 (seg0_p01 lo hi) lo hi).2, r_s11 := 0x12547e1b#32,
      r_s2 := (stf0_A5_1 (seg0_p01 lo hi) lo hi).1, r_s3 := (stf0_A4_1 (seg0_p01 lo hi) lo hi).2,
      r_s6 := (stf0_z10 lo hi).1, r_s8 := (stf0_A9_1 (seg0_p01 lo hi) lo hi).2,
      r_s9 := 0x1df3bd45#32, r_t0 := (stf0_z15 lo hi).1,
      r_t1 := (stf0_A5_1 (seg0_p01 lo hi) lo hi).2, r_t2 := 0x009318d2#32, r_t5 := 0x1fffffff#32 }
    { w_50 := (stf0_z6 lo hi).2, w_51 := (stf0_z6 lo hi).1, w_60 := (stf0_z7 lo hi).1,
      w_66 := (stf0_z11 lo hi).2, w_67 := (stf0_z11 lo hi).1, w_68 := (stf0_z12 lo hi).1,
      w_71 := (stf0_z12 lo hi).2, w_73 := (stf0_z10 lo hi).2,
      w_74 := (stf0_A8_0 (seg0_p01 lo hi) lo hi).1, w_75 := (stf0_A9_1 (seg0_p01 lo hi) lo hi).1,
      w_76 := (stf0_A8_0 (seg0_p01 lo hi) lo hi).2 }
    { w_79 := 0x1cf5d3ed#32, w_80 := (stf0_z7 lo hi).2, w_82 := (stf0_z14 lo hi).1,
      w_83 := (stf0_z15 lo hi).1, w_84 := (stf0_z13 lo hi).1, w_85 := (stf0_z14 lo hi).2,
      w_86 := (stf0_z15 lo hi).2, w_87 := (stf0_z16 lo hi).2, w_88 := (stf0_z13 lo hi).2,
      w_89 := (stf0_z16 lo hi).1 }

@[expose] def sigP2ACanon (z : Fin 17 → BitVec 64) : Sig873Out :=
  let regs : Sig873Regs :=
    { r_a0 := s64Lo (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9
        1))),
      r_a2 := s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))),
      r_a3 := s64Hi (((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9
        1))),
      r_a4 := s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))),
      r_ra := edL29 (f9 2),
      r_s10 := s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2))),
      r_s11 := SCALAR_LFACTOR, r_s2 := s64Lo ((z (f17 5) + mL64 (montP1 z).2 (f9 4))),
      r_s3 := s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3))),
      r_s6 := s64Lo ((z (f17 10) + z (f17 15))),
      r_s8 := s64Hi ((z (f17 9) + mL64 (montP1 z).2 (f9 8))), r_s9 := edL29 (f9 3),
      r_t0 := s64Lo (z (f17 15)), r_t1 := s64Hi ((z (f17 5) + mL64 (montP1 z).2 (f9 4))),
      r_t2 := edL29 (f9 1), r_t5 := SCALAR_M29 }
  let spA : Sig873SpA :=
    { w_50 := s64Hi (z (f17 6)), w_51 := s64Lo (z (f17 6)), w_60 := s64Lo (z (f17 7)),
      w_66 := s64Hi (z (f17 11)), w_67 := s64Lo (z (f17 11)), w_68 := s64Lo (z (f17 12)),
      w_71 := s64Hi (z (f17 12)), w_73 := s64Hi (z (f17 10)),
      w_74 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))),
      w_75 := s64Lo ((z (f17 9) + mL64 (montP1 z).2 (f9 8))),
      w_76 := s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8))) }
  let spB : Sig873SpB :=
    { w_79 := edL29 (f9 0), w_80 := s64Hi (z (f17 7)), w_82 := s64Lo (z (f17 14)),
      w_83 := s64Lo (z (f17 15)), w_84 := s64Lo (z (f17 13)), w_85 := s64Hi (z (f17 14)),
      w_86 := s64Hi (z (f17 15)), w_87 := s64Hi (z (f17 16)), w_88 := s64Hi (z (f17 13)),
      w_89 := s64Lo (z (f17 16)) }
  ⟨regs, spA, spB⟩

private noncomputable def sigOutOfTail (rMid : MidCutRegs) (spMid : MidCutSp) : Sig873Out :=
  Sig873Out.mk (tail873Exp rMid spMid).1
    { w_50 := spMid.w_50, w_51 := spMid.w_51, w_60 := (tail873Exp rMid spMid).2.w_60,
      w_66 := (tail873Exp rMid spMid).2.w_66, w_67 := (tail873Exp rMid spMid).2.w_67,
      w_68 := (tail873Exp rMid spMid).2.w_68, w_71 := spMid.w_71,
      w_73 := (tail873Exp rMid spMid).2.w_73, w_74 := (tail873Exp rMid spMid).2.w_74,
      w_75 := (tail873Exp rMid spMid).2.w_75, w_76 := (tail873Exp rMid spMid).2.w_76 }
    { w_79 := spMid.w_79, w_80 := (tail873Exp rMid spMid).2.w_80, w_82 := spMid.w_82,
      w_83 := spMid.w_83, w_84 := spMid.w_84, w_85 := spMid.w_85, w_86 := spMid.w_86,
      w_87 := spMid.w_87, w_88 := spMid.w_88, w_89 := spMid.w_89 }

private theorem tail_sw_60 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_60 = (stf0_z7 lo hi).1 := rfl
private theorem tail_sw_66 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_66 = (stf0_z11 lo hi).2 := rfl
private theorem tail_sw_67 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_67 = (stf0_z11 lo hi).1 := rfl
private theorem tail_sw_68 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_68 = (stf0_z12 lo hi).1 := rfl
private theorem tail_sw_73 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_73 = (stf0_z10 lo hi).2 := rfl
private theorem tail_sw_74 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_74 = (stf0_A8_0 (seg0_p01 lo hi) lo hi).1
      := rfl
private theorem tail_sw_75 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_75 = (stf0_A9_1 (seg0_p01 lo hi) lo hi).1
      := rfl
private theorem tail_sw_76 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_76 = (stf0_A8_0 (seg0_p01 lo hi) lo hi).2
      := rfl
private theorem tail_sw_80 (lo hi : Fin 65 → BitVec 32) :
    (tail873Sws (midCutExp lo hi).1 (midCutExp lo hi).2).w_80 = (stf0_z7 lo hi).2 := rfl
private theorem tail_rg_r_a0 (lo hi : Fin 65 → BitVec 32) :
    (tail873R1 (midCutExp lo hi).1 (midCutExp lo hi).2).1 = (stf0_s2 (seg0_p01 lo hi) lo hi).1 :=
      rfl
private theorem tail_rg_r_a2 (lo hi : Fin 65 → BitVec 32) :
    (tail873R1 (midCutExp lo hi).1 (midCutExp lo hi).2).2.1 = (stf0_A3_1 (seg0_p01 lo hi) lo hi).1
      := rfl
private theorem tail_rg_r_a3 (lo hi : Fin 65 → BitVec 32) :
    (tail873R1 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.1 = (stf0_s2 (seg0_p01 lo hi) lo hi).2
      := rfl
private theorem tail_rg_r_a4 (lo hi : Fin 65 → BitVec 32) :
    (tail873R1 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.2 = (stf0_A4_1 (seg0_p01 lo hi) lo hi).1
      := rfl
private theorem tail_rg_r_ra (lo hi : Fin 65 → BitVec 32) :
    (tail873R2 (midCutExp lo hi).1 (midCutExp lo hi).2).1 = 0x1de73596#32 := rfl
private theorem tail_rg_r_s10 (lo hi : Fin 65 → BitVec 32) :
    (tail873R2 (midCutExp lo hi).1 (midCutExp lo hi).2).2.1 = (stf0_A3_1 (seg0_p01 lo hi) lo hi).2
      := rfl
private theorem tail_rg_r_s11 (lo hi : Fin 65 → BitVec 32) :
    (tail873R2 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.1 = 0x12547e1b#32 := rfl
private theorem tail_rg_r_s2 (lo hi : Fin 65 → BitVec 32) :
    (tail873R2 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.2 = (stf0_A5_1 (seg0_p01 lo hi) lo hi).1
      := rfl
private theorem tail_rg_r_s3 (lo hi : Fin 65 → BitVec 32) :
    (tail873R3 (midCutExp lo hi).1 (midCutExp lo hi).2).1 = (stf0_A4_1 (seg0_p01 lo hi) lo hi).2 :=
      rfl
private theorem tail_rg_r_s6 (lo hi : Fin 65 → BitVec 32) :
    (tail873R3 (midCutExp lo hi).1 (midCutExp lo hi).2).2.1 = (stf0_z10 lo hi).1 := rfl
private theorem tail_rg_r_s8 (lo hi : Fin 65 → BitVec 32) :
    (tail873R3 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.1 = (stf0_A9_1 (seg0_p01 lo hi) lo hi).2
      := rfl
private theorem tail_rg_r_s9 (lo hi : Fin 65 → BitVec 32) :
    (tail873R3 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.2 = 0x1df3bd45#32 := rfl
private theorem tail_rg_r_t0 (lo hi : Fin 65 → BitVec 32) :
    (tail873R4 (midCutExp lo hi).1 (midCutExp lo hi).2).1 = (stf0_z15 lo hi).1 := rfl
private theorem tail_rg_r_t1 (lo hi : Fin 65 → BitVec 32) :
    (tail873R4 (midCutExp lo hi).1 (midCutExp lo hi).2).2.1 = (stf0_A5_1 (seg0_p01 lo hi) lo hi).2
      := rfl
private theorem tail_rg_r_t2 (lo hi : Fin 65 → BitVec 32) :
    (tail873R4 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.1 = 0x009318d2#32 := BitVec.zero_add _
private theorem tail_rg_r_t5 (lo hi : Fin 65 → BitVec 32) :
    (tail873R4 (midCutExp lo hi).1 (midCutExp lo hi).2).2.2.2 = 0x1fffffff#32 := rfl

private theorem tail_mid_eq_exp (lo hi : Fin 65 → BitVec 32) :
    let m := midCutExp lo hi
    sigOutOfTail m.1 m.2 = sigP2AExpOut lo hi := by
  intro m
  dsimp only [m, sigOutOfTail, tail873Exp, sigP2AExpOut]
  rw [tail_rg_r_a0 lo hi, tail_rg_r_a2 lo hi, tail_rg_r_a3 lo hi, tail_rg_r_a4 lo hi,
    tail_rg_r_ra lo hi, tail_rg_r_s10 lo hi, tail_rg_r_s11 lo hi, tail_rg_r_s2 lo hi,
    tail_rg_r_s3 lo hi, tail_rg_r_s6 lo hi, tail_rg_r_s8 lo hi, tail_rg_r_s9 lo hi,
    tail_rg_r_t0 lo hi, tail_rg_r_t1 lo hi, tail_rg_r_t2 lo hi, tail_rg_r_t5 lo hi,
    tail_sw_60 lo hi, tail_sw_66 lo hi, tail_sw_67 lo hi, tail_sw_68 lo hi, tail_sw_73 lo hi,
    tail_sw_74 lo hi, tail_sw_75 lo hi, tail_sw_76 lo hi, tail_sw_80 lo hi]
  rfl

private theorem sigP2AExpOut_eq_canon (P : Fin 65 → BitVec 64) (z : Fin 17 → BitVec 64)
    (hZ : ZKaratsubaOk P z) :
    sigP2AExpOut (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) = sigP2ACanon z := by
  have hP01 : seg0_p01 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) = seg0P01Canon z :=
    seg0_p01_eq P z hZ
  dsimp only [sigP2AExpOut, sigP2ACanon]
  rw [hP01, stf0_z16_eq P z hZ, stf0_z15_eq P z hZ, stf0_z14_eq P z hZ, stf0_z13_eq P z hZ,
      stf0_z12_eq P z hZ, stf0_z11_eq P z hZ, stf0_z10_eq P z hZ, stf0_z7_eq P z hZ, stf0_z6_eq P z
      hZ, stf0_A8_0_eq P z hZ, stf0_A9_1_eq P z hZ, stf0_A5_1_eq P z hZ, stf0_A4_1_eq P z hZ,
      stf0_A3_1_eq P z hZ, stf0_s2_eq P z hZ, edL29_0_eq, edL29_1_eq, edL29_2_eq, edL29_3_eq]; rfl

private theorem runStfP2A_4_rfl (mulSp : BitVec 32) (rf : RegFile 32)
    (w : Nat → BitVec 32) (s : Fin 9 → BitVec 32) (lo hi : Fin 65 → BitVec 32) :
    let hp := hiProds16Canon lo hi
    let m := midCutExp lo hi
    (runStfP2A_4 ⟨0x60012176#32, mkCryptoRegsV2 rf (sigRegsOvs405_gen mulSp lo hi hp),
      ⟨.wordTree mulSp 4 99 (sigTree405_gen w s lo hi hp), .empty, .empty, .empty, .empty,
        .empty⟩⟩).map
        midCutSummary =
      some ⟨0x600124cc#32, mulSp + 0#32, rf.get .s7, m.1, m.2,
        ⟨w 0, w 1, w 77, w 78⟩, mulSp, 396, true,
        (.empty, .empty, .empty, .empty, .empty)⟩ := rfl

private theorem sigTryFrom_seg0_partA (env : MmioEnv 32) (st405 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32)
    (s : Fin 9 → BitVec 32) (lo hi : Fin 65 → BitVec 32)
    (hMatch :
      let hp := hiProds16Canon lo hi
      (CryptoSymStateV2.mk 0x60012176#32
        (mkCryptoRegsV2 st405.mach.data.regs (sigRegsOvs405_gen mulSp lo hi hp))
        (CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree405_gen w s lo hi hp))
          .empty .empty .empty .empty .empty)).Matches frame st405) :
    let m := midCutExp lo hi
    ∃ (stMid : MmioState 32) (wMid : Nat → BitVec 32),
      Boot0Steps env 299 st405 stMid ∧ stMid.mmioLog = st405.mmioLog ∧
      stMid.mach.pc = pc64 0x600124cc#32 ∧ stMid.mach.data.regs.get .sp = mulSp ∧
      stMid.mach.data.regs.get .s7 = st405.mach.data.regs.get .s7 ∧
      (CryptoRegionV2.word mulSp 99 wMid).Valid ∧
      (stMid.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 wMid).asSep ⋆ frame) ∧
      { r_a0 := stMid.mach.data.regs.get .a0, r_a2 := stMid.mach.data.regs.get .a2,
        r_a3 := stMid.mach.data.regs.get .a3, r_a4 := stMid.mach.data.regs.get .a4,
        r_a5 := stMid.mach.data.regs.get .a5, r_a6 := stMid.mach.data.regs.get .a6,
        r_a7 := stMid.mach.data.regs.get .a7, r_s3 := stMid.mach.data.regs.get .s3,
        r_s4 := stMid.mach.data.regs.get .s4, r_s5 := stMid.mach.data.regs.get .s5,
        r_s8 := stMid.mach.data.regs.get .s8, r_t0 := stMid.mach.data.regs.get .t0,
        r_t2 := stMid.mach.data.regs.get .t2, r_t3 := stMid.mach.data.regs.get .t3,
        r_t4 := stMid.mach.data.regs.get .t4,
        r_t6 := stMid.mach.data.regs.get .t6 : MidCutRegs } = m.1 ∧
      { w_5 := wMid 5, w_28 := wMid 28, w_29 := wMid 29, w_31 := wMid 31, w_32 := wMid 32,
        w_33 := wMid 33, w_34 := wMid 34, w_38 := wMid 38, w_40 := wMid 40, w_41 := wMid 41,
        w_43 := wMid 43, w_44 := wMid 44, w_45 := wMid 45, w_49 := wMid 49, w_50 := wMid 50,
        w_51 := wMid 51, w_55 := wMid 55, w_56 := wMid 56, w_57 := wMid 57, w_58 := wMid 58,
        w_60 := wMid 60, w_61 := wMid 61, w_62 := wMid 62, w_63 := wMid 63, w_64 := wMid 64,
        w_65 := wMid 65, w_66 := wMid 66, w_67 := wMid 67, w_68 := wMid 68, w_69 := wMid 69,
        w_70 := wMid 70, w_71 := wMid 71, w_72 := wMid 72, w_73 := wMid 73, w_74 := wMid 74,
        w_75 := wMid 75, w_76 := wMid 76, w_79 := wMid 79, w_80 := wMid 80, w_81 := wMid 81,
        w_82 := wMid 82, w_83 := wMid 83, w_84 := wMid 84, w_85 := wMid 85, w_86 := wMid 86,
        w_87 := wMid 87, w_88 := wMid 88, w_89 := wMid 89 : MidCutSp } = m.2 ∧
      { w_0 := wMid 0, w_1 := wMid 1, w_77 := wMid 77, w_78 := wMid 78 : SigSaved4 } =
        { w_0 := w 0, w_1 := w 1, w_77 := w 77, w_78 := w 78 } := by
  intro m
  obtain ⟨cs4, st4, hB4, hL4, ⟨hPc4, hAg4, hMem4⟩, hCk4⟩ :=
    runStfP2A_4_sound env _ frame st405 midCutSummary _ hMatch
      (runStfP2A_4_rfl mulSp st405.mach.data.regs w s lo hi)
  have hR0Ok : (match cs4.mem.r0 with | .wordTree _ 4 99 _ => true | _ => false) = true :=
    congrArg MidCutCkpt.r0ok hCk4
  have hR0B : cs4.mem.r0.base = mulSp := congrArg MidCutCkpt.r0b hCk4
  cases hr0 : cs4.mem.r0 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ => rw [hr0] at hR0Ok; cases hR0Ok
  | wordTree bp dp np tMid =>
    rw [hr0] at hR0Ok hR0B
    cases dp with | zero => cases hR0Ok | succ d1 =>
    cases d1 with | zero => cases hR0Ok | succ d2 =>
    cases d2 with | zero => cases hR0Ok | succ d3 =>
    cases d3 with | zero => cases hR0Ok | succ d4 =>
    cases d4 with | succ _ => cases hR0Ok | zero =>
    have hnp : np = 99 := by
      have hS : cs4.mem.r0.size = 396 := congrArg MidCutCkpt.r0s hCk4
      rw [hr0] at hS; dsimp only [CryptoRegionV2.size] at hS; omega
    subst hnp; dsimp only [CryptoRegionV2.base] at hR0B; subst bp
    have hMemEq : cs4.mem = CryptoMemV2.mk (.wordTree mulSp 4 99 tMid)
        .empty .empty .empty .empty .empty := by
      have hR := congrArg MidCutCkpt.rest hCk4
      have h1 : cs4.mem.r1 = .empty := congrArg Prod.fst hR
      have h2 : cs4.mem.r2 = .empty := congrArg (fun x => x.2.1) hR
      have h3 : cs4.mem.r3 = .empty := congrArg (fun x => x.2.2.1) hR
      have h4 : cs4.mem.r4 = .empty := congrArg (fun x => x.2.2.2.1) hR
      have h5 : cs4.mem.r5 = .empty := congrArg (fun x => x.2.2.2.2) hR
      cases hm : cs4.mem; rw [hm] at hr0 h1 h2 h3 h4 h5
      dsimp only at hr0 h1 h2 h3 h4 h5; rw [hr0, h1, h2, h3, h4, h5]
    rw [hMemEq] at hMem4
    obtain ⟨hTV, hSepT⟩ := cryptoMemV2_mk1_unmatch hMem4
    let wMid : Nat → BitVec 32 := fun i => tMid.get 4 i
    have hWFlat : (CryptoRegionV2.wordTree mulSp 4 99 tMid).asSep =
        (CryptoRegionV2.word mulSp 99 wMid).asSep := by
      unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; rfl
    rw [hWFlat] at hSepT
    refine ⟨st4, wMid, hB4, hL4,
      hPc4.trans (congrArg pc64 (congrArg MidCutCkpt.pc hCk4)),
      ((hAg4 .sp).1.trans (congrArg MidCutCkpt.sp hCk4)).trans (BitVec.add_zero mulSp),
      (hAg4 .s7).1.trans (congrArg MidCutCkpt.s7 hCk4), ⟨hTV.1, hTV.2.1⟩, hSepT, ?_, ?_, ?_⟩
    · have hR : (midCutSummary cs4).regs = m.1 := congrArg MidCutCkpt.regs hCk4
      rw [← hR]; dsimp only [midCutSummary]
      rw [(hAg4 .a0).1, (hAg4 .a2).1, (hAg4 .a3).1, (hAg4 .a4).1, (hAg4 .a5).1, (hAg4 .a6).1,
        (hAg4 .a7).1, (hAg4 .s3).1, (hAg4 .s4).1, (hAg4 .s5).1, (hAg4 .s8).1, (hAg4 .t0).1,
        (hAg4 .t2).1, (hAg4 .t3).1, (hAg4 .t4).1, (hAg4 .t6).1]
    · have hW : (midCutSummary cs4).spW = m.2 := congrArg MidCutCkpt.spW hCk4
      rw [← hW]; dsimp only [midCutSummary]; rw [hr0]; rfl
    · have hS : (midCutSummary cs4).saved = { w_0 := w 0, w_1 := w 1, w_77 := w 77, w_78 := w 78 }
      :=
        congrArg MidCutCkpt.saved hCk4
      rw [← hS]; dsimp only [midCutSummary]; rw [hr0]; rfl

/-- **Stage-2A Machine-Code Theorem (`sigTryFrom_seg0_correct`, `554` `Boot0Steps`, `<= std3`):**
Executes `0x6001_207a..0x6001_26ce` (`86` `to405` + `299` `WordTree4` + `169` flat-stack steps) on
`bao1x-boot0.img`, proving all `16` live registers and `21` live stack words match `sigP2ACanon z`
and preserving `w 0, 1, 77, 78` and `.s7`! -/
theorem sigTryFrom_seg0_correct (env : MmioEnv 32) (st319 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp : BitVec 32) (w : Nat → BitVec 32)
    (hMatch :
      let s := unpackWords8ToScalar29 (fun i => w (90 + i.val))
      let lo : Fin 65 → BitVec 32 := fun k => s64Lo (scalarKaratsubaProd65 s scalarR k)
      let hi : Fin 65 → BitVec 32 := fun k => s64Hi (scalarKaratsubaProd65 s scalarR k)
      (CryptoSymStateV2.mk 0x6001_207a#32
        (mkCryptoRegsV2 st319.mach.data.regs (sigRegsOvs319 mulSp s lo hi))
        (CryptoMemV2.mk (.wordTree mulSp 4 99 (sigTree319 w s lo hi))
          .empty .empty .empty .empty .empty)).Matches frame st319) :
    let s := unpackWords8ToScalar29 (fun i => w (90 + i.val))
    let z := scalarKaratsubaRecombine (scalarKaratsubaProd65 s scalarR)
    ∃ (st873 : MmioState 32) (w873 : Nat → BitVec 32),
      Boot0Steps env 554 st319 st873 ∧ st873.mmioLog = st319.mmioLog ∧
      st873.mach.pc = pc64 0x6001_26ce#32 ∧ st873.mach.data.regs.get .sp = mulSp ∧
      st873.mach.data.regs.get .s7 = st319.mach.data.regs.get .s7 ∧
      (CryptoRegionV2.word mulSp 99 w873).Valid ∧
      (st873.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 99 w873).asSep ⋆ frame) ∧
      { r_a0 := st873.mach.data.regs.get .a0, r_a2 := st873.mach.data.regs.get .a2,
        r_a3 := st873.mach.data.regs.get .a3, r_a4 := st873.mach.data.regs.get .a4,
        r_ra := st873.mach.data.regs.get .ra, r_s10 := st873.mach.data.regs.get .s10,
        r_s11 := st873.mach.data.regs.get .s11, r_s2 := st873.mach.data.regs.get .s2,
        r_s3 := st873.mach.data.regs.get .s3, r_s6 := st873.mach.data.regs.get .s6,
        r_s8 := st873.mach.data.regs.get .s8, r_s9 := st873.mach.data.regs.get .s9,
        r_t0 := st873.mach.data.regs.get .t0, r_t1 := st873.mach.data.regs.get .t1,
        r_t2 := st873.mach.data.regs.get .t2,
        r_t5 := st873.mach.data.regs.get .t5 : Sig873Regs } = (sigP2ACanon z).regs ∧
      { w_50 := w873 50, w_51 := w873 51, w_60 := w873 60, w_66 := w873 66, w_67 := w873 67,
        w_68 := w873 68, w_71 := w873 71, w_73 := w873 73, w_74 := w873 74, w_75 := w873 75,
        w_76 := w873 76 : Sig873SpA } = (sigP2ACanon z).spA ∧
      { w_79 := w873 79, w_80 := w873 80, w_82 := w873 82, w_83 := w873 83, w_84 := w873 84,
        w_85 := w873 85, w_86 := w873 86, w_87 := w873 87, w_88 := w873 88,
        w_89 := w873 89 : Sig873SpB } = (sigP2ACanon z).spB ∧
      { w_0 := w873 0, w_1 := w873 1, w_77 := w873 77, w_78 := w873 78 : SigSaved4 } =
        { w_0 := w 0, w_1 := w 1, w_77 := w 77, w_78 := w 78 } := by
  intro s z
  let P := scalarKaratsubaProd65 s scalarR
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  obtain ⟨st405, hB0, hL0, hS7_0, hM405⟩ :=
    sigTryFrom_to405_correct env st319 frame mulSp w hMatch
  obtain ⟨stMid, wMid, hBA, hLA, hPcMid, hSpMid, hS7A, hWVMid, hMemMid, hMidR, hMidSp, hSavMid⟩ :=
    sigTryFrom_seg0_partA env st405 frame mulSp w s lo hi hM405
  let rMid : MidCutRegs :=
    { r_a0 := stMid.mach.data.regs.get .a0, r_a2 := stMid.mach.data.regs.get .a2,
      r_a3 := stMid.mach.data.regs.get .a3, r_a4 := stMid.mach.data.regs.get .a4,
      r_a5 := stMid.mach.data.regs.get .a5, r_a6 := stMid.mach.data.regs.get .a6,
      r_a7 := stMid.mach.data.regs.get .a7, r_s3 := stMid.mach.data.regs.get .s3,
      r_s4 := stMid.mach.data.regs.get .s4, r_s5 := stMid.mach.data.regs.get .s5,
      r_s8 := stMid.mach.data.regs.get .s8, r_t0 := stMid.mach.data.regs.get .t0,
      r_t2 := stMid.mach.data.regs.get .t2, r_t3 := stMid.mach.data.regs.get .t3,
      r_t4 := stMid.mach.data.regs.get .t4, r_t6 := stMid.mach.data.regs.get .t6 }
  let mMid : CryptoMemV2 := ⟨.word mulSp 99 wMid, .empty, .empty, .empty, .empty, .empty⟩
  let ovsMid : List (Reg × RVal) := [(.sp, .ptr 0 mulSp 0#32), (.a0, .val rMid.r_a0), (.a2, .val
    rMid.r_a2), (.a3, .val rMid.r_a3), (.a4, .val rMid.r_a4), (.a5, .val rMid.r_a5), (.a6, .val
    rMid.r_a6), (.a7, .val rMid.r_a7), (.s3, .val rMid.r_s3), (.s4, .val rMid.r_s4), (.s5, .val
    rMid.r_s5), (.s8, .val rMid.r_s8), (.t0, .val rMid.r_t0), (.t2, .val rMid.r_t2), (.t3, .val
    rMid.r_t3), (.t4, .val rMid.r_t4), (.t6, .val rMid.r_t6)]
  let crMid := mkCryptoRegsV2 stMid.mach.data.regs ovsMid
  have hAgMid : crMid.agrees mMid stMid.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [ovsMid, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hSpMid, rfl⟩
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> exact ⟨by simp, rfl, trivial⟩
  let spMid : MidCutSp :=
    { w_5 := wMid 5, w_28 := wMid 28, w_29 := wMid 29, w_31 := wMid 31, w_32 := wMid 32,
      w_33 := wMid 33, w_34 := wMid 34, w_38 := wMid 38, w_40 := wMid 40, w_41 := wMid 41,
      w_43 := wMid 43, w_44 := wMid 44, w_45 := wMid 45, w_49 := wMid 49, w_50 := wMid 50,
      w_51 := wMid 51, w_55 := wMid 55, w_56 := wMid 56, w_57 := wMid 57, w_58 := wMid 58,
      w_60 := wMid 60, w_61 := wMid 61, w_62 := wMid 62, w_63 := wMid 63, w_64 := wMid 64,
      w_65 := wMid 65, w_66 := wMid 66, w_67 := wMid 67, w_68 := wMid 68, w_69 := wMid 69,
      w_70 := wMid 70, w_71 := wMid 71, w_72 := wMid 72, w_73 := wMid 73, w_74 := wMid 74,
      w_75 := wMid 75, w_76 := wMid 76, w_79 := wMid 79, w_80 := wMid 80, w_81 := wMid 81,
      w_82 := wMid 82, w_83 := wMid 83, w_84 := wMid 84, w_85 := wMid 85, w_86 := wMid 86,
      w_87 := wMid 87, w_88 := wMid 88, w_89 := wMid 89 }
  let t := tail873Exp rMid spMid
  let w873 := wUpd (wUpd (wUpd (wUpd (wUpd (wUpd (wUpd (wUpd (wUpd (wMid) 68 (t.2.w_68)) 60
    (t.2.w_60)) 80 (t.2.w_80)) 67 (t.2.w_67)) 66 (t.2.w_66)) 74 (t.2.w_74)) 73 (t.2.w_73)) 76
    (t.2.w_76)) 75 (t.2.w_75)
  let get7 (cs : CryptoSymStateV2) : BitVec 32 × BitVec 32 × BitVec 32 × Sig873Regs × CryptoMemV2 :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .s7).eval,
     { r_a0 := (cs.regs.get .a0).eval, r_a2 := (cs.regs.get .a2).eval,
       r_a3 := (cs.regs.get .a3).eval, r_a4 := (cs.regs.get .a4).eval,
       r_ra := (cs.regs.get .ra).eval, r_s10 := (cs.regs.get .s10).eval,
       r_s11 := (cs.regs.get .s11).eval, r_s2 := (cs.regs.get .s2).eval,
       r_s3 := (cs.regs.get .s3).eval, r_s6 := (cs.regs.get .s6).eval,
       r_s8 := (cs.regs.get .s8).eval, r_s9 := (cs.regs.get .s9).eval,
       r_t0 := (cs.regs.get .t0).eval, r_t1 := (cs.regs.get .t1).eval,
       r_t2 := (cs.regs.get .t2).eval, r_t5 := (cs.regs.get .t5).eval }, cs.mem)
  let exp7 : BitVec 32 × BitVec 32 × BitVec 32 × Sig873Regs × CryptoMemV2 :=
    (0x6001_26ce#32, mulSp + 0#32, stMid.mach.data.regs.get .s7, t.1,
     ⟨.word mulSp 99 w873, .empty, .empty, .empty, .empty, .empty⟩)
  obtain ⟨cs7, st7, hBB, hLB, ⟨hPc7, hAg7, hMem7⟩, hCk7⟩ :=
    runStfP2A_2_sound env ⟨0x600124cc#32, crMid, mMid⟩ frame stMid get7 exp7
      ⟨hPcMid, hAgMid, cryptoMemV2_mk1_matches hWVMid hMemMid⟩ rfl
  have hMemEq : cs7.mem = exp7.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hCk7
  rw [hMemEq] at hMem7
  let m := midCutExp lo hi
  have hOutEq : Sig873Out.mk t.1
      { w_50 := w873 50, w_51 := w873 51, w_60 := w873 60, w_66 := w873 66, w_67 := w873 67,
        w_68 := w873 68, w_71 := w873 71, w_73 := w873 73, w_74 := w873 74, w_75 := w873 75,
        w_76 := w873 76 }
      { w_79 := w873 79, w_80 := w873 80, w_82 := w873 82, w_83 := w873 83, w_84 := w873 84,
        w_85 := w873 85, w_86 := w873 86, w_87 := w873 87, w_88 := w873 88, w_89 := w873 89 }
      = sigP2ACanon z := by
    have hEq0 : Sig873Out.mk t.1
        { w_50 := w873 50, w_51 := w873 51, w_60 := w873 60, w_66 := w873 66, w_67 := w873 67,
          w_68 := w873 68, w_71 := w873 71, w_73 := w873 73, w_74 := w873 74, w_75 := w873 75,
          w_76 := w873 76 }
        { w_79 := w873 79, w_80 := w873 80, w_82 := w873 82, w_83 := w873 83, w_84 := w873 84,
          w_85 := w873 85, w_86 := w873 86, w_87 := w873 87, w_88 := w873 88, w_89 := w873 89 }
        = sigOutOfTail rMid spMid := rfl
    rw [hEq0, show rMid = m.1 from hMidR, show spMid = m.2 from hMidSp]
    exact (tail_mid_eq_exp lo hi).trans (sigP2AExpOut_eq_canon P z (zKaratsubaOk_proof w))
  refine ⟨st7, w873, (hB0.trans hBA).trans hBB, by rw [hLB, hLA, hL0],
    hPc7.trans (congrArg pc64 (congrArg Prod.fst hCk7)),
    ((hAg7 .sp).1.trans (congrArg (fun x => x.2.1) hCk7)).trans (BitVec.add_zero mulSp),
    ((hAg7 .s7).1.trans (congrArg (fun x => x.2.2.1) hCk7)).trans (hS7A.trans hS7_0),
    hWVMid, (cryptoMemV2_mk1_unmatch hMem7).2, ?_,
    congrArg Sig873Out.spA hOutEq, congrArg Sig873Out.spB hOutEq, hSavMid⟩
  have hR := (congrArg (fun x => x.2.2.2.1) hCk7).trans (congrArg Sig873Out.regs hOutEq)
  rw [← hR]; dsimp only [get7]
  rw [(hAg7 .a0).1, (hAg7 .a2).1, (hAg7 .a3).1, (hAg7 .a4).1, (hAg7 .ra).1, (hAg7 .s10).1,
    (hAg7 .s11).1, (hAg7 .s2).1, (hAg7 .s3).1, (hAg7 .s6).1, (hAg7 .s8).1, (hAg7 .s9).1,
    (hAg7 .t0).1, (hAg7 .t1).1, (hAg7 .t2).1, (hAg7 .t5).1]

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sigTryFrom_seg0_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sigTryFrom_seg0_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
