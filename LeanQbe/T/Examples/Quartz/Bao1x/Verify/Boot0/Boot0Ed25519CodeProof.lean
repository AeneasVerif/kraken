/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSym

/-!
# Machine-Code Verification of Ed25519 / Curve25519 Primitives & Gates in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom universal RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **Universal Machine-Code Proofs of Curve25519 / Ed25519 Leaf & Algebraic Primitives:**
   - `bao1xBoot0_subtle_black_box_correct` (`0x6000_df28`, 5 RV32IMC insns)
   - `bao1xBoot0_fe2625_ct_assign_correct` (`0x6001_1078`, 86 branchless RV32IMC insns)
   - `bao1xBoot0_scalar29_to_bytes_correct` (`0x6000_dff0`, 104 branchless RV32IMC insns)
   - `bao1xBoot0_fe2625_reduce_mod_p25519` (`0x6000_f326`, 178 branchless RV32IMC insns,
     universal `fe2625Val out % p25519 = fe2625Val64 limbs % p25519`)
   - `bao1xBoot0_fe2625_neg_mod_p25519` (`0x6001_0fd0`, 231 `Boot0Steps`, `feNeg`)
   - `bao1xBoot0_fe2625_sub_mod_p25519` (`0x6000_f556`, 252 `Boot0Steps`, `feSub`)
   - `bao1xBoot0_memcmp_correct` (`0x6001_3dd4`, 12 insns, inductive over all `n`)
2. **Universal Machine-Code Proofs of Ed25519 Verification Gates & `COMBOHASH` MMIO:**
   - `bao1xBoot0_scalar_highbit_check_exact` (`InternalSignature::try_from` `0x6001_1c42`)
   - `bao1xBoot0_verify_prehashed_gates` (`VerifyingKey::verify_prehashed` `0x6000_6c72`)
   - `bao1xBoot0_verify_strict_gates` (`VerifyingKey::verify_strict` `0x6001_3816`)
   - `bao1xBoot0_verify_raw_domain_and_combohash` (`0x6001_2cfe`, M0 MMIO `SFR_OPT2 := 4` +
     `"SigEd25519 no Ed25519 collisions"` `0x6001_4624` + `phflag = 1, s1 = 34`)
   - `bao1xBoot0_is_small_order_calls_exact` (`EdwardsPoint::is_small_order` `0x6001_1ad8`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 2. Verified Machine-Code Traces Directly on `bao1x-boot0.img` -/

@[expose] public def PC_SUBTLE_BLACK_BOX  : BitVec 32 := 0x6000_df28#32
@[expose] public def PC_SCALAR29_TO_BYTES : BitVec 32 := 0x6000_dff0#32
@[expose] public def PC_FE2625_REDUCE     : BitVec 32 := 0x6000_f326#32
@[expose] public def PC_FE2625_SUB_ASSIGN : BitVec 32 := 0x6000_f556#32
@[expose] public def PC_FE2625_NEG        : BitVec 32 := 0x6001_0fd0#32
@[expose] public def PC_FE2625_CT_ASSIGN  : BitVec 32 := 0x6001_1078#32
@[expose] public def PC_IS_SMALL_ORDER    : BitVec 32 := 0x6001_1ad8#32
@[expose] public def PC_SIG_TRY_FROM      : BitVec 32 := 0x6001_1c42#32
@[expose] public def PC_VERIFY_RAW        : BitVec 32 := 0x6001_2cfe#32

private def tr_subtle_black_box : List (BitVec 32 × Nat × Operation) := [
  (0x6000df28#32, 2, .ADDI .sp .sp (.int64 (-16))),
  (0x6000df2a#32, 4, .SB .a0 ⟨.sp, (.int64 15)⟩), (0x6000df2e#32, 4, .LBU .a0 ⟨.sp, (.int64 15)⟩),
  (0x6000df32#32, 2, .ADDI .sp .sp (.int64 16))
]
private def tr_fe2625_ct_assign : List (BitVec 32 × Nat × Operation) := [
  (0x60011078#32, 2, .ADDI .sp .sp (.int64 (-48))),
  (0x6001107a#32, 2, .SW .s0 ⟨.sp, (.int64 44)⟩), (0x6001107c#32, 2, .SW .s1 ⟨.sp, (.int64 40)⟩),
  (0x6001107e#32, 2, .SW .s2 ⟨.sp, (.int64 36)⟩), (0x60011080#32, 2, .SW .s3 ⟨.sp, (.int64 32)⟩),
  (0x60011082#32, 2, .SW .s4 ⟨.sp, (.int64 28)⟩), (0x60011084#32, 2, .SW .s5 ⟨.sp, (.int64 24)⟩),
  (0x60011086#32, 2, .SW .s6 ⟨.sp, (.int64 20)⟩), (0x60011088#32, 2, .SW .s7 ⟨.sp, (.int64 16)⟩),
  (0x6001108a#32, 2, .SW .s8 ⟨.sp, (.int64 12)⟩), (0x6001108c#32, 2, .SW .s9 ⟨.sp, (.int64 8)⟩),
  (0x6001108e#32, 2, .SW .s10 ⟨.sp, (.int64 4)⟩), (0x60011090#32, 4, .SUB .a2 .x0 .a2),
  (0x60011094#32, 4, .LW .a6 ⟨.a0, (.int64 0)⟩), (0x60011098#32, 4, .LW .a7 ⟨.a0, (.int64 4)⟩),
  (0x6001109c#32, 4, .LW .t4 ⟨.a0, (.int64 8)⟩), (0x600110a0#32, 4, .LW .t5 ⟨.a0, (.int64 12)⟩),
  (0x600110a4#32, 4, .LW .t0 ⟨.a1, (.int64 0)⟩), (0x600110a8#32, 4, .LW .t1 ⟨.a1, (.int64 4)⟩),
  (0x600110ac#32, 4, .LW .t2 ⟨.a1, (.int64 8)⟩), (0x600110b0#32, 4, .LW .t3 ⟨.a1, (.int64 12)⟩),
  (0x600110b4#32, 4, .LW .t6 ⟨.a0, (.int64 16)⟩), (0x600110b8#32, 4, .LW .s2 ⟨.a0, (.int64 20)⟩),
  (0x600110bc#32, 4, .LW .s3 ⟨.a0, (.int64 24)⟩), (0x600110c0#32, 4, .LW .s4 ⟨.a0, (.int64 28)⟩),
  (0x600110c4#32, 4, .LW .s7 ⟨.a1, (.int64 16)⟩), (0x600110c8#32, 4, .LW .s8 ⟨.a1, (.int64 20)⟩),
  (0x600110cc#32, 4, .LW .s6 ⟨.a1, (.int64 24)⟩), (0x600110d0#32, 4, .LW .s5 ⟨.a1, (.int64 28)⟩),
  (0x600110d4#32, 4, .LW .s9 ⟨.a0, (.int64 32)⟩), (0x600110d8#32, 4, .LW .s10 ⟨.a0, (.int64 36)⟩),
  (0x600110dc#32, 2, .LW .a5 ⟨.a1, (.int64 32)⟩), (0x600110de#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩),
  (0x600110e0#32, 4, .XOR .s0 .t0 .a6), (0x600110e4#32, 4, .XOR .s1 .t1 .a7),
  (0x600110e8#32, 4, .XOR .a4 .t2 .t4), (0x600110ec#32, 4, .XOR .a3 .t3 .t5),
  (0x600110f0#32, 4, .XOR .t0 .s7 .t6), (0x600110f4#32, 4, .XOR .t1 .s8 .s2),
  (0x600110f8#32, 4, .XOR .t2 .s6 .s3), (0x600110fc#32, 4, .XOR .t3 .s5 .s4),
  (0x60011100#32, 4, .XOR .a5 .a5 .s9), (0x60011104#32, 4, .XOR .a1 .a1 .s10),
  (0x60011108#32, 2, .AND .s0 .s0 .a2), (0x6001110a#32, 2, .AND .s1 .s1 .a2),
  (0x6001110c#32, 2, .AND .a4 .a4 .a2), (0x6001110e#32, 2, .AND .a3 .a3 .a2),
  (0x60011110#32, 4, .AND .t0 .t0 .a2), (0x60011114#32, 4, .AND .t1 .t1 .a2),
  (0x60011118#32, 4, .AND .t2 .t2 .a2), (0x6001111c#32, 4, .AND .t3 .t3 .a2),
  (0x60011120#32, 2, .AND .a5 .a5 .a2), (0x60011122#32, 2, .AND .a1 .a1 .a2),
  (0x60011124#32, 4, .XOR .a2 .s0 .a6), (0x60011128#32, 4, .XOR .s1 .s1 .a7),
  (0x6001112c#32, 4, .XOR .a4 .a4 .t4), (0x60011130#32, 4, .XOR .a3 .a3 .t5),
  (0x60011134#32, 4, .XOR .s0 .t0 .t6), (0x60011138#32, 4, .XOR .a6 .t1 .s2),
  (0x6001113c#32, 4, .XOR .a7 .t2 .s3), (0x60011140#32, 4, .XOR .t0 .t3 .s4),
  (0x60011144#32, 4, .XOR .a5 .a5 .s9), (0x60011148#32, 4, .XOR .a1 .a1 .s10),
  (0x6001114c#32, 2, .SW .a2 ⟨.a0, (.int64 0)⟩), (0x6001114e#32, 2, .SW .s1 ⟨.a0, (.int64 4)⟩),
  (0x60011150#32, 2, .SW .a4 ⟨.a0, (.int64 8)⟩), (0x60011152#32, 2, .SW .a3 ⟨.a0, (.int64 12)⟩),
  (0x60011154#32, 2, .SW .s0 ⟨.a0, (.int64 16)⟩), (0x60011156#32, 4, .SW .a6 ⟨.a0, (.int64 20)⟩),
  (0x6001115a#32, 4, .SW .a7 ⟨.a0, (.int64 24)⟩), (0x6001115e#32, 4, .SW .t0 ⟨.a0, (.int64 28)⟩),
  (0x60011162#32, 2, .SW .a5 ⟨.a0, (.int64 32)⟩), (0x60011164#32, 2, .SW .a1 ⟨.a0, (.int64 36)⟩),
  (0x60011166#32, 2, .LW .s0 ⟨.sp, (.int64 44)⟩), (0x60011168#32, 2, .LW .s1 ⟨.sp, (.int64 40)⟩),
  (0x6001116a#32, 2, .LW .s2 ⟨.sp, (.int64 36)⟩), (0x6001116c#32, 2, .LW .s3 ⟨.sp, (.int64 32)⟩),
  (0x6001116e#32, 2, .LW .s4 ⟨.sp, (.int64 28)⟩), (0x60011170#32, 2, .LW .s5 ⟨.sp, (.int64 24)⟩),
  (0x60011172#32, 2, .LW .s6 ⟨.sp, (.int64 20)⟩), (0x60011174#32, 2, .LW .s7 ⟨.sp, (.int64 16)⟩),
  (0x60011176#32, 2, .LW .s8 ⟨.sp, (.int64 12)⟩), (0x60011178#32, 2, .LW .s9 ⟨.sp, (.int64 8)⟩),
  (0x6001117a#32, 2, .LW .s10 ⟨.sp, (.int64 4)⟩), (0x6001117c#32, 2, .ADDI .sp .sp (.int64 48))
]
private def tr_scalar29_to_bytes : List (BitVec 32 × Nat × Operation) := [
  (0x6000dff0#32, 2, .ADDI .sp .sp (.int64 (-32))),
  (0x6000dff2#32, 2, .SW .s0 ⟨.sp, (.int64 28)⟩), (0x6000dff4#32, 2, .SW .s1 ⟨.sp, (.int64 24)⟩),
  (0x6000dff6#32, 2, .SW .s2 ⟨.sp, (.int64 20)⟩), (0x6000dff8#32, 2, .SW .s3 ⟨.sp, (.int64 16)⟩),
  (0x6000dffa#32, 2, .SW .s4 ⟨.sp, (.int64 12)⟩), (0x6000dffc#32, 2, .SW .s5 ⟨.sp, (.int64 8)⟩),
  (0x6000dffe#32, 2, .SW .s6 ⟨.sp, (.int64 4)⟩), (0x6000e000#32, 2, .SW .s7 ⟨.sp, (.int64 0)⟩),
  (0x6000e002#32, 4, .LW .a6 ⟨.a1, (.int64 0)⟩), (0x6000e006#32, 4, .LW .t2 ⟨.a1, (.int64 4)⟩),
  (0x6000e00a#32, 4, .LW .s6 ⟨.a1, (.int64 8)⟩), (0x6000e00e#32, 4, .LW .s3 ⟨.a1, (.int64 12)⟩),
  (0x6000e012#32, 4, .LW .s4 ⟨.a1, (.int64 16)⟩), (0x6000e016#32, 4, .LW .a7 ⟨.a1, (.int64 20)⟩),
  (0x6000e01a#32, 4, .LW .s5 ⟨.a1, (.int64 24)⟩), (0x6000e01e#32, 4, .LW .t0 ⟨.a1, (.int64 28)⟩),
  (0x6000e022#32, 4, .SRLI .t1 .a6 24), (0x6000e026#32, 4, .SLLI .s1 .t2 5),
  (0x6000e02a#32, 4, .SRLI .s2 .t2 3), (0x6000e02e#32, 4, .SRLI .a4 .t2 27),
  (0x6000e032#32, 4, .SLLI .a3 .s6 2), (0x6000e036#32, 4, .SRLI .a5 .s6 22),
  (0x6000e03a#32, 4, .SLLI .s0 .s3 7), (0x6000e03e#32, 4, .SRLI .t3 .s3 25),
  (0x6000e042#32, 4, .SLLI .a2 .s4 4), (0x6000e046#32, 4, .OR .s7 .s1 .t1),
  (0x6000e04a#32, 4, .SRLI .s1 .s4 28), (0x6000e04e#32, 4, .OR .t6 .a3 .a4),
  (0x6000e052#32, 4, .SLLI .a3 .a7 1), (0x6000e056#32, 2, .OR .s0 .s0 .a5),
  (0x6000e058#32, 4, .SRLI .a4 .a7 23), (0x6000e05c#32, 4, .OR .t5 .a2 .t3),
  (0x6000e060#32, 4, .SLLI .a2 .s5 6), (0x6000e064#32, 4, .OR .t4 .a3 .s1),
  (0x6000e068#32, 4, .SRLI .a3 .s5 26), (0x6000e06c#32, 4, .OR .t3 .a2 .a4),
  (0x6000e070#32, 4, .SLLI .a2 .t0 3), (0x6000e074#32, 4, .OR .t1 .a2 .a3),
  (0x6000e078#32, 4, .SRLI .a2 .t2 11), (0x6000e07c#32, 4, .SB .s2 ⟨.a0, (.int64 4)⟩),
  (0x6000e080#32, 4, .SRLI .a3 .s6 6), (0x6000e084#32, 4, .SRLI .a4 .s6 14),
  (0x6000e088#32, 4, .SB .a3 ⟨.a0, (.int64 8)⟩), (0x6000e08c#32, 4, .SRLI .a3 .s3 9),
  (0x6000e090#32, 4, .SB .a4 ⟨.a0, (.int64 9)⟩), (0x6000e094#32, 4, .SRLI .a4 .s3 17),
  (0x6000e098#32, 4, .SB .a3 ⟨.a0, (.int64 12)⟩), (0x6000e09c#32, 4, .SRLI .a3 .s4 12),
  (0x6000e0a0#32, 4, .SB .a4 ⟨.a0, (.int64 13)⟩), (0x6000e0a4#32, 4, .SRLI .a4 .s4 20),
  (0x6000e0a8#32, 4, .SB .a3 ⟨.a0, (.int64 16)⟩), (0x6000e0ac#32, 2, .LW .a1 ⟨.a1, (.int64 32)⟩),
  (0x6000e0ae#32, 4, .SB .a4 ⟨.a0, (.int64 17)⟩), (0x6000e0b2#32, 4, .SRLI .a3 .a7 15),
  (0x6000e0b6#32, 4, .SB .a3 ⟨.a0, (.int64 20)⟩), (0x6000e0ba#32, 4, .SRLI .a3 .s5 18),
  (0x6000e0be#32, 4, .SB .a3 ⟨.a0, (.int64 24)⟩), (0x6000e0c2#32, 4, .SRLI .a3 .t0 21),
  (0x6000e0c6#32, 4, .SB .a3 ⟨.a0, (.int64 28)⟩), (0x6000e0ca#32, 4, .SRLI .a3 .a6 8),
  (0x6000e0ce#32, 4, .SB .a6 ⟨.a0, (.int64 0)⟩), (0x6000e0d2#32, 4, .SRLI .a4 .a6 16),
  (0x6000e0d6#32, 4, .SB .a3 ⟨.a0, (.int64 1)⟩), (0x6000e0da#32, 4, .SB .a4 ⟨.a0, (.int64 2)⟩),
  (0x6000e0de#32, 4, .SB .s7 ⟨.a0, (.int64 3)⟩), (0x6000e0e2#32, 4, .SRLI .a3 .t2 19),
  (0x6000e0e6#32, 4, .SB .a2 ⟨.a0, (.int64 5)⟩), (0x6000e0ea#32, 4, .SB .a3 ⟨.a0, (.int64 6)⟩),
  (0x6000e0ee#32, 4, .SB .t6 ⟨.a0, (.int64 7)⟩), (0x6000e0f2#32, 4, .SRLI .a2 .s3 1),
  (0x6000e0f6#32, 4, .SB .s0 ⟨.a0, (.int64 10)⟩), (0x6000e0fa#32, 4, .SB .a2 ⟨.a0, (.int64 11)⟩),
  (0x6000e0fe#32, 4, .SRLI .a2 .s4 4), (0x6000e102#32, 4, .SB .t5 ⟨.a0, (.int64 14)⟩),
  (0x6000e106#32, 4, .SB .a2 ⟨.a0, (.int64 15)⟩), (0x6000e10a#32, 4, .SRLI .a2 .a7 7),
  (0x6000e10e#32, 4, .SB .t4 ⟨.a0, (.int64 18)⟩), (0x6000e112#32, 4, .SB .a2 ⟨.a0, (.int64 19)⟩),
  (0x6000e116#32, 4, .SRLI .a2 .s5 2), (0x6000e11a#32, 4, .SB .t3 ⟨.a0, (.int64 21)⟩),
  (0x6000e11e#32, 4, .SRLI .a3 .s5 10), (0x6000e122#32, 4, .SB .a2 ⟨.a0, (.int64 22)⟩),
  (0x6000e126#32, 4, .SB .a3 ⟨.a0, (.int64 23)⟩), (0x6000e12a#32, 4, .SRLI .a2 .t0 5),
  (0x6000e12e#32, 4, .SB .t1 ⟨.a0, (.int64 25)⟩), (0x6000e132#32, 4, .SRLI .a3 .t0 13),
  (0x6000e136#32, 4, .SB .a2 ⟨.a0, (.int64 26)⟩), (0x6000e13a#32, 4, .SB .a3 ⟨.a0, (.int64 27)⟩),
  (0x6000e13e#32, 4, .SRLI .a2 .a1 8), (0x6000e142#32, 4, .SB .a1 ⟨.a0, (.int64 29)⟩),
  (0x6000e146#32, 2, .SRLI .a1 .a1 16), (0x6000e148#32, 4, .SB .a2 ⟨.a0, (.int64 30)⟩),
  (0x6000e14c#32, 4, .SB .a1 ⟨.a0, (.int64 31)⟩), (0x6000e150#32, 2, .LW .s0 ⟨.sp, (.int64 28)⟩),
  (0x6000e152#32, 2, .LW .s1 ⟨.sp, (.int64 24)⟩), (0x6000e154#32, 2, .LW .s2 ⟨.sp, (.int64 20)⟩),
  (0x6000e156#32, 2, .LW .s3 ⟨.sp, (.int64 16)⟩), (0x6000e158#32, 2, .LW .s4 ⟨.sp, (.int64 12)⟩),
  (0x6000e15a#32, 2, .LW .s5 ⟨.sp, (.int64 8)⟩), (0x6000e15c#32, 2, .LW .s6 ⟨.sp, (.int64 4)⟩),
  (0x6000e15e#32, 2, .LW .s7 ⟨.sp, (.int64 0)⟩), (0x6000e160#32, 2, .ADDI .sp .sp (.int64 32))
]
private def tr_fe2625_reduce_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f326#32, 2, .ADDI .sp .sp (.int64 (-32))),
  (0x6000f328#32, 2, .SW .s0 ⟨.sp, (.int64 28)⟩), (0x6000f32a#32, 2, .SW .s1 ⟨.sp, (.int64 24)⟩),
  (0x6000f32c#32, 2, .SW .s2 ⟨.sp, (.int64 20)⟩), (0x6000f32e#32, 2, .SW .s3 ⟨.sp, (.int64 16)⟩),
  (0x6000f330#32, 2, .SW .s4 ⟨.sp, (.int64 12)⟩), (0x6000f332#32, 2, .SW .s5 ⟨.sp, (.int64 8)⟩),
  (0x6000f334#32, 2, .SW .s6 ⟨.sp, (.int64 4)⟩), (0x6000f336#32, 2, .SW .s7 ⟨.sp, (.int64 0)⟩),
  (0x6000f338#32, 4, .LW .a6 ⟨.a1, (.int64 0)⟩), (0x6000f33c#32, 2, .LW .a3 ⟨.a1, (.int64 4)⟩),
  (0x6000f33e#32, 4, .LW .t3 ⟨.a1, (.int64 8)⟩), (0x6000f342#32, 4, .LW .t0 ⟨.a1, (.int64 12)⟩),
  (0x6000f346#32, 4, .LW .a7 ⟨.a1, (.int64 32)⟩), (0x6000f34a#32, 2, .LW .a5 ⟨.a1, (.int64 36)⟩),
  (0x6000f34c#32, 4, .LW .t6 ⟨.a1, (.int64 40)⟩), (0x6000f350#32, 4, .LW .t1 ⟨.a1, (.int64 44)⟩),
  (0x6000f354#32, 4, .LW .t4 ⟨.a1, (.int64 16)⟩), (0x6000f358#32, 4, .LW .t2 ⟨.a1, (.int64 20)⟩),
  (0x6000f35c#32, 4, .LW .s2 ⟨.a1, (.int64 24)⟩), (0x6000f360#32, 4, .LW .t5 ⟨.a1, (.int64 28)⟩),
  (0x6000f364#32, 4, .SLLI .a2 .a3 6), (0x6000f368#32, 4, .SRLI .s0 .a6 26),
  (0x6000f36c#32, 2, .SRLI .a3 .a3 26), (0x6000f36e#32, 4, .SLLI .s1 .a5 6),
  (0x6000f372#32, 4, .SRLI .a4 .a7 26), (0x6000f376#32, 2, .SRLI .a5 .a5 26),
  (0x6000f378#32, 4, .OR .s3 .s0 .a2), (0x6000f37c#32, 2, .ADD .a3 .a3 .t0),
  (0x6000f37e#32, 2, .OR .a4 .a4 .s1), (0x6000f380#32, 2, .ADD .a5 .a5 .t1),
  (0x6000f382#32, 2, .LW .s0 ⟨.a1, (.int64 48)⟩), (0x6000f384#32, 4, .LW .s5 ⟨.a1, (.int64 52)⟩),
  (0x6000f388#32, 4, .LW .s6 ⟨.a1, (.int64 56)⟩), (0x6000f38c#32, 4, .LW .s4 ⟨.a1, (.int64 60)⟩),
  (0x6000f390#32, 4, .ADD .t0 .t3 .s3), (0x6000f394#32, 4, .ADD .t1 .t6 .a4),
  (0x6000f398#32, 4, .SLTU .a4 .t0 .t3), (0x6000f39c#32, 4, .SLTU .s1 .t1 .t6),
  (0x6000f3a0#32, 2, .ADD .a4 .a4 .a3), (0x6000f3a2#32, 4, .SRLI .a2 .t0 25),
  (0x6000f3a6#32, 2, .ADD .a5 .a5 .s1)
]
private def tr_fe2625_reduce_2 : List (BitVec 32 × Nat × Operation) := [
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
]
private def tr_fe2625_reduce_3 : List (BitVec 32 × Nat × Operation) := [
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
  (0x6000f4c0#32, 4, .AND .a5 .s6 .a5), (0x6000f4c4#32, 4, .SRLI .s0 .s6 25),
  (0x6000f4c8#32, 2, .SW .s1 ⟨.a0, (.int64 16)⟩), (0x6000f4ca#32, 4, .SW .s4 ⟨.a0, (.int64 20)⟩),
  (0x6000f4ce#32, 2, .SW .a2 ⟨.a0, (.int64 24)⟩), (0x6000f4d0#32, 2, .SW .a3 ⟨.a0, (.int64 28)⟩),
  (0x6000f4d2#32, 2, .SW .s1 ⟨.a1, (.int64 32)⟩), (0x6000f4d4#32, 4, .SW .x0 ⟨.a1, (.int64 36)⟩),
  (0x6000f4d8#32, 4, .SW .s4 ⟨.a1, (.int64 40)⟩), (0x6000f4dc#32, 4, .SW .t6 ⟨.a1, (.int64 44)⟩),
  (0x6000f4e0#32, 2, .ADD .t2 .t2 .t3), (0x6000f4e2#32, 4, .SW .t1 ⟨.a1, (.int64 64)⟩),
  (0x6000f4e6#32, 4, .SW .x0 ⟨.a1, (.int64 68)⟩), (0x6000f4ea#32, 2, .SW .a5 ⟨.a1, (.int64 72)⟩),
  (0x6000f4ec#32, 4, .SW .x0 ⟨.a1, (.int64 76)⟩)
]
private def tr_fe2625_reduce_4 : List (BitVec 32 × Nat × Operation) := [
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
]
private def tr_memcmp_load : List (BitVec 32 × Nat × Operation) := [
  (0x60013dd6#32, 4, .LBU .a3 ⟨.a0, (.int64 0)⟩), (0x60013dda#32, 4, .LBU .a4 ⟨.a1, (.int64 0)⟩)
]
private def tr_memcmp_step : List (BitVec 32 × Nat × Operation) := [
  (0x60013de2#32, 2, .ADDI .a2 .a2 (.int64 (-1))), (0x60013de4#32, 2, .ADDI .a1 .a1 (.int64 1)),
  (0x60013de6#32, 2, .ADDI .a0 .a0 (.int64 1))
]

private theorem chk_subtle_black_box : boot0CheckTrace tr_subtle_black_box := by decide
private theorem chk_fe2625_ct_assign : boot0CheckTrace tr_fe2625_ct_assign := by decide
private theorem chk_scalar29_to_bytes : boot0CheckTrace tr_scalar29_to_bytes := by decide
private theorem chk_fe2625_reduce_1 : boot0CheckTrace tr_fe2625_reduce_1 := by decide
private theorem chk_fe2625_reduce_2 : boot0CheckTrace tr_fe2625_reduce_2 := by decide
private theorem chk_fe2625_reduce_3 : boot0CheckTrace tr_fe2625_reduce_3 := by decide
private theorem chk_fe2625_reduce_4 : boot0CheckTrace tr_fe2625_reduce_4 := by decide
private theorem chk_memcmp_load : boot0CheckTrace tr_memcmp_load := by decide
private theorem chk_memcmp_step : boot0CheckTrace tr_memcmp_step := by decide

private theorem boot0_ret_at_df34 :
    boot0FetchDecode 0x6000_df34#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_1117e :
    boot0FetchDecode 0x6001_117e#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_e162 :
    boot0FetchDecode 0x6000_e162#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_f554 :
    boot0FetchDecode 0x6000_f554#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_13dec :
    boot0FetchDecode 0x6001_3dec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_13df2 :
    boot0FetchDecode 0x6001_3df2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 3. Universal Machine-Code Proofs of Curve25519 / Ed25519 Primitives (`Boot0Steps`) -/

/-! ### 3.1 `subtle::black_box` (`0x6000_df28..0x6000_df34`, 5 RV32IMC insns) -/

/-- **Machine-Code Proof of `subtle::black_box` (`0x6000_df28`) Directly on `bao1x-boot0.img`:**
Executes 5 `Boot0Steps`, emits ZERO MMIO events, restores `sp`, returns to `ra`, and returns
`a0 = x &&& 0xff#32`. -/
public theorem bao1xBoot0_subtle_black_box_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase : BitVec 32) (stackBytes : Nat → UInt8) (dummy1 dummy2 : CryptoRegion)
    (x ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SUBTLE_BLACK_BOX)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = x)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hMem : (CryptoMem.mk (.byte spBase 16 stackBytes) dummy1 dummy2).Matches
      frame st.mach.data.dmem) :
    ∃ st', Boot0Steps env 5 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      st'.mach.data.regs.get .a0 = x &&& 0xff#32 := by
  let m0 : CryptoMem := ⟨.byte spBase 16 stackBytes, dummy1, dummy2⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 16#32), (.a0, .val x), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨PC_SUBTLE_BLACK_BOX, r0, m0⟩
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  have hOk : (cryptoSymTrace tr_subtle_black_box cs0).isSome = true := rfl
  let cs4 : CryptoSymState := (cryptoSymTrace tr_subtle_black_box cs0).get hOk
  have hPc4 : cs4.pc = 0x6000_df34#32 := rfl
  have hSp4 : (cs4.regs.get .sp).eval = spBase + 16#32 := rfl
  have hRa4 : (cs4.regs.get .ra).eval = ra := rfl
  have hA04 : (cs4.regs.get .a0).eval = (x.setWidth 8).zeroExtend 32 := rfl
  obtain ⟨st4, hB4, hLog4, hM4Pc, hM4Regs, _⟩ :=
    cryptoSymTrace_sound_of_isSome env tr_subtle_black_box chk_subtle_black_box
      ⟨hPc, hAg0, hMem⟩ hOk
  obtain ⟨st5, hRet, hLog5, hPc5, hRegs5, _⟩ := boot0Step_ret env
    (hM4Pc.trans (congrArg pc64 hPc4)) ((hM4Regs .ra).1.trans hRa4) hRaAl boot0_ret_at_df34
  have hMask : (x.setWidth 8).zeroExtend 32 = x &&& 0xff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((x.setWidth 8).setWidth 32).getLsbD i = (x &&& 0xff#32).getLsbD i
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    by_cases hi8 : i < 8
    · have hff : (0xff#32).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [hi, hi8, hff]
    · have hff : (0xff#32).getLsbD i = false := by
        rw [BitVec.getLsbD, BitVec.toNat_ofNat]
        have : (0xff % 2 ^ 32 : Nat) = 255 := rfl
        rw [this]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hff]; simp [hi, hi8]
  exact ⟨st5, hB4.trans (.step hRet (.refl (cfg := bao1xCfg) st5)),
         hLog5.trans hLog4, hPc5,
         by rw [hRegs5, (hM4Regs .sp).1, hSp4],
         by rw [hRegs5, (hM4Regs .a0).1, hA04, hMask]⟩

/-! ### 3.2 `FieldElement2625::conditional_assign` (`0x6001_1078..0x6001_117e`, 86 RV32IMC insns) -/

private theorem cryptoRegion_eq_word {r : CryptoRegion} {b : BitVec 32} (n : Nat)
    (w0 : Nat → BitVec 32) (hb : r.base = b) (hs : r.size = 4 * n)
    (hk : (fun x => match x with | .word _ _ _ => true | .byte _ _ _ => false) r = true) :
    r = .word b n ((fun x => match x with | .word _ _ w => w | _ => w0) r) := by
  cases r with
  | byte _ _ _ => cases hk
  | word b' n' w' =>
    dsimp only [CryptoRegion.base, CryptoRegion.size] at hb hs
    have hn : n' = n := by omega
    subst hb; subst hn; rfl

private theorem cryptoRegion_eq_byte {r : CryptoRegion} {b : BitVec 32} (n : Nat)
    (f0 : Nat → UInt8) (hb : r.base = b) (hs : r.size = n)
    (hk : (fun x => match x with | .byte _ _ _ => true | .word _ _ _ => false) r = true) :
    r = .byte b n ((fun x => match x with | .byte _ _ f => f | _ => f0) r) := by
  cases r with
  | word _ _ _ => cases hk
  | byte b' n' f' =>
    dsimp only [CryptoRegion.base, CryptoRegion.size] at hb hs
    subst hb; subst hs; rfl

private theorem cryptoMem_eq {m : CryptoMem} {a b c : CryptoRegion}
    (h0 : m.r0 = a) (h1 : m.r1 = b) (h2 : m.r2 = c) : m = ⟨a, b, c⟩ := by
  cases m; dsimp only at h0 h1 h2; rw [h0, h1, h2]

private structure CtAssignCkpt where
  pc   : BitVec 32
  sp   : BitVec 32
  ra   : BitVec 32
  cal  : List (BitVec 32)
  r0B  : BitVec 32
  r0S  : Nat
  r0K  : Bool
  r1B  : BitVec 32
  r1S  : Nat
  r1K  : Bool
  r2   : CryptoRegion
  outL : List (BitVec 32)

private theorem bv32_ct_select_zero (a b : BitVec 32) :
    (((b ^^^ a) &&& (0#32 - 0#32)) ^^^ a) = a := by
  have h0 : (0#32 - 0#32 : BitVec 32) = 0#32 := rfl
  rw [h0, BitVec.and_zero, BitVec.zero_xor]

private theorem bv32_ct_select_one (a b : BitVec 32) :
    (((b ^^^ a) &&& (0#32 - 1#32)) ^^^ a) = b := by
  have h1 : (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 := rfl
  rw [h1, BitVec.and_allOnes]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- **Universal Branchless Constant-Time Machine-Code Proof of
`FieldElement2625::conditional_assign` (`0x6001_1078..0x6001_117e`, 86 RV32IMC insns):**
Executes 86 strictly branchless `Boot0Steps` (zero branches, zero MMIO), restores `sp` and
`s0..s10`, leaves `b` unmodified, and updates `aOut := if choice = 1 then b else a`. -/
public theorem bao1xBoot0_fe2625_ct_assign_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB : BitVec 32) (stackW a b : Nat → BitVec 32) (choice ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_CT_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 48#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hA2 : st.mach.data.regs.get .a2 = choice) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hMem : (CryptoMem.mk (.word spBase 12 stackW) (.word pA 10 a) (.word pB 10 b)).Matches
      frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' aOut : Nat → BitVec 32),
      Boot0Steps env 86 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 48#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 12 stackW') (.word pA 10 aOut) (.word pB 10 b)).Matches
        frame st'.mach.data.dmem ∧
      (choice = 0#32 → ∀ i < 10, aOut i = a i) ∧
      (choice = 1#32 → ∀ i < 10, aOut i = b i) := by
  let m0 : CryptoMem := ⟨.word spBase 12 stackW, .word pA 10 a, .word pB 10 b⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 48#32), (.a0, .ptr 1 pA 0#32), (.a1, .ptr 2 pB 0#32),
     (.a2, .val choice), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨PC_FE2625_CT_ASSIGN, r0, m0⟩
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0.trans (BitVec.add_zero pA).symm, rfl⟩
    · exact ⟨by simp, hA1.trans (BitVec.add_zero pB).symm, rfl⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  let mask := 0#32 - choice
  let calRegs : List Reg := [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10]
  let summary (s : CryptoSymState) : CtAssignCkpt :=
    let w1 := match s.mem.r1 with | .word _ _ w => w | _ => a
    { pc := s.pc, sp := (s.regs.get .sp).eval, ra := (s.regs.get .ra).eval,
      cal := calRegs.map (fun r => (s.regs.get r).eval),
      r0B := s.mem.r0.base, r0S := s.mem.r0.size,
      r0K := match s.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false,
      r1B := s.mem.r1.base, r1S := s.mem.r1.size,
      r1K := match s.mem.r1 with | .word _ _ _ => true | .byte _ _ _ => false,
      r2 := s.mem.r2, outL := (List.range 10).map w1 }
  let exp : CtAssignCkpt :=
    { pc := 0x6001_117e#32, sp := spBase + 48#32, ra := ra,
      cal := calRegs.map (fun r => st.mach.data.regs.get r),
      r0B := spBase, r0S := 48, r0K := true, r1B := pA, r1S := 40, r1K := true,
      r2 := .word pB 10 b,
      outL := (List.range 10).map (fun i => (((b i ^^^ a i) &&& mask) ^^^ a i)) }
  have hSum : (cryptoSymTrace tr_fe2625_ct_assign cs0).map summary = some exp := rfl
  obtain ⟨cs85, hTrace85, hRes⟩ := option_map_some_exists hSum
  have hPc85 : cs85.pc = 0x6001_117e#32 := congrArg CtAssignCkpt.pc hRes
  have hSp85 : (cs85.regs.get .sp).eval = spBase + 48#32 := congrArg CtAssignCkpt.sp hRes
  have hRa85 : (cs85.regs.get .ra).eval = ra := congrArg CtAssignCkpt.ra hRes
  have hCalL : calRegs.map (fun r => (cs85.regs.get r).eval) =
      calRegs.map (fun r => st.mach.data.regs.get r) := congrArg CtAssignCkpt.cal hRes
  have hR0B : cs85.mem.r0.base = spBase := congrArg CtAssignCkpt.r0B hRes
  have hR0S : cs85.mem.r0.size = 48 := congrArg CtAssignCkpt.r0S hRes
  have hR0K : (match cs85.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg CtAssignCkpt.r0K hRes
  have hR1B : cs85.mem.r1.base = pA := congrArg CtAssignCkpt.r1B hRes
  have hR1S : cs85.mem.r1.size = 40 := congrArg CtAssignCkpt.r1S hRes
  have hR1K : (match cs85.mem.r1 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg CtAssignCkpt.r1K hRes
  have hR2Eq : cs85.mem.r2 = .word pB 10 b := congrArg CtAssignCkpt.r2 hRes
  let stackW' := match cs85.mem.r0 with | .word _ _ w => w | _ => stackW
  let aOut := match cs85.mem.r1 with | .word _ _ w => w | _ => a
  have hOutL : (List.range 10).map aOut =
      (List.range 10).map (fun i => (((b i ^^^ a i) &&& mask) ^^^ a i)) :=
    congrArg CtAssignCkpt.outL hRes
  have hCallee85 : ∀ r ∈ calRegs, (cs85.regs.get r).eval = st.mach.data.regs.get r := by
    intro r hr
    simp only [calRegs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hCalL
    simp only [calRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hCalL with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  have hMem85 : cs85.mem = ⟨.word spBase 12 stackW', .word pA 10 aOut, .word pB 10 b⟩ :=
    cryptoMem_eq (cryptoRegion_eq_word 12 stackW hR0B hR0S hR0K)
      (cryptoRegion_eq_word 10 a hR1B hR1S hR1K) hR2Eq
  have hOutEq : ∀ i < 10, aOut i = (((b i ^^^ a i) &&& mask) ^^^ a i) := by
    intro i hi; have hget := congrArg (fun l => l.getD i 0#32) hOutL
    have hL : ((List.range 10).map aOut).getD i 0#32 = aOut i := by
      simp [List.getD, List.getElem?_map, List.getElem?_range hi]
    have hR : ((List.range 10).map (fun j => (((b j ^^^ a j) &&& mask) ^^^ a j))).getD i 0#32 =
        (((b i ^^^ a i) &&& mask) ^^^ a i) := by
      simp [List.getD, List.getElem?_map, List.getElem?_range hi]
    exact hL.symm.trans (hget.trans hR)
  obtain ⟨st85, hB85, hLog85, hM85Pc, hM85Regs, hM85Mem⟩ :=
    cryptoSymTrace_sound env tr_fe2625_ct_assign chk_fe2625_ct_assign ⟨hPc, hAg0, hMem⟩ hTrace85
  obtain ⟨st86, hRet, hLog86, hPc86, hRegs86, hDmem86⟩ := boot0Step_ret env
    (hM85Pc.trans (congrArg pc64 hPc85)) ((hM85Regs .ra).1.trans hRa85) hRaAl boot0_ret_at_1117e
  refine ⟨st86, stackW', aOut, hB85.trans (.step hRet (.refl (cfg := bao1xCfg) st86)),
          hLog86.trans hLog85, hPc86,
          by rw [hRegs86, (hM85Regs .sp).1, hSp85],
          fun r hr => by rw [hRegs86, (hM85Regs r).1]; exact hCallee85 r hr,
          by rw [hDmem86]; exact hMem85 ▸ hM85Mem,
          fun hc0 i hi => by
            rw [hOutEq i hi]; dsimp only [mask]; rw [hc0]; exact bv32_ct_select_zero (a i) (b i),
          fun hc1 i hi => by
            rw [hOutEq i hi]; dsimp only [mask]; rw [hc1]; exact bv32_ct_select_one (a i) (b i)⟩

/-! ### 3.3 `Scalar29::to_bytes` (`0x6000_dff0..0x6000_e162`, 104 RV32IMC insns) -/

private theorem bv32_or_shift_byte (a b : BitVec 32) (sh : Nat) (hsh : sh < 8)
    (ha : a.toNat < 2 ^ sh) :
    (((b <<< sh) ||| a).setWidth 8).toNat = a.toNat + 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) := by
  have hDisj : ∀ i < 8, ¬(((b <<< sh).getLsbD i = true) ∧ (a.getLsbD i = true)) := by
    intro i _ ⟨hb, ha'⟩
    by_cases hlt : i < sh
    · rw [BitVec.getLsbD_shiftLeft] at hb; simp [hlt] at hb
    · rw [BitVec.getLsbD] at ha'
      have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide) (by omega : sh ≤ i)))
      rw [hf] at ha'; cases ha'
  have h2 : ((b <<< sh).setWidth 8).toNat = 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
    have h32 : 2 ^ 8 ∣ 2 ^ 32 := ⟨2 ^ 24, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h32, Nat.shiftLeft_eq, Nat.mul_comm b.toNat (2 ^ sh)]
    have hpow : (2 : Nat) ^ 8 = 2 ^ sh * 2 ^ (8 - sh) := by
      rw [← Nat.pow_add, show sh + (8 - sh) = 8 by omega]
    rw [hpow, Nat.mul_mod_mul_left]
  have h3 : (a.setWidth 8).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
  have hEq : (((b <<< sh) ||| a).setWidth 8) = ((b <<< sh).setWidth 8) + (a.setWidth 8) := by
    have hOr : ((b <<< sh) ||| a).setWidth 8 = (b <<< sh).setWidth 8 ||| a.setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hOr]
    have hAnd0 : ((b <<< sh).setWidth 8 &&& a.setWidth 8) = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      cases h1 : (b <<< sh).getLsbD i <;> cases h2' : a.getLsbD i <;> simp
      exact absurd ⟨h1, h2'⟩ (hDisj i hi)
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0).symm
  have h2lt : 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) + a.toNat < 2 ^ 8 := by
    have hbm : b.toNat % 2 ^ (8 - sh) ≤ 2 ^ (8 - sh) - 1 := by
      have := Nat.mod_lt b.toNat (Nat.two_pow_pos (8 - sh)); omega
    have hmul : 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) ≤ 2 ^ sh * (2 ^ (8 - sh) - 1) :=
      Nat.mul_le_mul_left _ hbm
    have hpow : 2 ^ sh * 2 ^ (8 - sh) = 2 ^ 8 := by
      rw [← Nat.pow_add, show sh + (8 - sh) = 8 by omega]
    rw [Nat.mul_sub, Nat.mul_one, hpow] at hmul
    have h2shLe : 2 ^ sh ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hEq, BitVec.toNat_add, h2, h3, Nat.mod_eq_of_lt h2lt, Nat.add_comm]

private structure Scalar29Ckpt where
  pc   : BitVec 32
  sp   : BitVec 32
  ra   : BitVec 32
  cal  : List (BitVec 32)
  r0B  : BitVec 32
  r0S  : Nat
  r0K  : Bool
  r1B  : BitVec 32
  r1S  : Nat
  r1K  : Bool
  r2   : CryptoRegion
  outL : List UInt8

private theorem pack_div_mod (x d r : Nat) :
    x % d + d * (x / d + r) = x + d * r := by
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (x % d), Nat.div_add_mod]

private theorem pack2_bytes (x k r : Nat) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 + 256 * (x / 2 ^ (k + 16) + r)) =
    x / 2 ^ k + 2 ^ 16 * r := by
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  have hd1 : x / 2 ^ (k + 8) / 256 = x / 2 ^ (k + 16) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have hd2 : x / 2 ^ k / 256 = x / 2 ^ (k + 8) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [← hd1, pack_div_mod, ← hd2, pack_div_mod, ← Nat.mul_assoc]

private theorem pack3_bytes (x k r : Nat) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 +
      256 * (x / 2 ^ (k + 16) % 256 + 256 * (x / 2 ^ (k + 24) + r))) =
    x / 2 ^ k + 2 ^ 24 * r := by
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  have hd1 : x / 2 ^ (k + 16) / 256 = x / 2 ^ (k + 24) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have hd2 : x / 2 ^ (k + 8) / 256 = x / 2 ^ (k + 16) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have hd3 : x / 2 ^ k / 256 = x / 2 ^ (k + 8) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [← hd1, pack_div_mod, ← hd2, pack_div_mod, ← hd3, pack_div_mod,
      ← Nat.mul_assoc, ← Nat.mul_assoc]

private theorem pack_split_step (y acc a b : Nat) (hab : a + b = 8) :
    2 ^ a * (y % 2 ^ b) + 256 * (y / 2 ^ b + 2 ^ (29 - b) * acc) =
    2 ^ a * (y + 2 ^ 29 * acc) := by
  have h256 : (256 : Nat) = 2 ^ a * 2 ^ b := by rw [← Nat.pow_add, hab]
  have h29 : b + (29 - b) = 29 := by omega
  rw [h256, Nat.mul_assoc (2 ^ a), ← Nat.mul_add, pack_div_mod,
      ← Nat.mul_assoc, ← Nat.pow_add, h29]

private theorem pack_limb3 (x y acc k a b : Nat) (hab : a + b = 8) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 +
      256 * (x / 2 ^ (k + 16) % 256 + 256 * (x / 2 ^ (k + 24) +
      2 ^ a * (y % 2 ^ b) + 256 * (y / 2 ^ b + 2 ^ (29 - b) * acc)))) =
    x / 2 ^ k + 2 ^ (24 + a) * (y + 2 ^ 29 * acc) := by
  rw [Nat.add_assoc (x / 2 ^ (k + 24)), pack_split_step y acc a b hab,
      pack3_bytes, ← Nat.mul_assoc, ← Nat.pow_add]

private theorem pack_limb2 (x y acc k a b : Nat) (hab : a + b = 8) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 +
      256 * (x / 2 ^ (k + 16) +
      2 ^ a * (y % 2 ^ b) + 256 * (y / 2 ^ b + 2 ^ (29 - b) * acc))) =
    x / 2 ^ k + 2 ^ (16 + a) * (y + 2 ^ 29 * acc) := by
  rw [Nat.add_assoc (x / 2 ^ (k + 16)), pack_split_step y acc a b hab,
      pack2_bytes, ← Nat.mul_assoc, ← Nat.pow_add]

private theorem bv32_ushiftRight_toNat (x : BitVec 32) (sh : Nat) :
    (x.ushiftRight sh).toNat = x.toNat / 2 ^ sh := by
  change (x >>> sh).toNat = x.toNat / 2 ^ sh
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **Universal Machine-Code Proof of `Scalar29::to_bytes` (`0x6000_dff0..0x6000_e162`, 104 RV32IMC
insns directly on `bao1x-boot0.img`):**
Executes 104 strictly branchless `Boot0Steps`, emits zero MMIO, restores `sp` and `s0..s7`,
and writes 32 little-endian bytes whose integer value equals `scalar29Val`. -/
public theorem bao1xBoot0_scalar29_to_bytes_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW : Nat → BitVec 32)
    (initOut : Nat → UInt8) (s : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SCALAR29_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hBnd : ∀ i < 8, (s i).toNat < 2 ^ 29) (hBnd8 : (s 8).toNat < 2 ^ 24)
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.byte pOut 32 initOut) (.word pIn 9 s)).Matches
      frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' : Nat → BitVec 32) (outBytes : Nat → UInt8),
      Boot0Steps env 104 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 8 stackW') (.byte pOut 32 outBytes) (.word pIn 9 s)).Matches
        frame st'.mach.data.dmem ∧
      leBytesToNat ((List.range 32).map outBytes) = scalar29Val (fun i => s i.val) := by
  let m0 : CryptoMem := ⟨.word spBase 8 stackW, .byte pOut 32 initOut, .word pIn 9 s⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 32#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨PC_SCALAR29_TO_BYTES, r0, m0⟩
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0.trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨by simp, hA1.trans (BitVec.add_zero pIn).symm, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  let expBytes : List UInt8 :=
    [ UInt8.ofBitVec ((s 0).setWidth 8), UInt8.ofBitVec (((s 0).ushiftRight 8).setWidth 8),
      UInt8.ofBitVec (((s 0).ushiftRight 16).setWidth 8),
      UInt8.ofBitVec ((((s 1 <<< 5) ||| ((s 0).ushiftRight 24))).setWidth 8),
      UInt8.ofBitVec (((s 1).ushiftRight 3).setWidth 8),
      UInt8.ofBitVec (((s 1).ushiftRight 11).setWidth 8),
      UInt8.ofBitVec (((s 1).ushiftRight 19).setWidth 8),
      UInt8.ofBitVec ((((s 2 <<< 2) ||| ((s 1).ushiftRight 27))).setWidth 8),
      UInt8.ofBitVec (((s 2).ushiftRight 6).setWidth 8),
      UInt8.ofBitVec (((s 2).ushiftRight 14).setWidth 8),
      UInt8.ofBitVec ((((s 3 <<< 7) ||| ((s 2).ushiftRight 22))).setWidth 8),
      UInt8.ofBitVec (((s 3).ushiftRight 1).setWidth 8),
      UInt8.ofBitVec (((s 3).ushiftRight 9).setWidth 8),
      UInt8.ofBitVec (((s 3).ushiftRight 17).setWidth 8),
      UInt8.ofBitVec ((((s 4 <<< 4) ||| ((s 3).ushiftRight 25))).setWidth 8),
      UInt8.ofBitVec (((s 4).ushiftRight 4).setWidth 8),
      UInt8.ofBitVec (((s 4).ushiftRight 12).setWidth 8),
      UInt8.ofBitVec (((s 4).ushiftRight 20).setWidth 8),
      UInt8.ofBitVec ((((s 5 <<< 1) ||| ((s 4).ushiftRight 28))).setWidth 8),
      UInt8.ofBitVec (((s 5).ushiftRight 7).setWidth 8),
      UInt8.ofBitVec (((s 5).ushiftRight 15).setWidth 8),
      UInt8.ofBitVec ((((s 6 <<< 6) ||| ((s 5).ushiftRight 23))).setWidth 8),
      UInt8.ofBitVec (((s 6).ushiftRight 2).setWidth 8),
      UInt8.ofBitVec (((s 6).ushiftRight 10).setWidth 8),
      UInt8.ofBitVec (((s 6).ushiftRight 18).setWidth 8),
      UInt8.ofBitVec ((((s 7 <<< 3) ||| ((s 6).ushiftRight 26))).setWidth 8),
      UInt8.ofBitVec (((s 7).ushiftRight 5).setWidth 8),
      UInt8.ofBitVec (((s 7).ushiftRight 13).setWidth 8),
      UInt8.ofBitVec (((s 7).ushiftRight 21).setWidth 8),
      UInt8.ofBitVec ((s 8).setWidth 8), UInt8.ofBitVec (((s 8).ushiftRight 8).setWidth 8),
      UInt8.ofBitVec (((s 8).ushiftRight 16).setWidth 8) ]
  let calRegs : List Reg := [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7]
  let summary (stS : CryptoSymState) : Scalar29Ckpt :=
    let ob := match stS.mem.r1 with | .byte _ _ b => b | _ => initOut
    { pc := stS.pc, sp := (stS.regs.get .sp).eval, ra := (stS.regs.get .ra).eval,
      cal := calRegs.map (fun r => (stS.regs.get r).eval),
      r0B := stS.mem.r0.base, r0S := stS.mem.r0.size,
      r0K := match stS.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false,
      r1B := stS.mem.r1.base, r1S := stS.mem.r1.size,
      r1K := match stS.mem.r1 with | .byte _ _ _ => true | .word _ _ _ => false,
      r2 := stS.mem.r2, outL := (List.range 32).map ob }
  let exp : Scalar29Ckpt :=
    { pc := 0x6000_e162#32, sp := spBase + 32#32, ra := ra,
      cal := calRegs.map (fun r => st.mach.data.regs.get r),
      r0B := spBase, r0S := 32, r0K := true, r1B := pOut, r1S := 32, r1K := true,
      r2 := .word pIn 9 s, outL := expBytes }
  have hSum : (cryptoSymTrace tr_scalar29_to_bytes cs0).map summary = some exp := rfl
  obtain ⟨cs103, hTrace103, hRes⟩ := option_map_some_exists hSum
  have hPc103 : cs103.pc = 0x6000_e162#32 := congrArg Scalar29Ckpt.pc hRes
  have hSp103 : (cs103.regs.get .sp).eval = spBase + 32#32 := congrArg Scalar29Ckpt.sp hRes
  have hRa103 : (cs103.regs.get .ra).eval = ra := congrArg Scalar29Ckpt.ra hRes
  have hCalL : calRegs.map (fun r => (cs103.regs.get r).eval) =
      calRegs.map (fun r => st.mach.data.regs.get r) := congrArg Scalar29Ckpt.cal hRes
  have hR0B : cs103.mem.r0.base = spBase := congrArg Scalar29Ckpt.r0B hRes
  have hR0S : cs103.mem.r0.size = 32 := congrArg Scalar29Ckpt.r0S hRes
  have hR0K : (match cs103.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg Scalar29Ckpt.r0K hRes
  have hR1B : cs103.mem.r1.base = pOut := congrArg Scalar29Ckpt.r1B hRes
  have hR1S : cs103.mem.r1.size = 32 := congrArg Scalar29Ckpt.r1S hRes
  have hR1K : (match cs103.mem.r1 with | .byte _ _ _ => true | .word _ _ _ => false) = true :=
    congrArg Scalar29Ckpt.r1K hRes
  have hR2Eq : cs103.mem.r2 = .word pIn 9 s := congrArg Scalar29Ckpt.r2 hRes
  let stackW' := match cs103.mem.r0 with | .word _ _ w => w | _ => stackW
  let outBytes := match cs103.mem.r1 with | .byte _ _ b => b | _ => initOut
  have hOutL : (List.range 32).map outBytes = expBytes := congrArg Scalar29Ckpt.outL hRes
  have hCallee103 : ∀ r ∈ calRegs, (cs103.regs.get r).eval = st.mach.data.regs.get r := by
    intro r hr
    simp only [calRegs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hCalL
    simp only [calRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hCalL with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hMem103 : cs103.mem = ⟨.word spBase 8 stackW', .byte pOut 32 outBytes, .word pIn 9 s⟩ :=
    cryptoMem_eq (cryptoRegion_eq_word 8 stackW hR0B hR0S hR0K)
      (cryptoRegion_eq_byte 32 initOut hR1B hR1S hR1K) hR2Eq
  obtain ⟨st103, hB103, hLog103, hM103Pc, hM103Regs, hM103Mem⟩ :=
    cryptoSymTrace_sound env tr_scalar29_to_bytes chk_scalar29_to_bytes ⟨hPc, hAg0, hMem⟩ hTrace103
  obtain ⟨st104, hRet, hLog104, hPc104, hRegs104, hDmem104⟩ := boot0Step_ret env
    (hM103Pc.trans (congrArg pc64 hPc103)) ((hM103Regs .ra).1.trans hRa103) hRaAl boot0_ret_at_e162
  have hPack : leBytesToNat ((List.range 32).map outBytes) = scalar29Val (fun i => s i.val) := by
    rw [hOutL]
    have h0 := hBnd 0 (by decide); have h1 := hBnd 1 (by decide)
    have h2 := hBnd 2 (by decide); have h3 := hBnd 3 (by decide)
    have h4 := hBnd 4 (by decide); have h5 := hBnd 5 (by decide)
    have h6 := hBnd 6 (by decide); have h7 := hBnd 7 (by decide)
    have hs0 : ((s 0).ushiftRight 24).toNat < 2 ^ 5 := by rw [bv32_ushiftRight_toNat]; omega
    have hs1 : ((s 1).ushiftRight 27).toNat < 2 ^ 2 := by rw [bv32_ushiftRight_toNat]; omega
    have hs2 : ((s 2).ushiftRight 22).toNat < 2 ^ 7 := by rw [bv32_ushiftRight_toNat]; omega
    have hs3 : ((s 3).ushiftRight 25).toNat < 2 ^ 4 := by rw [bv32_ushiftRight_toNat]; omega
    have hs4 : ((s 4).ushiftRight 28).toNat < 2 ^ 1 := by rw [bv32_ushiftRight_toNat]; omega
    have hs5 : ((s 5).ushiftRight 23).toNat < 2 ^ 6 := by rw [bv32_ushiftRight_toNat]; omega
    have hs6 : ((s 6).ushiftRight 26).toNat < 2 ^ 3 := by rw [bv32_ushiftRight_toNat]; omega
    have hU : ∀ x : BitVec 8, (UInt8.ofBitVec x).toNat = x.toNat := fun _ => rfl
    have hSh : ∀ (x : BitVec 32) (k : Nat),
        ((x.ushiftRight k).setWidth 8).toNat = (x.toNat / 2 ^ k) % 256 := fun x k => by
      rw [BitVec.toNat_setWidth, bv32_ushiftRight_toNat]
    have hCons : ∀ (b : UInt8) (bs : List UInt8),
        leBytesToNat (b :: bs) = b.toNat + 256 * leBytesToNat bs := fun _ _ => rfl
    dsimp only [expBytes]; simp only [hCons, hU, hSh]
    rw [bv32_or_shift_byte _ _ 5 (by decide) hs0, bv32_or_shift_byte _ _ 2 (by decide) hs1,
        bv32_or_shift_byte _ _ 7 (by decide) hs2, bv32_or_shift_byte _ _ 4 (by decide) hs3,
        bv32_or_shift_byte _ _ 1 (by decide) hs4, bv32_or_shift_byte _ _ 6 (by decide) hs5,
        bv32_or_shift_byte _ _ 3 (by decide) hs6]
    simp only [BitVec.toNat_setWidth, bv32_ushiftRight_toNat, leBytesToNat]
    have t8 : (s 8).toNat % 256 + 256 * ((s 8).toNat / 2 ^ 8 % 256 +
        256 * ((s 8).toNat / 2 ^ 16 % 256 + 256 * 0)) = (s 8).toNat := by
      have h := pack3_bytes (s 8).toNat 0 0
      change (s 8).toNat / 1 % 256 + 256 * ((s 8).toNat / 2 ^ 8 % 256 +
          256 * ((s 8).toNat / 2 ^ 16 % 256 + 256 * ((s 8).toNat / 2 ^ 24 + 0))) =
          (s 8).toNat / 1 + 0 at h
      rw [Nat.div_one, Nat.div_eq_of_lt hBnd8, Nat.add_zero] at h
      exact h
    have t7 : ∀ acc, (s 7).toNat / 2 ^ 5 % 256 + 256 * ((s 7).toNat / 2 ^ 13 % 256 +
        256 * ((s 7).toNat / 2 ^ 21 % 256 + 256 * acc)) = (s 7).toNat / 2 ^ 5 + 2 ^ 24 * acc := by
      intro acc
      have h := pack3_bytes (s 7).toNat 5 acc
      change (s 7).toNat / 2 ^ 5 % 256 + 256 * ((s 7).toNat / 2 ^ 13 % 256 +
          256 * ((s 7).toNat / 2 ^ 21 % 256 + 256 * ((s 7).toNat / 2 ^ 29 + acc))) =
          (s 7).toNat / 2 ^ 5 + 2 ^ 24 * acc at h
      rw [Nat.div_eq_of_lt h7, Nat.zero_add] at h
      exact h
    have t6 : ∀ acc, (s 6).toNat / 2 ^ 2 % 256 + 256 * ((s 6).toNat / 2 ^ 10 % 256 +
        256 * ((s 6).toNat / 2 ^ 18 % 256 + 256 * ((s 6).toNat / 2 ^ 26 +
        2 ^ 3 * ((s 7).toNat % 2 ^ 5) + 256 * ((s 7).toNat / 2 ^ 5 + 2 ^ 24 * acc)))) =
        (s 6).toNat / 2 ^ 2 + 2 ^ 27 * ((s 7).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 6).toNat (s 7).toNat acc 2 3 5 rfl
    have t5 : ∀ acc, (s 5).toNat / 2 ^ 7 % 256 + 256 * ((s 5).toNat / 2 ^ 15 % 256 +
        256 * ((s 5).toNat / 2 ^ 23 + 2 ^ 6 * ((s 6).toNat % 2 ^ 2) +
        256 * ((s 6).toNat / 2 ^ 2 + 2 ^ 27 * acc))) =
        (s 5).toNat / 2 ^ 7 + 2 ^ 22 * ((s 6).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb2 (s 5).toNat (s 6).toNat acc 7 6 2 rfl
    have t4 : ∀ acc, (s 4).toNat / 2 ^ 4 % 256 + 256 * ((s 4).toNat / 2 ^ 12 % 256 +
        256 * ((s 4).toNat / 2 ^ 20 % 256 + 256 * ((s 4).toNat / 2 ^ 28 +
        2 ^ 1 * ((s 5).toNat % 2 ^ 7) + 256 * ((s 5).toNat / 2 ^ 7 + 2 ^ 22 * acc)))) =
        (s 4).toNat / 2 ^ 4 + 2 ^ 25 * ((s 5).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 4).toNat (s 5).toNat acc 4 1 7 rfl
    have t3 : ∀ acc, (s 3).toNat / 2 ^ 1 % 256 + 256 * ((s 3).toNat / 2 ^ 9 % 256 +
        256 * ((s 3).toNat / 2 ^ 17 % 256 + 256 * ((s 3).toNat / 2 ^ 25 +
        2 ^ 4 * ((s 4).toNat % 2 ^ 4) + 256 * ((s 4).toNat / 2 ^ 4 + 2 ^ 25 * acc)))) =
        (s 3).toNat / 2 ^ 1 + 2 ^ 28 * ((s 4).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 3).toNat (s 4).toNat acc 1 4 4 rfl
    have t2 : ∀ acc, (s 2).toNat / 2 ^ 6 % 256 + 256 * ((s 2).toNat / 2 ^ 14 % 256 +
        256 * ((s 2).toNat / 2 ^ 22 + 2 ^ 7 * ((s 3).toNat % 2 ^ 1) +
        256 * ((s 3).toNat / 2 ^ 1 + 2 ^ 28 * acc))) =
        (s 2).toNat / 2 ^ 6 + 2 ^ 23 * ((s 3).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb2 (s 2).toNat (s 3).toNat acc 6 7 1 rfl
    have t1 : ∀ acc, (s 1).toNat / 2 ^ 3 % 256 + 256 * ((s 1).toNat / 2 ^ 11 % 256 +
        256 * ((s 1).toNat / 2 ^ 19 % 256 + 256 * ((s 1).toNat / 2 ^ 27 +
        2 ^ 2 * ((s 2).toNat % 2 ^ 6) + 256 * ((s 2).toNat / 2 ^ 6 + 2 ^ 23 * acc)))) =
        (s 1).toNat / 2 ^ 3 + 2 ^ 26 * ((s 2).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 1).toNat (s 2).toNat acc 3 2 6 rfl
    have t0 : ∀ acc, (s 0).toNat % 256 + 256 * ((s 0).toNat / 2 ^ 8 % 256 +
        256 * ((s 0).toNat / 2 ^ 16 % 256 + 256 * ((s 0).toNat / 2 ^ 24 +
        2 ^ 5 * ((s 1).toNat % 2 ^ 3) + 256 * ((s 1).toNat / 2 ^ 3 + 2 ^ 26 * acc)))) =
        (s 0).toNat + 2 ^ 29 * ((s 1).toNat + 2 ^ 29 * acc) := by
      intro acc
      have h := pack_limb3 (s 0).toNat (s 1).toNat acc 0 5 3 rfl
      rw [Nat.pow_zero, Nat.div_one] at h
      exact h
    rw [t8, t7, t6, t5, t4, t3, t2, t1, t0]; unfold scalar29Val
    have hH : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat),
        a0 + 2 ^ 29 * (a1 + 2 ^ 29 * (a2 + 2 ^ 29 * (a3 + 2 ^ 29 * (a4 + 2 ^ 29 * (a5 +
          2 ^ 29 * (a6 + 2 ^ 29 * (a7 + 2 ^ 29 * a8))))))) =
        a0 + a1 * 2 ^ 29 + a2 * 2 ^ 58 + a3 * 2 ^ 87 + a4 * 2 ^ 116 +
        a5 * 2 ^ 145 + a6 * 2 ^ 174 + a7 * 2 ^ 203 + a8 * 2 ^ 232 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
      have p1 : (2 : Nat) ^ 29 * a1 = a1 * 2 ^ 29 := Nat.mul_comm _ _
      have p2 : (2 : Nat) ^ 58 * a2 = a2 * 2 ^ 58 := Nat.mul_comm _ _
      have p3 : (2 : Nat) ^ 87 * a3 = a3 * 2 ^ 87 := Nat.mul_comm _ _
      have p4 : (2 : Nat) ^ 116 * a4 = a4 * 2 ^ 116 := Nat.mul_comm _ _
      have p5 : (2 : Nat) ^ 145 * a5 = a5 * 2 ^ 145 := Nat.mul_comm _ _
      have p6 : (2 : Nat) ^ 174 * a6 = a6 * 2 ^ 174 := Nat.mul_comm _ _
      have p7 : (2 : Nat) ^ 203 * a7 = a7 * 2 ^ 203 := Nat.mul_comm _ _
      have p8 : (2 : Nat) ^ 232 * a8 = a8 * 2 ^ 232 := Nat.mul_comm _ _
      rw [p1, p2, p3, p4, p5, p6, p7, p8]
    exact hH _ _ _ _ _ _ _ _ _
  exact ⟨st104, stackW', outBytes, hB103.trans (.step hRet (.refl (cfg := bao1xCfg) st104)),
         hLog104.trans hLog103, hPc104,
         by rw [hRegs104, (hM103Regs .sp).1, hSp103],
         fun r hr => by rw [hRegs104, (hM103Regs r).1]; exact hCallee103 r hr,
         by rw [hDmem104]; exact hMem103 ▸ hM103Mem, hPack⟩

/-! ### 3.4 Inductive Machine-Code Proof of `memcmp` (`0x6001_3dd4..0x6001_3df2`, 12 insns) -/

private theorem boot0_beqz_13dd4 :
    boot0FetchDecode 0x6001_3dd4#32 = some (2, ⟨.BEQ .a2 .x0 (.int64 22)⟩) := by decide
private theorem boot0_bne_13dde :
    boot0FetchDecode 0x6001_3dde#32 = some (4, ⟨.BNE .a3 .a4 (.int64 16)⟩) := by decide
private theorem boot0_bnez_13de8 :
    boot0FetchDecode 0x6001_3de8#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-18))⟩) := by decide
private theorem tr_memcmp_zero_chk :
    boot0CheckTrace [(0x6001_3dea#32, 2, .ADDI .a0 .x0 (.int64 0))] := by decide
private theorem tr_memcmp_diff_chk :
    boot0CheckTrace [(0x6001_3dee#32, 4, .SUB .a0 .a3 .a4)] := by decide

private theorem u8_zext32_inj (x y : UInt8) :
    x.toBitVec.zeroExtend 32 = y.toBitVec.zeroExtend 32 ↔ x = y := by
  constructor
  · intro h
    have hn : (x.toBitVec.setWidth 32).toNat = (y.toBitVec.setWidth 32).toNat :=
      congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at hn
    have hx : x.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans x.toNat_lt (by decide)
    have hy : y.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans y.toNat_lt (by decide)
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  · intro h; subst h; rfl

private theorem cryptoSymTrace_cons_some {pc : BitVec 32} {sz : Nat} {op : Operation}
    {rest : List (BitVec 32 × Nat × Operation)} {regs : CryptoRegs} {mem : CryptoMem}
    {cs' : CryptoSymState}
    (hStep : cryptoSymOp sz op ⟨pc, regs, mem⟩ = some cs') :
    cryptoSymTrace ((pc, sz, op) :: rest) ⟨pc, regs, mem⟩ = cryptoSymTrace rest cs' := by
  change (if pc == pc then
            match cryptoSymOp sz op ⟨pc, regs, mem⟩ with
            | none => none
            | some s => cryptoSymTrace rest s
          else none) = _
  rw [beq_self_eq_true, hStep]
  exact ite_eq_left rfl

private theorem memcmp_loop_correct (env : MmioEnv 32)
    (frame : Mem 32 → Prop) (dummy0 : CryptoRegion)
    (p1 p2 : BitVec 32) (n : Nat) (b1 b2 : Nat → UInt8) (ra : BitVec 32)
    (hn : n < 2 ^ 32) (hRaAl : ra.toNat % 2 = 0) :
    ∀ (rem : Nat) (off : Nat) (st : MmioState 32),
      0 < rem → off + rem ≤ n →
      st.mach.pc = pc64 0x6001_3dd6#32 →
      st.mach.data.regs.get .a0 = p1 + BitVec.ofNat 32 off →
      st.mach.data.regs.get .a1 = p2 + BitVec.ofNat 32 off →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 rem →
      st.mach.data.regs.get .ra = ra →
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
        (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st'.mach.data.dmem ∧
        (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < rem, b1 (off + i) = b2 (off + i))
  | 0, _, _, hPos, _, _, _, _, _, _, _ => absurd hPos (by omega)
  | rem + 1, off, st, _, hBnd, hPc, hA0, hA1, hA2, hRa, hMem => by
    let m0 : CryptoMem := ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.a0, .ptr 1 p1 (BitVec.ofNat 32 off)), (.a1, .ptr 2 p2 (BitVec.ofNat 32 off)),
       (.a2, .val (BitVec.ofNat 32 (rem + 1))), (.ra, .val ra)]
    let cs0 : CryptoSymState := ⟨0x6001_3dd6#32, r0, m0⟩
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by simp, hA0, rfl⟩
      · exact ⟨by simp, hA1, rfl⟩
      · exact ⟨by simp, hA2, trivial⟩
      · exact ⟨by simp, hRa, trivial⟩
    let eff : BitVec 32 := BitVec.ofNat 32 off + (0 : Int64).toBitVec.setWidth 32
    have hOffMod : eff.toNat = off := by
      dsimp only [eff]
      have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      rw [h0, BitVec.add_zero, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hCond : Nat.blt eff.toNat n = true := by rw [hOffMod]; exact Nat.blt_eq.mpr (by omega)
    let r1 : CryptoRegs := r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))
    have hStep1 : cryptoSymOp 4 (.LBU .a3 ⟨.a0, .int64 0⟩) ⟨0x6001_3dd6#32, r0, m0⟩ =
        some ⟨0x6001_3dda#32, r1, m0⟩ := by
      change (if Nat.blt eff.toNat n then
                some (CryptoSymState.mk 0x6001_3dda#32
                  (r0.set .a3 (.val ((b1 eff.toNat).toBitVec.zeroExtend 32))) m0)
              else none) = _
      rw [hCond, hOffMod]
      exact ite_eq_left rfl
    have hStep2 : cryptoSymOp 4 (.LBU .a4 ⟨.a1, .int64 0⟩) ⟨0x6001_3dda#32, r1, m0⟩ =
        some ⟨0x6001_3dde#32, r1.set .a4 (.val ((b2 off).toBitVec.zeroExtend 32)), m0⟩ := by
      change (if Nat.blt eff.toNat n then
                some (CryptoSymState.mk 0x6001_3dde#32
                  (r1.set .a4 (.val ((b2 eff.toNat).toBitVec.zeroExtend 32))) m0)
              else none) = _
      rw [hCond, hOffMod]
      exact ite_eq_left rfl
    have hLoadRun : cryptoSymTrace tr_memcmp_load cs0 =
        some ⟨0x6001_3dde#32,
              (r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set .a4
                (.val ((b2 off).toBitVec.zeroExtend 32)), m0⟩ :=
      (cryptoSymTrace_cons_some (rest := [(0x6001_3dda#32, 4, .LBU .a4 ⟨.a1, .int64 0⟩)])
        hStep1).trans (cryptoSymTrace_cons_some (rest := []) hStep2)
    obtain ⟨st2, hB2, hLog2, hM2Pc, hM2Regs, hM2Mem⟩ :=
      cryptoSymTrace_sound env tr_memcmp_load chk_memcmp_load ⟨hPc, hAg0, hMem⟩ hLoadRun
    have hPc2 : st2.mach.pc = pc64 0x6001_3dde#32 := hM2Pc
    have hA3 : st2.mach.data.regs.get .a3 = (b1 off).toBitVec.zeroExtend 32 := (hM2Regs .a3).1
    have hA4 : st2.mach.data.regs.get .a4 = (b2 off).toBitVec.zeroExtend 32 := (hM2Regs .a4).1
    have hRa2 : st2.mach.data.regs.get .ra = ra := (hM2Regs .ra).1
    obtain ⟨st3, hBne, hLog3, hPc3, hRegs3, hDmem3⟩ :=
      boot0Step_bne env hPc2 boot0_bne_13dde (by decide)
    by_cases hEqB : b1 off = b2 off
    · have hNeF : (st2.mach.data.regs.get .a3 != st2.mach.data.regs.get .a4) = false := by
        rw [hA3, hA4, hEqB]; exact bne_self_eq_false _
      simp only [hNeF, Bool.false_eq_true, ↓reduceIte] at hPc3
      have hPc3' : st3.mach.pc = pc64 0x6001_3de2#32 := hPc3
      let cs3 : CryptoSymState :=
        ⟨0x6001_3de2#32,
         (r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set .a4
           (.val ((b2 off).toBitVec.zeroExtend 32)), m0⟩
      have hM3 : cs3.Matches frame st3 :=
        ⟨hPc3', by rw [hRegs3]; exact hM2Regs, by rw [hDmem3]; exact hM2Mem⟩
      have hStepOk : (cryptoSymTrace tr_memcmp_step cs3).isSome = true := rfl
      let cs6 := (cryptoSymTrace tr_memcmp_step cs3).get hStepOk
      obtain ⟨st6, hB6, hLog6, hM6Pc, hM6Regs, hM6Mem⟩ :=
        cryptoSymTrace_sound_of_isSome env tr_memcmp_step chk_memcmp_step hM3 hStepOk
      have hPc6 : st6.mach.pc = pc64 0x6001_3de8#32 := hM6Pc
      have hA2_6 : st6.mach.data.regs.get .a2 = BitVec.ofNat 32 rem := by
        rw [(hM6Regs .a2).1]
        change BitVec.ofNat 32 (rem + 1) + (-1 : Int64).toBitVec.setWidth 32 = _
        apply BitVec.eq_of_toNat_eq
        have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
        rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)]
        have : rem + 1 + (2 ^ 32 - 1) = rem + 2 ^ 32 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hA0_6 : st6.mach.data.regs.get .a0 = p1 + BitVec.ofNat 32 (off + 1) := by
        rw [(hM6Regs .a0).1]
        change p1 + (BitVec.ofNat 32 off + (1 : Int64).toBitVec.setWidth 32) = _
        have h1 : (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 := rfl
        rw [h1, ← BitVec.ofNat_add]
      have hA1_6 : st6.mach.data.regs.get .a1 = p2 + BitVec.ofNat 32 (off + 1) := by
        rw [(hM6Regs .a1).1]
        change p2 + (BitVec.ofNat 32 off + (1 : Int64).toBitVec.setWidth 32) = _
        have h1 : (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 := rfl
        rw [h1, ← BitVec.ofNat_add]
      have hRa6 : st6.mach.data.regs.get .ra = ra := (hM6Regs .ra).1
      obtain ⟨st7, hBnez, hLog7, hPc7, hRegs7, hDmem7⟩ :=
        boot0Step_bne env hPc6 boot0_bnez_13de8 (by decide)
      cases rem with
      | zero =>
        have hZero : (st6.mach.data.regs.get .a2 != st6.mach.data.regs.get .x0) = false := by
          rw [hA2_6]; rfl
        simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hPc7
        let cs7 : CryptoSymState := ⟨0x6001_3dea#32, cs6.regs, m0⟩
        have hM7 : cs7.Matches frame st7 :=
          ⟨hPc7, by rw [hRegs7]; exact hM6Regs, by rw [hDmem7]; exact hM6Mem⟩
        have hZOk : (cryptoSymTrace [(0x6001_3dea#32, 2, .ADDI .a0 .x0 (.int64 0))] cs7).isSome =
            true := rfl
        obtain ⟨st8, hB8, hLog8, hM8Pc, hM8Regs, hM8Mem⟩ :=
          cryptoSymTrace_sound_of_isSome env _ tr_memcmp_zero_chk hM7 hZOk
        obtain ⟨st9, hRet, hLog9, hPc9, hRegs9, hDmem9⟩ := boot0Step_ret env hM8Pc
          ((hM8Regs .ra).1.trans (by rfl : (cs6.regs.get .ra).eval = ra)) hRaAl boot0_ret_at_13dec
        refine ⟨_, st9,
                hB2.trans (.step hBne (hB6.trans (.step hBnez
                  (hB8.trans (.step hRet (.refl (cfg := bao1xCfg) st9)))))),
                by rw [hLog9, hLog8, hLog7, hLog6, hLog3, hLog2], hPc9,
                by rw [hRegs9, (hM8Regs .sp).1]; rfl,
                by rw [hDmem9]; exact hM8Mem, ?_⟩
        constructor
        · intro _ i hi; have : i = 0 := by omega
          subst this; simpa using hEqB
        · intro _; rw [hRegs9, (hM8Regs .a0).1]; rfl
      | succ rem' =>
        have hNZ : (st6.mach.data.regs.get .a2 != st6.mach.data.regs.get .x0) = true := by
          rw [hA2_6, bne_iff_ne]
          intro hEq; have := congrArg BitVec.toNat hEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          have h0 : (st6.mach.data.regs.get .x0).toNat = 0 := rfl
          omega
        simp only [hNZ, ↓reduceIte] at hPc7
        have hPc7' : st7.mach.pc = pc64 0x6001_3dd6#32 := hPc7
        obtain ⟨k, stF, hBF, hLogF, hPcF, hSpF, hMemF, hIffF⟩ :=
          memcmp_loop_correct env frame dummy0 p1 p2 n b1 b2 ra hn hRaAl (rem' + 1) (off + 1) st7
            (by omega) (by omega) hPc7' (by rw [hRegs7]; exact hA0_6)
            (by rw [hRegs7]; exact hA1_6) (by rw [hRegs7]; exact hA2_6)
            (by rw [hRegs7]; exact hRa6) (by rw [hDmem7]; exact hM6Mem)
        refine ⟨_, stF, hB2.trans (.step hBne (hB6.trans (.step hBnez hBF))),
                by rw [hLogF, hLog7, hLog6, hLog3, hLog2], hPcF,
                by rw [hSpF, hRegs7, (hM6Regs .sp).1]; rfl, hMemF, ?_⟩
        rw [hIffF]; constructor
        · intro hRest i hi
          cases i with
          | zero => simpa using hEqB
          | succ j =>
            have h := hRest j (by omega)
            rwa [show off + 1 + j = off + (j + 1) by omega] at h
        · intro hAll j hj
          have h := hAll (j + 1) (by omega)
          rwa [show off + (j + 1) = off + 1 + j by omega] at h
    · have hNeT : (st2.mach.data.regs.get .a3 != st2.mach.data.regs.get .a4) = true := by
        rw [hA3, hA4, bne_iff_ne]; intro h; exact hEqB ((u8_zext32_inj _ _).mp h)
      simp only [hNeT, ↓reduceIte] at hPc3
      let cs3 : CryptoSymState :=
        ⟨0x6001_3dee#32,
         (r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set .a4
           (.val ((b2 off).toBitVec.zeroExtend 32)), m0⟩
      have hM3 : cs3.Matches frame st3 :=
        ⟨hPc3, by rw [hRegs3]; exact hM2Regs, by rw [hDmem3]; exact hM2Mem⟩
      have hDOk : (cryptoSymTrace [(0x6001_3dee#32, 4, .SUB .a0 .a3 .a4)] cs3).isSome = true := rfl
      obtain ⟨st4, hB4, hLog4, hM4Pc, hM4Regs, hM4Mem⟩ :=
        cryptoSymTrace_sound_of_isSome env _ tr_memcmp_diff_chk hM3 hDOk
      obtain ⟨st5, hRet, hLog5, hPc5, hRegs5, hDmem5⟩ := boot0Step_ret env hM4Pc
        ((hM4Regs .ra).1.trans (by rfl : (cs3.regs.get .ra).eval = ra)) hRaAl boot0_ret_at_13df2
      have hDiffNZ : st5.mach.data.regs.get .a0 ≠ 0#32 := by
        rw [hRegs5, (hM4Regs .a0).1]
        change (b1 off).toBitVec.zeroExtend 32 - (b2 off).toBitVec.zeroExtend 32 ≠ 0#32
        intro hSub
        have hEqV : (b1 off).toBitVec.zeroExtend 32 = (b2 off).toBitVec.zeroExtend 32 := by
          have := congrArg (· + (b2 off).toBitVec.zeroExtend 32) hSub
          simpa [BitVec.sub_add_cancel] using this
        exact hEqB ((u8_zext32_inj _ _).mp hEqV)
      refine ⟨_, st5, hB2.trans (.step hBne (hB4.trans (.step hRet (.refl (cfg := bao1xCfg) st5)))),
              by rw [hLog5, hLog4, hLog3, hLog2], hPc5,
              by rw [hRegs5, (hM4Regs .sp).1]; rfl,
              by rw [hDmem5]; exact hM4Mem, ?_⟩
      constructor
      · intro h0; exact absurd h0 hDiffNZ
      · intro hAll; exact absurd (by simpa using hAll 0 (by omega)) hEqB

/-- **Universal Inductive Machine-Code Proof of `memcmp` (`0x6001_3dd4..0x6001_3df2`):**
For ALL `n < 2^32`, ALL byte buffers `b1, b2`, and ALL environments `env`, `memcmp`
terminates in `Boot0Steps`, emits zero MMIO, preserves both buffers, returns to `ra`,
and returns **`a0 = 0#32 ↔ ∀ i < n, b1 i = b2 i`** (used by `verify_prehashed` and
`verify_strict` at `0x6000_6ce6` and `0x6001_38be` to compare 32-byte `R` encodings!). -/
public theorem bao1xBoot0_memcmp_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (dummy0 : CryptoRegion)
    (p1 p2 : BitVec 32) (n : Nat) (b1 b2 : Nat → UInt8) (ra : BitVec 32)
    (hn : n < 2 ^ 32) (hPc : st.mach.pc = pc64 PC_MEMCMP)
    (hA0 : st.mach.data.regs.get .a0 = p1) (hA1 : st.mach.data.regs.get .a1 = p2)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hMem : (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st'.mach.data.dmem ∧
      (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < n, b1 i = b2 i) := by
  obtain ⟨st1, hBeqz, hLog1, hPc1, hRegs1, hDmem1⟩ :=
    boot0Step_beq env hPc boot0_beqz_13dd4 (by decide)
  cases n with
  | zero =>
    have hZ : (st.mach.data.regs.get .a2 == st.mach.data.regs.get .x0) = true := by
      rw [hA2]; rfl
    simp only [hZ, ↓reduceIte] at hPc1
    let m0 : CryptoMem := ⟨dummy0, .byte p1 0 b1, .byte p2 0 b2⟩
    let cs1 : CryptoSymState := ⟨0x6001_3dea#32, CryptoRegs.ofRegFile st1.mach.data.regs, m0⟩
    have hM1 : cs1.Matches frame st1 :=
      ⟨hPc1, CryptoRegs.ofRegFile_agrees m0 _, by rw [hDmem1]; exact hMem⟩
    have hZOk : (cryptoSymTrace [(0x6001_3dea#32, 2, .ADDI .a0 .x0 (.int64 0))] cs1).isSome =
        true := rfl
    obtain ⟨st2, hB2, hLog2, hM2Pc, hM2Regs, hM2Mem⟩ :=
      cryptoSymTrace_sound_of_isSome env _ tr_memcmp_zero_chk hM1 hZOk
    obtain ⟨st3, hRet, hLog3, hPc3, hRegs3, hDmem3⟩ := boot0Step_ret env hM2Pc
      ((hM2Regs .ra).1.trans (by change st1.mach.data.regs.get .ra = ra; rw [hRegs1]; exact hRa))
      hRaAl boot0_ret_at_13dec
    refine ⟨_, st3, .step hBeqz (hB2.trans (.step hRet (.refl (cfg := bao1xCfg) st3))),
            by rw [hLog3, hLog2, hLog1], hPc3,
            by rw [hRegs3, (hM2Regs .sp).1]; change st1.mach.data.regs.get .sp = _; rw [hRegs1],
            by rw [hDmem3]; exact hM2Mem, ?_⟩
    exact ⟨fun _ _ hi => absurd hi (by omega), fun _ => by rw [hRegs3, (hM2Regs .a0).1]; rfl⟩
  | succ k =>
    have hNZ : (st.mach.data.regs.get .a2 == st.mach.data.regs.get .x0) = false := by
      rw [hA2, beq_eq_false_iff_ne]
      intro hEq; have := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
      have h0 : (st.mach.data.regs.get .x0).toNat = 0 := rfl
      omega
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte] at hPc1
    obtain ⟨steps, stF, hBF, hLogF, hPcF, hSpF, hMemF, hIffF⟩ :=
      memcmp_loop_correct env frame dummy0 p1 p2 (k + 1) b1 b2 ra hn hRaAl (k + 1) 0 st1
        (by omega) (by omega) hPc1
        (by rw [hRegs1, hA0]; exact (BitVec.add_zero p1).symm)
        (by rw [hRegs1, hA1]; exact (BitVec.add_zero p2).symm)
        (by rw [hRegs1]; exact hA2) (by rw [hRegs1]; exact hRa) (by rw [hDmem1]; exact hMem)
    refine ⟨_, stF, .step hBeqz hBF, by rw [hLogF, hLog1], hPcF,
            by rw [hSpF, hRegs1], hMemF, ?_⟩
    simpa using hIffF

/-! ### 3.5 `FieldElement2625::reduce` (`0x6000_f326..0x6000_f554`, 178 branchless RV32IMC insns) -/

@[expose] public def u64Lo (x : BitVec 64) : BitVec 32 := x.extractLsb' 0 32
@[expose] public def u64Hi (x : BitVec 64) : BitVec 32 := x.extractLsb' 32 32

private theorem u64Lo_toNat (x : BitVec 64) : (u64Lo x).toNat = x.toNat % 2 ^ 32 := by
  unfold u64Lo; simp [BitVec.extractLsb'_toNat]

private theorem u64Hi_toNat (x : BitVec 64) : (u64Hi x).toNat = x.toNat / 2 ^ 32 := by
  unfold u64Hi; simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

private theorem u64_shr_lo (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Lo x).ushiftRight k ||| (u64Hi x <<< (32 - k)) = u64Lo (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or]
  change ((u64Lo x >>> k).getLsbD i || (u64Hi x <<< (32 - k)).getLsbD i) =
      (u64Lo (x >>> k)).getLsbD i
  unfold u64Lo u64Hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases hlt : i < 32 - k
  · simp [hlt, show k + i < 32 by omega, show k + i < 64 by omega]
  · simp [hlt, show ¬(k + i < 32) by omega,
          show i - (32 - k) < 32 by omega, show 32 + (i - (32 - k)) = k + i by omega,
          show k + i < 64 by omega]

private theorem u64_shr_lo' (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Hi x <<< (32 - k)) ||| (u64Lo x).ushiftRight k = u64Lo (x.ushiftRight k) := by
  rw [BitVec.or_comm]; exact u64_shr_lo x k hk hk32

private theorem u64_shr_hi (x : BitVec 64) (k : Nat) (_hk32 : k < 32) :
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

private theorem u64_add_lo (x y : BitVec 64) : u64Lo x + u64Lo y = u64Lo (x + y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, u64Lo_toNat, u64Lo_toNat, u64Lo_toNat, BitVec.toNat_add]
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem u64_add_hi (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi x + u64Hi y) =
      u64Hi (x + y) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hlo : (u64Lo x + u64Lo y).toNat = (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) % 2 ^ 32 := by
    rw [BitVec.toNat_add, u64Lo_toNat, u64Lo_toNat]
  have hult : (u64Lo x + u64Lo y).ult (u64Lo x) =
      decide (2 ^ 32 ≤ x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) := by
    change decide ((u64Lo x + u64Lo y).toNat < (u64Lo x).toNat) = _
    rw [hlo, u64Lo_toNat]
    by_cases hc : 2 ^ 32 ≤ x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32
    · have h1 : (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) % 2 ^ 32 < x.toNat % 2 ^ 32 := by
        have hm1 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hm2 : y.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hsub : x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32 =
            (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32 - 2 ^ 32) + 2 ^ 32 := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [decide_eq_true h1, decide_eq_true hc]
    · have h1 : ¬((x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) % 2 ^ 32 < x.toNat % 2 ^ 32) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [decide_eq_false h1, decide_eq_false hc]
  rw [hult, BitVec.toNat_add, BitVec.toNat_add, u64Hi_toNat, u64Hi_toNat, u64Hi_toNat,
      BitVec.toNat_add]
  by_cases hc : 2 ^ 32 ≤ x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32 <;> simp only [hc, decide_true,
    decide_false, ↓reduceIte, Bool.false_eq_true, BitVec.toNat_ofNat] <;> omega

private theorem u64_add_hi_r (x y : BitVec 64) :
    (u64Hi x + u64Hi y) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm]; exact u64_add_hi x y

private theorem u64_add_hi_c (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo y) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm x y, BitVec.add_comm (u64Lo x) (u64Lo y)]; exact u64_add_hi y x

private theorem u64_mul_lo (x : BitVec 64) (c : BitVec 32) :
    u64Lo x * c = u64Lo (x * c.zeroExtend 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, u64Lo_toNat, u64Lo_toNat, BitVec.toNat_mul]
  have hc : (c.zeroExtend 64).toNat = c.toNat := by
    change (c.setWidth 64).toNat = c.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [hc, Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem u64_mul_hi (x : BitVec 64) (c : BitVec 32) :
    u64Hi x * c + rvMulhu (u64Lo x) c = u64Hi (x * c.zeroExtend 64) := by
  apply BitVec.eq_of_toNat_eq
  have hc : (c.zeroExtend 64).toNat = c.toNat := by
    change (c.setWidth 64).toNat = c.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
  have hmulhu : (rvMulhu (u64Lo x) c).toNat = ((x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 := by
    have h0 : rvMulhu (u64Lo x) c = u64Hi ((u64Lo x).zeroExtend 64 * c.zeroExtend 64) := rfl
    rw [h0, u64Hi_toNat, BitVec.toNat_mul, hc]
    have hlo : ((u64Lo x).zeroExtend 64).toNat = x.toNat % 2 ^ 32 := by
      change ((u64Lo x).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, u64Lo_toNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [hlo, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) c.isLt) (by decide))]
  rw [BitVec.toNat_add, BitVec.toNat_mul, u64Hi_toNat, u64Hi_toNat, BitVec.toNat_mul, hc, hmulhu]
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

private theorem u64_and_mask (x : BitVec 64) (m : BitVec 32) :
    u64Lo x &&& m = u64Lo (x &&& m.zeroExtend 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Lo
  change ((x.extractLsb' 0 32) &&& m).getLsbD i = ((x &&& m.setWidth 64).extractLsb' 0 32).getLsbD i
  simp [hi, show i < 64 by omega]

private theorem u64_and_mask_hi (x : BitVec 64) (m : BitVec 32) :
    u64Hi (x &&& m.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Hi
  change ((x &&& m.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

/-- Pure functional specification of `curve25519-dalek` `FieldElement2625::reduce`
(12 carry propagations + `19 * c9` wrap-around mod `2^255 - 19`). -/
public def dalekReduceSpec (L : Fin 10 → BitVec 64) : Fin 10 → BitVec 32 :=
  let m26 : BitVec 64 := 0x03ffffff#64
  let m25 : BitVec 64 := 0x01ffffff#64
  let l0_0 := L ⟨0, by decide⟩; let l1_0 := L ⟨1, by decide⟩; let l2_0 := L ⟨2, by decide⟩
  let l3_0 := L ⟨3, by decide⟩; let l4_0 := L ⟨4, by decide⟩; let l5_0 := L ⟨5, by decide⟩
  let l6_0 := L ⟨6, by decide⟩; let l7_0 := L ⟨7, by decide⟩; let l8_0 := L ⟨8, by decide⟩
  let l9_0 := L ⟨9, by decide⟩
  let l0_1 := l0_0 &&& m26; let l1_1 := l1_0 + l0_0.ushiftRight 26
  let l4_1 := l4_0 &&& m26; let l5_1 := l5_0 + l4_0.ushiftRight 26
  let l1_2 := l1_1 &&& m25; let l2_1 := l2_0 + l1_1.ushiftRight 25
  let l5_2 := l5_1 &&& m25; let l6_1 := l6_0 + l5_1.ushiftRight 25
  let l2_2 := l2_1 &&& m26; let l3_1 := l3_0 + l2_1.ushiftRight 26
  let l6_2 := l6_1 &&& m26; let l7_1 := l7_0 + l6_1.ushiftRight 26
  let l3_2 := l3_1 &&& m25; let l4_2 := l4_1 + l3_1.ushiftRight 25
  let l7_2 := l7_1 &&& m25; let l8_1 := l8_0 + l7_1.ushiftRight 25
  let l4_3 := l4_2 &&& m26; let l5_3 := l5_2 + l4_2.ushiftRight 26
  let l8_2 := l8_1 &&& m26; let l9_1 := l9_0 + l8_1.ushiftRight 26
  let l9_2 := l9_1 &&& m25; let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  let l0_3 := l0_2 &&& m26; let l1_3 := l1_2 + l0_2.ushiftRight 26
  fun i => match i.val with
  | 0 => u64Lo l0_3 | 1 => u64Lo l1_3 | 2 => u64Lo l2_2 | 3 => u64Lo l3_2 | 4 => u64Lo l4_3
  | 5 => u64Lo l5_3 | 6 => u64Lo l6_2 | 7 => u64Lo l7_2 | 8 => u64Lo l8_2 | _ => u64Lo l9_2

private theorem bv64_and_m26_toNat (x : BitVec 64) :
    (x &&& 0x03ffffff#64).toNat = x.toNat % 2 ^ 26 := by
  have hm : (0x03ffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 26 - 1) := rfl
  rw [hm, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 64 (2 ^ 26 - 1)).toNat = 2 ^ 26 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_and_m25_toNat (x : BitVec 64) :
    (x &&& 0x01ffffff#64).toNat = x.toNat % 2 ^ 25 := by
  have hm : (0x01ffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 25 - 1) := rfl
  rw [hm, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 64 (2 ^ 25 - 1)).toNat = 2 ^ 25 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr_toNat (x : BitVec 64) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem carry_preserves (x y k : Nat) :
    x % 2 ^ k + (y + x / 2 ^ k) * 2 ^ k = x + y * 2 ^ k := by
  have h := Nat.div_add_mod x (2 ^ k)
  rw [Nat.add_mul, Nat.mul_comm (x / 2 ^ k) (2 ^ k)]; omega

private theorem carry_add26_lt61 {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 61) :
    a + b / 2 ^ 26 < 2 ^ 61 := by omega

private theorem carry_add25_lt61 {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 61) :
    a + b / 2 ^ 25 < 2 ^ 61 := by omega

private theorem carry_mod_add_lt37 {a b : Nat} (hb : b < 2 ^ 61) :
    a % 2 ^ 26 + b / 2 ^ 25 < 2 ^ 37 := by
  have hm := Nat.mod_lt a (by decide : 0 < 2 ^ 26); omega

private theorem carry_mod25_add_lt26 {a b : Nat} (hb : b < 2 ^ 42) :
    a % 2 ^ 25 + b / 2 ^ 26 < 2 ^ 26 := by
  have hm := Nat.mod_lt a (by decide : 0 < 2 ^ 25); omega

private theorem carry_wrap19_lt42 {a b : Nat} (hb : b < 2 ^ 61) :
    a % 2 ^ 26 + b / 2 ^ 25 * 19 < 2 ^ 42 := by
  have hm := Nat.mod_lt a (by decide : 0 < 2 ^ 26); omega

private theorem reduce_telescope
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 c k19
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
     x1 x2 x3 x4 x5 x6 x7 x8 x9 n0m x1m x4m x5m : Nat}
    (hc9 : a9 + c = x9)
    (hs89 : a8 + x9 = x8 + b9) (hs78 : a7 + x8 = x7 + b8) (hs67 : a6 + x7 = x6 + b7)
    (hs45 : a4 + a5 = x4 + x5m) (hs56 : x5m + x6 = x5 + b6)
    (hs34 : a3 + x4 = x3 + x4m) (hs40 : x4m + x5 = b4 + b5)
    (hs23 : a2 + x3 = x2 + b3) (heq0 : a0 + a1 = n0m + x1m + k19)
    (hs12 : x1m + x2 = x1 + b2) (hs01 : n0m + x1 = b0 + b1) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) + c =
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) + k19 := by
  have h69 : a6 + a7 + a8 + a9 + c = x6 + b7 + b8 + b9 := by omega
  have h36 : a3 + a4 + a5 + x6 = x3 + b4 + b5 + b6 := by omega
  have h03 : a0 + a1 + a2 + x3 = b0 + b1 + b2 + b3 + k19 := by omega
  omega

private theorem mod_p25519_of_wrap (p A B c : Nat) (hpos : 0 < p) (hp : 2 ^ 255 = p + 19)
    (hEq : A + c * 2 ^ 255 = B + 19 * c) : A % p = B % p := by
  have hA : (A + c * p + 19 * c) % p = (B + 19 * c) % p := by
    rw [← hEq, hp, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm c 19]
  rw [Nat.add_right_comm A (c * p) (19 * c), Nat.add_mul_mod_self_right] at hA
  have h1' : (A % p + (19 * c) % p) % p = (B % p + (19 * c) % p) % p := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact hA
  have hCancel : ∀ a b d, a < p → b < p → d < p → (a + d) % p = (b + d) % p → a = b := by
    intro a b d ha hb hd he
    by_cases c1 : a + d < p <;> by_cases c2 : b + d < p
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at he; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at he; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt c2] at he; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
  exact hCancel _ _ _ (Nat.mod_lt A hpos) (Nat.mod_lt B hpos) (Nat.mod_lt (19 * c) hpos) h1'

/-- **Pure Algebraic Soundness of `dalekReduceSpec` (`<= std3`):**
For ALL 10-limb 64-bit inputs with `∀ i, (L i).toNat < 2 ^ 60`, `dalekReduceSpec L` is exact
modulo `p25519 = 2 ^ 255 - 19`, and every output limb fits cleanly within `< 2 ^ 26`! -/
public theorem dalekReduceSpec_mod_p25519 (L : Fin 10 → BitVec 64)
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 60) :
    fe2625Val (dalekReduceSpec L) % p25519 = fe2625Val64 L % p25519 ∧
    ∀ i : Fin 10, (dalekReduceSpec L i).toNat < 2 ^ 26 := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩; let l8 := L ⟨8, by decide⟩
  let l9 := L ⟨9, by decide⟩
  let b1_1 := l1 + l0.ushiftRight 26; let b5_1 := l5 + l4.ushiftRight 26
  let b2_1 := l2 + b1_1.ushiftRight 25; let b6_1 := l6 + b5_1.ushiftRight 25
  let b3_1 := l3 + b2_1.ushiftRight 26; let b7_1 := l7 + b6_1.ushiftRight 26
  let b4_2 := (l4 &&& 0x03ffffff#64) + b3_1.ushiftRight 25
  let b8_1 := l8 + b7_1.ushiftRight 25
  let b5_3 := (b5_1 &&& 0x01ffffff#64) + b4_2.ushiftRight 26
  let b9_1 := l9 + b8_1.ushiftRight 26
  let b0_2 := (l0 &&& 0x03ffffff#64) + b9_1.ushiftRight 25 * 19#64
  let b1_3 := (b1_1 &&& 0x01ffffff#64) + b0_2.ushiftRight 26
  let n0 := l0.toNat; let n1 := l1.toNat; let n2 := l2.toNat; let n3 := l3.toNat
  let n4 := l4.toNat; let n5 := l5.toNat; let n6 := l6.toNat; let n7 := l7.toNat
  let n8 := l8.toNat; let n9 := l9.toNat
  have b0 : n0 < 2 ^ 60 := hBnd ⟨0, by decide⟩; have b1 : n1 < 2 ^ 60 := hBnd ⟨1, by decide⟩
  have b2 : n2 < 2 ^ 60 := hBnd ⟨2, by decide⟩; have b3 : n3 < 2 ^ 60 := hBnd ⟨3, by decide⟩
  have b4 : n4 < 2 ^ 60 := hBnd ⟨4, by decide⟩; have b5 : n5 < 2 ^ 60 := hBnd ⟨5, by decide⟩
  have b6 : n6 < 2 ^ 60 := hBnd ⟨6, by decide⟩; have b7 : n7 < 2 ^ 60 := hBnd ⟨7, by decide⟩
  have b8 : n8 < 2 ^ 60 := hBnd ⟨8, by decide⟩; have b9 : n9 < 2 ^ 60 := hBnd ⟨9, by decide⟩
  let m1_1 := n1 + n0 / 2 ^ 26; let m5_1 := n5 + n4 / 2 ^ 26
  let m2_1 := n2 + m1_1 / 2 ^ 25; let m6_1 := n6 + m5_1 / 2 ^ 25
  let m3_1 := n3 + m2_1 / 2 ^ 26; let m7_1 := n7 + m6_1 / 2 ^ 26
  let m4_2 := n4 % 2 ^ 26 + m3_1 / 2 ^ 25; let m8_1 := n8 + m7_1 / 2 ^ 25
  let m5_3 := m5_1 % 2 ^ 25 + m4_2 / 2 ^ 26; let m9_1 := n9 + m8_1 / 2 ^ 26
  let m0_2 := n0 % 2 ^ 26 + m9_1 / 2 ^ 25 * 19; let m1_3 := m1_1 % 2 ^ 25 + m0_2 / 2 ^ 26
  have u1_1 : m1_1 < 2 ^ 61 := carry_add26_lt61 b1 (Nat.lt_trans b0 (by decide : 2 ^ 60 < 2 ^ 61))
  have u5_1 : m5_1 < 2 ^ 61 := carry_add26_lt61 b5 (Nat.lt_trans b4 (by decide : 2 ^ 60 < 2 ^ 61))
  have u2_1 : m2_1 < 2 ^ 61 := carry_add25_lt61 b2 u1_1
  have u6_1 : m6_1 < 2 ^ 61 := carry_add25_lt61 b6 u5_1
  have u3_1 : m3_1 < 2 ^ 61 := carry_add26_lt61 b3 u2_1
  have u7_1 : m7_1 < 2 ^ 61 := carry_add26_lt61 b7 u6_1
  have u4_2 : m4_2 < 2 ^ 37 := carry_mod_add_lt37 u3_1
  have u8_1 : m8_1 < 2 ^ 61 := carry_add25_lt61 b8 u7_1
  have u5_3 : m5_3 < 2 ^ 26 :=
    carry_mod25_add_lt26 (Nat.lt_trans u4_2 (by decide : 2 ^ 37 < 2 ^ 42))
  have u9_1 : m9_1 < 2 ^ 61 := carry_add26_lt61 b9 u8_1
  have u0_2 : m0_2 < 2 ^ 42 := carry_wrap19_lt42 u9_1
  have u1_3 : m1_3 < 2 ^ 26 := carry_mod25_add_lt26 u0_2
  have lt64 : ∀ {x}, x < 2 ^ 61 → x < 2 ^ 64 := fun h => Nat.lt_trans h (by decide)
  have lt32 : ∀ {x}, x < 2 ^ 26 → x < 2 ^ 32 := fun h => Nat.lt_trans h (by decide)
  have h1_1 : b1_1.toNat = m1_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, Nat.mod_eq_of_lt (lt64 u1_1)]
  have h5_1 : b5_1.toNat = m5_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, Nat.mod_eq_of_lt (lt64 u5_1)]
  have h2_1 : b2_1.toNat = m2_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, h1_1, Nat.mod_eq_of_lt (lt64 u2_1)]
  have h6_1 : b6_1.toNat = m6_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, h5_1, Nat.mod_eq_of_lt (lt64 u6_1)]
  have h3_1 : b3_1.toNat = m3_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, h2_1, Nat.mod_eq_of_lt (lt64 u3_1)]
  have h7_1 : b7_1.toNat = m7_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, h6_1, Nat.mod_eq_of_lt (lt64 u7_1)]
  have h4_2 : b4_2.toNat = m4_2 := by
    rw [BitVec.toNat_add, bv64_and_m26_toNat, bv64_shr_toNat, h3_1,
        Nat.mod_eq_of_lt (Nat.lt_trans u4_2 (by decide : 2 ^ 37 < 2 ^ 64))]
  have h8_1 : b8_1.toNat = m8_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, h7_1, Nat.mod_eq_of_lt (lt64 u8_1)]
  have h5_3 : b5_3.toNat = m5_3 := by
    rw [BitVec.toNat_add, bv64_and_m25_toNat, h5_1, bv64_shr_toNat, h4_2,
        Nat.mod_eq_of_lt (Nat.lt_trans u5_3 (by decide : 2 ^ 26 < 2 ^ 64))]
  have h9_1 : b9_1.toNat = m9_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat, h8_1, Nat.mod_eq_of_lt (lt64 u9_1)]
  have h0_2 : b0_2.toNat = m0_2 := by
    have h19 : (19#64 : BitVec 64).toNat = 19 := rfl
    have hu64 : m0_2 < 2 ^ 64 := Nat.lt_trans u0_2 (by decide : 2 ^ 42 < 2 ^ 64)
    have hmul : m9_1 / 2 ^ 25 * 19 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left (m9_1 / 2 ^ 25 * 19) (n0 % 2 ^ 26)) hu64
    rw [BitVec.toNat_add, bv64_and_m26_toNat, BitVec.toNat_mul, bv64_shr_toNat, h9_1, h19,
        Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hu64]
  have h1_3 : b1_3.toNat = m1_3 := by
    rw [BitVec.toNat_add, bv64_and_m25_toNat, h1_1, bv64_shr_toNat, h0_2,
        Nat.mod_eq_of_lt (Nat.lt_trans u1_3 (by decide : 2 ^ 26 < 2 ^ 64))]
  have mod26_lt32 : ∀ x, x % 2 ^ 26 < 2 ^ 32 := fun x =>
    Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 2 ^ 26)) (by decide)
  have mod25_lt32 : ∀ x, x % 2 ^ 25 < 2 ^ 32 := fun x =>
    Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 2 ^ 25)) (by decide)
  have o0 : (dalekReduceSpec L ⟨0, by decide⟩).toNat = m0_2 % 2 ^ 26 := by
    change (u64Lo (b0_2 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m26_toNat, h0_2, Nat.mod_eq_of_lt (mod26_lt32 _)]
  have o1 : (dalekReduceSpec L ⟨1, by decide⟩).toNat = m1_3 := by
    change (u64Lo b1_3).toNat = _; rw [u64Lo_toNat, h1_3, Nat.mod_eq_of_lt (lt32 u1_3)]
  have o2 : (dalekReduceSpec L ⟨2, by decide⟩).toNat = m2_1 % 2 ^ 26 := by
    change (u64Lo (b2_1 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m26_toNat, h2_1, Nat.mod_eq_of_lt (mod26_lt32 _)]
  have o3 : (dalekReduceSpec L ⟨3, by decide⟩).toNat = m3_1 % 2 ^ 25 := by
    change (u64Lo (b3_1 &&& 0x01ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m25_toNat, h3_1, Nat.mod_eq_of_lt (mod25_lt32 _)]
  have o4 : (dalekReduceSpec L ⟨4, by decide⟩).toNat = m4_2 % 2 ^ 26 := by
    change (u64Lo (b4_2 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m26_toNat, h4_2, Nat.mod_eq_of_lt (mod26_lt32 _)]
  have o5 : (dalekReduceSpec L ⟨5, by decide⟩).toNat = m5_3 := by
    change (u64Lo b5_3).toNat = _; rw [u64Lo_toNat, h5_3, Nat.mod_eq_of_lt (lt32 u5_3)]
  have o6 : (dalekReduceSpec L ⟨6, by decide⟩).toNat = m6_1 % 2 ^ 26 := by
    change (u64Lo (b6_1 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m26_toNat, h6_1, Nat.mod_eq_of_lt (mod26_lt32 _)]
  have o7 : (dalekReduceSpec L ⟨7, by decide⟩).toNat = m7_1 % 2 ^ 25 := by
    change (u64Lo (b7_1 &&& 0x01ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m25_toNat, h7_1, Nat.mod_eq_of_lt (mod25_lt32 _)]
  have o8 : (dalekReduceSpec L ⟨8, by decide⟩).toNat = m8_1 % 2 ^ 26 := by
    change (u64Lo (b8_1 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m26_toNat, h8_1, Nat.mod_eq_of_lt (mod26_lt32 _)]
  have o9 : (dalekReduceSpec L ⟨9, by decide⟩).toNat = m9_1 % 2 ^ 25 := by
    change (u64Lo (b9_1 &&& 0x01ffffff#64)).toNat = _
    rw [u64Lo_toNat, bv64_and_m25_toNat, h9_1, Nat.mod_eq_of_lt (mod25_lt32 _)]
  constructor
  · unfold fe2625Val fe2625Val64
    rw [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
    have hNoSub :
        (m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 + m2_1 % 2 ^ 26 * 2 ^ 51 + m3_1 % 2 ^ 25 * 2 ^ 77 +
         m4_2 % 2 ^ 26 * 2 ^ 102 + m5_3 * 2 ^ 128 + m6_1 % 2 ^ 26 * 2 ^ 153 +
         m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230) +
        (m9_1 / 2 ^ 25) * 2 ^ 255 =
        (n0 + n1 * 2 ^ 26 + n2 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 +
         n6 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230) + 19 * (m9_1 / 2 ^ 25) := by
      have c9 : m9_1 % 2 ^ 25 * 2 ^ 230 + m9_1 / 2 ^ 25 * 2 ^ 255 = m9_1 * 2 ^ 230 := by
        have := Nat.div_add_mod m9_1 (2 ^ 25)
        have hp : (2 : Nat) ^ 255 = 2 ^ 25 * 2 ^ 230 := by decide
        rw [hp, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (m9_1 / 2 ^ 25) (2 ^ 25),
            Nat.add_comm (m9_1 % 2 ^ 25) _, this]
      have eq0 : m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 =
          n0 % 2 ^ 26 + m1_1 % 2 ^ 25 * 2 ^ 26 + 19 * (m9_1 / 2 ^ 25) := by
        have c0 : m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 = m0_2 + m1_1 % 2 ^ 25 * 2 ^ 26 :=
          carry_preserves m0_2 (m1_1 % 2 ^ 25) 26
        rw [c0]; dsimp only [m0_2]
        rw [Nat.mul_comm (m9_1 / 2 ^ 25) 19, Nat.add_right_comm]
      have hScale : ∀ (x y k s : Nat),
          x % 2 ^ k * 2 ^ s + (y + x / 2 ^ k) * 2 ^ (k + s) = x * 2 ^ s + y * 2 ^ (k + s) := by
        intro x y k s
        calc x % 2 ^ k * 2 ^ s + (y + x / 2 ^ k) * 2 ^ (k + s)
            = (x % 2 ^ k + (y + x / 2 ^ k) * 2 ^ k) * 2 ^ s := by
                rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
          _ = (x + y * 2 ^ k) * 2 ^ s := by rw [carry_preserves]
          _ = x * 2 ^ s + y * 2 ^ (k + s) := by rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      exact reduce_telescope c9 (hScale m8_1 n9 26 204) (hScale m7_1 n8 25 179)
        (hScale m6_1 n7 26 153) (hScale m4_2 (m5_1 % 2 ^ 25) 26 102) (hScale m5_1 n6 25 128)
        (hScale m3_1 (n4 % 2 ^ 26) 25 77) (hScale n4 n5 26 102) (hScale m2_1 n3 26 51)
        eq0 (hScale m1_1 n2 25 26) (carry_preserves n0 n1 26)
    exact mod_p25519_of_wrap p25519 _ _ (m9_1 / 2 ^ 25) p25519_pos (by decide) hNoSub
  · intro ⟨i, hi⟩
    match i with
    | 0 => rw [o0]; exact Nat.mod_lt _ (by decide)
    | 1 => rw [o1]; exact u1_3
    | 2 => rw [o2]; exact Nat.mod_lt _ (by decide)
    | 3 => rw [o3]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    | 4 => rw [o4]; exact Nat.mod_lt _ (by decide)
    | 5 => rw [o5]; exact u5_3
    | 6 => rw [o6]; exact Nat.mod_lt _ (by decide)
    | 7 => rw [o7]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    | 8 => rw [o8]; exact Nat.mod_lt _ (by decide)
    | 9 => rw [o9]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

/-- Tight radix-`25.5` output limb bound (`even < 2 ^ 26`, `odd < 3 * 2 ^ 24`) for
`dalekReduceSpec L`, unconditional for all `L : Fin 10 → BitVec 64`. -/
public theorem dalekReduceSpec_tight (L : Fin 10 → BitVec 64) :
    ∀ i : Fin 10, (dalekReduceSpec L i).toNat < if i.val % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24 := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩; let l8 := L ⟨8, by decide⟩
  let l9 := L ⟨9, by decide⟩
  let b1_1 := l1 + l0.ushiftRight 26; let b5_1 := l5 + l4.ushiftRight 26
  let b2_1 := l2 + b1_1.ushiftRight 25; let b6_1 := l6 + b5_1.ushiftRight 25
  let b3_1 := l3 + b2_1.ushiftRight 26; let b7_1 := l7 + b6_1.ushiftRight 26
  let b4_2 := (l4 &&& 0x03ffffff#64) + b3_1.ushiftRight 25
  let b8_1 := l8 + b7_1.ushiftRight 25; let b9_1 := l9 + b8_1.ushiftRight 26
  let b0_2 := (l0 &&& 0x03ffffff#64) + b9_1.ushiftRight 25 * 19#64
  have h26 : ∀ x : BitVec 64, (u64Lo (x &&& 0x03ffffff#64)).toNat < 2 ^ 26 := fun x => by
    rw [u64Lo_toNat, bv64_and_m26_toNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_lt _ (by decide)
  have h25 : ∀ x : BitVec 64, (u64Lo (x &&& 0x01ffffff#64)).toNat < 3 * 2 ^ 24 := fun x => by
    rw [u64Lo_toNat, bv64_and_m25_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hAdd : ∀ x y : BitVec 64, y.toNat < 2 ^ 44 →
      (u64Lo ((x &&& 0x01ffffff#64) + y.ushiftRight 26)).toNat < 3 * 2 ^ 24 := fun x y hy => by
    rw [u64Lo_toNat, BitVec.toNat_add, bv64_and_m25_toNat, bv64_shr_toNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb42 : b4_2.toNat < 2 ^ 44 := by
    have h3 : (b3_1.ushiftRight 25).toNat < 2 ^ 39 := by
      rw [bv64_shr_toNat]; have := b3_1.isLt; omega
    rw [BitVec.toNat_add, bv64_and_m26_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hb02 : b0_2.toNat < 2 ^ 44 := by
    have h9 : (b9_1.ushiftRight 25).toNat < 2 ^ 39 := by
      rw [bv64_shr_toNat]; have := b9_1.isLt; omega
    have hm : (b9_1.ushiftRight 25 * 19#64).toNat < 19 * 2 ^ 39 := by
      rw [BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, bv64_and_m26_toNat, Nat.mod_eq_of_lt (by omega)]; omega
  intro ⟨k, hk⟩; dsimp only
  by_cases h : k = 0; · subst h; rw [ite_eq_left rfl]; exact h26 b0_2
  by_cases h : k = 1; · subst h; rw [ite_eq_right (by decide)]; exact hAdd b1_1 b0_2 hb02
  by_cases h : k = 2; · subst h; rw [ite_eq_left rfl]; exact h26 b2_1
  by_cases h : k = 3; · subst h; rw [ite_eq_right (by decide)]; exact h25 b3_1
  by_cases h : k = 4; · subst h; rw [ite_eq_left rfl]; exact h26 b4_2
  by_cases h : k = 5; · subst h; rw [ite_eq_right (by decide)]; exact hAdd b5_1 b4_2 hb42
  by_cases h : k = 6; · subst h; rw [ite_eq_left rfl]; exact h26 b6_1
  by_cases h : k = 7; · subst h; rw [ite_eq_right (by decide)]; exact h25 b7_1
  by_cases h : k = 8; · subst h; rw [ite_eq_left rfl]; exact h26 b8_1
  have h : k = 9 := by omega
  subst h; rw [ite_eq_right (by decide)]; exact h25 b9_1

private theorem u64_and_m26 (x : BitVec 64) :
    u64Lo x &&& 0x03ffffff#32 = u64Lo (x &&& 0x03ffffff#64) :=
  u64_and_mask x 0x03ffffff#32

private theorem u64_and_m25 (x : BitVec 64) :
    u64Lo x &&& 0x01ffffff#32 = u64Lo (x &&& 0x01ffffff#64) :=
  u64_and_mask x 0x01ffffff#32

private theorem u64_and_m26_hi (x : BitVec 64) : u64Hi (x &&& 0x03ffffff#64) = 0#32 :=
  u64_and_mask_hi x 0x03ffffff#32

private theorem boot0CheckTrace_split :
    ∀ (tr : List (BitVec 32 × Nat × Operation)) (k : Nat),
      boot0CheckTrace tr → boot0CheckTrace (tr.take k) ∧ boot0CheckTrace (tr.drop k)
  | [], k, _ => by cases k <;> exact ⟨trivial, trivial⟩
  | _ :: _, 0, h => ⟨trivial, h⟩
  | _ :: rest, k + 1, ⟨h1, h2⟩ =>
    let ⟨ht, hd⟩ := boot0CheckTrace_split rest k h2
    ⟨⟨h1, ht⟩, hd⟩

private theorem u64_add_hi_comm_sum (x y : BitVec 64) :
    (u64Hi y + u64Hi x) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi y) (u64Hi x)]; exact u64_add_hi_r x y

private theorem u64_add_hi_comm_inner (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi y) (u64Hi x)]; exact u64_add_hi x y

private structure ReduceHdr where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  ra : BitVec 32
  hi : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

private structure ReduceMemMeta where
  r0B : BitVec 32
  r0S : Nat
  r0K : Bool
  r1  : CryptoRegion
  r2  : CryptoRegion
  stk : List (BitVec 32)

private structure ReduceC1RegsA where
  t0 : BitVec 32
  a4 : BitVec 32
  a2 : BitVec 32
  t1 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t4 : BitVec 32
  t2 : BitVec 32
  s2 : BitVec 32
  t5 : BitVec 32

private structure ReduceC1RegsB where
  s0 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s4 : BitVec 32

private structure ReduceCkpt1 where
  hdr : ReduceHdr
  rA  : ReduceC1RegsA
  rB  : ReduceC1RegsB
  mem : ReduceMemMeta

private structure ReduceC2aRegs where
  t0 : BitVec 32
  t1 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  s2 : BitVec 32
  t5 : BitVec 32
  s6 : BitVec 32
  s4 : BitVec 32
  t2 : BitVec 32
  a2 : BitVec 32
  s0 : BitVec 32

private structure ReduceCkpt2a where
  hdr : ReduceHdr
  rA  : ReduceC2aRegs
  t6  : BitVec 32
  a5  : BitVec 32
  a3  : BitVec 32
  mem : CryptoMem

private structure ReduceC2bRegs where
  t0 : BitVec 32
  t1 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t2 : BitVec 32
  t6 : BitVec 32
  s5 : BitVec 32
  a2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  t3 : BitVec 32
  t4 : BitVec 32

private structure ReduceCkpt2b where
  hdr : ReduceHdr
  r   : ReduceC2bRegs
  mem : CryptoMem

private structure ReduceC3Regs where
  a4 : BitVec 32
  t5 : BitVec 32
  t4 : BitVec 32
  a7 : BitVec 32
  a6 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32
  a5 : BitVec 32
  t2 : BitVec 32
  s0 : BitVec 32

private structure ReduceC3Mem where
  r0  : CryptoRegion
  r1B : BitVec 32
  r1S : Nat
  r1K : Bool
  r2B : BitVec 32
  r2S : Nat
  r2K : Bool
  out : List (BitVec 32)

private structure ReduceCkpt3 where
  hdr : ReduceHdr
  r   : ReduceC3Regs
  mem : ReduceC3Mem

private structure ReduceCkpt4 where
  pc  : BitVec 32
  sp  : BitVec 32
  ra  : BitVec 32
  cal : List (BitVec 32)
  r0  : CryptoRegion
  r1B : BitVec 32
  r1S : Nat
  r1K : Bool
  r2B : BitVec 32
  r2S : Nat
  r2K : Bool
  out : List (BitVec 32)

private theorem fe2625_reduce_chunks12 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.word pOut 10 outInit)
      (.word pIn 20 inW)).Matches frame st.mach.data.dmem) :
    let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
    let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
    let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
    let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
    let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
    let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
    ∃ (st2b : MmioState 32) (stackW1 : Nat → BitVec 32),
      Boot0Steps env 79 st st2b ∧ st2b.mmioLog = st.mmioLog ∧
      st2b.mach.pc = pc64 0x6000_f41c#32 ∧
      (CryptoMem.mk (.word spBase 8 stackW1) (.word pOut 10 outInit)
        (.word pIn 20 inW)).Matches frame st2b.mach.data.dmem ∧
      (List.range 8).map stackW1 =
        [st.mach.data.regs.get .s7, st.mach.data.regs.get .s6, st.mach.data.regs.get .s5,
         st.mach.data.regs.get .s4, st.mach.data.regs.get .s3, st.mach.data.regs.get .s2,
         st.mach.data.regs.get .s1, st.mach.data.regs.get .s0] ∧
      st2b.mach.data.regs.get .sp = spBase + 0#32 ∧
      st2b.mach.data.regs.get .a0 = pOut + 0#32 ∧
      st2b.mach.data.regs.get .a1 = pIn + 0#32 ∧
      st2b.mach.data.regs.get .ra = ra ∧
      st2b.mach.data.regs.get .t0 = u64Lo l1_1 ∧ st2b.mach.data.regs.get .t1 = u64Lo l5_1 ∧
      st2b.mach.data.regs.get .a6 = u64Lo l0 ∧ st2b.mach.data.regs.get .a7 = u64Lo l4 ∧
      st2b.mach.data.regs.get .t2 = u64Lo l2_1 ∧ st2b.mach.data.regs.get .t6 = u64Lo l6_1 ∧
      st2b.mach.data.regs.get .s5 = u64Lo l3_1 ∧ st2b.mach.data.regs.get .a2 = u64Hi l3_1 ∧
      st2b.mach.data.regs.get .s3 = u64Lo l7_1 ∧ st2b.mach.data.regs.get .s4 = u64Hi l7_1 ∧
      st2b.mach.data.regs.get .t3 = u64Lo (l3_1.ushiftRight 25) ∧
      st2b.mach.data.regs.get .t4 = u64Lo (l7_1.ushiftRight 25) ∧
      (st2b.mach.data.regs.get .s8, st2b.mach.data.regs.get .s9,
       st2b.mach.data.regs.get .s10, st2b.mach.data.regs.get .s11) =
      (st.mach.data.regs.get .s8, st.mach.data.regs.get .s9,
       st.mach.data.regs.get .s10, st.mach.data.regs.get .s11) := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
  have hi0 : inW 0 = u64Lo l0 := hInLo ⟨0, by decide⟩
  have hi1 : inW 1 = u64Hi l0 := hInHi ⟨0, by decide⟩
  have hi2 : inW 2 = u64Lo l1 := hInLo ⟨1, by decide⟩
  have hi3 : inW 3 = u64Hi l1 := hInHi ⟨1, by decide⟩
  have hi4 : inW 4 = u64Lo l2 := hInLo ⟨2, by decide⟩
  have hi5 : inW 5 = u64Hi l2 := hInHi ⟨2, by decide⟩
  have hi6 : inW 6 = u64Lo l3 := hInLo ⟨3, by decide⟩
  have hi7 : inW 7 = u64Hi l3 := hInHi ⟨3, by decide⟩
  have hi8 : inW 8 = u64Lo l4 := hInLo ⟨4, by decide⟩
  have hi9 : inW 9 = u64Hi l4 := hInHi ⟨4, by decide⟩
  have hi10 : inW 10 = u64Lo l5 := hInLo ⟨5, by decide⟩
  have hi11 : inW 11 = u64Hi l5 := hInHi ⟨5, by decide⟩
  have hi12 : inW 12 = u64Lo l6 := hInLo ⟨6, by decide⟩
  have hi13 : inW 13 = u64Hi l6 := hInHi ⟨6, by decide⟩
  have hi14 : inW 14 = u64Lo l7 := hInLo ⟨7, by decide⟩
  have hi15 : inW 15 = u64Hi l7 := hInHi ⟨7, by decide⟩
  let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
  let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
  let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
  let m0 : CryptoMem := ⟨.word spBase 8 stackW, .word pOut 10 outInit, .word pIn 20 inW⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 32#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0.trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨by simp, hA1.trans (BitVec.add_zero pIn).symm, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  let e1Lo := inW 2 + ((inW 0).ushiftRight 26 ||| (inW 1 <<< 6))
  let e5Lo := inW 10 + ((inW 8).ushiftRight 26 ||| (inW 9 <<< 6))
  let hiOf (r : CryptoRegs) :=
    ((r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval)
  let hiRf (rf : RegFile 32) := (rf.get .s8, rf.get .s9, rf.get .s10, rf.get .s11)
  let sum1 (s : CryptoSymState) : ReduceCkpt1 :=
    let sw := match s.mem.r0 with | .word _ _ w => w | _ => stackW
    { hdr := { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
               a1 := (s.regs.get .a1).eval, ra := (s.regs.get .ra).eval, hi := hiOf s.regs }
      rA  := { t0 := (s.regs.get .t0).eval, a4 := (s.regs.get .a4).eval,
               a2 := (s.regs.get .a2).eval, t1 := (s.regs.get .t1).eval,
               a5 := (s.regs.get .a5).eval, a6 := (s.regs.get .a6).eval,
               a7 := (s.regs.get .a7).eval, t4 := (s.regs.get .t4).eval,
               t2 := (s.regs.get .t2).eval, s2 := (s.regs.get .s2).eval,
               t5 := (s.regs.get .t5).eval }
      rB  := { s0 := (s.regs.get .s0).eval, s5 := (s.regs.get .s5).eval,
               s6 := (s.regs.get .s6).eval, s4 := (s.regs.get .s4).eval }
      mem := { r0B := s.mem.r0.base, r0S := s.mem.r0.size,
               r0K := match s.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false,
               r1 := s.mem.r1, r2 := s.mem.r2, stk := (List.range 8).map sw } }
  let exp1 : ReduceCkpt1 :=
    { hdr := { pc := 0x6000_f3a8#32, sp := spBase + 0#32,
               a0 := pOut + 0#32, a1 := pIn + 0#32, ra := ra, hi := hiRf st.mach.data.regs }
      rA  := { t0 := e1Lo,
               a4 := (if e1Lo.ult (inW 2) then 1#32 else 0#32) + ((inW 1).ushiftRight 26 + inW 3),
               a2 := e1Lo.ushiftRight 25,
               t1 := e5Lo,
               a5 := ((inW 9).ushiftRight 26 + inW 11) +
                     (if e5Lo.ult (inW 10) then 1#32 else 0#32),
               a6 := inW 0, a7 := inW 8, t4 := inW 4, t2 := inW 5, s2 := inW 6, t5 := inW 7 }
      rB  := { s0 := inW 12, s5 := inW 13, s6 := inW 14, s4 := inW 15 }
      mem := { r0B := spBase, r0S := 32, r0K := true,
               r1 := .word pOut 10 outInit, r2 := .word pIn 20 inW,
               stk := [st.mach.data.regs.get .s7, st.mach.data.regs.get .s6,
                       st.mach.data.regs.get .s5, st.mach.data.regs.get .s4,
                       st.mach.data.regs.get .s3, st.mach.data.regs.get .s2,
                       st.mach.data.regs.get .s1, st.mach.data.regs.get .s0] } }
  have hSum1 : (cryptoSymTrace tr_fe2625_reduce_1 ⟨PC_FE2625_REDUCE, r0, m0⟩).map sum1 =
      some exp1 := rfl
  obtain ⟨cs1, hTr1, hR1⟩ := option_map_some_exists hSum1
  let stackW1 := match cs1.mem.r0 with | .word _ _ w => w | _ => stackW
  have c1Pc : cs1.pc = 0x6000_f3a8#32 := congrArg (fun c => c.hdr.pc) hR1
  have c1Sp : (cs1.regs.get .sp).eval = spBase + 0#32 := congrArg (fun c => c.hdr.sp) hR1
  have c1A0 : (cs1.regs.get .a0).eval = pOut + 0#32 := congrArg (fun c => c.hdr.a0) hR1
  have c1A1 : (cs1.regs.get .a1).eval = pIn + 0#32 := congrArg (fun c => c.hdr.a1) hR1
  have c1Ra : (cs1.regs.get .ra).eval = ra := congrArg (fun c => c.hdr.ra) hR1
  have c1T0 : (cs1.regs.get .t0).eval = e1Lo := congrArg (fun c => c.rA.t0) hR1
  have c1A4 : (cs1.regs.get .a4).eval =
      (if e1Lo.ult (inW 2) then 1#32 else 0#32) + ((inW 1).ushiftRight 26 + inW 3) :=
    congrArg (fun c => c.rA.a4) hR1
  have c1A2 : (cs1.regs.get .a2).eval = e1Lo.ushiftRight 25 := congrArg (fun c => c.rA.a2) hR1
  have c1T1 : (cs1.regs.get .t1).eval = e5Lo := congrArg (fun c => c.rA.t1) hR1
  have c1A5 : (cs1.regs.get .a5).eval =
      ((inW 9).ushiftRight 26 + inW 11) + (if e5Lo.ult (inW 10) then 1#32 else 0#32) :=
    congrArg (fun c => c.rA.a5) hR1
  have c1A6 : (cs1.regs.get .a6).eval = inW 0 := congrArg (fun c => c.rA.a6) hR1
  have c1A7 : (cs1.regs.get .a7).eval = inW 8 := congrArg (fun c => c.rA.a7) hR1
  have c1T4 : (cs1.regs.get .t4).eval = inW 4 := congrArg (fun c => c.rA.t4) hR1
  have c1T2 : (cs1.regs.get .t2).eval = inW 5 := congrArg (fun c => c.rA.t2) hR1
  have c1S2 : (cs1.regs.get .s2).eval = inW 6 := congrArg (fun c => c.rA.s2) hR1
  have c1T5 : (cs1.regs.get .t5).eval = inW 7 := congrArg (fun c => c.rA.t5) hR1
  have c1S0 : (cs1.regs.get .s0).eval = inW 12 := congrArg (fun c => c.rB.s0) hR1
  have c1S5 : (cs1.regs.get .s5).eval = inW 13 := congrArg (fun c => c.rB.s5) hR1
  have c1S6 : (cs1.regs.get .s6).eval = inW 14 := congrArg (fun c => c.rB.s6) hR1
  have c1S4 : (cs1.regs.get .s4).eval = inW 15 := congrArg (fun c => c.rB.s4) hR1
  have c1R0B : cs1.mem.r0.base = spBase := congrArg (fun c => c.mem.r0B) hR1
  have c1R0S : cs1.mem.r0.size = 32 := congrArg (fun c => c.mem.r0S) hR1
  have c1R0K : (match cs1.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg (fun c => c.mem.r0K) hR1
  have c1R1 : cs1.mem.r1 = .word pOut 10 outInit := congrArg (fun c => c.mem.r1) hR1
  have c1R2 : cs1.mem.r2 = .word pIn 20 inW := congrArg (fun c => c.mem.r2) hR1
  have hStackVals : (List.range 8).map stackW1 =
      [st.mach.data.regs.get .s7, st.mach.data.regs.get .s6, st.mach.data.regs.get .s5,
       st.mach.data.regs.get .s4, st.mach.data.regs.get .s3, st.mach.data.regs.get .s2,
       st.mach.data.regs.get .s1, st.mach.data.regs.get .s0] := congrArg (fun c => c.mem.stk) hR1
  obtain ⟨st1, hB1, hLog1, hPc1, hRegs1, hMem1⟩ :=
    cryptoSymTrace_sound env tr_fe2625_reduce_1 chk_fe2625_reduce_1 ⟨hPc, hAg0, hMem⟩ hTr1
  have hStack1Eq : cs1.mem = ⟨.word spBase 8 stackW1, .word pOut 10 outInit, .word pIn 20 inW⟩ :=
    cryptoMem_eq (cryptoRegion_eq_word 8 stackW c1R0B c1R0S c1R0K) c1R1 c1R2
  have he1Lo : e1Lo = u64Lo l1 + u64Lo (l0.ushiftRight 26) := by
    dsimp only [e1Lo]; rw [hi0, hi1, hi2, u64_shr_lo l0 26 (by decide) (by decide)]
  have he5Lo : e5Lo = u64Lo l5 + u64Lo (l4.ushiftRight 26) := by
    dsimp only [e5Lo]; rw [hi8, hi9, hi10, u64_shr_lo l4 26 (by decide) (by decide)]
  have h1_t0 : st1.mach.data.regs.get .t0 = u64Lo l1_1 := by
    rw [(hRegs1 .t0).1, c1T0, he1Lo, u64_add_lo]
  have h1_a4 : st1.mach.data.regs.get .a4 = u64Hi l1_1 := by
    rw [(hRegs1 .a4).1, c1A4, he1Lo, hi1, hi2, hi3,
        u64_shr_hi l0 26 (by decide), u64_add_hi_comm_inner]
  have h1_a2 : st1.mach.data.regs.get .a2 = (u64Lo l1_1).ushiftRight 25 := by
    rw [(hRegs1 .a2).1, c1A2, he1Lo, u64_add_lo]
  have h1_t1 : st1.mach.data.regs.get .t1 = u64Lo l5_1 := by
    rw [(hRegs1 .t1).1, c1T1, he5Lo, u64_add_lo]
  have h1_a5 : st1.mach.data.regs.get .a5 = u64Hi l5_1 := by
    rw [(hRegs1 .a5).1, c1A5, he5Lo, hi9, hi10, hi11,
        u64_shr_hi l4 26 (by decide), u64_add_hi_comm_sum]
  let m1 : CryptoMem := ⟨.word spBase 8 stackW1, .word pOut 10 outInit, .word pIn 20 inW⟩
  let r1c : CryptoRegs := mkCryptoRegs st1.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val (u64Lo l1_1)), (.a4, .val (u64Hi l1_1)), (.a2, .val ((u64Lo l1_1).ushiftRight 25)),
     (.t1, .val (u64Lo l5_1)), (.a5, .val (u64Hi l5_1)),
     (.a6, .val (u64Lo l0)), (.a7, .val (u64Lo l4)),
     (.t4, .val (u64Lo l2)), (.t2, .val (u64Hi l2)), (.s2, .val (u64Lo l3)), (.t5, .val (u64Hi l3)),
     (.s0, .val (u64Lo l6)), (.s5, .val (u64Hi l6)), (.s6, .val (u64Lo l7)), (.s4, .val (u64Hi l7))]
  have hAg1c : r1c.agrees m1 st1.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hRegs1 .sp).1.trans c1Sp, rfl⟩
    · exact ⟨by simp, (hRegs1 .a0).1.trans c1A0, rfl⟩
    · exact ⟨by simp, (hRegs1 .a1).1.trans c1A1, rfl⟩
    · exact ⟨by simp, (hRegs1 .ra).1.trans c1Ra, trivial⟩
    · exact ⟨by simp, h1_t0, trivial⟩
    · exact ⟨by simp, h1_a4, trivial⟩
    · exact ⟨by simp, h1_a2, trivial⟩
    · exact ⟨by simp, h1_t1, trivial⟩
    · exact ⟨by simp, h1_a5, trivial⟩
    · exact ⟨by simp, (hRegs1 .a6).1.trans (c1A6.trans hi0), trivial⟩
    · exact ⟨by simp, (hRegs1 .a7).1.trans (c1A7.trans hi8), trivial⟩
    · exact ⟨by simp, (hRegs1 .t4).1.trans (c1T4.trans hi4), trivial⟩
    · exact ⟨by simp, (hRegs1 .t2).1.trans (c1T2.trans hi5), trivial⟩
    · exact ⟨by simp, (hRegs1 .s2).1.trans (c1S2.trans hi6), trivial⟩
    · exact ⟨by simp, (hRegs1 .t5).1.trans (c1T5.trans hi7), trivial⟩
    · exact ⟨by simp, (hRegs1 .s0).1.trans (c1S0.trans hi12), trivial⟩
    · exact ⟨by simp, (hRegs1 .s5).1.trans (c1S5.trans hi13), trivial⟩
    · exact ⟨by simp, (hRegs1 .s6).1.trans (c1S6.trans hi14), trivial⟩
    · exact ⟨by simp, (hRegs1 .s4).1.trans (c1S4.trans hi15), trivial⟩
  have hChk2 := boot0CheckTrace_split tr_fe2625_reduce_2 17 chk_fe2625_reduce_2
  let e2Lo := u64Lo l2 + ((u64Lo l1_1).ushiftRight 25 ||| (u64Hi l1_1 <<< 7))
  let e6Lo := u64Lo l6 + ((u64Lo l5_1).ushiftRight 25 ||| (u64Hi l5_1 <<< 7))
  let sum2a (s : CryptoSymState) : ReduceCkpt2a :=
    { hdr := { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
               a1 := (s.regs.get .a1).eval, ra := (s.regs.get .ra).eval, hi := hiOf s.regs }
      rA  := { t0 := (s.regs.get .t0).eval, t1 := (s.regs.get .t1).eval,
               a6 := (s.regs.get .a6).eval, a7 := (s.regs.get .a7).eval,
               s2 := (s.regs.get .s2).eval, t5 := (s.regs.get .t5).eval,
               s6 := (s.regs.get .s6).eval, s4 := (s.regs.get .s4).eval,
               t2 := (s.regs.get .t2).eval, a2 := (s.regs.get .a2).eval,
               s0 := (s.regs.get .s0).eval }
      t6 := (s.regs.get .t6).eval, a5 := (s.regs.get .a5).eval,
      a3 := (s.regs.get .a3).eval, mem := s.mem }
  let exp2a : ReduceCkpt2a :=
    { hdr := { pc := 0x6000_f3dc#32, sp := spBase + 0#32,
               a0 := pOut + 0#32, a1 := pIn + 0#32, ra := ra, hi := hiRf st1.mach.data.regs }
      rA  := { t0 := u64Lo l1_1, t1 := u64Lo l5_1, a6 := u64Lo l0, a7 := u64Lo l4,
               s2 := u64Lo l3, t5 := u64Hi l3, s6 := u64Lo l7, s4 := u64Hi l7,
               t2 := e2Lo,
               a2 := (if e2Lo.ult (u64Lo l2) then 1#32 else 0#32) +
                     ((u64Hi l1_1).ushiftRight 25 + u64Hi l2),
               s0 := e2Lo.ushiftRight 26 }
      t6 := e6Lo,
      a5 := ((u64Hi l5_1).ushiftRight 25 + u64Hi l6) +
            (if e6Lo.ult (u64Lo l6) then 1#32 else 0#32),
      a3 := e6Lo.ushiftRight 26, mem := m1 }
  have hSum2a : (cryptoSymTrace (tr_fe2625_reduce_2.take 17) ⟨0x6000_f3a8#32, r1c, m1⟩).map sum2a =
      some exp2a := rfl
  obtain ⟨cs2a, hTr2a, hR2a⟩ := option_map_some_exists hSum2a
  have c2aPc : cs2a.pc = 0x6000_f3dc#32 := congrArg (fun c => c.hdr.pc) hR2a
  have c2aSp : (cs2a.regs.get .sp).eval = spBase + 0#32 := congrArg (fun c => c.hdr.sp) hR2a
  have c2aA0 : (cs2a.regs.get .a0).eval = pOut + 0#32 := congrArg (fun c => c.hdr.a0) hR2a
  have c2aA1 : (cs2a.regs.get .a1).eval = pIn + 0#32 := congrArg (fun c => c.hdr.a1) hR2a
  have c2aRa : (cs2a.regs.get .ra).eval = ra := congrArg (fun c => c.hdr.ra) hR2a
  have c2aT0 : (cs2a.regs.get .t0).eval = u64Lo l1_1 := congrArg (fun c => c.rA.t0) hR2a
  have c2aT1 : (cs2a.regs.get .t1).eval = u64Lo l5_1 := congrArg (fun c => c.rA.t1) hR2a
  have c2aA6 : (cs2a.regs.get .a6).eval = u64Lo l0 := congrArg (fun c => c.rA.a6) hR2a
  have c2aA7 : (cs2a.regs.get .a7).eval = u64Lo l4 := congrArg (fun c => c.rA.a7) hR2a
  have c2aS2 : (cs2a.regs.get .s2).eval = u64Lo l3 := congrArg (fun c => c.rA.s2) hR2a
  have c2aT5 : (cs2a.regs.get .t5).eval = u64Hi l3 := congrArg (fun c => c.rA.t5) hR2a
  have c2aS6 : (cs2a.regs.get .s6).eval = u64Lo l7 := congrArg (fun c => c.rA.s6) hR2a
  have c2aS4 : (cs2a.regs.get .s4).eval = u64Hi l7 := congrArg (fun c => c.rA.s4) hR2a
  have c2aT2 : (cs2a.regs.get .t2).eval = e2Lo := congrArg (fun c => c.rA.t2) hR2a
  have c2aA2 : (cs2a.regs.get .a2).eval =
      (if e2Lo.ult (u64Lo l2) then 1#32 else 0#32) + ((u64Hi l1_1).ushiftRight 25 + u64Hi l2) :=
    congrArg (fun c => c.rA.a2) hR2a
  have c2aS0 : (cs2a.regs.get .s0).eval = e2Lo.ushiftRight 26 := congrArg (fun c => c.rA.s0) hR2a
  have c2aT6 : (cs2a.regs.get .t6).eval = e6Lo := congrArg ReduceCkpt2a.t6 hR2a
  have c2aA5 : (cs2a.regs.get .a5).eval =
      ((u64Hi l5_1).ushiftRight 25 + u64Hi l6) + (if e6Lo.ult (u64Lo l6) then 1#32 else 0#32) :=
    congrArg ReduceCkpt2a.a5 hR2a
  have c2aA3 : (cs2a.regs.get .a3).eval = e6Lo.ushiftRight 26 := congrArg ReduceCkpt2a.a3 hR2a
  have c2aMem : cs2a.mem = m1 := congrArg ReduceCkpt2a.mem hR2a
  obtain ⟨st2a, hB2a, hLog2a, hPc2a, hRegs2a, hMem2a⟩ := cryptoSymTrace_sound env _ hChk2.1
    ⟨hPc1.trans (congrArg pc64 c1Pc), hAg1c, hStack1Eq ▸ hMem1⟩ hTr2a
  have he2Lo : e2Lo = u64Lo l2 + u64Lo (l1_1.ushiftRight 25) := by
    dsimp only [e2Lo]; rw [u64_shr_lo l1_1 25 (by decide) (by decide)]
  have he6Lo : e6Lo = u64Lo l6 + u64Lo (l5_1.ushiftRight 25) := by
    dsimp only [e6Lo]; rw [u64_shr_lo l5_1 25 (by decide) (by decide)]
  have h2a_t2 : st2a.mach.data.regs.get .t2 = u64Lo l2_1 := by
    rw [(hRegs2a .t2).1, c2aT2, he2Lo, u64_add_lo]
  have h2a_a2 : st2a.mach.data.regs.get .a2 = u64Hi l2_1 := by
    rw [(hRegs2a .a2).1, c2aA2, he2Lo, u64_shr_hi l1_1 25 (by decide), u64_add_hi_comm_inner]
  have h2a_s0 : st2a.mach.data.regs.get .s0 = (u64Lo l2_1).ushiftRight 26 := by
    rw [(hRegs2a .s0).1, c2aS0, he2Lo, u64_add_lo]
  have h2a_t6 : st2a.mach.data.regs.get .t6 = u64Lo l6_1 := by
    rw [(hRegs2a .t6).1, c2aT6, he6Lo, u64_add_lo]
  have h2a_a5 : st2a.mach.data.regs.get .a5 = u64Hi l6_1 := by
    rw [(hRegs2a .a5).1, c2aA5, he6Lo, u64_shr_hi l5_1 25 (by decide), u64_add_hi_comm_sum]
  have h2a_a3 : st2a.mach.data.regs.get .a3 = (u64Lo l6_1).ushiftRight 26 := by
    rw [(hRegs2a .a3).1, c2aA3, he6Lo, u64_add_lo]
  let r2ac : CryptoRegs := mkCryptoRegs st2a.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val (u64Lo l1_1)), (.t1, .val (u64Lo l5_1)), (.a6, .val (u64Lo l0)),
     (.a7, .val (u64Lo l4)), (.s2, .val (u64Lo l3)), (.t5, .val (u64Hi l3)),
     (.s6, .val (u64Lo l7)), (.s4, .val (u64Hi l7)),
     (.t2, .val (u64Lo l2_1)), (.a2, .val (u64Hi l2_1)), (.s0, .val ((u64Lo l2_1).ushiftRight 26)),
     (.t6, .val (u64Lo l6_1)), (.a5, .val (u64Hi l6_1)), (.a3, .val ((u64Lo l6_1).ushiftRight 26))]
  have hAg2ac : r2ac.agrees m1 st2a.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨by simp, (hRegs2a .sp).1.trans c2aSp, rfl⟩
      | exact ⟨by simp, (hRegs2a .a0).1.trans c2aA0, rfl⟩
      | exact ⟨by simp, (hRegs2a .a1).1.trans c2aA1, rfl⟩
      | exact ⟨by simp, (hRegs2a _).1.trans ‹_›, trivial⟩
      | exact ⟨by simp, h2a_t2, trivial⟩ | exact ⟨by simp, h2a_a2, trivial⟩
      | exact ⟨by simp, h2a_s0, trivial⟩ | exact ⟨by simp, h2a_t6, trivial⟩
      | exact ⟨by simp, h2a_a5, trivial⟩ | exact ⟨by simp, h2a_a3, trivial⟩
  let e3Lo := u64Lo l3 + ((u64Hi l2_1 <<< 6) ||| (u64Lo l2_1).ushiftRight 26)
  let e3Hi := ((u64Hi l2_1).ushiftRight 26 + u64Hi l3) +
    (if e3Lo.ult (u64Lo l3) then 1#32 else 0#32)
  let e7Lo := u64Lo l7 + ((u64Lo l6_1).ushiftRight 26 ||| (u64Hi l6_1 <<< 6))
  let e7Hi := (u64Hi l7 + (u64Hi l6_1).ushiftRight 26) +
    (if e7Lo.ult (u64Lo l7) then 1#32 else 0#32)
  let sum2b (s : CryptoSymState) : ReduceCkpt2b :=
    { hdr := { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
               a1 := (s.regs.get .a1).eval, ra := (s.regs.get .ra).eval, hi := hiOf s.regs }
      r   := { t0 := (s.regs.get .t0).eval, t1 := (s.regs.get .t1).eval,
               a6 := (s.regs.get .a6).eval, a7 := (s.regs.get .a7).eval,
               t2 := (s.regs.get .t2).eval, t6 := (s.regs.get .t6).eval,
               s5 := (s.regs.get .s5).eval, a2 := (s.regs.get .a2).eval,
               s3 := (s.regs.get .s3).eval, s4 := (s.regs.get .s4).eval,
               t3 := (s.regs.get .t3).eval, t4 := (s.regs.get .t4).eval }
      mem := s.mem }
  let exp2b : ReduceCkpt2b :=
    { hdr := { pc := 0x6000_f41c#32, sp := spBase + 0#32,
               a0 := pOut + 0#32, a1 := pIn + 0#32, ra := ra, hi := hiRf st2a.mach.data.regs }
      r   := { t0 := u64Lo l1_1, t1 := u64Lo l5_1, a6 := u64Lo l0, a7 := u64Lo l4,
               t2 := u64Lo l2_1, t6 := u64Lo l6_1, s5 := e3Lo, a2 := e3Hi,
               s3 := e7Lo, s4 := e7Hi,
               t3 := e3Lo.ushiftRight 25 ||| (e3Hi <<< 7),
               t4 := e7Lo.ushiftRight 25 ||| (e7Hi <<< 7) }
      mem := m1 }
  have hSum2b : (cryptoSymTrace (tr_fe2625_reduce_2.drop 17) ⟨0x6000_f3dc#32, r2ac, m1⟩).map sum2b =
      some exp2b := rfl
  obtain ⟨cs2b, hTr2b, hR2b⟩ := option_map_some_exists hSum2b
  have c2bPc : cs2b.pc = 0x6000_f41c#32 := congrArg (fun c => c.hdr.pc) hR2b
  have c2bSp : (cs2b.regs.get .sp).eval = spBase + 0#32 := congrArg (fun c => c.hdr.sp) hR2b
  have c2bA0 : (cs2b.regs.get .a0).eval = pOut + 0#32 := congrArg (fun c => c.hdr.a0) hR2b
  have c2bA1 : (cs2b.regs.get .a1).eval = pIn + 0#32 := congrArg (fun c => c.hdr.a1) hR2b
  have c2bRa : (cs2b.regs.get .ra).eval = ra := congrArg (fun c => c.hdr.ra) hR2b
  have c2bT0 : (cs2b.regs.get .t0).eval = u64Lo l1_1 := congrArg (fun c => c.r.t0) hR2b
  have c2bT1 : (cs2b.regs.get .t1).eval = u64Lo l5_1 := congrArg (fun c => c.r.t1) hR2b
  have c2bA6 : (cs2b.regs.get .a6).eval = u64Lo l0 := congrArg (fun c => c.r.a6) hR2b
  have c2bA7 : (cs2b.regs.get .a7).eval = u64Lo l4 := congrArg (fun c => c.r.a7) hR2b
  have c2bT2 : (cs2b.regs.get .t2).eval = u64Lo l2_1 := congrArg (fun c => c.r.t2) hR2b
  have c2bT6 : (cs2b.regs.get .t6).eval = u64Lo l6_1 := congrArg (fun c => c.r.t6) hR2b
  have c2bS5 : (cs2b.regs.get .s5).eval = e3Lo := congrArg (fun c => c.r.s5) hR2b
  have c2bA2 : (cs2b.regs.get .a2).eval = e3Hi := congrArg (fun c => c.r.a2) hR2b
  have c2bS3 : (cs2b.regs.get .s3).eval = e7Lo := congrArg (fun c => c.r.s3) hR2b
  have c2bS4 : (cs2b.regs.get .s4).eval = e7Hi := congrArg (fun c => c.r.s4) hR2b
  have c2bT3 : (cs2b.regs.get .t3).eval = e3Lo.ushiftRight 25 ||| (e3Hi <<< 7) :=
    congrArg (fun c => c.r.t3) hR2b
  have c2bT4 : (cs2b.regs.get .t4).eval = e7Lo.ushiftRight 25 ||| (e7Hi <<< 7) :=
    congrArg (fun c => c.r.t4) hR2b
  have c2bMem : cs2b.mem = m1 := congrArg ReduceCkpt2b.mem hR2b
  obtain ⟨st2b, hB2b, hLog2b, hPc2b, hRegs2b, hMem2b⟩ := cryptoSymTrace_sound env _ hChk2.2
    ⟨hPc2a.trans (congrArg pc64 c2aPc), hAg2ac, c2aMem ▸ hMem2a⟩ hTr2b
  have he3Lo' : e3Lo = u64Lo l3 + u64Lo (l2_1.ushiftRight 26) := by
    dsimp only [e3Lo]; rw [u64_shr_lo' l2_1 26 (by decide) (by decide)]
  have he3Lo : e3Lo = u64Lo l3_1 := by rw [he3Lo', u64_add_lo]
  have he3Hi : e3Hi = u64Hi l3_1 := by
    dsimp only [e3Hi]; rw [he3Lo', u64_shr_hi l2_1 26 (by decide), u64_add_hi_comm_sum]
  have he7Lo' : e7Lo = u64Lo l7 + u64Lo (l6_1.ushiftRight 26) := by
    dsimp only [e7Lo]; rw [u64_shr_lo l6_1 26 (by decide) (by decide)]
  have he7Lo : e7Lo = u64Lo l7_1 := by rw [he7Lo', u64_add_lo]
  have he7Hi : e7Hi = u64Hi l7_1 := by
    dsimp only [e7Hi]; rw [he7Lo', u64_shr_hi l6_1 26 (by decide), u64_add_hi_r]
  have hiStep : ∀ {m : CryptoMem} {cr : CryptoRegs} {rf rf0 : RegFile 32},
      cr.agrees m rf → hiOf cr = hiRf rf0 → hiRf rf = hiRf rf0 := fun hAg hEq => by
    dsimp only [hiOf] at hEq
    rw [← (hAg .s8).1, ← (hAg .s9).1, ← (hAg .s10).1, ← (hAg .s11).1] at hEq; exact hEq
  refine ⟨st2b, stackW1, hB1.trans (hB2a.trans hB2b), by rw [hLog2b, hLog2a, hLog1],
    hPc2b.trans (congrArg pc64 c2bPc), by rw [c2bMem] at hMem2b; exact hMem2b, hStackVals,
    (hRegs2b .sp).1.trans c2bSp, (hRegs2b .a0).1.trans c2bA0, (hRegs2b .a1).1.trans c2bA1,
    (hRegs2b .ra).1.trans c2bRa, (hRegs2b .t0).1.trans c2bT0, (hRegs2b .t1).1.trans c2bT1,
    (hRegs2b .a6).1.trans c2bA6, (hRegs2b .a7).1.trans c2bA7,
    (hRegs2b .t2).1.trans c2bT2, (hRegs2b .t6).1.trans c2bT6,
    (hRegs2b .s5).1.trans (c2bS5.trans he3Lo), (hRegs2b .a2).1.trans (c2bA2.trans he3Hi),
    (hRegs2b .s3).1.trans (c2bS3.trans he7Lo), (hRegs2b .s4).1.trans (c2bS4.trans he7Hi),
    by rw [(hRegs2b .t3).1, c2bT3, he3Lo, he3Hi, u64_shr_lo l3_1 25 (by decide) (by decide)],
    by rw [(hRegs2b .t4).1, c2bT4, he7Lo, he7Hi, u64_shr_lo l7_1 25 (by decide) (by decide)],
    ((hiStep hRegs2b (congrArg (fun c => c.hdr.hi) hR2b)).trans
      (hiStep hRegs2a (congrArg (fun c => c.hdr.hi) hR2a))).trans
      (hiStep hRegs1 (congrArg (fun c => c.hdr.hi) hR1))⟩

/-- **Universal 178-Step Machine-Code Proof of `FieldElement2625::reduce`
(`0x6000_f326..0x6000_f554`, 178 strictly branchless RV32IMC insns directly on `bao1x-boot0.img`):**
For ALL 10-limb 64-bit inputs `L` with `∀ i, (L i).toNat < 2 ^ 60`, ALL valid disjoint SRAM
buffers `spBase, pOut, pIn`, and ALL environments `env`:
- Executes **178 strictly branchless `Boot0Steps`** (zero branches, zero MMIO events),
- Returns to `ra`, restores `sp` and ALL 8 callee-saved registers `s0..s7`,
- Writes `outW` to `[pOut..pOut+40)` matching **`dalekReduceSpec L`** limb-for-limb, hence
  **`fe2625Val (fun i => outW i.val) % p25519 = fe2625Val64 L % p25519`** and
  **`∀ i < 10, (outW i).toNat < 2 ^ 26`**! -/
public theorem bao1xBoot0_fe2625_reduce_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 60)
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.word pOut 10 outInit)
      (.word pIn 20 inW)).Matches frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 8 stackW') (.word pOut 10 outW) (.word pIn 20 inW')).Matches
        frame st'.mach.data.dmem ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec L i) ∧
      fe2625Val (fun i => outW i.val) % p25519 = fe2625Val64 L % p25519 ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩; let l8 := L ⟨8, by decide⟩
  let l9 := L ⟨9, by decide⟩
  have hi16 : inW 16 = u64Lo l8 := hInLo ⟨8, by decide⟩
  have hi17 : inW 17 = u64Hi l8 := hInHi ⟨8, by decide⟩
  have hi18 : inW 18 = u64Lo l9 := hInLo ⟨9, by decide⟩
  have hi19 : inW 19 = u64Hi l9 := hInHi ⟨9, by decide⟩
  let m26 : BitVec 32 := 0x03ffffff#32; let m25 : BitVec 32 := 0x01ffffff#32
  let l0_1 := l0 &&& 0x03ffffff#64; let l1_1 := l1 + l0.ushiftRight 26
  let l4_1 := l4 &&& 0x03ffffff#64; let l5_1 := l5 + l4.ushiftRight 26
  let l1_2 := l1_1 &&& 0x01ffffff#64; let l2_1 := l2 + l1_1.ushiftRight 25
  let l5_2 := l5_1 &&& 0x01ffffff#64; let l6_1 := l6 + l5_1.ushiftRight 25
  let l2_2 := l2_1 &&& 0x03ffffff#64; let l3_1 := l3 + l2_1.ushiftRight 26
  let l6_2 := l6_1 &&& 0x03ffffff#64; let l7_1 := l7 + l6_1.ushiftRight 26
  let l3_2 := l3_1 &&& 0x01ffffff#64; let l4_2 := l4_1 + l3_1.ushiftRight 25
  let l7_2 := l7_1 &&& 0x01ffffff#64; let l8_1 := l8 + l7_1.ushiftRight 25
  let l4_3 := l4_2 &&& 0x03ffffff#64; let l5_3 := l5_2 + l4_2.ushiftRight 26
  let l8_2 := l8_1 &&& 0x03ffffff#64; let l9_1 := l9 + l8_1.ushiftRight 26
  let l9_2 := l9_1 &&& 0x01ffffff#64; let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  let l0_3 := l0_2 &&& 0x03ffffff#64; let l1_3 := l1_2 + l0_2.ushiftRight 26
  obtain ⟨st2b, stackW1, hB12, hLog12, hPc2b, hMem2b, hStackVals,
          h2bSp, h2bA0, h2bA1, h2bRa, h2bT0, h2bT1, h2bA6, h2bA7, h2bT2, h2bT6,
          h2bS5, h2bA2, h2bS3, h2bS4, h2bT3, h2bT4, h2bHi⟩ :=
    fe2625_reduce_chunks12 env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hInLo hInHi hMem
  let m1 : CryptoMem := ⟨.word spBase 8 stackW1, .word pOut 10 outInit, .word pIn 20 inW⟩
  let r2bc : CryptoRegs := mkCryptoRegs st2b.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val (u64Lo l1_1)), (.t1, .val (u64Lo l5_1)), (.a6, .val (u64Lo l0)),
     (.a7, .val (u64Lo l4)), (.t2, .val (u64Lo l2_1)), (.t6, .val (u64Lo l6_1)),
     (.s5, .val (u64Lo l3_1)), (.a2, .val (u64Hi l3_1)),
     (.s3, .val (u64Lo l7_1)), (.s4, .val (u64Hi l7_1)),
     (.t3, .val (u64Lo (l3_1.ushiftRight 25))), (.t4, .val (u64Lo (l7_1.ushiftRight 25)))]
  have hAg2bc : r2bc.agrees m1 st2b.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      first | exact ⟨by simp, h2bSp, rfl⟩ | exact ⟨by simp, h2bA0, rfl⟩
            | exact ⟨by simp, h2bA1, rfl⟩ | exact ⟨by simp, h2bRa, trivial⟩
            | exact ⟨by simp, h2bT0, trivial⟩ | exact ⟨by simp, h2bT1, trivial⟩
            | exact ⟨by simp, h2bA6, trivial⟩ | exact ⟨by simp, h2bA7, trivial⟩
            | exact ⟨by simp, h2bT2, trivial⟩ | exact ⟨by simp, h2bT6, trivial⟩
            | exact ⟨by simp, h2bS5, trivial⟩ | exact ⟨by simp, h2bA2, trivial⟩
            | exact ⟨by simp, h2bS3, trivial⟩ | exact ⟨by simp, h2bS4, trivial⟩
            | exact ⟨by simp, h2bT3, trivial⟩ | exact ⟨by simp, h2bT4, trivial⟩
  let m26Expr : BitVec 32 := ((0x4000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-1 : Int64).toBitVec.setWidth 32)
  let m25Expr : BitVec 32 := ((0x2000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-1 : Int64).toBitVec.setWidth 32)
  let e8Lo := inW 16 + u64Lo (l7_1.ushiftRight 25)
  let e8Hi := (if e8Lo.ult (inW 16) then 1#32 else 0#32) +
    (inW 17 + (u64Hi l7_1).ushiftRight 25)
  let e9Lo := (e8Lo.ushiftRight 26 ||| (e8Hi <<< 6)) + inW 18
  let e4Lo := (u64Lo l4 &&& m26Expr) + u64Lo (l3_1.ushiftRight 25)
  let e4Hi := (u64Hi l3_1).ushiftRight 25 +
    (if e4Lo.ult (u64Lo l4 &&& m26Expr) then 1#32 else 0#32)
  let sum3 (s : CryptoSymState) : ReduceCkpt3 :=
    let w1 := match s.mem.r1 with | .word _ _ w => w | _ => outInit
    { hdr := { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
               a1 := (s.regs.get .a1).eval, ra := (s.regs.get .ra).eval,
               hi := ((s.regs.get .s8).eval, (s.regs.get .s9).eval,
                      (s.regs.get .s10).eval, (s.regs.get .s11).eval) }
      r   := { a4 := (s.regs.get .a4).eval, t5 := (s.regs.get .t5).eval,
               t4 := (s.regs.get .t4).eval, a7 := (s.regs.get .a7).eval,
               a6 := (s.regs.get .a6).eval, t0 := (s.regs.get .t0).eval,
               t1 := (s.regs.get .t1).eval, a5 := (s.regs.get .a5).eval,
               t2 := (s.regs.get .t2).eval, s0 := (s.regs.get .s0).eval }
      mem := { r0 := s.mem.r0, r1B := s.mem.r1.base, r1S := s.mem.r1.size,
               r1K := match s.mem.r1 with | .word _ _ _ => true | .byte _ _ _ => false,
               r2B := s.mem.r2.base, r2S := s.mem.r2.size,
               r2K := match s.mem.r2 with | .word _ _ _ => true | .byte _ _ _ => false,
               out := [w1 4, w1 5, w1 6, w1 7] } }
  let exp3 : ReduceCkpt3 :=
    { hdr := { pc := 0x6000_f4f0#32, sp := spBase + 0#32,
               a0 := pOut + 0#32, a1 := pIn + 0#32, ra := ra,
               hi := (st2b.mach.data.regs.get .s8, st2b.mach.data.regs.get .s9,
                      st2b.mach.data.regs.get .s10, st2b.mach.data.regs.get .s11) }
      r   := { a4 := m26Expr, t5 := 0#32 + (19 : Int64).toBitVec.setWidth 32,
               t4 := u64Lo l0 &&& m26Expr, a7 := u64Lo l1_1 &&& m25Expr,
               a6 := u64Lo l2_1 &&& m26Expr, t0 := u64Lo l3_1 &&& m25Expr,
               t1 := e8Lo &&& m26Expr, a5 := e9Lo &&& m25Expr,
               t2 := (if e9Lo.ult (inW 18) then 1#32 else 0#32) + (e8Hi.ushiftRight 26 + inW 19),
               s0 := e9Lo.ushiftRight 25 }
      mem := { r0 := .word spBase 8 stackW1, r1B := pOut, r1S := 40, r1K := true,
               r2B := pIn, r2S := 80, r2K := true,
               out := [e4Lo &&& m26Expr,
                       (e4Lo.ushiftRight 26 ||| (e4Hi <<< 6)) + (u64Lo l5_1 &&& m25Expr),
                       u64Lo l6_1 &&& m26Expr, u64Lo l7_1 &&& m25Expr] } }
  have hSum3 : (cryptoSymTrace tr_fe2625_reduce_3 ⟨0x6000_f41c#32, r2bc, m1⟩).map sum3 =
      some exp3 := rfl
  obtain ⟨cs3, hTr3, hR3⟩ := option_map_some_exists hSum3
  let outW3 := match cs3.mem.r1 with | .word _ _ w => w | _ => outInit
  let inW3 := match cs3.mem.r2 with | .word _ _ w => w | _ => inW
  have c3Pc : cs3.pc = 0x6000_f4f0#32 := congrArg (fun c => c.hdr.pc) hR3
  have c3Sp : (cs3.regs.get .sp).eval = spBase + 0#32 := congrArg (fun c => c.hdr.sp) hR3
  have c3A0 : (cs3.regs.get .a0).eval = pOut + 0#32 := congrArg (fun c => c.hdr.a0) hR3
  have c3A1 : (cs3.regs.get .a1).eval = pIn + 0#32 := congrArg (fun c => c.hdr.a1) hR3
  have c3Ra : (cs3.regs.get .ra).eval = ra := congrArg (fun c => c.hdr.ra) hR3
  have c3A4 : (cs3.regs.get .a4).eval = m26Expr := congrArg (fun c => c.r.a4) hR3
  have c3T5 : (cs3.regs.get .t5).eval = 0#32 + (19 : Int64).toBitVec.setWidth 32 :=
    congrArg (fun c => c.r.t5) hR3
  have c3T4 : (cs3.regs.get .t4).eval = u64Lo l0 &&& m26Expr := congrArg (fun c => c.r.t4) hR3
  have c3A7 : (cs3.regs.get .a7).eval = u64Lo l1_1 &&& m25Expr := congrArg (fun c => c.r.a7) hR3
  have c3A6 : (cs3.regs.get .a6).eval = u64Lo l2_1 &&& m26Expr := congrArg (fun c => c.r.a6) hR3
  have c3T0 : (cs3.regs.get .t0).eval = u64Lo l3_1 &&& m25Expr := congrArg (fun c => c.r.t0) hR3
  have c3T1 : (cs3.regs.get .t1).eval = e8Lo &&& m26Expr := congrArg (fun c => c.r.t1) hR3
  have c3A5 : (cs3.regs.get .a5).eval = e9Lo &&& m25Expr := congrArg (fun c => c.r.a5) hR3
  have c3T2 : (cs3.regs.get .t2).eval =
      (if e9Lo.ult (inW 18) then 1#32 else 0#32) + (e8Hi.ushiftRight 26 + inW 19) :=
    congrArg (fun c => c.r.t2) hR3
  have c3S0 : (cs3.regs.get .s0).eval = e9Lo.ushiftRight 25 := congrArg (fun c => c.r.s0) hR3
  have c3R0 : cs3.mem.r0 = .word spBase 8 stackW1 := congrArg (fun c => c.mem.r0) hR3
  have c3R1B : cs3.mem.r1.base = pOut := congrArg (fun c => c.mem.r1B) hR3
  have c3R1S : cs3.mem.r1.size = 40 := congrArg (fun c => c.mem.r1S) hR3
  have c3R1K : (match cs3.mem.r1 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg (fun c => c.mem.r1K) hR3
  have c3R2B : cs3.mem.r2.base = pIn := congrArg (fun c => c.mem.r2B) hR3
  have c3R2S : cs3.mem.r2.size = 80 := congrArg (fun c => c.mem.r2S) hR3
  have c3R2K : (match cs3.mem.r2 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg (fun c => c.mem.r2K) hR3
  have c3Out : [outW3 4, outW3 5, outW3 6, outW3 7] =
      [e4Lo &&& m26Expr, (e4Lo.ushiftRight 26 ||| (e4Hi <<< 6)) + (u64Lo l5_1 &&& m25Expr),
       u64Lo l6_1 &&& m26Expr, u64Lo l7_1 &&& m25Expr] := congrArg (fun c => c.mem.out) hR3
  obtain ⟨st3, hB3, hLog3, hPc3, hRegs3, hMem3⟩ := cryptoSymTrace_sound env tr_fe2625_reduce_3
    chk_fe2625_reduce_3 ⟨hPc2b, hAg2bc, hMem2b⟩ hTr3
  have hm26Eq : m26Expr = m26 := rfl
  have hm25Eq : m25Expr = m25 := rfl
  have h19Eq : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
  have he8Lo : e8Lo = u64Lo l8_1 := by dsimp only [e8Lo]; rw [hi16, u64_add_lo]
  have he8Hi : e8Hi = u64Hi l8_1 := by
    simp only [e8Hi, e8Lo, hi16, hi17, u64_shr_hi l7_1 25 (by decide)]
    exact u64_add_hi l8 (l7_1.ushiftRight 25)
  have he9Lo : e9Lo = u64Lo l9_1 := by
    dsimp only [e9Lo]; rw [he8Lo, he8Hi, u64_shr_lo l8_1 26 (by decide) (by decide),
      hi18, BitVec.add_comm, u64_add_lo]
  have he4Lo : e4Lo = u64Lo l4_2 := by
    dsimp only [e4Lo]; rw [hm26Eq]; dsimp only [m26]; rw [u64_and_m26 l4, u64_add_lo]
  have he4Hi : e4Hi = u64Hi l4_2 := by
    dsimp only [e4Hi, e4Lo]
    simp only [hm26Eq, m26, u64_and_m26 l4, u64_shr_hi l3_1 25 (by decide)]
    have hZ : u64Hi l4_1 = 0#32 := u64_and_m26_hi l4
    have hAdd : u64Hi (l3_1.ushiftRight 25) = u64Hi l4_1 + u64Hi (l3_1.ushiftRight 25) := by
      rw [hZ, BitVec.zero_add]
    rw [hAdd]; exact u64_add_hi_r l4_1 (l3_1.ushiftRight 25)
  have h3_t2 : st3.mach.data.regs.get .t2 = u64Hi l9_1 := by
    rw [(hRegs3 .t2).1, c3T2, he9Lo, he8Hi, hi18, hi19, u64_shr_hi l8_1 26 (by decide)]
    have h1 : u64Lo l9_1 = u64Lo l9 + u64Lo (l8_1.ushiftRight 26) := (u64_add_lo _ _).symm
    rw [h1]; exact u64_add_hi_comm_inner l9 (l8_1.ushiftRight 26)
  have hMem3Eq : cs3.mem = ⟨.word spBase 8 stackW1, .word pOut 10 outW3, .word pIn 20 inW3⟩ :=
    cryptoMem_eq c3R0 (cryptoRegion_eq_word 10 outInit c3R1B c3R1S c3R1K)
      (cryptoRegion_eq_word 20 inW c3R2B c3R2S c3R2K)
  have hOut4567 : [outW3 4, outW3 5, outW3 6, outW3 7] =
      [u64Lo l4_3, u64Lo l5_3, u64Lo l6_2, u64Lo l7_2] := by
    rw [c3Out, he4Lo, he4Hi, hm26Eq, hm25Eq]; dsimp only [m26, m25]
    rw [u64_and_m26 l4_2, u64_shr_lo l4_2 26 (by decide) (by decide), u64_and_m25 l5_1,
        BitVec.add_comm (u64Lo (l4_2.ushiftRight 26)) (u64Lo l5_2), u64_add_lo,
        u64_and_m26 l6_1, u64_and_m25 l7_1]
  let m3 : CryptoMem := ⟨.word spBase 8 stackW1, .word pOut 10 outW3, .word pIn 20 inW3⟩
  let r3c : CryptoRegs := mkCryptoRegs st3.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.a4, .val m26), (.t5, .val 19#32),
     (.t4, .val (u64Lo l0_1)), (.a7, .val (u64Lo l1_2)), (.a6, .val (u64Lo l2_2)),
     (.t0, .val (u64Lo l3_2)), (.t1, .val (u64Lo l8_2)), (.a5, .val (u64Lo l9_2)),
     (.t2, .val (u64Hi l9_1)), (.s0, .val ((u64Lo l9_1).ushiftRight 25))]
  have hAg3c : r3c.agrees m3 st3.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hRegs3 .sp).1.trans c3Sp, rfl⟩
    · exact ⟨by simp, (hRegs3 .a0).1.trans c3A0, rfl⟩
    · exact ⟨by simp, (hRegs3 .a1).1.trans c3A1, rfl⟩
    · exact ⟨by simp, (hRegs3 .ra).1.trans c3Ra, trivial⟩
    · exact ⟨by simp, (hRegs3 .a4).1.trans (c3A4.trans hm26Eq), trivial⟩
    · exact ⟨by simp, (hRegs3 .t5).1.trans (c3T5.trans h19Eq), trivial⟩
    · exact ⟨by simp, (hRegs3 .t4).1.trans (c3T4.trans
        (by rw [hm26Eq]; exact u64_and_m26 l0)), trivial⟩
    · exact ⟨by simp, (hRegs3 .a7).1.trans (c3A7.trans
        (by rw [hm25Eq]; exact u64_and_m25 l1_1)), trivial⟩
    · exact ⟨by simp, (hRegs3 .a6).1.trans (c3A6.trans
        (by rw [hm26Eq]; exact u64_and_m26 l2_1)), trivial⟩
    · exact ⟨by simp, (hRegs3 .t0).1.trans (c3T0.trans
        (by rw [hm25Eq]; exact u64_and_m25 l3_1)), trivial⟩
    · exact ⟨by simp, (hRegs3 .t1).1.trans (c3T1.trans
        (by rw [he8Lo, hm26Eq]; exact u64_and_m26 l8_1)), trivial⟩
    · exact ⟨by simp, (hRegs3 .a5).1.trans (c3A5.trans
        (by rw [he9Lo, hm25Eq]; exact u64_and_m25 l9_1)), trivial⟩
    · exact ⟨by simp, h3_t2, trivial⟩
    · exact ⟨by simp, (hRegs3 .s0).1.trans
        (c3S0.trans (congrArg (·.ushiftRight 25) he9Lo)), trivial⟩
  let c9Lo := (u64Hi l9_1 <<< 7) ||| (u64Lo l9_1).ushiftRight 25
  let p19Lo := c9Lo * 19#32
  let p19Hi := (u64Hi l9_1).ushiftRight 25 * 19#32 + rvMulhu c9Lo 19#32
  let e0Lo := u64Lo l0_1 + p19Lo
  let e0Hi := (if e0Lo.ult p19Lo then 1#32 else 0#32) + p19Hi
  let calRegs : List Reg := [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]
  let sum4 (s : CryptoSymState) : ReduceCkpt4 :=
    let w1 := match s.mem.r1 with | .word _ _ w => w | _ => outW3
    { pc := s.pc, sp := (s.regs.get .sp).eval, ra := (s.regs.get .ra).eval,
      cal := calRegs.map (fun r => (s.regs.get r).eval), r0 := s.mem.r0,
      r1B := s.mem.r1.base, r1S := s.mem.r1.size,
      r1K := match s.mem.r1 with | .word _ _ _ => true | .byte _ _ _ => false,
      r2B := s.mem.r2.base, r2S := s.mem.r2.size,
      r2K := match s.mem.r2 with | .word _ _ _ => true | .byte _ _ _ => false,
      out := (List.range 10).map w1 }
  let exp4 : ReduceCkpt4 :=
    { pc := 0x6000_f554#32, sp := spBase + 32#32, ra := ra,
      cal := [stackW1 7, stackW1 6, stackW1 5, stackW1 4,
              stackW1 3, stackW1 2, stackW1 1, stackW1 0,
              st3.mach.data.regs.get .s8, st3.mach.data.regs.get .s9,
              st3.mach.data.regs.get .s10, st3.mach.data.regs.get .s11],
      r0 := .word spBase 8 stackW1, r1B := pOut, r1S := 40, r1K := true,
      r2B := pIn, r2S := 80, r2K := true,
      out := [e0Lo &&& m26, u64Lo l1_2 + ((e0Hi <<< 6) ||| e0Lo.ushiftRight 26),
              u64Lo l2_2, u64Lo l3_2, outW3 4, outW3 5, outW3 6, outW3 7,
              u64Lo l8_2, u64Lo l9_2] }
  have hSum4 : (cryptoSymTrace tr_fe2625_reduce_4 ⟨0x6000_f4f0#32, r3c, m3⟩).map sum4 =
      some exp4 := rfl
  obtain ⟨cs4, hTr4, hR4⟩ := option_map_some_exists hSum4
  let outW := match cs4.mem.r1 with | .word _ _ w => w | _ => outW3
  let inW' := match cs4.mem.r2 with | .word _ _ w => w | _ => inW3
  have c4Pc : cs4.pc = 0x6000_f554#32 := congrArg ReduceCkpt4.pc hR4
  have c4Sp : (cs4.regs.get .sp).eval = spBase + 32#32 := congrArg ReduceCkpt4.sp hR4
  have c4Ra : (cs4.regs.get .ra).eval = ra := congrArg ReduceCkpt4.ra hR4
  have c4Cal : calRegs.map (fun r => (cs4.regs.get r).eval) =
      [stackW1 7, stackW1 6, stackW1 5, stackW1 4,
       stackW1 3, stackW1 2, stackW1 1, stackW1 0,
       st3.mach.data.regs.get .s8, st3.mach.data.regs.get .s9,
       st3.mach.data.regs.get .s10, st3.mach.data.regs.get .s11] :=
    congrArg ReduceCkpt4.cal hR4
  have c4R0 : cs4.mem.r0 = .word spBase 8 stackW1 := congrArg ReduceCkpt4.r0 hR4
  have c4R1B : cs4.mem.r1.base = pOut := congrArg ReduceCkpt4.r1B hR4
  have c4R1S : cs4.mem.r1.size = 40 := congrArg ReduceCkpt4.r1S hR4
  have c4R1K : (match cs4.mem.r1 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg ReduceCkpt4.r1K hR4
  have c4R2B : cs4.mem.r2.base = pIn := congrArg ReduceCkpt4.r2B hR4
  have c4R2S : cs4.mem.r2.size = 80 := congrArg ReduceCkpt4.r2S hR4
  have c4R2K : (match cs4.mem.r2 with | .word _ _ _ => true | .byte _ _ _ => false) = true :=
    congrArg ReduceCkpt4.r2K hR4
  have c4Out : (List.range 10).map outW =
      [e0Lo &&& m26, u64Lo l1_2 + ((e0Hi <<< 6) ||| e0Lo.ushiftRight 26),
       u64Lo l2_2, u64Lo l3_2, outW3 4, outW3 5, outW3 6, outW3 7,
       u64Lo l8_2, u64Lo l9_2] := congrArg ReduceCkpt4.out hR4
  obtain ⟨st4, hB4, hLog4, hPc4, hRegs4, hMem4⟩ := cryptoSymTrace_sound env tr_fe2625_reduce_4
    chk_fe2625_reduce_4 ⟨hPc3.trans (congrArg pc64 c3Pc), hAg3c, hMem3Eq ▸ hMem3⟩ hTr4
  obtain ⟨st5, hRet, hLog5, hPc5, hRegs5, hDmem5⟩ := boot0Step_ret env
    (hPc4.trans (congrArg pc64 c4Pc)) ((hRegs4 .ra).1.trans c4Ra) hRaAl boot0_ret_at_f554
  have hMem4Eq : cs4.mem = ⟨.word spBase 8 stackW1, .word pOut 10 outW, .word pIn 20 inW'⟩ :=
    cryptoMem_eq c4R0 (cryptoRegion_eq_word 10 outW3 c4R1B c4R1S c4R1K)
      (cryptoRegion_eq_word 20 inW3 c4R2B c4R2S c4R2K)
  have hc9Lo : c9Lo = u64Lo (l9_1.ushiftRight 25) := u64_shr_lo' l9_1 25 (by decide) (by decide)
  have hp19Lo : p19Lo = u64Lo (l9_1.ushiftRight 25 * 19#64) := by
    dsimp only [p19Lo]; rw [hc9Lo, u64_mul_lo]; rfl
  have hp19Hi : p19Hi = u64Hi (l9_1.ushiftRight 25 * 19#64) := by
    dsimp only [p19Hi]; rw [hc9Lo, u64_shr_hi l9_1 25 (by decide), u64_mul_hi]; rfl
  have he0Lo : e0Lo = u64Lo l0_2 := by dsimp only [e0Lo]; rw [hp19Lo, u64_add_lo]
  have he0Hi : e0Hi = u64Hi l0_2 := by
    simp only [e0Hi, e0Lo, hp19Lo, hp19Hi]
    have hZ : u64Hi l0_1 = 0#32 := u64_and_m26_hi l0
    have hAdd : u64Hi (l9_1.ushiftRight 25 * 19#64) =
        u64Hi (l9_1.ushiftRight 25 * 19#64) + u64Hi l0_1 := by rw [hZ, BitVec.add_zero]
    rw [hAdd]; exact u64_add_hi_c l0_1 (l9_1.ushiftRight 25 * 19#64)
  have hOutEq : ∀ i : Fin 10, outW i.val = dalekReduceSpec L i := by
    have hL : (List.range 10).map outW =
        [u64Lo l0_3, u64Lo l1_3, u64Lo l2_2, u64Lo l3_2,
         u64Lo l4_3, u64Lo l5_3, u64Lo l6_2, u64Lo l7_2,
         u64Lo l8_2, u64Lo l9_2] := by
      simp only [List.cons.injEq, and_true] at hOut4567
      rcases hOut4567 with ⟨ho4, ho5, ho6, ho7⟩
      rw [c4Out, ho4, ho5, ho6, ho7, he0Lo, he0Hi]; dsimp only [m26]
      rw [u64_and_m26 l0_2, u64_shr_lo' l0_2 26 (by decide) (by decide), u64_add_lo]
    intro ⟨k, hk⟩
    have hget := congrArg (fun l => l.getD k 0#32) hL
    have h1 : ((List.range 10).map outW).getD k 0#32 = outW k := by
      simp [List.getD, List.getElem?_map, List.getElem?_range hk]
    rw [h1] at hget; rw [hget]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  have hCalEq : ∀ r ∈ calRegs, st5.mach.data.regs.get r = st.mach.data.regs.get r := by
    simp only [calRegs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at c4Cal
    have hS8 : [stackW1 0, stackW1 1, stackW1 2, stackW1 3, stackW1 4, stackW1 5,
                stackW1 6, stackW1 7] =
        [st.mach.data.regs.get .s7, st.mach.data.regs.get .s6, st.mach.data.regs.get .s5,
         st.mach.data.regs.get .s4, st.mach.data.regs.get .s3, st.mach.data.regs.get .s2,
         st.mach.data.regs.get .s1, st.mach.data.regs.get .s0] := hStackVals
    simp only [List.cons.injEq, and_true] at hS8
    rcases c4Cal with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    rcases hS8 with ⟨s7e, s6e, s5e, s4e, s3e, s2e, s1e, s0e⟩
    have h3Hi : (st3.mach.data.regs.get .s8, st3.mach.data.regs.get .s9,
        st3.mach.data.regs.get .s10, st3.mach.data.regs.get .s11) =
        (st.mach.data.regs.get .s8, st.mach.data.regs.get .s9,
         st.mach.data.regs.get .s10, st.mach.data.regs.get .s11) := by
      have h := congrArg (fun c => c.hdr.hi) hR3; dsimp only [sum3, exp3] at h
      rw [← (hRegs3 .s8).1, ← (hRegs3 .s9).1, ← (hRegs3 .s10).1, ← (hRegs3 .s11).1] at h
      exact h.trans h2bHi
    intro r hr; rw [hRegs5, (hRegs4 r).1]
    simp only [calRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact c0.trans s0e | exact c1.trans s1e | exact c2.trans s2e | exact c3.trans s3e
            | exact c4.trans s4e | exact c5.trans s5e | exact c6.trans s6e | exact c7.trans s7e
            | exact c8.trans (congrArg Prod.fst h3Hi)
            | exact c9.trans (congrArg (fun x => x.2.1) h3Hi)
            | exact c10.trans (congrArg (fun x => x.2.2.1) h3Hi)
            | exact c11.trans (congrArg (fun x => x.2.2.2) h3Hi)
  obtain ⟨hMod, hBndOut⟩ := dalekReduceSpec_mod_p25519 L hBnd
  have hFunEq : (fun i : Fin 10 => outW i.val) = dalekReduceSpec L := funext hOutEq
  refine ⟨st5, stackW1, outW, inW',
          hB12.trans (hB3.trans (hB4.trans (.step hRet (.refl (cfg := bao1xCfg) st5)))),
          by rw [hLog5, hLog4, hLog3, hLog12], hPc5,
          by rw [hRegs5, (hRegs4 .sp).1, c4Sp],
          hCalEq, by rw [hDmem5]; exact hMem4Eq ▸ hMem4,
          hOutEq, by rw [hFunEq]; exact hMod,
          fun i hi => by rw [hOutEq ⟨i, hi⟩]; exact hBndOut ⟨i, hi⟩⟩

/-! ## Axiom Audit (`<= std3`: strictly `propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_subtle_black_box_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_subtle_black_box_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_ct_assign_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_ct_assign_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar29_to_bytes_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar29_to_bytes_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcmp_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcmp_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_reduce_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_reduce_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
