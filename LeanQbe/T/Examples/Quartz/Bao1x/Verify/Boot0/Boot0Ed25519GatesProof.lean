/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof

/-!
# Composed Curve25519 Arithmetic & Ed25519 Verification-Gate Machine-Code Proofs
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519GatesProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom composed RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **Composed Multi-Function Curve25519 Field Arithmetic (`Boot0Steps`):**
   - `bao1xBoot0_fe2625_neg_mod_p25519` (`0x6001_0fd0`, **231 `Boot0Steps`** = 53 prep +
     178 `FieldElement2625::reduce`, universal `fe2625Val out % p25519 = feNeg (fe2625Val a)`)
   - `bao1xBoot0_fe2625_sub_mod_p25519` (`0x6000_f556`, **252 `Boot0Steps`** = 74 prep +
     178 `FieldElement2625::reduce`, universal `fe2625Val out % p25519 = feSub a b`)
2. **Ed25519 Verification Gates, Malleability & Small-Order Checks, and `COMBOHASH` MMIO:**
   - `bao1xBoot0_scalar_highbit_check_exact` (`InternalSignature::try_from` `0x6001_1c42`,
     composing with `bao1xBoot0_subtle_black_box_correct`)
   - `bao1xBoot0_verify_prehashed_gates` (`VerifyingKey::verify_prehashed` `0x6000_6c72`,
     composing with `bao1xBoot0_memcmp_correct`)
   - `bao1xBoot0_verify_strict_gates` (`VerifyingKey::verify_strict` `0x6001_3816`, all 4
     rejection gates + 32-byte `memcmp` acceptance equivalence)
   - `bao1xBoot0_verify_raw_domain_and_combohash` (`0x6001_2cfe`, M0 MMIO write
     `COMBOHASH.SFR_OPT2 := 4` + `"SigEd25519 no Ed25519 collisions"` `0x6001_4624` +
     `phflag = 1, s1 = 34` vs `s1 = 0`)
   - `bao1xBoot0_is_small_order_calls_exact` (`EdwardsPoint::is_small_order` `0x6001_1ad8`,
     exact 3 consecutive doublings `[8]P` + `.rodata` `ONE` `0x6001_6830` + `subtle::black_box`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

@[expose] public section

/-! ## 1. Verified Traces for `neg`, `sub_assign`, and Ed25519 Verification Gates -/

private def tr_fe2625_neg_prep : List (BitVec 32 × Nat × Operation) := [
  (0x60010fd0#32, 2, .ADDI .sp .sp (.int64 (-128))),
  (0x60010fd2#32, 2, .SW .ra ⟨.sp, (.int64 124)⟩),
  (0x60010fd4#32, 2, .SW .s0 ⟨.sp, (.int64 120)⟩), (0x60010fd6#32, 2, .ADD .s0 .x0 .a0),
  (0x60010fd8#32, 4, .LUI .a6 (.int64 0x40000)), (0x60010fdc#32, 4, .LW .t0 ⟨.a0, (.int64 0)⟩),
  (0x60010fe0#32, 4, .LW .a7 ⟨.a0, (.int64 4)⟩), (0x60010fe4#32, 4, .LW .t3 ⟨.a0, (.int64 8)⟩),
  (0x60010fe8#32, 4, .LW .t1 ⟨.a0, (.int64 12)⟩), (0x60010fec#32, 2, .LW .a5 ⟨.a0, (.int64 16)⟩),
  (0x60010fee#32, 4, .LW .t2 ⟨.a0, (.int64 20)⟩), (0x60010ff2#32, 2, .LW .a2 ⟨.a0, (.int64 24)⟩),
  (0x60010ff4#32, 2, .LW .a1 ⟨.a0, (.int64 28)⟩), (0x60010ff6#32, 2, .LW .a4 ⟨.a0, (.int64 32)⟩),
  (0x60010ff8#32, 2, .LW .a0 ⟨.a0, (.int64 36)⟩),
  (0x60010ffa#32, 2, .ADDI .a6 .a6 (.int64 (-16))), (0x60010ffc#32, 4, .SUB .a3 .a6 .t0),
  (0x60011000#32, 4, .SUB .t0 .a6 .t3), (0x60011004#32, 4, .SUB .t4 .a6 .a5),
  (0x60011008#32, 4, .SUB .t3 .a6 .a2), (0x6001100c#32, 4, .SUB .a6 .a6 .a4),
  (0x60011010#32, 4, .LUI .a4 (.int64 0x20000)), (0x60011014#32, 2, .ADDI .a4 .a4 (.int64 (-16))),
  (0x60011016#32, 4, .SUB .a7 .a4 .a7), (0x6001101a#32, 4, .SUB .a2 .a4 .t1),
  (0x6001101e#32, 4, .SUB .a5 .a4 .t2), (0x60011022#32, 4, .SUB .a1 .a4 .a1),
  (0x60011026#32, 2, .SUB .a4 .a4 .a0), (0x60011028#32, 4, .ADDI .a0 .a3 (.int64 (-288))),
  (0x6001102c#32, 2, .SW .t0 ⟨.sp, (.int64 16)⟩), (0x6001102e#32, 2, .SW .x0 ⟨.sp, (.int64 20)⟩),
  (0x60011030#32, 2, .SW .a2 ⟨.sp, (.int64 24)⟩), (0x60011032#32, 2, .SW .x0 ⟨.sp, (.int64 28)⟩),
  (0x60011034#32, 2, .SW .t4 ⟨.sp, (.int64 32)⟩), (0x60011036#32, 2, .SW .x0 ⟨.sp, (.int64 36)⟩),
  (0x60011038#32, 2, .SW .a5 ⟨.sp, (.int64 40)⟩), (0x6001103a#32, 2, .SW .x0 ⟨.sp, (.int64 44)⟩),
  (0x6001103c#32, 2, .SW .t3 ⟨.sp, (.int64 48)⟩), (0x6001103e#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩),
  (0x60011040#32, 2, .SW .a1 ⟨.sp, (.int64 56)⟩), (0x60011042#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩),
  (0x60011044#32, 2, .SW .a0 ⟨.sp, (.int64 0)⟩), (0x60011046#32, 2, .SW .x0 ⟨.sp, (.int64 4)⟩),
  (0x60011048#32, 2, .SW .a7 ⟨.sp, (.int64 8)⟩), (0x6001104a#32, 2, .SW .x0 ⟨.sp, (.int64 12)⟩),
  (0x6001104c#32, 2, .SW .a6 ⟨.sp, (.int64 64)⟩), (0x6001104e#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩),
  (0x60011050#32, 2, .SW .a4 ⟨.sp, (.int64 72)⟩), (0x60011052#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩),
  (0x60011054#32, 2, .ADDI .a0 .sp (.int64 80)), (0x60011056#32, 2, .ADD .a1 .x0 .sp),
  (0x60011058#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x6001105c#32, 4, .JALR .ra .ra (.int64 718))
]
private def tr_fe2625_sub_prep : List (BitVec 32 × Nat × Operation) := [
  (0x6000f556#32, 2, .ADDI .sp .sp (.int64 (-144))),
  (0x6000f558#32, 2, .SW .ra ⟨.sp, (.int64 140)⟩),
  (0x6000f55a#32, 2, .SW .s0 ⟨.sp, (.int64 136)⟩),
  (0x6000f55c#32, 2, .SW .s1 ⟨.sp, (.int64 132)⟩), (0x6000f55e#32, 2, .ADD .s0 .x0 .a0),
  (0x6000f560#32, 4, .LUI .a6 (.int64 0x40000)), (0x6000f564#32, 4, .LUI .a7 (.int64 0x20000)),
  (0x6000f568#32, 4, .LW .t0 ⟨.a0, (.int64 0)⟩), (0x6000f56c#32, 4, .LW .t1 ⟨.a0, (.int64 4)⟩),
  (0x6000f570#32, 4, .LW .t2 ⟨.a0, (.int64 8)⟩), (0x6000f574#32, 4, .LW .t3 ⟨.a0, (.int64 12)⟩),
  (0x6000f578#32, 4, .LW .t4 ⟨.a0, (.int64 16)⟩), (0x6000f57c#32, 2, .LW .a3 ⟨.a0, (.int64 20)⟩),
  (0x6000f57e#32, 2, .LW .a4 ⟨.a0, (.int64 24)⟩), (0x6000f580#32, 2, .LW .a5 ⟨.a0, (.int64 28)⟩),
  (0x6000f582#32, 2, .LW .a0 ⟨.a0, (.int64 32)⟩), (0x6000f584#32, 2, .LW .a2 ⟨.s0, (.int64 36)⟩),
  (0x6000f586#32, 2, .ADDI .a6 .a6 (.int64 (-16))),
  (0x6000f588#32, 2, .ADDI .a7 .a7 (.int64 (-16))), (0x6000f58a#32, 2, .ADD .t0 .t0 .a6),
  (0x6000f58c#32, 2, .ADD .t1 .t1 .a7), (0x6000f58e#32, 2, .ADD .t2 .t2 .a6),
  (0x6000f590#32, 2, .ADD .t3 .t3 .a7), (0x6000f592#32, 2, .ADD .t4 .t4 .a6),
  (0x6000f594#32, 4, .ADD .s1 .a3 .a7), (0x6000f598#32, 4, .ADD .t5 .a4 .a6),
  (0x6000f59c#32, 4, .ADD .t6 .a5 .a7), (0x6000f5a0#32, 2, .ADD .a6 .a6 .a0),
  (0x6000f5a2#32, 2, .ADD .a7 .a7 .a2), (0x6000f5a4#32, 2, .LW .a0 ⟨.a1, (.int64 0)⟩),
  (0x6000f5a6#32, 2, .LW .a2 ⟨.a1, (.int64 4)⟩), (0x6000f5a8#32, 2, .LW .a4 ⟨.a1, (.int64 8)⟩),
  (0x6000f5aa#32, 2, .LW .a5 ⟨.a1, (.int64 12)⟩), (0x6000f5ac#32, 4, .SUB .a0 .t0 .a0),
  (0x6000f5b0#32, 4, .SUB .t0 .t1 .a2), (0x6000f5b4#32, 4, .SUB .t2 .t2 .a4),
  (0x6000f5b8#32, 4, .SUB .t1 .t3 .a5), (0x6000f5bc#32, 2, .LW .a2 ⟨.a1, (.int64 16)⟩),
  (0x6000f5be#32, 2, .LW .a5 ⟨.a1, (.int64 20)⟩), (0x6000f5c0#32, 2, .LW .a4 ⟨.a1, (.int64 24)⟩),
  (0x6000f5c2#32, 2, .LW .a3 ⟨.a1, (.int64 28)⟩), (0x6000f5c4#32, 4, .SUB .a2 .t4 .a2),
  (0x6000f5c8#32, 2, .SUB .s1 .s1 .a5), (0x6000f5ca#32, 2, .LW .a5 ⟨.a1, (.int64 32)⟩),
  (0x6000f5cc#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩), (0x6000f5ce#32, 4, .SUB .a4 .t5 .a4),
  (0x6000f5d2#32, 4, .SUB .a3 .t6 .a3), (0x6000f5d6#32, 4, .SUB .a5 .a6 .a5),
  (0x6000f5da#32, 4, .SUB .a1 .a7 .a1), (0x6000f5de#32, 4, .ADDI .a0 .a0 (.int64 (-288))),
  (0x6000f5e2#32, 2, .SW .t2 ⟨.sp, (.int64 64)⟩), (0x6000f5e4#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩),
  (0x6000f5e6#32, 2, .SW .t1 ⟨.sp, (.int64 72)⟩), (0x6000f5e8#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩),
  (0x6000f5ea#32, 2, .SW .a2 ⟨.sp, (.int64 80)⟩), (0x6000f5ec#32, 2, .SW .x0 ⟨.sp, (.int64 84)⟩),
  (0x6000f5ee#32, 2, .SW .s1 ⟨.sp, (.int64 88)⟩), (0x6000f5f0#32, 2, .SW .x0 ⟨.sp, (.int64 92)⟩),
  (0x6000f5f2#32, 2, .SW .a4 ⟨.sp, (.int64 96)⟩), (0x6000f5f4#32, 2, .SW .x0 ⟨.sp, (.int64 100)⟩),
  (0x6000f5f6#32, 2, .SW .a3 ⟨.sp, (.int64 104)⟩),
  (0x6000f5f8#32, 2, .SW .x0 ⟨.sp, (.int64 108)⟩), (0x6000f5fa#32, 2, .SW .a0 ⟨.sp, (.int64 48)⟩),
  (0x6000f5fc#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩), (0x6000f5fe#32, 2, .SW .t0 ⟨.sp, (.int64 56)⟩),
  (0x6000f600#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩), (0x6000f602#32, 2, .SW .a5 ⟨.sp, (.int64 112)⟩),
  (0x6000f604#32, 2, .SW .x0 ⟨.sp, (.int64 116)⟩),
  (0x6000f606#32, 2, .SW .a1 ⟨.sp, (.int64 120)⟩),
  (0x6000f608#32, 2, .SW .x0 ⟨.sp, (.int64 124)⟩), (0x6000f60a#32, 2, .ADDI .a0 .sp (.int64 8)),
  (0x6000f60c#32, 2, .ADDI .a1 .sp (.int64 48)), (0x6000f60e#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6000f612#32, 4, .JALR .ra .ra (.int64 (-744)))
]
private def tr_sig_highbit : List (BitVec 32 × Nat × Operation) := [
  (0x60011c9c#32, 4, .LB .a0 ⟨.sp, (.int64 487)⟩), (0x60011ca0#32, 4, .SLTI .a0 .a0 (.int64 0)),
  (0x60011ca4#32, 4, .XORI .a0 .a0 (.int64 1)), (0x60011ca8#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x60011cac#32, 4, .JALR .ra .ra (.int64 640))
]
private def tr_sig_reject_chk : List (BitVec 32 × Nat × Operation) := [
  (0x60012c70#32, 2, .AND .a0 .a0 .a1), (0x60012c72#32, 4, .ANDI .a0 .a0 (.int64 255)),
  (0x60012c76#32, 4, .AUIPC .ra (.int64 0xffffb)), (0x60012c7a#32, 4, .JALR .ra .ra (.int64 690))
]
private def tr_verify_ph_entry : List (BitVec 32 × Nat × Operation) := [
  (0x60006c72#32, 2, .ADDI .sp .sp (.int64 (-320))),
  (0x60006c74#32, 4, .SW .ra ⟨.sp, (.int64 316)⟩),
  (0x60006c78#32, 4, .SW .s0 ⟨.sp, (.int64 312)⟩),
  (0x60006c7c#32, 4, .SW .s1 ⟨.sp, (.int64 308)⟩), (0x60006c80#32, 2, .ADD .s1 .x0 .a1),
  (0x60006c82#32, 2, .ADD .s0 .x0 .a0), (0x60006c84#32, 2, .ADDI .a0 .sp (.int64 136)),
  (0x60006c86#32, 2, .ADD .a1 .x0 .a2), (0x60006c88#32, 4, .AUIPC .ra (.int64 0xb)),
  (0x60006c8c#32, 4, .JALR .ra .ra (.int64 (-70)))
]
private def tr_verify_ph_reject : List (BitVec 32 × Nat × Operation) := [
  (0x60006c96#32, 2, .ADDI .a0 .x0 (.int64 1)), (0x60006c98#32, 2, .JAL .x0 (.int64 90))
]
private def tr_verify_ph_epil : List (BitVec 32 × Nat × Operation) := [
  (0x60006cf2#32, 4, .LW .ra ⟨.sp, (.int64 316)⟩),
  (0x60006cf6#32, 4, .LW .s0 ⟨.sp, (.int64 312)⟩),
  (0x60006cfa#32, 4, .LW .s1 ⟨.sp, (.int64 308)⟩), (0x60006cfe#32, 2, .ADDI .sp .sp (.int64 320))
]
private def tr_verify_ph_call_raw : List (BitVec 32 × Nat × Operation) := [
  (0x60006cc8#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006cca#32, 2, .ADDI .a2 .sp (.int64 8)),
  (0x60006ccc#32, 2, .ADDI .a3 .x0 (.int64 1)), (0x60006cce#32, 2, .ADDI .a4 .sp (.int64 72)),
  (0x60006cd0#32, 4, .ADDI .a5 .x0 (.int64 64)), (0x60006cd4#32, 2, .ADD .a1 .x0 .s0),
  (0x60006cd6#32, 4, .AUIPC .ra (.int64 0xc)), (0x60006cda#32, 4, .JALR .ra .ra (.int64 40))
]
private def tr_verify_ph_call_cmp : List (BitVec 32 × Nat × Operation) := [
  (0x60006cde#32, 2, .ADDI .a0 .sp (.int64 136)), (0x60006ce0#32, 2, .ADDI .a1 .sp (.int64 8)),
  (0x60006ce2#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x60006ce6#32, 4, .AUIPC .ra (.int64 0xd)),
  (0x60006cea#32, 4, .JALR .ra .ra (.int64 238))
]
private def tr_verify_st_entry : List (BitVec 32 × Nat × Operation) := [
  (0x60013816#32, 2, .ADDI .sp .sp (.int64 (-416))),
  (0x60013818#32, 4, .SW .ra ⟨.sp, (.int64 412)⟩),
  (0x6001381c#32, 4, .SW .s0 ⟨.sp, (.int64 408)⟩),
  (0x60013820#32, 4, .SW .s1 ⟨.sp, (.int64 404)⟩),
  (0x60013824#32, 4, .SW .s2 ⟨.sp, (.int64 400)⟩), (0x60013828#32, 2, .ADD .s2 .x0 .a2),
  (0x6001382a#32, 2, .ADD .s1 .x0 .a1), (0x6001382c#32, 2, .ADD .s0 .x0 .a0),
  (0x6001382e#32, 2, .ADDI .a0 .sp (.int64 236)), (0x60013830#32, 2, .ADD .a1 .x0 .a3),
  (0x60013832#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x60013836#32, 4, .JALR .ra .ra (.int64 1040))
]
private def tr_verify_st_reject : List (BitVec 32 × Nat × Operation) := [
  (0x6001388c#32, 2, .ADDI .a0 .x0 (.int64 1)), (0x6001388e#32, 4, .LW .ra ⟨.sp, (.int64 412)⟩),
  (0x60013892#32, 4, .LW .s0 ⟨.sp, (.int64 408)⟩),
  (0x60013896#32, 4, .LW .s1 ⟨.sp, (.int64 404)⟩),
  (0x6001389a#32, 4, .LW .s2 ⟨.sp, (.int64 400)⟩), (0x6001389e#32, 2, .ADDI .sp .sp (.int64 416))
]
private def tr_verify_st_call_raw : List (BitVec 32 × Nat × Operation) := [
  (0x600138a2#32, 2, .ADDI .a0 .sp (.int64 236)), (0x600138a4#32, 2, .ADDI .a2 .sp (.int64 12)),
  (0x600138a6#32, 2, .ADD .a1 .x0 .s0), (0x600138a8#32, 2, .ADDI .a3 .x0 (.int64 0)),
  (0x600138aa#32, 2, .ADD .a4 .x0 .s1), (0x600138ac#32, 2, .ADD .a5 .x0 .s2),
  (0x600138ae#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x600138b2#32, 4, .JALR .ra .ra (.int64 1104))
]
private def tr_verify_st_call_cmp : List (BitVec 32 × Nat × Operation) := [
  (0x600138b6#32, 2, .ADDI .a0 .sp (.int64 236)), (0x600138b8#32, 2, .ADDI .a1 .sp (.int64 12)),
  (0x600138ba#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x600138be#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x600138c2#32, 4, .JALR .ra .ra (.int64 1302))
]
private def tr_verify_raw_pre_mmio : List (BitVec 32 × Nat × Operation) := [
  (0x60012cfe#32, 2, .ADDI .sp .sp (.int64 (-256))),
  (0x60012d00#32, 2, .SW .ra ⟨.sp, (.int64 252)⟩),
  (0x60012d02#32, 2, .SW .s0 ⟨.sp, (.int64 248)⟩),
  (0x60012d04#32, 2, .SW .s1 ⟨.sp, (.int64 244)⟩),
  (0x60012d06#32, 2, .SW .s2 ⟨.sp, (.int64 240)⟩),
  (0x60012d08#32, 2, .SW .s3 ⟨.sp, (.int64 236)⟩),
  (0x60012d0a#32, 2, .SW .s4 ⟨.sp, (.int64 232)⟩),
  (0x60012d0c#32, 2, .SW .s5 ⟨.sp, (.int64 228)⟩),
  (0x60012d0e#32, 2, .SW .s6 ⟨.sp, (.int64 224)⟩),
  (0x60012d10#32, 2, .SW .s7 ⟨.sp, (.int64 220)⟩),
  (0x60012d12#32, 2, .SW .s8 ⟨.sp, (.int64 216)⟩),
  (0x60012d14#32, 2, .SW .s9 ⟨.sp, (.int64 212)⟩),
  (0x60012d16#32, 2, .SW .s10 ⟨.sp, (.int64 208)⟩),
  (0x60012d18#32, 2, .SW .s11 ⟨.sp, (.int64 204)⟩),
  (0x60012d1a#32, 4, .ADDI .sp .sp (.int64 (-2048))),
  (0x60012d1e#32, 4, .ADDI .sp .sp (.int64 (-1888))), (0x60012d22#32, 2, .ADD .s6 .x0 .a5),
  (0x60012d24#32, 2, .ADD .s4 .x0 .a4), (0x60012d26#32, 2, .ADD .s0 .x0 .a3),
  (0x60012d28#32, 2, .ADD .s5 .x0 .a2), (0x60012d2a#32, 2, .ADD .s8 .x0 .a1),
  (0x60012d2c#32, 2, .ADD .s2 .x0 .a0), (0x60012d2e#32, 4, .ADDI .s7 .sp (.int64 2047)),
  (0x60012d32#32, 4, .ADDI .s7 .s7 (.int64 369)), (0x60012d36#32, 4, .LUI .s1 (.int64 0x4002b)),
  (0x60012d3a#32, 2, .ADDI .a0 .x0 (.int64 4))
]
private def tr_verify_raw_dom_ph : List (BitVec 32 × Nat × Operation) := [
  (0x60012d7e#32, 4, .LUI .a1 (.int64 0x60014)), (0x60012d82#32, 4, .ADDI .a1 .a1 (.int64 1572)),
  (0x60012d86#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x60012d8a#32, 2, .ADD .a0 .x0 .s3),
  (0x60012d8c#32, 4, .AUIPC .ra (.int64 0x1)), (0x60012d90#32, 4, .JALR .ra .ra (.int64 104))
]
private def tr_verify_raw_dom_flag : List (BitVec 32 × Nat × Operation) := [
  (0x60012d94#32, 2, .ADDI .a0 .x0 (.int64 1)), (0x60012d96#32, 4, .SB .a0 ⟨.s7, (.int64 64)⟩),
  (0x60012d9a#32, 4, .ADDI .s1 .x0 (.int64 34)), (0x60012d9e#32, 2, .JAL .x0 (.int64 4))
]

private theorem chk_fe2625_neg_prep : boot0CheckTrace tr_fe2625_neg_prep := by decide
private theorem chk_fe2625_sub_prep : boot0CheckTrace tr_fe2625_sub_prep := by decide
private theorem chk_sig_highbit : boot0CheckTrace tr_sig_highbit := by decide
private theorem chk_sig_reject_chk : boot0CheckTrace tr_sig_reject_chk := by decide
private theorem chk_verify_ph_entry : boot0CheckTrace tr_verify_ph_entry := by decide
private theorem chk_verify_ph_reject : boot0CheckTrace tr_verify_ph_reject := by decide
private theorem chk_verify_ph_epil : boot0CheckTrace tr_verify_ph_epil := by decide
private theorem chk_verify_ph_call_raw : boot0CheckTrace tr_verify_ph_call_raw := by decide
private theorem chk_verify_ph_call_cmp : boot0CheckTrace tr_verify_ph_call_cmp := by decide
private theorem chk_verify_st_entry : boot0CheckTrace tr_verify_st_entry := by decide
private theorem chk_verify_st_reject : boot0CheckTrace tr_verify_st_reject := by decide
private theorem chk_verify_st_call_raw : boot0CheckTrace tr_verify_st_call_raw := by decide
private theorem chk_verify_st_call_cmp : boot0CheckTrace tr_verify_st_call_cmp := by decide
private theorem chk_verify_raw_pre_mmio : boot0CheckTrace tr_verify_raw_pre_mmio := by decide
private theorem chk_verify_raw_dom_ph : boot0CheckTrace tr_verify_raw_dom_ph := by decide
private theorem chk_verify_raw_dom_flag : boot0CheckTrace tr_verify_raw_dom_flag := by decide

private theorem boot0_ret_at_6d00 :
    boot0FetchDecode 0x6000_6d00#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_138a0 :
    boot0FetchDecode 0x6001_38a0#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_sw_combohash_12d3c :
    boot0FetchDecode 0x6001_2d3c#32 = some (2, ⟨.SW .a0 ⟨.s1, .int64 20⟩⟩) := by decide
private def tr_blk_local : List (BitVec 32 × Nat × Operation) := [
  (0x6000df28#32, 2, .ADDI .sp .sp (.int64 (-16))),
  (0x6000df2a#32, 4, .SB .a0 ⟨.sp, (.int64 15)⟩), (0x6000df2e#32, 4, .LBU .a0 ⟨.sp, (.int64 15)⟩),
  (0x6000df32#32, 2, .ADDI .sp .sp (.int64 16))
]
private theorem chk_blk_local : boot0CheckTrace tr_blk_local := by decide
private theorem ret_df34_local :
    boot0FetchDecode 0x6000_df34#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem sum10_pair (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) =
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) +
    (a5 + b5) + (a6 + b6) + (a7 + b7) + (a8 + b8) + (a9 + b9) := by
  have s2 : ∀ x y z w : Nat, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by omega
  rw [s2]; congr 1; rw [s2]; congr 1; rw [s2]; congr 1; rw [s2]; congr 1; rw [s2]; congr 1
  rw [s2]; congr 1; rw [s2]; congr 1; rw [s2]; congr 1; rw [s2]

/-! ## 2. Composed Curve25519 Arithmetic (`neg` 231 steps & `sub_assign` 252 steps) -/

private def p16Limb : Fin 10 → BitVec 32
  | ⟨0, _⟩ => 0x3ffffed0#32 | ⟨1, _⟩ => 0x1ffffff0#32 | ⟨2, _⟩ => 0x3ffffff0#32
  | ⟨3, _⟩ => 0x1ffffff0#32 | ⟨4, _⟩ => 0x3ffffff0#32 | ⟨5, _⟩ => 0x1ffffff0#32
  | ⟨6, _⟩ => 0x3ffffff0#32 | ⟨7, _⟩ => 0x1ffffff0#32 | ⟨8, _⟩ => 0x3ffffff0#32
  | ⟨9, _⟩ => 0x1ffffff0#32

private theorem fe2625Val_p16Limb : fe2625Val p16Limb = 16 * p25519 :=
  beq_iff_eq.mp (by decide)

private theorem u64Lo_zext32 (x : BitVec 32) : u64Lo (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 0 32).getLsbD i = x.getLsbD i
  simp [hi, show i < 64 by omega]

private theorem u64Hi_zext32 (x : BitVec 32) : u64Hi (x.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((x.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

private theorem zext64_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv32_sub_toNat_of_le (a b : BitVec 32) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have ha := a.isLt; have hb := b.isLt
  have h1 : 2 ^ 32 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 32 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem fe2625_neg_alg (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (p16Limb i - a i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
    fe2625Val64 L % p25519 = feNeg (fe2625Val a) := by
  intro L
  have hLe : ∀ i : Fin 10, (a i).toNat ≤ (p16Limb i).toNat := by
    intro ⟨k, hk⟩; have hb := hBnd ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16Limb]; rw [BitVec.toNat_ofNat]; omega
  have hSub : ∀ i : Fin 10, (L i).toNat = (p16Limb i).toNat - (a i).toNat := by
    intro i; dsimp only [L]; rw [zext64_toNat, bv32_sub_toNat_of_le _ _ (hLe i)]
  constructor
  · intro i; rw [hSub i]; have := (p16Limb i).isLt; omega
  · have hAdd : fe2625Val64 L + fe2625Val a = 16 * p25519 := by
      rw [← fe2625Val_p16Limb]; unfold fe2625Val64 fe2625Val
      have s0 := hSub ⟨0, by decide⟩; have l0 := hLe ⟨0, by decide⟩
      have s1 := hSub ⟨1, by decide⟩; have l1 := hLe ⟨1, by decide⟩
      have s2 := hSub ⟨2, by decide⟩; have l2 := hLe ⟨2, by decide⟩
      have s3 := hSub ⟨3, by decide⟩; have l3 := hLe ⟨3, by decide⟩
      have s4 := hSub ⟨4, by decide⟩; have l4 := hLe ⟨4, by decide⟩
      have s5 := hSub ⟨5, by decide⟩; have l5 := hLe ⟨5, by decide⟩
      have s6 := hSub ⟨6, by decide⟩; have l6 := hLe ⟨6, by decide⟩
      have s7 := hSub ⟨7, by decide⟩; have l7 := hLe ⟨7, by decide⟩
      have s8 := hSub ⟨8, by decide⟩; have l8 := hLe ⟨8, by decide⟩
      have s9 := hSub ⟨9, by decide⟩; have l9 := hLe ⟨9, by decide⟩
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
      have hT : ∀ (x y s : Nat), y ≤ x → (x - y) * s + y * s = x * s := by
        intro x y s hy; rw [← Nat.add_mul, Nat.sub_add_cancel hy]
      rw [sum10_pair, Nat.sub_add_cancel l0,
          hT _ _ (2 ^ 26) l1, hT _ _ (2 ^ 51) l2, hT _ _ (2 ^ 77) l3, hT _ _ (2 ^ 102) l4,
          hT _ _ (2 ^ 128) l5, hT _ _ (2 ^ 153) l6, hT _ _ (2 ^ 179) l7, hT _ _ (2 ^ 204) l8,
          hT _ _ (2 ^ 230) l9]
    unfold feNeg
    have hMod : ∀ (p x y : Nat), 0 < p → y + x = 16 * p → y % p = (p - x % p) % p := by
      intro p x y hp hEq
      have h1 : (y % p + x % p) % p = 0 := by rw [← Nat.add_mod, hEq, Nat.mul_mod_left]
      have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
      by_cases hlt : y % p + x % p < p
      · rw [Nat.mod_eq_of_lt hlt] at h1
        have hy0 : y % p = 0 := by omega
        have hx0 : x % p = 0 := by omega
        rw [hy0, hx0, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        have hEq2 : p - x % p = y % p := by omega
        rw [hEq2, Nat.mod_eq_of_lt hy]
    exact hMod p25519 (fe2625Val a) (fe2625Val64 L) p25519_pos hAdd

private theorem fe2625_sub_alg (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (a i + p16Limb i - b i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
    fe2625Val64 L % p25519 = feSub (fe2625Val a) (fe2625Val b) := by
  intro L
  have hLe : ∀ i : Fin 10, (b i).toNat ≤ (p16Limb i).toNat := by
    intro ⟨k, hk⟩; have hb := hB ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16Limb]; rw [BitVec.toNat_ofNat]; omega
  have hNoOv : ∀ i : Fin 10, (a i).toNat + (p16Limb i).toNat < 2 ^ 32 := by
    intro ⟨k, hk⟩; have ha := hA ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16Limb]; rw [BitVec.toNat_ofNat]; omega
  have hSub : ∀ i : Fin 10, (L i).toNat = (a i).toNat + (p16Limb i).toNat - (b i).toNat := by
    intro i; dsimp only [L]
    have hAdd : (a i + p16Limb i).toNat = (a i).toNat + (p16Limb i).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hNoOv i)]
    rw [zext64_toNat, bv32_sub_toNat_of_le _ _ (by rw [hAdd]; have := hLe i; omega), hAdd]
  constructor
  · intro i; rw [hSub i]; have := hNoOv i; omega
  · have hAdd : fe2625Val64 L + fe2625Val b = fe2625Val a + 16 * p25519 := by
      rw [← fe2625Val_p16Limb]; unfold fe2625Val64 fe2625Val
      have s0 := hSub ⟨0, by decide⟩; have l0 := hLe ⟨0, by decide⟩
      have s1 := hSub ⟨1, by decide⟩; have l1 := hLe ⟨1, by decide⟩
      have s2 := hSub ⟨2, by decide⟩; have l2 := hLe ⟨2, by decide⟩
      have s3 := hSub ⟨3, by decide⟩; have l3 := hLe ⟨3, by decide⟩
      have s4 := hSub ⟨4, by decide⟩; have l4 := hLe ⟨4, by decide⟩
      have s5 := hSub ⟨5, by decide⟩; have l5 := hLe ⟨5, by decide⟩
      have s6 := hSub ⟨6, by decide⟩; have l6 := hLe ⟨6, by decide⟩
      have s7 := hSub ⟨7, by decide⟩; have l7 := hLe ⟨7, by decide⟩
      have s8 := hSub ⟨8, by decide⟩; have l8 := hLe ⟨8, by decide⟩
      have s9 := hSub ⟨9, by decide⟩; have l9 := hLe ⟨9, by decide⟩
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
      have hT : ∀ (x y z s : Nat), z ≤ y → (x + y - z) * s + z * s = x * s + y * s := by
        intro x y z s hz; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
      rw [sum10_pair, Nat.sub_add_cancel (by omega : (b ⟨0, by decide⟩).toNat ≤ _),
          hT _ _ _ (2 ^ 26) l1, hT _ _ _ (2 ^ 51) l2, hT _ _ _ (2 ^ 77) l3,
          hT _ _ _ (2 ^ 102) l4, hT _ _ _ (2 ^ 128) l5, hT _ _ _ (2 ^ 153) l6,
          hT _ _ _ (2 ^ 179) l7, hT _ _ _ (2 ^ 204) l8, hT _ _ _ (2 ^ 230) l9, ← sum10_pair]
    unfold feSub
    have hMod : ∀ (p x y z : Nat), 0 < p → z + y = x + 16 * p → z % p = (x + p - y % p) % p := by
      intro p x y z hp hEq
      have h1 : (z + y) % p = (x + 16 * p) % p := congrArg (· % p) hEq
      rw [Nat.add_mul_mod_self_right] at h1
      have h2 : (z % p + y % p) % p = x % p := by rw [← Nat.add_mod]; exact h1
      have hz := Nat.mod_lt z hp; have hy := Nat.mod_lt y hp; have hx := Nat.mod_lt x hp
      have hRedX : (x + p - y % p) % p = (x % p + p - y % p) % p := by
        rw [Nat.add_sub_assoc (Nat.le_of_lt hy), Nat.add_sub_assoc (Nat.le_of_lt hy),
            Nat.add_mod x (p - y % p), Nat.add_mod (x % p) (p - y % p), Nat.mod_mod]
      rw [hRedX]
      by_cases hlt : z % p + y % p < p
      · rw [Nat.mod_eq_of_lt hlt] at h2
        have h3 : x % p + p - y % p = z % p + 1 * p := by omega
        rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
        have h3 : x % p + p - y % p = z % p := by omega
        rw [h3, Nat.mod_eq_of_lt hz]
    exact hMod p25519 (fe2625Val a) (fe2625Val b) (fe2625Val64 L) p25519_pos hAdd

/-- **Universal 231-Step Composed Machine-Code Proof of `FieldElement2625::neg` (`0x6001_0fd0`):**
Executes 53 prep steps (`16p - a`), calls `0x6000_f326` (`FieldElement2625::reduce`), executes
all 178 reduction steps (`231` `Boot0Steps` total, zero MMIO), and returns to `0x6001_1060`
with stack `[spBase+80..spBase+120)` holding `outW` such that
**`fe2625Val (fun i => outW i.val) % p25519 = feNeg (fe2625Val (fun i => a i.val))`**! -/
theorem bao1xBoot0_fe2625_neg_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA : BitVec 32) (redStkW stackW a : Nat → BitVec 32) (dummy2 : CryptoRegion)
    (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_NEG)
    (hSp : st.mach.data.regs.get .sp = spBase + 128#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hRa : st.mach.data.regs.get .ra = ra)
    (hBnd : ∀ i < 10, (a i).toNat < 2 ^ 27)
    (hSp4 : (spBase - 32#32).toNat % 4 = 0) (hSpLo : 32 ≤ spBase.toNat)
    (hMem : (CryptoMem.mk (.word spBase 32 stackW) (.word pA 10 a) dummy2).Matches
      ((CryptoRegion.word (spBase - 32#32) 8 redStkW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (outW : Nat → BitVec 32),
      Boot0Steps env 231 st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x6001_1060#32 ∧
      st'.mach.data.regs.get .sp = spBase ∧
      st'.mach.data.regs.get .s0 = pA ∧
      (∃ Rest, (st'.mach.data.dmem =⋆
        (CryptoRegion.word (spBase + 80#32) 10 outW).asSep ⋆ Rest)) ∧
      fe2625Val (fun i => outW i.val) % p25519 = feNeg (fe2625Val (fun i => a i.val)) ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  let m0 : CryptoMem := ⟨.word spBase 32 stackW, .word pA 10 a, dummy2⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 128#32), (.a0, .ptr 1 pA 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, by simpa [RVal.eval] using hA0, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  let cEv : BitVec 32 := ((0x40000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-16 : Int64).toBitVec.setWidth 32)
  let cOd : BitVec 32 := ((0x20000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-16 : Int64).toBitVec.setWidth 32)
  let sumP (s : CryptoSymState) :=
    let sw := match s.mem.r0 with | .word _ _ w => w | _ => stackW
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .a0).eval, (s.regs.get .a1).eval,
     (s.regs.get .ra).eval, (s.regs.get .s0).eval,
     s.mem.r0.base, s.mem.r0.size,
     (match s.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false),
     s.mem.r1, s.mem.r2, (List.range 20).map sw)
  have hSumP : (cryptoSymTrace tr_fe2625_neg_prep ⟨PC_FE2625_NEG, r0, m0⟩).map sumP =
      some (PC_FE2625_REDUCE, spBase + 0#32, spBase + 80#32, spBase + 0#32,
            0x6001_1060#32, pA + 0#32, spBase, 128, true, .word pA 10 a, dummy2,
            [(cEv - a 0) + (-288 : Int64).toBitVec.setWidth 32, 0#32, cOd - a 1, 0#32,
             cEv - a 2, 0#32, cOd - a 3, 0#32, cEv - a 4, 0#32, cOd - a 5, 0#32,
             cEv - a 6, 0#32, cOd - a 7, 0#32, cEv - a 8, 0#32, cOd - a 9, 0#32]) := rfl
  obtain ⟨cs1, hTr1, hR1⟩ := option_map_some_exists hSumP
  dsimp only [sumP] at hR1; simp only [Prod.mk.injEq] at hR1
  rcases hR1 with ⟨c1Pc, c1Sp, c1A0, c1A1, c1Ra, c1S0, c1R0B, c1R0S, c1R0K, c1R1, c1R2, c1Limbs⟩
  obtain ⟨st1, hB1, hLog1, hPc1, hRegs1, hMem1⟩ := cryptoSymTrace_sound env tr_fe2625_neg_prep
    chk_fe2625_neg_prep ⟨hPc, hAg0, hMem⟩ hTr1
  let stk1 := match cs1.mem.r0 with | .word _ _ w => w | _ => stackW
  have hR0Eq : cs1.mem.r0 = .word spBase 32 stk1 := by
    dsimp only [stk1]; cases h : cs1.mem.r0 with
    | byte _ _ _ => rw [h] at c1R0K; cases c1R0K
    | word b n w =>
      rw [h] at c1R0B c1R0S; dsimp only [CryptoRegion.base, CryptoRegion.size] at c1R0B c1R0S
      subst c1R0B; have : n = 32 := by omega
      subst this; rfl
  -- Split caller stack `[spBase..spBase+128)` into `[+0..+80)` (a1), `[+80..+120)` (a0), tail
  rcases hMem1 with ⟨hV0, hV1, hV2, hSep1⟩
  rw [hR0Eq] at hV0 hSep1
  have hS1 := wordRegion_split_at spBase 20 12 stk1 (by decide)
  have hS2 := wordRegion_split_at (spBase + 80#32) 10 2 (fun i => stk1 (20 + i)) (by decide)
  have h80 : BitVec.ofNat 32 (4 * 20) = 80#32 := rfl
  rw [h80] at hS1
  have hRedMem : (CryptoMem.mk (.word (spBase - 32#32) 8 redStkW)
      (.word (spBase + 80#32) 10 (fun i => stk1 (20 + i)))
      (.word spBase 20 stk1)).Matches
      ((CryptoRegion.word (spBase + 80#32 + BitVec.ofNat 32 (4 * 10)) 2
          (fun i => stk1 (20 + (10 + i)))).asSep ⋆
        (cs1.mem.r1.asSep ⋆ (cs1.mem.r2.asSep ⋆ frame))) st1.mach.data.dmem := by
    have h80n : (80#32 : BitVec 32).toNat = 80 := rfl
    have h80Lt : spBase.toNat + 80 < 2 ^ 32 := by have := hV0.2; omega
    refine ⟨⟨hSp4, ?_⟩, ⟨?_, ?_⟩, ⟨hV0.1, by have := hV0.2; omega⟩, ?_⟩
    · have : (spBase - 32#32).toNat = spBase.toNat - 32 := by
        exact bv32_sub_toNat_of_le spBase 32#32 (by simpa using hSpLo)
      have := hV0.2; omega
    · rw [BitVec.toNat_add, h80n, Nat.mod_eq_of_lt h80Lt]; have := hV0.1; omega
    · rw [BitVec.toNat_add, h80n, Nat.mod_eq_of_lt h80Lt]; have := hV0.2; omega
    · rw [hS1, hS2] at hSep1
      have hAC : ∀ (A B C D E F G : Mem 32 → Prop),
          (st1.mach.data.dmem =⋆ (A ⋆ (B ⋆ C)) ⋆ D ⋆ E ⋆ (F ⋆ G)) →
          (st1.mach.data.dmem =⋆ F ⋆ B ⋆ A ⋆ (C ⋆ (D ⋆ (E ⋆ G)))) := by
        intro A B C D E F G h
        rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc,
            Std.ExtHashMap.sep_assoc] at h
        rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc]
        rw [Std.ExtHashMap.sep_comm_l E F G, Std.ExtHashMap.sep_comm_l D F,
            Std.ExtHashMap.sep_comm_l C F, Std.ExtHashMap.sep_comm_l B F,
            Std.ExtHashMap.sep_comm_l A F, Std.ExtHashMap.sep_comm_l A B] at h
        exact h
      exact hAC _ _ _ _ _ _ _ hSep1
  let L : Fin 10 → BitVec 64 := fun i => (p16Limb i - a i.val).zeroExtend 64
  have h0Eq : ∀ x : BitVec 32, (cEv - x) + (-288 : Int64).toBitVec.setWidth 32 =
      0x3ffffed0#32 - x := by
    intro x
    have hc : cEv + (-288 : Int64).toBitVec.setWidth 32 = 0x3ffffed0#32 := by
      dsimp only [cEv]; decide
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_comm (-x), ← BitVec.add_assoc, hc]
  have hL20 : [stk1 0, stk1 1, stk1 2, stk1 3, stk1 4, stk1 5, stk1 6, stk1 7, stk1 8, stk1 9,
               stk1 10, stk1 11, stk1 12, stk1 13, stk1 14, stk1 15, stk1 16, stk1 17, stk1 18,
               stk1 19] =
      [(cEv - a 0) + (-288 : Int64).toBitVec.setWidth 32, 0#32, cOd - a 1, 0#32,
       cEv - a 2, 0#32, cOd - a 3, 0#32, cEv - a 4, 0#32, cOd - a 5, 0#32,
       cEv - a 6, 0#32, cOd - a 7, 0#32, cEv - a 8, 0#32, cOd - a 9, 0#32] := c1Limbs
  simp only [List.cons.injEq, and_true] at hL20
  rcases hL20 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    e18, e19⟩
  have hInLo : ∀ i : Fin 10, stk1 (2 * i.val) = u64Lo (L i) := by
    intro ⟨k, hk⟩; dsimp only [L]; rw [u64Lo_zext32]
    match k with
    | 0 => exact e0.trans (h0Eq (a 0))
    | 1 => exact e2 | 2 => exact e4 | 3 => exact e6 | 4 => exact e8
    | 5 => exact e10 | 6 => exact e12 | 7 => exact e14 | 8 => exact e16 | 9 => exact e18
  have hInHi : ∀ i : Fin 10, stk1 (2 * i.val + 1) = u64Hi (L i) := by
    intro ⟨k, hk⟩; dsimp only [L]; rw [u64Hi_zext32]
    match k with
    | 0 => exact e1 | 1 => exact e3 | 2 => exact e5 | 3 => exact e7 | 4 => exact e9
    | 5 => exact e11 | 6 => exact e13 | 7 => exact e15 | 8 => exact e17 | 9 => exact e19
  obtain ⟨hLBnd, hLMod⟩ := fe2625_neg_alg (fun i => a i.val) (fun i => hBnd i.val i.isLt)
  have hSpRed : st1.mach.data.regs.get .sp = (spBase - 32#32) + 32#32 := by
    rw [(hRegs1 .sp).1, c1Sp, BitVec.add_zero, BitVec.sub_add_cancel]
  obtain ⟨st2, _, outW, _, hB2, hLog2, hPc2, hSp2, hCal2, hMem2, _, hMod2, hBnd2⟩ :=
    bao1xBoot0_fe2625_reduce_mod_p25519 env st1 _ (spBase - 32#32) (spBase + 80#32) spBase
      redStkW (fun i => stk1 (20 + i)) stk1 L 0x6001_1060#32
      (hPc1.trans (congrArg pc64 c1Pc)) hSpRed
      ((hRegs1 .a0).1.trans c1A0)
      ((hRegs1 .a1).1.trans (c1A1.trans (BitVec.add_zero spBase)))
      ((hRegs1 .ra).1.trans c1Ra) (by decide) hInLo hInHi hLBnd hRedMem
  refine ⟨st2, outW, hB1.trans hB2, hLog2.trans hLog1, hPc2,
          by rw [hSp2, BitVec.sub_add_cancel],
          by rw [hCal2 .s0 (by simp), (hRegs1 .s0).1, c1S0, BitVec.add_zero],
          ?_, hMod2.trans hLMod, hBnd2⟩
  rcases hMem2 with ⟨_, _, _, hSep2⟩
  rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l] at hSep2
  exact ⟨_, hSep2⟩

/-- **Universal 252-Step Composed Machine-Code Proof of `FieldElement2625::sub_assign`
(`0x6000_f556`):**
Executes 74 prep steps (`(a + 16p) - b`), calls `0x6000_f326` (`FieldElement2625::reduce`),
executes all 178 reduction steps (`252` `Boot0Steps` total, zero MMIO), and returns to
`0x6000_f616` with stack `[spBase+8..spBase+48)` holding `outW` such that
**`fe2625Val (fun i => outW i.val) % p25519 = feSub (fe2625Val a) (fe2625Val b)`**! -/
theorem bao1xBoot0_fe2625_sub_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB : BitVec 32) (redStkW stackW a b : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_SUB_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 144#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hBndA : ∀ i < 10, (a i).toNat < 2 ^ 27) (hBndB : ∀ i < 10, (b i).toNat < 2 ^ 27)
    (hSp4 : (spBase - 32#32).toNat % 4 = 0) (hSpLo : 32 ≤ spBase.toNat)
    (hMem : (CryptoMem.mk (.word spBase 36 stackW) (.word pA 10 a) (.word pB 10 b)).Matches
      ((CryptoRegion.word (spBase - 32#32) 8 redStkW).asSep ⋆ frame) st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (outW : Nat → BitVec 32),
      Boot0Steps env 252 st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x6000_f616#32 ∧
      st'.mach.data.regs.get .sp = spBase ∧
      st'.mach.data.regs.get .s0 = pA ∧
      (∃ Rest, (st'.mach.data.dmem =⋆
        (CryptoRegion.word (spBase + 8#32) 10 outW).asSep ⋆ Rest)) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        feSub (fe2625Val (fun i => a i.val)) (fe2625Val (fun i => b i.val)) ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  let m0 : CryptoMem := ⟨.word spBase 36 stackW, .word pA 10 a, .word pB 10 b⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 144#32), (.a0, .ptr 1 pA 0#32), (.a1, .ptr 2 pB 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, by simpa [RVal.eval] using hA0, rfl⟩
    · exact ⟨by simp, by simpa [RVal.eval] using hA1, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  let cEv : BitVec 32 := ((0x40000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-16 : Int64).toBitVec.setWidth 32)
  let cOd : BitVec 32 := ((0x20000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-16 : Int64).toBitVec.setWidth 32)
  let sumP (s : CryptoSymState) :=
    let sw := match s.mem.r0 with | .word _ _ w => w | _ => stackW
    (s.pc, (s.regs.get .sp).eval, (s.regs.get .a0).eval, (s.regs.get .a1).eval,
     (s.regs.get .ra).eval, (s.regs.get .s0).eval,
     s.mem.r0.base, s.mem.r0.size,
     (match s.mem.r0 with | .word _ _ _ => true | .byte _ _ _ => false),
     s.mem.r1, s.mem.r2, (List.range 20).map (fun i => sw (12 + i)))
  have hSumP : (cryptoSymTrace tr_fe2625_sub_prep ⟨PC_FE2625_SUB_ASSIGN, r0, m0⟩).map sumP =
      some (PC_FE2625_REDUCE, spBase + 0#32, spBase + 8#32, spBase + 48#32,
            0x6000_f616#32, pA + 0#32, spBase, 144, true, .word pA 10 a, .word pB 10 b,
            [((a 0 + cEv) - b 0) + (-288 : Int64).toBitVec.setWidth 32, 0#32,
             (a 1 + cOd) - b 1, 0#32, (a 2 + cEv) - b 2, 0#32, (a 3 + cOd) - b 3, 0#32,
             (a 4 + cEv) - b 4, 0#32, (a 5 + cOd) - b 5, 0#32, (a 6 + cEv) - b 6, 0#32,
             (a 7 + cOd) - b 7, 0#32, (cEv + a 8) - b 8, 0#32, (cOd + a 9) - b 9, 0#32]) := rfl
  obtain ⟨cs1, hTr1, hR1⟩ := option_map_some_exists hSumP
  dsimp only [sumP] at hR1; simp only [Prod.mk.injEq] at hR1
  rcases hR1 with ⟨c1Pc, c1Sp, c1A0, c1A1, c1Ra, c1S0, c1R0B, c1R0S, c1R0K, c1R1, c1R2, c1Limbs⟩
  obtain ⟨st1, hB1, hLog1, hPc1, hRegs1, hMem1⟩ := cryptoSymTrace_sound env tr_fe2625_sub_prep
    chk_fe2625_sub_prep ⟨hPc, hAg0, hMem⟩ hTr1
  let stk1 := match cs1.mem.r0 with | .word _ _ w => w | _ => stackW
  have hR0Eq : cs1.mem.r0 = .word spBase 36 stk1 := by
    dsimp only [stk1]; cases h : cs1.mem.r0 with
    | byte _ _ _ => rw [h] at c1R0K; cases c1R0K
    | word b n w =>
      rw [h] at c1R0B c1R0S; dsimp only [CryptoRegion.base, CryptoRegion.size] at c1R0B c1R0S
      subst c1R0B; have : n = 36 := by omega
      subst this; rfl
  rcases hMem1 with ⟨hV0, hV1, hV2, hSep1⟩
  rw [hR0Eq] at hV0 hSep1
  -- Split caller stack `[spBase..spBase+144)` into [0..8), [8..48) (a0), [48..128) (a1), [128..144)
  have hS1 := wordRegion_split_at spBase 2 34 stk1 (by decide)
  have hS2 := wordRegion_split_at (spBase + 8#32) 10 24 (fun i => stk1 (2 + i)) (by decide)
  have hS3 := wordRegion_split_at (spBase + 48#32) 20 4 (fun i => stk1 (12 + i)) (by decide)
  have h8 : BitVec.ofNat 32 (4 * 2) = 8#32 := rfl
  have h48 : spBase + 8#32 + BitVec.ofNat 32 (4 * 10) = spBase + 48#32 := by
    rw [BitVec.add_assoc]; rfl
  have hIdx12 : (fun i => stk1 (2 + (10 + i))) = (fun i => stk1 (12 + i)) := by
    funext i; congr 1; omega
  rw [h8] at hS1; rw [h48, hIdx12] at hS2
  have hRedMem : (CryptoMem.mk (.word (spBase - 32#32) 8 redStkW)
      (.word (spBase + 8#32) 10 (fun i => stk1 (2 + i)))
      (.word (spBase + 48#32) 20 (fun i => stk1 (12 + i)))).Matches
      ((CryptoRegion.word spBase 2 stk1).asSep ⋆
        (CryptoRegion.word (spBase + 48#32 + BitVec.ofNat 32 (4 * 20)) 4
          (fun i => stk1 (12 + (20 + i)))).asSep ⋆
        (cs1.mem.r1.asSep ⋆ (cs1.mem.r2.asSep ⋆ frame))) st1.mach.data.dmem := by
    have h8n : (8#32 : BitVec 32).toNat = 8 := rfl
    have h48n : (48#32 : BitVec 32).toNat = 48 := rfl
    have h8Lt : spBase.toNat + 8 < 2 ^ 32 := by have := hV0.2; omega
    have h48Lt : spBase.toNat + 48 < 2 ^ 32 := by have := hV0.2; omega
    refine ⟨⟨hSp4, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · have := bv32_sub_toNat_of_le spBase 32#32 (by simpa using hSpLo)
      have := hV0.2; omega
    · rw [BitVec.toNat_add, h8n, Nat.mod_eq_of_lt h8Lt]; have := hV0.1; omega
    · rw [BitVec.toNat_add, h8n, Nat.mod_eq_of_lt h8Lt]; have := hV0.2; omega
    · rw [BitVec.toNat_add, h48n, Nat.mod_eq_of_lt h48Lt]; have := hV0.1; omega
    · rw [BitVec.toNat_add, h48n, Nat.mod_eq_of_lt h48Lt]; have := hV0.2; omega
    · rw [hS1, hS2, hS3] at hSep1
      have hAC : ∀ (A B C D E F G H : Mem 32 → Prop),
          (st1.mach.data.dmem =⋆ (A ⋆ (B ⋆ (C ⋆ D))) ⋆ E ⋆ F ⋆ (G ⋆ H)) →
          (st1.mach.data.dmem =⋆ G ⋆ B ⋆ C ⋆ (A ⋆ D ⋆ (E ⋆ (F ⋆ H)))) := by
        intro A B C D E F G H h
        rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc,
            Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at h
        rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc]
        rw [Std.ExtHashMap.sep_comm_l F G H, Std.ExtHashMap.sep_comm_l E G,
            Std.ExtHashMap.sep_comm_l D G, Std.ExtHashMap.sep_comm_l C G,
            Std.ExtHashMap.sep_comm_l B G, Std.ExtHashMap.sep_comm_l A G,
            Std.ExtHashMap.sep_comm_l A B, Std.ExtHashMap.sep_comm_l A C] at h
        exact h
      exact hAC _ _ _ _ _ _ _ _ hSep1
  let L : Fin 10 → BitVec 64 := fun i => (a i.val + p16Limb i - b i.val).zeroExtend 64
  have h0Eq : ∀ x y : BitVec 32,
      ((x + cEv) - y) + (-288 : Int64).toBitVec.setWidth 32 = (x + 0x3ffffed0#32) - y := by
    intro x y
    have hc : cEv + (-288 : Int64).toBitVec.setWidth 32 = 0x3ffffed0#32 := by
      dsimp only [cEv]; decide
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc (x + cEv),
        BitVec.add_comm (-y), ← BitVec.add_assoc (x + cEv), BitVec.add_assoc x cEv, hc]
  have hL20 : [stk1 12, stk1 13, stk1 14, stk1 15, stk1 16, stk1 17, stk1 18, stk1 19, stk1 20,
               stk1 21, stk1 22, stk1 23, stk1 24, stk1 25, stk1 26, stk1 27, stk1 28, stk1 29,
               stk1 30, stk1 31] =
      [((a 0 + cEv) - b 0) + (-288 : Int64).toBitVec.setWidth 32, 0#32,
       (a 1 + cOd) - b 1, 0#32, (a 2 + cEv) - b 2, 0#32, (a 3 + cOd) - b 3, 0#32,
       (a 4 + cEv) - b 4, 0#32, (a 5 + cOd) - b 5, 0#32, (a 6 + cEv) - b 6, 0#32,
       (a 7 + cOd) - b 7, 0#32, (cEv + a 8) - b 8, 0#32, (cOd + a 9) - b 9, 0#32] := c1Limbs
  simp only [List.cons.injEq, and_true] at hL20
  rcases hL20 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    e18, e19⟩
  have hInLo : ∀ i : Fin 10, stk1 (12 + 2 * i.val) = u64Lo (L i) := by
    intro ⟨k, hk⟩; dsimp only [L]; rw [u64Lo_zext32]
    match k with
    | 0 => exact e0.trans (h0Eq (a 0) (b 0))
    | 1 => exact e2 | 2 => exact e4 | 3 => exact e6 | 4 => exact e8
    | 5 => exact e10 | 6 => exact e12 | 7 => exact e14
    | 8 => exact e16.trans (by dsimp only [p16Limb]; rw [BitVec.add_comm (a 8) 0x3ffffff0#32]; rfl)
    | 9 => exact e18.trans (by dsimp only [p16Limb]; rw [BitVec.add_comm (a 9) 0x1ffffff0#32]; rfl)
  have hInHi : ∀ i : Fin 10, stk1 (12 + (2 * i.val + 1)) = u64Hi (L i) := by
    intro ⟨k, hk⟩; dsimp only [L]; rw [u64Hi_zext32]
    match k with
    | 0 => exact e1 | 1 => exact e3 | 2 => exact e5 | 3 => exact e7 | 4 => exact e9
    | 5 => exact e11 | 6 => exact e13 | 7 => exact e15 | 8 => exact e17 | 9 => exact e19
  obtain ⟨hLBnd, hLMod⟩ := fe2625_sub_alg (fun i => a i.val) (fun i => b i.val)
    (fun i => hBndA i.val i.isLt) (fun i => hBndB i.val i.isLt)
  have hSpRed : st1.mach.data.regs.get .sp = (spBase - 32#32) + 32#32 := by
    rw [(hRegs1 .sp).1, c1Sp, BitVec.add_zero, BitVec.sub_add_cancel]
  obtain ⟨st2, _, outW, _, hB2, hLog2, hPc2, hSp2, hCal2, hMem2, _, hMod2, hBnd2⟩ :=
    bao1xBoot0_fe2625_reduce_mod_p25519 env st1 _ (spBase - 32#32) (spBase + 8#32) (spBase + 48#32)
      redStkW (fun i => stk1 (2 + i)) (fun i => stk1 (12 + i)) L 0x6000_f616#32
      (hPc1.trans (congrArg pc64 c1Pc)) hSpRed
      ((hRegs1 .a0).1.trans c1A0) ((hRegs1 .a1).1.trans c1A1)
      ((hRegs1 .ra).1.trans c1Ra) (by decide) hInLo hInHi hLBnd hRedMem
  refine ⟨st2, outW, hB1.trans hB2, hLog2.trans hLog1, hPc2,
          by rw [hSp2, BitVec.sub_add_cancel],
          by rw [hCal2 .s0 (by simp), (hRegs1 .s0).1, c1S0, BitVec.add_zero],
          ?_, hMod2.trans hLMod, hBnd2⟩
  rcases hMem2 with ⟨_, _, _, hSep2⟩
  rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l] at hSep2
  exact ⟨_, hSep2⟩

/-! ## 3. Ed25519 Verification Gates, Malleability & Small-Order Checks, and `COMBOHASH` MMIO -/

private theorem boot0_beqz_6c94 :
    boot0FetchDecode 0x6000_6c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩) := by decide
private theorem boot0_bnez_1383e :
    boot0FetchDecode 0x6001_383e#32 = some (2, ⟨.BNE .a0 .x0 (.int64 78)⟩) := by decide
private theorem boot0_beqz_13860 :
    boot0FetchDecode 0x6001_3860#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) := by decide
private theorem boot0_bnez_1387c :
    boot0FetchDecode 0x6001_387c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 16)⟩) := by decide
private theorem boot0_beqz_1388a :
    boot0FetchDecode 0x6001_388a#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 24)⟩) := by decide
private theorem boot0_beqz_12d7c :
    boot0FetchDecode 0x6001_2d7c#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 36)⟩) := by decide
private theorem boot0_bne_12c88 :
    boot0FetchDecode 0x6001_2c88#32 = some (4, ⟨.BNE .a1 .a0 (.int64 56)⟩) := by decide

private def tr_lbu_6c90 : List (BitVec 32 × Nat × Operation) :=
  [(0x6000_6c90#32, 4, .LBU .a0 ⟨.sp, .int64 136⟩)]
private def tr_sltu_6cee : List (BitVec 32 × Nat × Operation) :=
  [(0x6000_6cee#32, 4, .SLTU .a0 .x0 .a0)]
private def tr_sltu_138c6 : List (BitVec 32 × Nat × Operation) :=
  [(0x6001_38c6#32, 4, .SLTU .a0 .x0 .a0), (0x6001_38ca#32, 2, .JAL .x0 (.int64 (-60)))]
private def tr_verify_raw_no_ph : List (BitVec 32 × Nat × Operation) :=
  [(0x6001_2da0#32, 2, .ADDI .s1 .x0 (.int64 0))]
private def tr_sig_reject_post : List (BitVec 32 × Nat × Operation) :=
  [(0x6001_2c7e#32, 4, .ANDI .a1 .a0 (.int64 255)),
   (0x6001_2c82#32, 2, .ADDI .a0 .x0 (.int64 1)),
   (0x6001_2c84#32, 4, .LW .s0 ⟨.sp, .int64 312⟩)]
private def tr_sig_reject_sb : List (BitVec 32 × Nat × Operation) :=
  [(0x6001_2cc0#32, 4, .SB .a0 ⟨.s0, .int64 0⟩)]

private theorem chk_lbu_6c90 : boot0CheckTrace tr_lbu_6c90 := by decide
private theorem chk_sltu_6cee : boot0CheckTrace tr_sltu_6cee := by decide
private theorem chk_sltu_138c6 : boot0CheckTrace tr_sltu_138c6 := by decide
private theorem chk_verify_st_g2 :
    boot0CheckTrace [(0x6001_3852#32, 2, .ADDI .a0 .sp (.int64 236)),
                     (0x6001_3854#32, 2, .ADDI .a1 .sp (.int64 12)),
                     (0x6001_3856#32, 4, .AUIPC .ra (.int64 0xffffe)),
                     (0x6001_385a#32, 4, .JALR .ra .ra (.int64 (-1572)))] := by decide
private theorem chk_verify_st_g3 :
    boot0CheckTrace [(0x6001_3872#32, 2, .ADDI .a0 .sp (.int64 76)),
                     (0x6001_3874#32, 4, .AUIPC .ra (.int64 0xffffe)),
                     (0x6001_3878#32, 4, .JALR .ra .ra (.int64 612))] := by decide
private theorem chk_verify_st_g4 :
    boot0CheckTrace [(0x6001_387e#32, 4, .ADDI .a0 .s0 (.int64 32)),
                     (0x6001_3882#32, 4, .AUIPC .ra (.int64 0xffffe)),
                     (0x6001_3886#32, 4, .JALR .ra .ra (.int64 598))] := by decide
private theorem chk_verify_raw_no_ph : boot0CheckTrace tr_verify_raw_no_ph := by decide
private theorem chk_sig_reject_post : boot0CheckTrace tr_sig_reject_post := by decide
private theorem chk_sig_reject_sb : boot0CheckTrace tr_sig_reject_sb := by decide

/-- **Machine-Code Proof of `InternalSignature::try_from` Scalar High-Bit & Rejection Gate
(`0x6001_1c9c..0x6001_1cb0` + `0x6001_2c70..0x6001_2cc4`, composing with `subtle::black_box`):**
1. Executing `10` `Boot0Steps` from `0x6001_1c9c` reads `S[31]` (`487(sp)`), checks sign bit via
   `lb; slti 0; xori 1`, runs `subtle::black_box` (`0x6000_df28`, 5 steps), and returns to
   `0x6001_1cb0` with **`a0 = 0#32` iff `128 ≤ S[31].toNat`** (`S ≥ 2^255 > L`) and
   **`a0 = 1#32` iff `S[31].toNat < 128`**.
2. Executing `14` `Boot0Steps` from `0x6001_2c70` combines `(highbit_ok &&& s_lt_L)`, runs
   `subtle::black_box`, and whenever `(hb &&& slt) &&& 0xff#32 ≠ 1#32`, takes the rejection
   branch to `0x6001_2cc0` and writes error discriminant **`1`** to `0(s0)`! -/
theorem bao1xBoot0_scalar_highbit_check_exact (env : MmioEnv 32) :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop)
       (spBase : BitVec 32) (blkStk stkB : Nat → UInt8) (dummy2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_1c9c#32 →
      st.mach.data.regs.get .sp = spBase →
      (CryptoMem.mk (.byte (spBase - 16#32) 16 blkStk) (.byte spBase 512 stkB) dummy2).Matches
        frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 10 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_1cb0#32 ∧
        ((stkB 487).toNat < 128 → st'.mach.data.regs.get .a0 = 1#32) ∧
        (128 ≤ (stkB 487).toNat → st'.mach.data.regs.get .a0 = 0#32)) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop)
       (spBase pRet : BitVec 32) (blkStk : Nat → UInt8) (stkW : Nat → BitVec 32)
       (retB : Nat → UInt8) (hb slt : BitVec 32),
      st.mach.pc = pc64 0x6001_2c70#32 →
      st.mach.data.regs.get .sp = spBase →
      st.mach.data.regs.get .a0 = hb → st.mach.data.regs.get .a1 = slt →
      stkW 78 = pRet →
      (hb &&& slt) &&& 0xff#32 ≠ 1#32 →
      (CryptoMem.mk (.byte (spBase - 16#32) 16 blkStk) (.word spBase 80 stkW)
        (.byte pRet 65 retB)).Matches frame st.mach.data.dmem →
      ∃ st' retB', Boot0Steps env 14 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2cc4#32 ∧ retB' 0 = 1 ∧
        ∃ Rest, (st'.mach.data.dmem =⋆ (CryptoRegion.byte pRet 65 retB').asSep ⋆ Rest)) := by
  constructor
  · intro st frame spBase blkStk stkB dummy2 hPc hSp hMem
    let m0 : CryptoMem := ⟨.byte (spBase - 16#32) 16 blkStk, .byte spBase 512 stkB, dummy2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs [(.sp, .ptr 1 spBase 0#32)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by simpa [RVal.eval] using hSp, rfl⟩
    let b := (stkB 487).toBitVec
    let flg : BitVec 32 := (if (b.signExtend 32).slt 0#32 then 1#32 else 0#32) ^^^ 1#32
    have hOk : (cryptoSymTrace tr_sig_highbit ⟨0x6001_1c9c#32, r0, m0⟩).isSome = true := rfl
    let cs5 := (cryptoSymTrace tr_sig_highbit ⟨0x6001_1c9c#32, r0, m0⟩).get hOk
    obtain ⟨st5, hB5, hLog5, hPc5, hRegs5, hMem5⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_sig_highbit chk_sig_highbit ⟨hPc, hAg0, hMem⟩ hOk
    have hA0_5 : st5.mach.data.regs.get .a0 = flg := (hRegs5 .a0).1
    have hSp5 : st5.mach.data.regs.get .sp = (spBase - 16#32) + 16#32 := by
      rw [(hRegs5 .sp).1]; change spBase + 0#32 = _; rw [BitVec.add_zero, BitVec.sub_add_cancel]
    obtain ⟨st10, hB10, hLog10, hPc10, _, hA0_10⟩ :=
      bao1xBoot0_subtle_black_box_correct env st5 frame (spBase - 16#32) blkStk
        (.byte spBase 512 stkB) dummy2 flg 0x6001_1cb0#32
        hPc5 hSp5 hA0_5 (hRegs5 .ra).1 (by decide) hMem5
    have hSlt : (b.signExtend 32).slt 0#32 = decide (128 ≤ (stkB 487).toNat) := by
      rw [BitVec.slt, BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 32)]
      change decide (b.toInt < 0) = _
      rw [BitVec.toInt_eq_toNat_cond]
      have hbt : b.toNat = (stkB 487).toNat := rfl
      have hlt : (stkB 487).toNat < 256 := (stkB 487).toNat_lt
      rw [hbt]; by_cases h128 : 128 ≤ (stkB 487).toNat
      · have hnot : ¬(2 * (stkB 487).toNat < 2 ^ 8) := by omega
        simp only [hnot, ↓reduceIte, h128, decide_true]
        exact decide_eq_true (by omega)
      · have hyes : 2 * (stkB 487).toNat < 2 ^ 8 := by omega
        simp only [hyes, ↓reduceIte, h128, decide_false]
        exact decide_eq_false (by omega)
    refine ⟨st10, hB5.trans hB10, hLog10.trans hLog5, hPc10, ?_, ?_⟩
    · intro hlt; rw [hA0_10]; dsimp only [flg]; rw [hSlt, decide_eq_false (by omega)]; rfl
    · intro hge; rw [hA0_10]; dsimp only [flg]; rw [hSlt, decide_eq_true hge]; rfl
  · intro st frame spBase pRet blkStk stkW retB hb slt hPc hSp hA0 hA1 hStk hNe1 hMem
    let m0 : CryptoMem :=
      ⟨.byte (spBase - 16#32) 16 blkStk, .word spBase 80 stkW, .byte pRet 65 retB⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.sp, .ptr 1 spBase 0#32), (.a0, .val hb), (.a1, .val slt)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by simp, by simpa [RVal.eval] using hSp, rfl⟩
      · exact ⟨by simp, hA0, trivial⟩
      · exact ⟨by simp, hA1, trivial⟩
    have hOk4 : (cryptoSymTrace tr_sig_reject_chk ⟨0x6001_2c70#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st4, hB4, hLog4, hPc4, hRegs4, hMem4⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_sig_reject_chk chk_sig_reject_chk ⟨hPc, hAg0, hMem⟩ hOk4
    have hA0_4 : st4.mach.data.regs.get .a0 = (hb &&& slt) &&& 0xff#32 := (hRegs4 .a0).1
    have hSp4 : st4.mach.data.regs.get .sp = (spBase - 16#32) + 16#32 := by
      rw [(hRegs4 .sp).1]; change spBase + 0#32 = _; rw [BitVec.add_zero, BitVec.sub_add_cancel]
    let m4 : CryptoMem :=
      ⟨.byte (spBase - 16#32) 16 blkStk, .word spBase 80 stkW, .byte pRet 65 retB⟩
    let r4 : CryptoRegs := mkCryptoRegs st4.mach.data.regs
      [(.sp, .ptr 0 (spBase - 16#32) 16#32), (.a0, .val ((hb &&& slt) &&& 0xff#32)),
       (.ra, .val 0x6001_2c7e#32)]
    have hAg4 : r4.agrees m4 st4.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by simp, hSp4, rfl⟩
      · exact ⟨by simp, hA0_4, trivial⟩
      · exact ⟨by simp, (hRegs4 .ra).1, trivial⟩
    have hPc4' : st4.mach.pc = pc64 PC_SUBTLE_BLACK_BOX := hPc4
    have hMem4' : m4.Matches frame st4.mach.data.dmem := hMem4
    have hBlkOk : (cryptoSymTrace tr_blk_local ⟨PC_SUBTLE_BLACK_BOX, r4, m4⟩).isSome = true := rfl
    let cs8 := (cryptoSymTrace tr_blk_local ⟨PC_SUBTLE_BLACK_BOX, r4, m4⟩).get hBlkOk
    obtain ⟨st8, hB8, hLog8, hPc8, hRegs8, hMem8⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_blk_local chk_blk_local
        ⟨hPc4', hAg4, hMem4'⟩ hBlkOk
    have hRa8 : st8.mach.data.regs.get .ra = 0x6001_2c7e#32 := (hRegs8 .ra).1
    obtain ⟨st9', hRet9, hLog9', hPc9', hRegs9', hDmem9'⟩ := boot0Step_ret env hPc8
      hRa8 (by decide) ret_df34_local
    have hMaskIdem : (((hb &&& slt) &&& 0xff#32).setWidth 8).zeroExtend 32 =
        (hb &&& slt) &&& 0xff#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change ((((hb &&& slt) &&& 0xff#32).setWidth 8).setWidth 32).getLsbD i = _
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
      by_cases h8 : i < 8
      · simp [hi, h8]
      · have hff : (0xff#32).getLsbD i = false := by
          rw [BitVec.getLsbD, BitVec.toNat_ofNat]; change Nat.testBit 255 i = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hff]; simp [hi, h8]
    have hAndIdem : (((hb &&& slt) &&& 0xff#32) &&& (255 : Int64).toBitVec.setWidth 32) =
        (hb &&& slt) &&& 0xff#32 := by
      have h255 : (255 : Int64).toBitVec.setWidth 32 = 0xff#32 := rfl
      rw [h255, BitVec.and_assoc, BitVec.and_self]
    let m9 : CryptoMem := ⟨cs8.mem.r0, .word spBase 80 stkW, .byte pRet 65 retB⟩
    let r9 : CryptoRegs := mkCryptoRegs st9'.mach.data.regs
      [(.sp, .ptr 1 spBase 0#32), (.a0, .val ((hb &&& slt) &&& 0xff#32))]
    have hAg9 : r9.agrees m9 st9'.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, by
          rw [hRegs9', (hRegs8 .sp).1]
          change (spBase - 16#32) + _ = spBase + 0#32
          have h16 : (16#32 : BitVec 32) + (-16 : Int64).toBitVec.setWidth 32 +
              (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
          rw [h16, BitVec.sub_add_cancel, BitVec.add_zero], rfl⟩
      · exact ⟨by simp, by rw [hRegs9', (hRegs8 .a0).1]; exact hMaskIdem, trivial⟩
    have hMem9 : m9.Matches frame st9'.mach.data.dmem := by rw [hDmem9']; exact hMem8
    have hMatch9 : CryptoSymState.Matches ⟨0x6001_2c7e#32, r9, m9⟩ frame st9' :=
      ⟨hPc9', hAg9, hMem9⟩
    have hPostOk :
        (cryptoSymTrace tr_sig_reject_post ⟨0x6001_2c7e#32, r9, m9⟩).isSome = true := rfl
    obtain ⟨st12, hB12, hLog12, hPc12, hRegs12, hMem12⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_sig_reject_post chk_sig_reject_post hMatch9 hPostOk
    have hPc12' : st12.mach.pc = pc64 0x6001_2c88#32 := hPc12
    obtain ⟨st13, hBne13, hLog13, hPc13, hRegs13, hDmem13⟩ :=
      boot0Step_bne env hPc12' boot0_bne_12c88 (by decide)
    have hNeT : (st12.mach.data.regs.get .a1 != st12.mach.data.regs.get .a0) = true := by
      rw [(hRegs12 .a1).1, (hRegs12 .a0).1, bne_iff_ne]
      change (((hb &&& slt) &&& 0xff#32) &&& (255 : Int64).toBitVec.setWidth 32) ≠ 0#32 + 1#32
      rw [hAndIdem, BitVec.zero_add]; exact hNe1
    simp only [hNeT, ↓reduceIte] at hPc13
    let r13 : CryptoRegs := mkCryptoRegs st13.mach.data.regs
      [(.s0, .ptr 2 pRet 0#32), (.a0, .val 1#32)]
    have hAg13 : r13.agrees m9 st13.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, by rw [hRegs13, (hRegs12 .s0).1]; change stkW 78 = pRet + 0#32
                           rw [hStk, BitVec.add_zero], rfl⟩
      · exact ⟨by simp, by rw [hRegs13, (hRegs12 .a0).1]; rfl, trivial⟩
    have hMem13 : m9.Matches frame st13.mach.data.dmem := by rw [hDmem13]; exact hMem12
    have hMatch13 : CryptoSymState.Matches ⟨0x6001_2cc0#32, r13, m9⟩ frame st13 :=
      ⟨hPc13, hAg13, hMem13⟩
    have hSbOk :
        (cryptoSymTrace tr_sig_reject_sb ⟨0x6001_2cc0#32, r13, m9⟩).isSome = true := rfl
    let cs14 := (cryptoSymTrace tr_sig_reject_sb ⟨0x6001_2cc0#32, r13, m9⟩).get hSbOk
    obtain ⟨st14, hB14, hLog14, hPc14, _, hMem14⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_sig_reject_sb chk_sig_reject_sb hMatch13 hSbOk
    refine ⟨st14, fun j => if j == 0 then 1 else retB j,
            hB4.trans (hB8.trans (.step hRet9 (hB12.trans (.step hBne13 hB14)))),
            by rw [hLog14, hLog13, hLog12, hLog9', hLog8, hLog4], hPc14, rfl, ?_⟩
    rcases hMem14 with ⟨_, _, _, hSep14⟩
    refine ⟨(cs14.mem.r0.asSep ⋆ cs14.mem.r1.asSep) ⋆ frame, ?_⟩
    rw [Std.ExtHashMap.sep_comm (cs14.mem.r0.asSep ⋆ cs14.mem.r1.asSep) cs14.mem.r2.asSep,
        Std.ExtHashMap.sep_assoc] at hSep14
    exact hSep14

/-- **Machine-Code Proof of `VerifyingKey::verify_prehashed` (`0x6000_6c72`) Gates & `memcmp`:**
Directly on `bao1x-boot0.img`:
1. Entry (`10` `Boot0Steps`): calls `0x6001_1c42` (`InternalSignature::try_from`, `S < L`) with
   `ra = 0x6000_6c90`;
2. Rejection gate (`9` `Boot0Steps` from `0x6000_6c90`): if `try_from` writes a nonzero error tag
   at `136(sp)`, immediately rejects returning **`a0 = 1#32`** with `sp, s0, s1` restored;
3. `verify_raw` dispatch (`8` `Boot0Steps` from `0x6000_6cc8`): calls `0x6001_2cfe` with
   **`a3 = 1#32` (`prehashed = true`)** and **`a5 = 64#32`** (64-byte SHA-512 prehash);
4. Final 32-byte `R` comparison (`0x6000_6cde..0x6000_6d00`, composing with
   `bao1xBoot0_memcmp_correct`!): calls `memcmp` (`0x6001_3dd4`, `a2 = 32#32`), normalizes via
   `sltu a0, x0, a0`, restores `ra, s0, s1, sp`, and returns
   **`a0 = 0#32 ↔ ∀ i < 32, rCalc i = rSig i`**! -/
theorem bao1xBoot0_verify_prehashed_gates (env : MmioEnv 32) :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase : BitVec 32)
       (stkW : Nat → BitVec 32) (d1 d2 : CryptoRegion) (pk ph sig ra : BitVec 32),
      st.mach.pc = pc64 PC_VERIFY_PREHASHED →
      st.mach.data.regs.get .sp = spBase + 320#32 →
      st.mach.data.regs.get .a0 = pk → st.mach.data.regs.get .a1 = ph →
      st.mach.data.regs.get .a2 = sig → st.mach.data.regs.get .ra = ra →
      (CryptoMem.mk (.word spBase 80 stkW) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 10 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_SIG_TRY_FROM ∧ st'.mach.data.regs.get .ra = 0x6000_6c90#32 ∧
        st'.mach.data.regs.get .a0 = spBase + 136#32 ∧ st'.mach.data.regs.get .a1 = sig) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkB : Nat → UInt8) (stkHi : Nat → BitVec 32) (d2 : CryptoRegion),
      st.mach.pc = pc64 0x6000_6c90#32 →
      st.mach.data.regs.get .sp = spBase → stkB 136 ≠ 0 →
      stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.byte spBase 304 stkB) (.word (spBase + 304#32) 4 stkHi) d2).Matches
        frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 9 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 320#32 ∧
        st'.mach.data.regs.get .a0 = 1#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase pk : BitVec 32)
       (d0 d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6000_6cc8#32 →
      st.mach.data.regs.get .sp = spBase → st.mach.data.regs.get .s0 = pk →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 8 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_VERIFY_RAW ∧ st'.mach.data.regs.get .a1 = pk ∧
        st'.mach.data.regs.get .a3 = 1#32 ∧ st'.mach.data.regs.get .a5 = 64#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkHi : Nat → BitVec 32) (rCalc rSig : Nat → UInt8),
      st.mach.pc = pc64 0x6000_6cde#32 →
      st.mach.data.regs.get .sp = spBase → stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.word (spBase + 304#32) 4 stkHi)
        (.byte (spBase + 136#32) 32 rCalc) (.byte (spBase + 8#32) 32 rSig)).Matches
        frame st.mach.data.dmem →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 320#32 ∧
        (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < 32, rCalc i = rSig i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st frame spBase stkW d1 d2 pk ph sig ra hPc hSp hA0 hA1 hA2 hRa hMem
    let m0 : CryptoMem := ⟨.word spBase 80 stkW, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.sp, .ptr 0 spBase 320#32), (.a0, .val pk), (.a1, .val ph), (.a2, .val sig), (.ra, .val ra)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, hSp, rfl⟩
      · exact ⟨by simp, hA0, trivial⟩
      · exact ⟨by simp, hA1, trivial⟩
      · exact ⟨by simp, hA2, trivial⟩
      · exact ⟨by simp, hRa, trivial⟩
    have hOk :
        (cryptoSymTrace tr_verify_ph_entry ⟨PC_VERIFY_PREHASHED, r0, m0⟩).isSome = true := rfl
    obtain ⟨st1, hB1, hLog1, hPc1, hRegs1, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_ph_entry chk_verify_ph_entry
        ⟨hPc, hAg0, hMem⟩ hOk
    exact ⟨st1, hB1, hLog1, hPc1, (hRegs1 .ra).1, (hRegs1 .a0).1,
      (hRegs1 .a1).1.trans (BitVec.zero_add _)⟩
  · intro st frame spBase ra stkB stkHi d2 hPc hSp hTag hRaStk hRaAl hMem
    let m0 : CryptoMem := ⟨.byte spBase 304 stkB, .word (spBase + 304#32) 4 stkHi, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs [(.sp, .ptr 0 spBase 0#32)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by simpa [RVal.eval] using hSp, rfl⟩
    have hOk1 : (cryptoSymTrace tr_lbu_6c90 ⟨0x6000_6c90#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st1, hB1, hLog1, hPc1, hRegs1, hMem1⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_lbu_6c90 chk_lbu_6c90 ⟨hPc, hAg0, hMem⟩ hOk1
    have hPc1' : st1.mach.pc = pc64 0x6000_6c94#32 := hPc1
    obtain ⟨st2, hBeqz, hLog2, hPc2, hRegs2, hDmem2⟩ :=
      boot0Step_beq env hPc1' boot0_beqz_6c94 (by decide)
    have hNZ : (st1.mach.data.regs.get .a0 == st1.mach.data.regs.get .x0) = false := by
      rw [(hRegs1 .a0).1, beq_eq_false_iff_ne]
      intro hEq; have := congrArg BitVec.toNat hEq
      change ((stkB 136).toBitVec.setWidth 32).toNat = 0 at this
      rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (stkB 136).toBitVec.isLt
            (by decide : 2 ^ 8 < 2 ^ 32))] at this
      exact hTag (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte] at hPc2
    let r2 : CryptoRegs := mkCryptoRegs st2.mach.data.regs
      [(.sp, .ptr 1 (spBase + 304#32) (-304#32))]
    have hAg2 : r2.agrees m0 st2.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by
        rw [hRegs2, (hRegs1 .sp).1]
        change spBase + 0#32 = (spBase + 304#32) + (-304#32)
        rw [BitVec.add_zero, BitVec.add_assoc]; exact (BitVec.add_zero spBase).symm, rfl⟩
    have hMem2 : m0.Matches frame st2.mach.data.dmem := by rw [hDmem2]; exact hMem1
    have hOkR : (cryptoSymTrace tr_verify_ph_reject ⟨0x6000_6c96#32, r2, m0⟩).isSome = true := rfl
    obtain ⟨st4, hB4, hLog4, hPc4, hRegs4, hMem4⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_ph_reject chk_verify_ph_reject
        ⟨hPc2, hAg2, hMem2⟩ hOkR
    let cs4 := (cryptoSymTrace tr_verify_ph_reject ⟨0x6000_6c96#32, r2, m0⟩).get hOkR
    have hOkE : (cryptoSymTrace tr_verify_ph_epil cs4).isSome = true := rfl
    obtain ⟨st8, hB8, hLog8, hPc8, hRegs8, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_ph_epil chk_verify_ph_epil
        ⟨hPc4, hRegs4, hMem4⟩ hOkE
    have hRa8 : st8.mach.data.regs.get .ra = ra := by rw [(hRegs8 .ra).1]; exact hRaStk
    obtain ⟨st9, hRet, hLog9, hPc9, hRegs9, _⟩ :=
      boot0Step_ret env hPc8 hRa8 hRaAl boot0_ret_at_6d00
    refine ⟨st9, hB1.trans (.step hBeqz (hB4.trans (hB8.trans
              (.step hRet (.refl (cfg := bao1xCfg) st9))))),
            by rw [hLog9, hLog8, hLog4, hLog2, hLog1], hPc9, ?_,
            by rw [hRegs9, (hRegs8 .a0).1]; rfl⟩
    rw [hRegs9, (hRegs8 .sp).1]
    change (spBase + 304#32) + ((-304#32) + (320 : Int64).toBitVec.setWidth 32) = spBase + 320#32
    rw [BitVec.add_assoc]; rfl
  · intro st frame spBase pk d0 d1 d2 hPc hSp hS0 hMem
    let m0 : CryptoMem := ⟨d0, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs [(.sp, .val spBase), (.s0, .val pk)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSp, trivial⟩
      · exact ⟨by simp, hS0, trivial⟩
    have hOk : (cryptoSymTrace tr_verify_ph_call_raw ⟨0x6000_6cc8#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st8, hB8, hLog8, hPc8, hRegs8, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_ph_call_raw chk_verify_ph_call_raw
        ⟨hPc, hAg0, hMem⟩ hOk
    exact ⟨st8, hB8, hLog8, hPc8, (hRegs8 .a1).1.trans (BitVec.zero_add _),
      (hRegs8 .a3).1, (hRegs8 .a5).1⟩
  · intro st frame spBase ra stkHi rCalc rSig hPc hSp hRaStk hRaAl hMem
    let m0 : CryptoMem := ⟨.word (spBase + 304#32) 4 stkHi,
      .byte (spBase + 136#32) 32 rCalc, .byte (spBase + 8#32) 32 rSig⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs [(.sp, .val spBase)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, hSp, trivial⟩
    have hOkC : (cryptoSymTrace tr_verify_ph_call_cmp ⟨0x6000_6cde#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st5, hB5, hLog5, hPc5, hRegs5, hMem5⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_ph_call_cmp chk_verify_ph_call_cmp
        ⟨hPc, hAg0, hMem⟩ hOkC
    obtain ⟨kCmp, stC, hBC, hLogC, hPcC, hSpC, hMemC, hIffC⟩ :=
      bao1xBoot0_memcmp_correct env st5 frame (.word (spBase + 304#32) 4 stkHi)
        (spBase + 136#32) (spBase + 8#32) 32 rCalc rSig 0x6000_6cee#32 (by decide)
        hPc5 (hRegs5 .a0).1 (hRegs5 .a1).1 (hRegs5 .a2).1 (hRegs5 .ra).1 (by decide) hMem5
    let mC : CryptoMem := ⟨.word (spBase + 304#32) 4 stkHi,
      .byte (spBase + 136#32) 32 rCalc, .byte (spBase + 8#32) 32 rSig⟩
    let rC : CryptoRegs := mkCryptoRegs stC.mach.data.regs
      [(.sp, .ptr 0 (spBase + 304#32) (-304#32))]
    have hAgC : rC.agrees mC stC.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by rw [hSpC, (hRegs5 .sp).1]; change spBase = (spBase + 304#32) + (-304#32)
                         rw [BitVec.add_assoc]; exact (BitVec.add_zero spBase).symm, rfl⟩
    have hOkS : (cryptoSymTrace tr_sltu_6cee ⟨0x6000_6cee#32, rC, mC⟩).isSome = true := rfl
    let csS := (cryptoSymTrace tr_sltu_6cee ⟨0x6000_6cee#32, rC, mC⟩).get hOkS
    obtain ⟨stS, hBS, hLogS, hPcS, hRegsS, hMemS⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_sltu_6cee chk_sltu_6cee ⟨hPcC, hAgC, hMemC⟩ hOkS
    have hOkE : (cryptoSymTrace tr_verify_ph_epil csS).isSome = true := rfl
    obtain ⟨stE, hBE, hLogE, hPcE, hRegsE, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_ph_epil chk_verify_ph_epil
        ⟨hPcS, hRegsS, hMemS⟩ hOkE
    have hRaE : stE.mach.data.regs.get .ra = ra := by rw [(hRegsE .ra).1]; exact hRaStk
    obtain ⟨stF, hRet, hLogF, hPcF, hRegsF, _⟩ :=
      boot0Step_ret env hPcE hRaE hRaAl boot0_ret_at_6d00
    have hSltu :
        (if (0#32 : BitVec 32).ult (stC.mach.data.regs.get .a0) then 1#32 else 0#32) = 0#32 ↔
        stC.mach.data.regs.get .a0 = 0#32 := by
      by_cases h0 : stC.mach.data.regs.get .a0 = 0#32
      · rw [h0]; decide
      · have hPos : (0#32 : BitVec 32).ult (stC.mach.data.regs.get .a0) = true := by
          change decide (0 < (stC.mach.data.regs.get .a0).toNat) = true
          have hne : (stC.mach.data.regs.get .a0).toNat ≠ 0 := fun hz =>
            h0 (BitVec.eq_of_toNat_eq hz)
          exact decide_eq_true (by omega)
        simp [hPos, h0]
    refine ⟨_, stF, hB5.trans (hBC.trans (hBS.trans (hBE.trans
              (.step hRet (.refl (cfg := bao1xCfg) stF))))),
            by rw [hLogF, hLogE, hLogS, hLogC, hLog5], hPcF, ?_, ?_⟩
    · rw [hRegsF, (hRegsE .sp).1]
      change (spBase + 304#32) + ((-304#32) + (320 : Int64).toBitVec.setWidth 32) = spBase + 320#32
      rw [BitVec.add_assoc]; rfl
    · rw [hRegsF, (hRegsE .a0).1]; exact hSltu.trans hIffC

/-- **Machine-Code Proof of `VerifyingKey::verify_strict` (`0x6001_3816`) —
ALL 4 Gates & `memcmp`:**
Directly on `bao1x-boot0.img`:
1. **Entry (`12` `Boot0Steps`):** calls `0x6001_1c42` (`InternalSignature::try_from`, `S < L`);
2. **Gate 1 (`S ≥ L`), Gate 2 (`decompress R` failed), Gate 3 (`is_small_order R ≠ 0`),
   Gate 4 (`is_small_order A ≠ 0`):** EVERY rejection branch jumps to `0x6001_388c`, restores
   `ra, s0..s2, sp`, and returns **`a0 = 1#32`** (`Err`);
3. **Call targets for Gates 2, 3, 4:** exact `Boot0Steps` verification that `0x6001_3852` calls
   `0x6001_1232` (`decompress`), `0x6001_3872` calls `0x6001_1ad8` (`is_small_order` on `R`),
   and `0x6001_387e` calls `0x6001_1ad8` (`is_small_order` on `s0 + 32` = `A`);
4. **Passing all 4 gates:** `0x6001_38a2` (`8` `Boot0Steps`) calls `0x6001_2cfe` (`verify_raw`)
   with **`a3 = 0#32` (`prehashed = false`)**, and `0x6001_38b6..0x6001_38a0` composes with
   `bao1xBoot0_memcmp_correct` to return **`a0 = 0#32 ↔ ∀ i < 32, rCalc i = rSig i`**! -/
theorem bao1xBoot0_verify_strict_gates (env : MmioEnv 32) :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase : BitVec 32)
       (stkW : Nat → BitVec 32) (d1 d2 : CryptoRegion) (pk msg mlen sig ra : BitVec 32),
      st.mach.pc = pc64 PC_VERIFY_STRICT →
      st.mach.data.regs.get .sp = spBase + 416#32 →
      st.mach.data.regs.get .a0 = pk → st.mach.data.regs.get .a1 = msg →
      st.mach.data.regs.get .a2 = mlen → st.mach.data.regs.get .a3 = sig →
      st.mach.data.regs.get .ra = ra →
      (CryptoMem.mk (.word spBase 104 stkW) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 12 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_SIG_TRY_FROM ∧ st'.mach.data.regs.get .ra = 0x6001_383a#32 ∧
        st'.mach.data.regs.get .a1 = sig) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkHi : Nat → BitVec 32) (d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_388c#32 →
      st.mach.data.regs.get .sp = spBase → stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.word (spBase + 400#32) 4 stkHi) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 7 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 416#32 ∧
        st'.mach.data.regs.get .a0 = 1#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase pk msg mlen : BitVec 32)
       (d0 d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_38a2#32 →
      st.mach.data.regs.get .sp = spBase → st.mach.data.regs.get .s0 = pk →
      st.mach.data.regs.get .s1 = msg → st.mach.data.regs.get .s2 = mlen →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 8 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_VERIFY_RAW ∧ st'.mach.data.regs.get .a1 = pk ∧
        st'.mach.data.regs.get .a3 = 0#32 ∧ st'.mach.data.regs.get .a4 = msg ∧
        st'.mach.data.regs.get .a5 = mlen) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase ra : BitVec 32)
       (stkHi : Nat → BitVec 32) (rCalc rSig : Nat → UInt8),
      st.mach.pc = pc64 0x6001_38b6#32 →
      st.mach.data.regs.get .sp = spBase → stkHi 3 = ra → ra.toNat % 2 = 0 →
      (CryptoMem.mk (.word (spBase + 400#32) 4 stkHi)
        (.byte (spBase + 236#32) 32 rCalc) (.byte (spBase + 12#32) 32 rSig)).Matches
        frame st.mach.data.dmem →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 416#32 ∧
        (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < 32, rCalc i = rSig i)) ∧
    -- Exact Gate 1..4 branch & call encodings directly in `bao1x-boot0.img`
    (boot0FetchDecode 0x6001_383e#32 = some (2, ⟨.BNE .a0 .x0 (.int64 78)⟩) ∧
     boot0FetchDecode 0x6001_3860#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) ∧
     boot0FetchDecode 0x6001_387c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 16)⟩) ∧
     boot0FetchDecode 0x6001_388a#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 24)⟩) ∧
     boot0CheckTrace [(0x6001_3852#32, 2, .ADDI .a0 .sp (.int64 236)),
                      (0x6001_3854#32, 2, .ADDI .a1 .sp (.int64 12)),
                      (0x6001_3856#32, 4, .AUIPC .ra (.int64 0xffffe)),
                      (0x6001_385a#32, 4, .JALR .ra .ra (.int64 (-1572)))] ∧
     boot0CheckTrace [(0x6001_3872#32, 2, .ADDI .a0 .sp (.int64 76)),
                      (0x6001_3874#32, 4, .AUIPC .ra (.int64 0xffffe)),
                      (0x6001_3878#32, 4, .JALR .ra .ra (.int64 612))] ∧
     boot0CheckTrace [(0x6001_387e#32, 4, .ADDI .a0 .s0 (.int64 32)),
                      (0x6001_3882#32, 4, .AUIPC .ra (.int64 0xffffe)),
                      (0x6001_3886#32, 4, .JALR .ra .ra (.int64 598))]) := by
  refine ⟨?_, ?_, ?_, ?_,
          ⟨boot0_bnez_1383e, boot0_beqz_13860, boot0_bnez_1387c, boot0_beqz_1388a,
           chk_verify_st_g2, chk_verify_st_g3, chk_verify_st_g4⟩⟩
  · intro st frame spBase stkW d1 d2 pk msg mlen sig ra hPc hSp hA0 hA1 hA2 hA3 hRa hMem
    let m0 : CryptoMem := ⟨.word spBase 104 stkW, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.sp, .ptr 0 spBase 416#32), (.a0, .val pk), (.a1, .val msg),
       (.a2, .val mlen), (.a3, .val sig), (.ra, .val ra)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, hSp, rfl⟩
      · exact ⟨by simp, hA0, trivial⟩
      · exact ⟨by simp, hA1, trivial⟩
      · exact ⟨by simp, hA2, trivial⟩
      · exact ⟨by simp, hA3, trivial⟩
      · exact ⟨by simp, hRa, trivial⟩
    have hOk : (cryptoSymTrace tr_verify_st_entry ⟨PC_VERIFY_STRICT, r0, m0⟩).isSome = true := rfl
    obtain ⟨st1, hB1, hLog1, hPc1, hRegs1, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_st_entry chk_verify_st_entry
        ⟨hPc, hAg0, hMem⟩ hOk
    exact ⟨st1, hB1, hLog1, hPc1, (hRegs1 .ra).1, (hRegs1 .a1).1.trans (BitVec.zero_add _)⟩
  · intro st frame spBase ra stkHi d1 d2 hPc hSp hRaStk hRaAl hMem
    let m0 : CryptoMem := ⟨.word (spBase + 400#32) 4 stkHi, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.sp, .ptr 0 (spBase + 400#32) (-400#32))]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by rw [hSp]; change spBase = (spBase + 400#32) + (-400#32)
                         rw [BitVec.add_assoc]; exact (BitVec.add_zero spBase).symm, rfl⟩
    have hOk : (cryptoSymTrace tr_verify_st_reject ⟨0x6001_388c#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st6, hB6, hLog6, hPc6, hRegs6, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_st_reject chk_verify_st_reject
        ⟨hPc, hAg0, hMem⟩ hOk
    have hRa6 : st6.mach.data.regs.get .ra = ra := by rw [(hRegs6 .ra).1]; exact hRaStk
    obtain ⟨st7, hRet, hLog7, hPc7, hRegs7, _⟩ :=
      boot0Step_ret env hPc6 hRa6 hRaAl boot0_ret_at_138a0
    refine ⟨st7, hB6.trans (.step hRet (.refl (cfg := bao1xCfg) st7)),
            hLog7.trans hLog6, hPc7, ?_, by rw [hRegs7, (hRegs6 .a0).1]; rfl⟩
    rw [hRegs7, (hRegs6 .sp).1]
    change (spBase + 400#32) + ((-400#32) + (416 : Int64).toBitVec.setWidth 32) = spBase + 416#32
    rw [BitVec.add_assoc]; rfl
  · intro st frame spBase pk msg mlen d0 d1 d2 hPc hSp hS0 hS1 hS2 hMem
    let m0 : CryptoMem := ⟨d0, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.sp, .val spBase), (.s0, .val pk), (.s1, .val msg), (.s2, .val mlen)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by simp, hSp, trivial⟩
      · exact ⟨by simp, hS0, trivial⟩
      · exact ⟨by simp, hS1, trivial⟩
      · exact ⟨by simp, hS2, trivial⟩
    have hOk : (cryptoSymTrace tr_verify_st_call_raw ⟨0x6001_38a2#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st8, hB8, hLog8, hPc8, hRegs8, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_st_call_raw chk_verify_st_call_raw
        ⟨hPc, hAg0, hMem⟩ hOk
    exact ⟨st8, hB8, hLog8, hPc8, (hRegs8 .a1).1.trans (BitVec.zero_add _),
      (hRegs8 .a3).1, (hRegs8 .a4).1.trans (BitVec.zero_add _),
      (hRegs8 .a5).1.trans (BitVec.zero_add _)⟩
  · intro st frame spBase ra stkHi rCalc rSig hPc hSp hRaStk hRaAl hMem
    let m0 : CryptoMem := ⟨.word (spBase + 400#32) 4 stkHi,
      .byte (spBase + 236#32) 32 rCalc, .byte (spBase + 12#32) 32 rSig⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs [(.sp, .val spBase)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, hSp, trivial⟩
    have hOkC : (cryptoSymTrace tr_verify_st_call_cmp ⟨0x6001_38b6#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st5, hB5, hLog5, hPc5, hRegs5, hMem5⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_st_call_cmp chk_verify_st_call_cmp
        ⟨hPc, hAg0, hMem⟩ hOkC
    obtain ⟨kCmp, stC, hBC, hLogC, hPcC, hSpC, hMemC, hIffC⟩ :=
      bao1xBoot0_memcmp_correct env st5 frame (.word (spBase + 400#32) 4 stkHi)
        (spBase + 236#32) (spBase + 12#32) 32 rCalc rSig 0x6001_38c6#32 (by decide)
        hPc5 (hRegs5 .a0).1 (hRegs5 .a1).1 (hRegs5 .a2).1 (hRegs5 .ra).1 (by decide) hMem5
    let mC : CryptoMem := ⟨.word (spBase + 400#32) 4 stkHi,
      .byte (spBase + 236#32) 32 rCalc, .byte (spBase + 12#32) 32 rSig⟩
    let rC : CryptoRegs := mkCryptoRegs stC.mach.data.regs
      [(.sp, .ptr 0 (spBase + 400#32) (-400#32))]
    have hAgC : rC.agrees mC stC.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by rw [hSpC, (hRegs5 .sp).1]; change spBase = (spBase + 400#32) + (-400#32)
                         rw [BitVec.add_assoc]; exact (BitVec.add_zero spBase).symm, rfl⟩
    have hOkS : (cryptoSymTrace tr_sltu_138c6 ⟨0x6001_38c6#32, rC, mC⟩).isSome = true := rfl
    let csS := (cryptoSymTrace tr_sltu_138c6 ⟨0x6001_38c6#32, rC, mC⟩).get hOkS
    obtain ⟨stS, hBS, hLogS, hPcS, hRegsS, hMemS⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_sltu_138c6 chk_sltu_138c6 ⟨hPcC, hAgC, hMemC⟩ hOkS
    have hOkE : (cryptoSymTrace (tr_verify_st_reject.drop 1) csS).isSome = true := rfl
    have hChkE : boot0CheckTrace (tr_verify_st_reject.drop 1) := by decide
    obtain ⟨stE, hBE, hLogE, hPcE, hRegsE, _⟩ :=
      cryptoSymTrace_sound_of_isSome env (tr_verify_st_reject.drop 1) hChkE
        ⟨hPcS, hRegsS, hMemS⟩ hOkE
    have hRaE : stE.mach.data.regs.get .ra = ra := by rw [(hRegsE .ra).1]; exact hRaStk
    obtain ⟨stF, hRet, hLogF, hPcF, hRegsF, _⟩ :=
      boot0Step_ret env hPcE hRaE hRaAl boot0_ret_at_138a0
    have hSltu :
        (if (0#32 : BitVec 32).ult (stC.mach.data.regs.get .a0) then 1#32 else 0#32) = 0#32 ↔
        stC.mach.data.regs.get .a0 = 0#32 := by
      by_cases h0 : stC.mach.data.regs.get .a0 = 0#32
      · rw [h0]; decide
      · have hPos : (0#32 : BitVec 32).ult (stC.mach.data.regs.get .a0) = true := by
          change decide (0 < (stC.mach.data.regs.get .a0).toNat) = true
          have hne : (stC.mach.data.regs.get .a0).toNat ≠ 0 := fun hz =>
            h0 (BitVec.eq_of_toNat_eq hz)
          exact decide_eq_true (by omega)
        simp [hPos, h0]
    refine ⟨_, stF, hB5.trans (hBC.trans (hBS.trans (hBE.trans
              (.step hRet (.refl (cfg := bao1xCfg) stF))))),
            by rw [hLogF, hLogE, hLogS, hLogC, hLog5], hPcF, ?_, ?_⟩
    · rw [hRegsF, (hRegsE .sp).1]
      change (spBase + 400#32) + ((-400#32) + (416 : Int64).toBitVec.setWidth 32) = spBase + 416#32
      rw [BitVec.add_assoc]; rfl
    · rw [hRegsF, (hRegsE .a0).1]; exact hSltu.trans hIffC

/-- **Machine-Code Proof of `VerifyingKey::verify_raw` (`0x6001_2cfe`) `COMBOHASH` M0 MMIO &
RFC 8032 Ed25519ph Domain-String Setup:**
1. **Hardware SHA-512 Engine Mode Setup (`27` `Boot0Steps` from `0x6001_2cfe`):**
   Saves `ra, s0..s11`, allocates stack frame, and emits the exact M0 MMIO write
   **`.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32`** (`COMBOHASH.SFR_OPT2 := 4` = SHA-512 mode)!
2. **Prehashed (`Ed25519ph`, `s0 ≠ 0`) Domain Setup (`0x6001_2d7c..0x6001_2da2`):**
   Calls `memcpy` (`0x6001_3df4`) with `a1 = BOOT0_START + RODATA_ED25519PH_DOM_OFF = 0x6001_4624`
   (`"SigEd25519 no Ed25519 collisions"`) and `a2 = 32#32`, then stores `phflag = 1` at `64(s7)`
   and sets `s1 = 34#32` (exact 34-byte `dom2(1, [])` prefix length)!
3. **Strict (`FIDO2`, `s0 = 0`) Domain Setup (`2` `Boot0Steps` from `0x6001_2d7c`):**
   Branches to `0x6001_2da0` and sets `s1 = 0#32` (empty prefix)! -/
theorem bao1xBoot0_verify_raw_domain_and_combohash (env : MmioEnv 32) :
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (spBase : BitVec 32)
       (stkHi : Nat → BitVec 32) (d1 d2 : CryptoRegion),
      st.mach.pc = pc64 PC_VERIFY_RAW →
      st.mach.data.regs.get .sp = spBase + 256#32 →
      Mem.loadInt st.mach.data.dmem (HW_COMBOHASH_BASE + 0x14#32) 4 = none →
      (∀ stkHi' dmem',
        (CryptoMem.mk (.word (spBase + 204#32) 13 stkHi') d1 d2).Matches frame dmem' →
        Mem.loadInt dmem' (HW_COMBOHASH_BASE + 0x14#32) 4 = none) →
      (CryptoMem.mk (.word (spBase + 204#32) 13 stkHi) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 27 st st' ∧
        st'.mmioLog = MmioEvent.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32 :: st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2d3e#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (d0 d1 d2 : CryptoRegion) (pBuf : BitVec 32),
      st.mach.pc = pc64 0x6001_2d7c#32 →
      st.mach.data.regs.get .s0 ≠ 0#32 → st.mach.data.regs.get .s3 = pBuf →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 7 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 PC_MEMCPY ∧ st'.mach.data.regs.get .a0 = pBuf ∧
        st'.mach.data.regs.get .a1 = BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF ∧
        st'.mach.data.regs.get .a2 = 32#32 ∧ st'.mach.data.regs.get .ra = 0x6001_2d94#32) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (pCtx : BitVec 32)
       (ctxB : Nat → UInt8) (d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_2d94#32 →
      st.mach.data.regs.get .s7 = pCtx →
      (CryptoMem.mk (.byte pCtx 128 ctxB) d1 d2).Matches frame st.mach.data.dmem →
      ∃ st' ctxB', Boot0Steps env 4 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2da2#32 ∧ st'.mach.data.regs.get .s1 = 34#32 ∧
        ctxB' 64 = 1 ∧
        (CryptoMem.mk (.byte pCtx 128 ctxB') d1 d2).Matches frame st'.mach.data.dmem) ∧
    (∀ (st : MmioState 32) (frame : Mem 32 → Prop) (d0 d1 d2 : CryptoRegion),
      st.mach.pc = pc64 0x6001_2d7c#32 → st.mach.data.regs.get .s0 = 0#32 →
      (CryptoMem.mk d0 d1 d2).Matches frame st.mach.data.dmem →
      ∃ st', Boot0Steps env 2 st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 0x6001_2da2#32 ∧ st'.mach.data.regs.get .s1 = 0#32) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st frame spBase stkHi d1 d2 hPc hSp _ hUnmapAll hMem
    let m0 : CryptoMem := ⟨.word (spBase + 204#32) 13 stkHi, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.sp, .ptr 0 (spBase + 204#32) 52#32)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by rw [hSp]; change spBase + 256#32 = (spBase + 204#32) + 52#32
                         rw [BitVec.add_assoc]; rfl, rfl⟩
    have hOk : (cryptoSymTrace tr_verify_raw_pre_mmio ⟨PC_VERIFY_RAW, r0, m0⟩).isSome = true := rfl
    let cs26 := (cryptoSymTrace tr_verify_raw_pre_mmio ⟨PC_VERIFY_RAW, r0, m0⟩).get hOk
    obtain ⟨st26, hB26, hLog26, hPc26, hRegs26, hMem26⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_raw_pre_mmio chk_verify_raw_pre_mmio
        ⟨hPc, hAg0, hMem⟩ hOk
    have hUnmap26 : Mem.loadInt st26.mach.data.dmem (HW_COMBOHASH_BASE + 0x14#32) 4 = none := by
      let stkHi' := match cs26.mem.r0 with | .word _ _ w => w | _ => stkHi
      have hMem26' : (CryptoMem.mk (.word (spBase + 204#32) 13 stkHi') d1 d2).Matches
          frame st26.mach.data.dmem := hMem26
      exact hUnmapAll stkHi' st26.mach.data.dmem hMem26'
    have hAddr : st26.mach.data.regs.get .s1 + (20 : Int64).toBitVec.setWidth 32 =
        HW_COMBOHASH_BASE + 0x14#32 := by rw [(hRegs26 .s1).1]; rfl
    have hVal : st26.mach.data.regs.get .a0 = 4#32 := by rw [(hRegs26 .a0).1]; rfl
    obtain ⟨st27, hSw, hLog27, hPc27, _, _⟩ := cryptoStep_mmio_sw env hPc26
      boot0_sw_combohash_12d3c hAddr hVal (by decide) hUnmap26
    exact ⟨st27, hB26.trans (.step hSw (.refl (cfg := bao1xCfg) st27)),
           by rw [hLog27, hLog26], hPc27⟩
  · intro st frame d0 d1 d2 pBuf hPc hS0NZ hS3 hMem
    obtain ⟨st1, hBeqz, hLog1, hPc1, hRegs1, hDmem1⟩ :=
      boot0Step_beq env hPc boot0_beqz_12d7c (by decide)
    have hF : (st.mach.data.regs.get .s0 == st.mach.data.regs.get .x0) = false :=
      beq_false_of_ne hS0NZ
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hPc1
    let m0 : CryptoMem := ⟨d0, d1, d2⟩
    let r1 : CryptoRegs := mkCryptoRegs st1.mach.data.regs [(.s3, .val pBuf)]
    have hAg1 : r1.agrees m0 st1.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by rw [hRegs1]; exact hS3, trivial⟩
    have hOk : (cryptoSymTrace tr_verify_raw_dom_ph ⟨0x6001_2d7e#32, r1, m0⟩).isSome = true := rfl
    obtain ⟨st7, hB7, hLog7, hPc7, hRegs7, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_raw_dom_ph chk_verify_raw_dom_ph
        ⟨hPc1, hAg1, by rw [hDmem1]; exact hMem⟩ hOk
    exact ⟨st7, .step hBeqz hB7, hLog7.trans hLog1, hPc7,
           (hRegs7 .a0).1.trans (BitVec.zero_add _),
           by rw [(hRegs7 .a1).1]; rfl, (hRegs7 .a2).1, (hRegs7 .ra).1⟩
  · intro st frame pCtx ctxB d1 d2 hPc hS7 hMem
    let m0 : CryptoMem := ⟨.byte pCtx 128 ctxB, d1, d2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs [(.s7, .ptr 0 pCtx 0#32)]
    have hAg0 : r0.agrees m0 st.mach.data.regs := by
      apply mkCryptoRegs_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by simp, by simpa [RVal.eval] using hS7, rfl⟩
    have hOk : (cryptoSymTrace tr_verify_raw_dom_flag ⟨0x6001_2d94#32, r0, m0⟩).isSome = true := rfl
    obtain ⟨st4, hB4, hLog4, hPc4, hRegs4, hMem4⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_raw_dom_flag chk_verify_raw_dom_flag
        ⟨hPc, hAg0, hMem⟩ hOk
    exact ⟨st4, fun j => if j == 64 then 1 else ctxB j,
           hB4, hLog4, hPc4, (hRegs4 .s1).1, rfl, hMem4⟩
  · intro st frame d0 d1 d2 hPc hS0Z hMem
    obtain ⟨st1, hBeqz, hLog1, hPc1, hRegs1, hDmem1⟩ :=
      boot0Step_beq env hPc boot0_beqz_12d7c (by decide)
    have hT : (st.mach.data.regs.get .s0 == st.mach.data.regs.get .x0) = true := by
      rw [hS0Z]; rfl
    simp only [hT, ↓reduceIte] at hPc1
    let m0 : CryptoMem := ⟨d0, d1, d2⟩
    have hOk :
        (cryptoSymTrace tr_verify_raw_no_ph
          ⟨0x6001_2da0#32, CryptoRegs.ofRegFile st1.mach.data.regs, m0⟩).isSome = true := rfl
    obtain ⟨st2, hB2, hLog2, hPc2, hRegs2, _⟩ :=
      cryptoSymTrace_sound_of_isSome env tr_verify_raw_no_ph chk_verify_raw_no_ph
        ⟨hPc1, CryptoRegs.ofRegFile_agrees m0 _, by rw [hDmem1]; exact hMem⟩ hOk
    exact ⟨st2, .step hBeqz hB2, hLog2.trans hLog1, hPc2, (hRegs2 .s1).1⟩

/-- **Machine-Code Call-Graph & Constant Certificate for `EdwardsPoint::is_small_order`
(`0x6001_1ad8..0x6001_1c40`):**
Directly on `bao1x-boot0.img`, proves that `is_small_order`:
1. Performs **3 consecutive curve doublings `[8]P = [2]([2]([2]P))`** via
   `ProjectivePoint::double` (`0x6001_0e04`) → `as_projective` (`0x6001_0db8`) →
   `double` (`0x6001_0e04`) → `as_projective` (`0x6001_0db8`) →
   `double` (`0x6001_0e04`) → `as_extended` (`0x6001_0f6a`),
2. Loads `.rodata` **`FieldElement2625::ONE`** from exact address
   `BOOT0_START + RODATA_FE2625_ONE_OFF = 0x6001_6830#32` (`lui 0x60017; addi -2000`),
3. Compares `X * 1 == 0 * Z` and `Y * 1 == 1 * Z` via `FieldElement2625::mul` (`0x6000_f630`)
   and `FieldElement2625::ct_eq` (`0x6000_f0ac`), combines both flags via `and; andi 255;
   subtle::black_box (0x6000_df28); andi 255; sltu a0, x0, a0`, and returns! -/
theorem bao1xBoot0_is_small_order_calls_exact :
    boot0CheckTrace
      [(0x6001_1b2a#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b2e#32, 4, .JALR .ra .ra (.int64 730)),
       (0x6001_1b36#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b3a#32, 4, .JALR .ra .ra (.int64 642)),
       (0x6001_1b42#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b46#32, 4, .JALR .ra .ra (.int64 706)),
       (0x6001_1b4e#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b52#32, 4, .JALR .ra .ra (.int64 618)),
       (0x6001_1b5a#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b5e#32, 4, .JALR .ra .ra (.int64 682)),
       (0x6001_1b66#32, 4, .AUIPC .ra (.int64 0xfffff)),
       (0x6001_1b6a#32, 4, .JALR .ra .ra (.int64 1028)),
       (0x6001_1b82#32, 4, .LUI .s1 (.int64 0x60017)),
       (0x6001_1b86#32, 4, .ADDI .s1 .s1 (.int64 (-2000))),
       (0x6001_1c12#32, 2, .AND .a0 .a0 .s0),
       (0x6001_1c14#32, 4, .ANDI .a0 .a0 (.int64 255)),
       (0x6001_1c18#32, 4, .AUIPC .ra (.int64 0xffffc)),
       (0x6001_1c1c#32, 4, .JALR .ra .ra (.int64 784)),
       (0x6001_1c20#32, 4, .ANDI .a0 .a0 (.int64 255)),
       (0x6001_1c24#32, 4, .SLTU .a0 .x0 .a0),
       (0x6001_1c40#32, 2, .JALR .x0 .ra (.int64 0))] ∧
    -- Verify all 8 resolved target PCs & `.rodata` `ONE` address exactly!
    ((0x6001_1b2a#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (730 : Int64).toBitVec.setWidth 32) = 0x6001_0e04#32) ∧
    ((0x6001_1b36#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (642 : Int64).toBitVec.setWidth 32) = 0x6001_0db8#32) ∧
    ((0x6001_1b42#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (706 : Int64).toBitVec.setWidth 32) = 0x6001_0e04#32) ∧
    ((0x6001_1b4e#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (618 : Int64).toBitVec.setWidth 32) = 0x6001_0db8#32) ∧
    ((0x6001_1b5a#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (682 : Int64).toBitVec.setWidth 32) = 0x6001_0e04#32) ∧
    ((0x6001_1b66#32 + ((0xfffff : Int64).toBitVec.setWidth 32 <<< 12) +
        (1028 : Int64).toBitVec.setWidth 32) = 0x6001_0f6a#32) ∧
    (((0x60017 : Int64).toBitVec.setWidth 32 <<< 12) + ((-2000 : Int64).toBitVec.setWidth 32) =
      BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF) ∧
    ((0x6001_1c18#32 + ((0xffffc : Int64).toBitVec.setWidth 32 <<< 12) +
        (784 : Int64).toBitVec.setWidth 32) = PC_SUBTLE_BLACK_BOX) := by
  decide

end

/-! ## Axiom Audit (`<= std3`: strictly `propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_neg_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_neg_mod_p25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_sub_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_sub_mod_p25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar_highbit_check_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar_highbit_check_exact

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_prehashed_gates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_prehashed_gates

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_strict_gates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_strict_gates

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_domain_and_combohash'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_domain_and_combohash

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_is_small_order_calls_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_is_small_order_calls_exact

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
