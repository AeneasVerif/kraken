/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof

/-!
# Phase-2B Tier-1 `fe2625_reduce` Tight-Bound & `to_bytes` Proofs in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1BytesProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom RV32IMC machine-code proofs:
1. `fe2625_reduce_tight_and_s8_11` (`0x6000_f326`): unconditional `Fe2625TightBound`
   (`even < 2^26`, `odd < 3 * 2^24`), `(outW 9).toNat < 2^25`, and `s8..s11` preservation.
2. `bao1xBoot0_fe2625_to_bytes_correct` (`0x6000_f124`, 358 `Boot0Steps` → canonical 32B LE).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Unconditional Tight Bound & `s8..s11` Preservation for `fe2625_reduce` (`0x6000_f326`) -/

private noncomputable def tr_red_1 : List (BitVec 32 × Nat × Operation) := [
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
]
private noncomputable def tr_red_2 : List (BitVec 32 × Nat × Operation) := [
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
private noncomputable def tr_red_3a1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f41c#32, 4, .LW .s6 ⟨.a1, (.int64 64)⟩), (0x6000f420#32, 2, .LW .a4 ⟨.a1, (.int64 68)⟩),
  (0x6000f422#32, 4, .LW .s2 ⟨.a1, (.int64 72)⟩), (0x6000f426#32, 4, .LW .t5 ⟨.a1, (.int64 76)⟩),
  (0x6000f42a#32, 4, .SRLI .s0 .s4 25), (0x6000f42e#32, 4, .ADD .s4 .a4 .s0),
  (0x6000f432#32, 4, .LUI .a4 (.int64 0x4000)), (0x6000f436#32, 2, .ADDI .a4 .a4 (.int64 (-1))),
  (0x6000f438#32, 4, .AND .a3 .a7 .a4), (0x6000f43c#32, 2, .SRLI .a2 .a2 25),
  (0x6000f43e#32, 4, .ADD .s1 .a3 .t3), (0x6000f442#32, 4, .ADD .s7 .s6 .t4)
]
private noncomputable def tr_red_3a2 : List (BitVec 32 × Nat × Operation) := [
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
  (0x6000f4ae#32, 2, .AND .s1 .s1 .a4), (0x6000f4b0#32, 4, .AND .t1 .s7 .a4)
]
private noncomputable def tr_red_3b : List (BitVec 32 × Nat × Operation) := [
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
private noncomputable def tr_red_4a : List (BitVec 32 × Nat × Operation) := [
  (0x6000f4f0#32, 4, .SLLI .a2 .t2 7), (0x6000f4f4#32, 4, .SRLI .a3 .t2 25),
  (0x6000f4f8#32, 2, .OR .a2 .a2 .s0)
]
private noncomputable def tr_red_4b : List (BitVec 32 × Nat × Operation) := [
  (0x6000f4fa#32, 4, .MUL .a3 .a3 .t5), (0x6000f4fe#32, 4, .MULHU .s1 .a2 .t5),
  (0x6000f502#32, 4, .MUL .a2 .a2 .t5), (0x6000f506#32, 2, .ADD .a3 .a3 .s1),
  (0x6000f508#32, 2, .ADD .t4 .t4 .a2)
]
private noncomputable def tr_red_4c : List (BitVec 32 × Nat × Operation) := [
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
private theorem chk_red_1 : boot0CheckTrace tr_red_1 := by decide
private theorem chk_red_2 : boot0CheckTrace tr_red_2 := by decide
private theorem chk_red_3a1 : boot0CheckTrace tr_red_3a1 := by decide
private theorem chk_red_3a2 : boot0CheckTrace tr_red_3a2 := by decide
private theorem chk_red_3b : boot0CheckTrace tr_red_3b := by decide
private theorem chk_red_4a : boot0CheckTrace tr_red_4a := by decide
private theorem chk_red_4b : boot0CheckTrace tr_red_4b := by decide
private theorem chk_red_4c : boot0CheckTrace tr_red_4c := by decide
private theorem boot0_red_ret_f554 :
    boot0FetchDecode 0x6000f554#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure RedMemOk where
  m0 : Option (BitVec 32 × Nat)
  m1 : Option (BitVec 32 × Nat)
  m2 : Option (BitVec 32 × Nat)
  ok3 : Bool
  ok4 : Bool
  ok5 : Bool

private noncomputable def getRedMemOk (m : CryptoMemV2) : RedMemOk :=
  { m0 := wordRegMeta m.r0, m1 := wordRegMeta m.r1, m2 := wordRegMeta m.r2,
    ok3 := isEmptyReg m.r3, ok4 := isEmptyReg m.r4, ok5 := isEmptyReg m.r5 }

private theorem mem_unpack_word3 {m : CryptoMemV2} {spB pOut pIn : BitVec 32}
    (h : getRedMemOk m = ⟨some (spB, 8), some (pOut, 10), some (pIn, 20), true, true, true⟩) :
    ∃ w0 w1 w2,
      m = ⟨.word spB 8 w0, .word pOut 10 w1, .word pIn 20 w2, .empty, .empty, .empty⟩ := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  dsimp only [getRedMemOk] at h
  obtain ⟨w0, rfl⟩ := exists_word_of_meta (congrArg RedMemOk.m0 h)
  obtain ⟨w1, rfl⟩ := exists_word_of_meta (congrArg RedMemOk.m1 h)
  obtain ⟨w2, rfl⟩ := exists_word_of_meta (congrArg RedMemOk.m2 h)
  have h3 : r3 = .empty := eq_empty_of_isEmptyReg (congrArg RedMemOk.ok3 h)
  have h4 : r4 = .empty := eq_empty_of_isEmptyReg (congrArg RedMemOk.ok4 h)
  have h5 : r5 = .empty := eq_empty_of_isEmptyReg (congrArg RedMemOk.ok5 h)
  exact ⟨w0, w1, w2, by rw [h3, h4, h5]⟩

private theorem bv32_and_m25_lt (x : BitVec 32) : (x &&& 0x01ffffff#32).toNat < 2 ^ 25 := by
  rw [BitVec.toNat_and, show (0x01ffffff#32 : BitVec 32).toNat = 2 ^ 25 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem bv32_shr25_lt (x : BitVec 32) : (x >>> 25).toNat < 128 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le x.isLt (by decide))

private theorem bv32_carry_s4_lt (x a2 : BitVec 32) (b : Bool) (ha2 : a2.toNat < 128) :
    ((x >>> 26) ||| ((a2 + (if b then 1#32 else 0#32)) <<< 6)).toNat < 2 ^ 14 := by
  have hx : (x >>> 26).toNat < 2 ^ 6 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le x.isLt (by decide))
  have hb : (if b then 1#32 else 0#32).toNat ≤ 1 := by cases b <;> decide
  have ha : (a2 + (if b then 1#32 else 0#32)).toNat < 2 ^ 8 := by
    rw [bv32_add_toNat_noWrap _ _ (by omega)]; omega
  have hs : ((a2 + (if b then 1#32 else 0#32)) <<< 6).toNat < 2 ^ 14 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow (Nat.lt_trans hx (by decide)) hs

private theorem bv32_mul19_carry_lt (a3 a2 : BitVec 32) (ha3 : a3.toNat < 128) :
    (a3 * 19#32 + rvMulhu a2 19#32).toNat < 2451 := by
  have hm : (rvMulhu a2 19#32).toNat < 19 := by
    unfold rvMulhu
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul]
    have hz : (a2.zeroExtend (32 + 32)).toNat = a2.toNat := by
      change (a2.setWidth 64).toNat = a2.toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a2.isLt (by decide))]
    have h19e : ((19#32 : BitVec 32).zeroExtend (32 + 32)).toNat = 19 := rfl
    have hProd : a2.toNat * 19 % 2 ^ (32 + 32) = a2.toNat * 19 :=
      Nat.mod_eq_of_lt (by have := a2.isLt; change a2.toNat * 19 < 2 ^ 64; omega)
    rw [hz, h19e, hProd]
    have h2 : a2.toNat * 19 / 2 ^ 32 < 19 := by have := a2.isLt; omega
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h2
  have h19 : (a3 * 19#32).toNat < 2432 := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [bv32_add_toNat_noWrap _ _ (by omega)]; omega

private theorem bv32_carry_a7_lt (a3 w : BitVec 32) (b : Bool) (ha3 : a3.toNat < 2451) :
    ((((if b then 1#32 else 0#32) + a3) <<< 6) ||| (w >>> 26)).toNat < 2 ^ 18 := by
  have hw : (w >>> 26).toNat < 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le w.isLt (by decide))
  have hb : (if b then 1#32 else 0#32).toNat ≤ 1 := by cases b <;> decide
  have hsum : ((if b then 1#32 else 0#32) + a3).toNat < 2 ^ 12 := by
    rw [bv32_add_toNat_noWrap _ _ (by omega)]; omega
  have hs : (((if b then 1#32 else 0#32) + a3) <<< 6).toNat < 2 ^ 18 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow hs (Nat.lt_trans hw (by decide))

private theorem bv32_add_lt_3m24 {a b : BitVec 32} (ha : a.toNat < 2 ^ 25) (hb : b.toNat < 2 ^ 24) :
    (a + b).toNat < 3 * 2 ^ 24 := by
  have hSum : a.toNat + b.toNat < 3 * 2 ^ 24 := by omega
  rw [bv32_add_toNat_noWrap a b (Nat.lt_trans hSum (by decide))]; exact hSum

private theorem bv32_add_lt_3m24_r {a b : BitVec 32}
    (ha : a.toNat < 2 ^ 24) (hb : b.toNat < 2 ^ 25) :
    (a + b).toNat < 3 * 2 ^ 24 := by
  have hSum : a.toNat + b.toNat < 3 * 2 ^ 24 := by omega
  rw [bv32_add_toNat_noWrap a b (Nat.lt_trans hSum (by decide))]; exact hSum

private theorem fin10_cases {P : Fin 10 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) (h8 : P ⟨8, by decide⟩)
    (h9 : P ⟨9, by decide⟩) : ∀ i : Fin 10, P i := by
  intro ⟨k, hk⟩
  by_cases h : k = 0; · subst h; exact h0
  by_cases h : k = 1; · subst h; exact h1
  by_cases h : k = 2; · subst h; exact h2
  by_cases h : k = 3; · subst h; exact h3
  by_cases h : k = 4; · subst h; exact h4
  by_cases h : k = 5; · subst h; exact h5
  by_cases h : k = 6; · subst h; exact h6
  by_cases h : k = 7; · subst h; exact h7
  by_cases h : k = 8; · subst h; exact h8
  have h : k = 9 := by omega
  subst h; exact h9

private theorem fe2625TightBound_of_odds (w : Nat → BitVec 32)
    (h26 : ∀ i < 10, (w i).toNat < 2 ^ 26)
    (h1 : (w 1).toNat < 3 * 2 ^ 24) (h3 : (w 3).toNat < 3 * 2 ^ 24)
    (h5 : (w 5).toNat < 3 * 2 ^ 24) (h7 : (w 7).toNat < 3 * 2 ^ 24)
    (h9 : (w 9).toNat < 3 * 2 ^ 24) : Fe2625TightBound (fun i => w i.val) :=
  fin10_cases (h26 0 (by decide)) h1 (h26 2 (by decide)) h3 (h26 4 (by decide))
    h5 (h26 6 (by decide)) h7 (h26 8 (by decide)) h9

private structure Red3aCkpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  ra : BitVec 32
  a5 : BitVec 32
  t5 : BitVec 32
  a7 : BitVec 32
  s0 : BitVec 32
  t0 : BitVec 32
  a3 : BitVec 32
  s4 : BitVec 32

private structure RedS811 where
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

private noncomputable def getRedS811 (cr : CryptoRegsV2) : RedS811 :=
  ⟨(cr.get .s8).eval, (cr.get .s9).eval, (cr.get .s10).eval, (cr.get .s11).eval⟩

private structure Red3bCkpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  ra : BitVec 32
  a5 : BitVec 32
  t5 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  w5 : BitVec 32
  w7 : BitVec 32

private structure Red4Ckpt where
  pc : BitVec 32
  ra : BitVec 32
  w1 : BitVec 32
  w3 : BitVec 32
  w5 : BitVec 32
  w7 : BitVec 32
  w9 : BitVec 32

/-- **Unconditional Tight Output Bound & `s8..s11` Preservation for `fe2625_reduce`
(`0x6000_f326`):**
For ANY 178-step execution of `fe2625_reduce`, proves all odd output limbs satisfy `< 3 * 2 ^ 24`
(with limbs `3, 7, 9 < 2 ^ 25`), hence combined with `∀ i < 10, (outW i).toNat < 2 ^ 26` yields
`Fe2625TightBound (fun i => outW i.val)`, and preserves `s8..s11`. -/
public theorem fe2625_reduce_tight_and_s8_11 (env : MmioEnv 32) (st stEnd : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW stackW' outW inW' : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hM0 : (CryptoMemV2.mk (.word spBase 8 stackW) (.word pOut 10 outInit) (.word pIn 20 inW)
      .empty .empty .empty).Matches frame st.mach.data.dmem)
    (hSteps : Boot0Steps env 178 st stEnd)
    (hBnd26 : ∀ i < 10, (outW i).toNat < 2 ^ 26)
    (hMEnd : (CryptoMemV2.mk (.word spBase 8 stackW') (.word pOut 10 outW) (.word pIn 20 inW')
      .empty .empty .empty).Matches frame stEnd.mach.data.dmem) :
    Fe2625TightBound (fun i => outW i.val) ∧ (outW 9).toNat < 2 ^ 25 ∧
      stEnd.mach.data.regs.get .s8 = st.mach.data.regs.get .s8 ∧
      stEnd.mach.data.regs.get .s9 = st.mach.data.regs.get .s9 ∧
      stEnd.mach.data.regs.get .s10 = st.mach.data.regs.get .s10 ∧
      stEnd.mach.data.regs.get .s11 = st.mach.data.regs.get .s11 := by
  let expM : RedMemOk := ⟨some (spBase, 8), some (pOut, 10), some (pIn, 20), true, true, true⟩
  let mkR (rf : RegFile 32) (spOff : BitVec 32) :=
    mkCryptoRegsV2 rf [(.sp, .ptr 0 spBase spOff), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32)]
  have mkAg : ∀ (rf : RegFile 32) (m : CryptoMemV2) (spOff : BitVec 32) w0 w1 w2,
      m = ⟨.word spBase 8 w0, .word pOut 10 w1, .word pIn 20 w2, .empty, .empty, .empty⟩ →
      rf.get .sp = spBase + spOff → rf.get .a0 = pOut → rf.get .a1 = pIn →
      (mkR rf spOff).agrees m rf := by
    intro rf m spOff w0 w1 w2 hm hs ha0 ha1; subst hm
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hs, rfl⟩
    · exact ⟨Reg.noConfusion, ha0.trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, ha1.trans (BitVec.add_zero pIn).symm, rfl⟩
  let m0 : CryptoMemV2 :=
    ⟨.word spBase 8 stackW, .word pOut 10 outInit, .word pIn 20 inW, .empty, .empty, .empty⟩
  let rf0 := st.mach.data.regs
  let sum12 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .ra).eval, getRedS811 cs.regs, getRedMemOk cs.mem)
  -- Chunk 1: 42 insns (0x6000f326 -> 0x6000f3a8)
  obtain ⟨cs1, st1, hB1, _, ⟨hP1, hR1, hM1⟩, hE1⟩ := symV2_ckpt env tr_red_1 chk_red_1
    (cs0 := ⟨PC_FE2625_REDUCE, mkR rf0 32#32, m0⟩) sum12
    (0x6000f3a8#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf0.X1,
      ⟨rf0.X24, rf0.X25, rf0.X26, rf0.X27⟩, expM)
    ⟨hPc, mkAg _ _ _ _ _ _ rfl hSp hA0 hA1, hM0⟩ rfl
  obtain ⟨w0_1, w1_1, w2_1, hm1⟩ := mem_unpack_word3 (congrArg (fun t => t.2.2.2.2.2.2) hE1)
  have h1Ra : st1.mach.data.regs.get .ra = ra :=
    (hR1 .ra).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE1).trans hRa)
  have h1S := congrArg (fun t => t.2.2.2.2.2.1) hE1
  have h1S8 : st1.mach.data.regs.get .s8 = rf0.get .s8 :=
    (hR1 .s8).1.trans (congrArg RedS811.s8 h1S)
  have h1S9 : st1.mach.data.regs.get .s9 = rf0.get .s9 :=
    (hR1 .s9).1.trans (congrArg RedS811.s9 h1S)
  have h1S10 : st1.mach.data.regs.get .s10 = rf0.get .s10 :=
    (hR1 .s10).1.trans (congrArg RedS811.s10 h1S)
  have h1S11 : st1.mach.data.regs.get .s11 = rf0.get .s11 :=
    (hR1 .s11).1.trans (congrArg RedS811.s11 h1S)
  -- Chunk 2: 37 insns (0x6000f3a8 -> 0x6000f41c)
  let rf1 := st1.mach.data.regs
  obtain ⟨cs2, st2, hB2, _, ⟨hP2, hR2, hM2⟩, hE2⟩ := symV2_ckpt env tr_red_2 chk_red_2
    (cs0 := ⟨0x6000f3a8#32, mkR rf1 0#32,
      ⟨.word spBase 8 w0_1, .word pOut 10 w1_1, .word pIn 20 w2_1, .empty, .empty, .empty⟩⟩)
    sum12 (0x6000f41c#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf1.X1,
      ⟨rf1.X24, rf1.X25, rf1.X26, rf1.X27⟩, expM)
    ⟨hP1.trans (congrArg pc64 (congrArg Prod.fst hE1)),
     mkAg _ _ _ _ _ _ rfl ((hR1 .sp).1.trans (congrArg (fun t => t.2.1) hE1))
       (((hR1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE1)).trans (BitVec.add_zero pOut))
       (((hR1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE1)).trans (BitVec.add_zero pIn)),
     mem_matches_cast hm1 hM1⟩ rfl
  obtain ⟨w0_2, w1_2, w2_2, hm2⟩ := mem_unpack_word3 (congrArg (fun t => t.2.2.2.2.2.2) hE2)
  have h2Ra : st2.mach.data.regs.get .ra = ra :=
    (hR2 .ra).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE2).trans h1Ra)
  have h2S := congrArg (fun t => t.2.2.2.2.2.1) hE2
  have h2S8 : st2.mach.data.regs.get .s8 = rf0.get .s8 :=
    ((hR2 .s8).1.trans (congrArg RedS811.s8 h2S)).trans h1S8
  have h2S9 : st2.mach.data.regs.get .s9 = rf0.get .s9 :=
    ((hR2 .s9).1.trans (congrArg RedS811.s9 h2S)).trans h1S9
  have h2S10 : st2.mach.data.regs.get .s10 = rf0.get .s10 :=
    ((hR2 .s10).1.trans (congrArg RedS811.s10 h2S)).trans h1S10
  have h2S11 : st2.mach.data.regs.get .s11 = rf0.get .s11 :=
    ((hR2 .s11).1.trans (congrArg RedS811.s11 h2S)).trans h1S11
  -- Chunk 3a1: 12 insns (0x6000f41c -> 0x6000f446)
  let rf2 := st2.mach.data.regs
  let sum3a1 (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .ra).eval, (cs.regs.get .a2).eval, getRedS811 cs.regs, getRedMemOk cs.mem)
  obtain ⟨cs3a1, st3a1, hB3a1, _, ⟨hP3a1, hR3a1, hM3a1⟩, hE3a1⟩ := symV2_ckpt env tr_red_3a1
    chk_red_3a1 (cs0 := ⟨0x6000f41c#32, mkR rf2 0#32,
      ⟨.word spBase 8 w0_2, .word pOut 10 w1_2, .word pIn 20 w2_2, .empty, .empty, .empty⟩⟩)
    sum3a1 (0x6000f446#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf2.X1, rf2.X12 >>> 25,
      ⟨rf2.X24, rf2.X25, rf2.X26, rf2.X27⟩, expM)
    ⟨hP2.trans (congrArg pc64 (congrArg Prod.fst hE2)),
     mkAg _ _ _ _ _ _ rfl ((hR2 .sp).1.trans (congrArg (fun t => t.2.1) hE2))
       (((hR2 .a0).1.trans (congrArg (fun t => t.2.2.1) hE2)).trans (BitVec.add_zero pOut))
       (((hR2 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE2)).trans (BitVec.add_zero pIn)),
     mem_matches_cast hm2 hM2⟩ rfl
  obtain ⟨w0_3a1, w1_3a1, w2_3a1, hm3a1⟩ :=
    mem_unpack_word3 (congrArg (fun t => t.2.2.2.2.2.2.2) hE3a1)
  have h3a1Ra : st3a1.mach.data.regs.get .ra = ra :=
    (hR3a1 .ra).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE3a1).trans h2Ra)
  have h3a1A2Lt : (st3a1.mach.data.regs.get .a2).toNat < 128 := by
    rw [(hR3a1 .a2).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE3a1)]; exact bv32_shr25_lt _
  have h3a1S := congrArg (fun t => t.2.2.2.2.2.2.1) hE3a1
  have h3a1S8 : st3a1.mach.data.regs.get .s8 = rf0.get .s8 :=
    ((hR3a1 .s8).1.trans (congrArg RedS811.s8 h3a1S)).trans h2S8
  have h3a1S9 : st3a1.mach.data.regs.get .s9 = rf0.get .s9 :=
    ((hR3a1 .s9).1.trans (congrArg RedS811.s9 h3a1S)).trans h2S9
  have h3a1S10 : st3a1.mach.data.regs.get .s10 = rf0.get .s10 :=
    ((hR3a1 .s10).1.trans (congrArg RedS811.s10 h3a1S)).trans h2S10
  have h3a1S11 : st3a1.mach.data.regs.get .s11 = rf0.get .s11 :=
    ((hR3a1 .s11).1.trans (congrArg RedS811.s11 h3a1S)).trans h2S11
  -- Chunk 3a2: 32 insns (0x6000f446 -> 0x6000f4b4)
  let rf3a1 := st3a1.mach.data.regs
  let s4_3a := (rf3a1.X9 >>> 26) |||
    ((rf3a1.X12 + (if rf3a1.X9.ult rf3a1.X13 then 1#32 else 0#32)) <<< 6)
  let sum3a (cs : CryptoSymStateV2) : Red3aCkpt × RedS811 × RedMemOk :=
    (⟨cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .ra).eval, (cs.regs.get .a5).eval, (cs.regs.get .t5).eval,
      (cs.regs.get .a7).eval, (cs.regs.get .s0).eval, (cs.regs.get .t0).eval,
      (cs.regs.get .a3).eval, (cs.regs.get .s4).eval⟩,
     getRedS811 cs.regs, getRedMemOk cs.mem)
  obtain ⟨cs3a, st3a, hB3a2, _, ⟨hP3a, hR3a, hM3a⟩, hE3a⟩ := symV2_ckpt env tr_red_3a2 chk_red_3a2
    (cs0 := ⟨0x6000f446#32, mkR rf3a1 0#32,
      ⟨.word spBase 8 w0_3a1, .word pOut 10 w1_3a1, .word pIn 20 w2_3a1, .empty, .empty, .empty⟩⟩)
    sum3a
    (⟨0x6000f4b4#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf3a1.X1, 0x01ffffff#32, 19#32,
      rf3a1.X5 &&& 0x01ffffff#32, rf3a1.X6 &&& 0x01ffffff#32, rf3a1.X21 &&& 0x01ffffff#32,
      rf3a1.X19 &&& 0x01ffffff#32, s4_3a⟩,
     ⟨rf3a1.X24, rf3a1.X25, rf3a1.X26, rf3a1.X27⟩, expM)
    ⟨hP3a1.trans (congrArg pc64 (congrArg Prod.fst hE3a1)),
     mkAg _ _ _ _ _ _ rfl ((hR3a1 .sp).1.trans (congrArg (fun t => t.2.1) hE3a1))
       (((hR3a1 .a0).1.trans (congrArg (fun t => t.2.2.1) hE3a1)).trans (BitVec.add_zero pOut))
       (((hR3a1 .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE3a1)).trans (BitVec.add_zero pIn)),
     mem_matches_cast hm3a1 hM3a1⟩ rfl
  have hr3a := congrArg Prod.fst hE3a; have hs3a := congrArg (fun t => t.2.1) hE3a
  obtain ⟨w0_3a, w1_3a, w2_3a, hm3a⟩ := mem_unpack_word3 (congrArg (fun t => t.2.2) hE3a)
  have h3aRa : st3a.mach.data.regs.get .ra = ra :=
    (hR3a .ra).1.trans ((congrArg Red3aCkpt.ra hr3a).trans h3a1Ra)
  have h3aA5 : st3a.mach.data.regs.get .a5 = 0x01ffffff#32 :=
    (hR3a .a5).1.trans (congrArg Red3aCkpt.a5 hr3a)
  have h3aT5 : st3a.mach.data.regs.get .t5 = 19#32 :=
    (hR3a .t5).1.trans (congrArg Red3aCkpt.t5 hr3a)
  have h3aA7Lt : (st3a.mach.data.regs.get .a7).toNat < 2 ^ 25 := by
    rw [(hR3a .a7).1.trans (congrArg Red3aCkpt.a7 hr3a)]; exact bv32_and_m25_lt _
  have h3aS0Lt : (st3a.mach.data.regs.get .s0).toNat < 2 ^ 25 := by
    rw [(hR3a .s0).1.trans (congrArg Red3aCkpt.s0 hr3a)]; exact bv32_and_m25_lt _
  have h3aT0Lt : (st3a.mach.data.regs.get .t0).toNat < 2 ^ 25 := by
    rw [(hR3a .t0).1.trans (congrArg Red3aCkpt.t0 hr3a)]; exact bv32_and_m25_lt _
  have h3aA3Lt : (st3a.mach.data.regs.get .a3).toNat < 2 ^ 25 := by
    rw [(hR3a .a3).1.trans (congrArg Red3aCkpt.a3 hr3a)]; exact bv32_and_m25_lt _
  have h3aS4Lt : (st3a.mach.data.regs.get .s4).toNat < 2 ^ 14 := by
    rw [(hR3a .s4).1.trans (congrArg Red3aCkpt.s4 hr3a)]
    exact bv32_carry_s4_lt _ _ _ h3a1A2Lt
  have h3aS8 : st3a.mach.data.regs.get .s8 = rf0.get .s8 :=
    ((hR3a .s8).1.trans (congrArg RedS811.s8 hs3a)).trans h3a1S8
  have h3aS9 : st3a.mach.data.regs.get .s9 = rf0.get .s9 :=
    ((hR3a .s9).1.trans (congrArg RedS811.s9 hs3a)).trans h3a1S9
  have h3aS10 : st3a.mach.data.regs.get .s10 = rf0.get .s10 :=
    ((hR3a .s10).1.trans (congrArg RedS811.s10 hs3a)).trans h3a1S10
  have h3aS11 : st3a.mach.data.regs.get .s11 = rf0.get .s11 :=
    ((hR3a .s11).1.trans (congrArg RedS811.s11 hs3a)).trans h3a1S11
  -- Chunk 3b: 19 insns (0x6000f4b4 -> 0x6000f4f0)
  let rf3a := st3a.mach.data.regs
  let sum3b (cs : CryptoSymStateV2) : Red3bCkpt × RedS811 × RedMemOk :=
    (⟨cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .ra).eval, (cs.regs.get .a5).eval, (cs.regs.get .t5).eval,
      (cs.regs.get .a7).eval, (cs.regs.get .t0).eval, wordAtIdx 5 cs.mem.r1,
      wordAtIdx 7 cs.mem.r1⟩, getRedS811 cs.regs, getRedMemOk cs.mem)
  obtain ⟨cs3b, st3b, hB3b, _, ⟨hP3b, hR3b, hM3b⟩, hE3b⟩ := symV2_ckpt env tr_red_3b chk_red_3b
    (cs0 := ⟨0x6000f4b4#32, mkR rf3a 0#32,
      ⟨.word spBase 8 w0_3a, .word pOut 10 w1_3a, .word pIn 20 w2_3a, .empty, .empty, .empty⟩⟩)
    sum3b
    (⟨0x6000f4f0#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf3a.X1,
      (rf3a.X22 + rf3a.X18) &&& rf3a.X15, rf3a.X30, rf3a.X17, rf3a.X5,
      rf3a.X20 + rf3a.X8, rf3a.X13⟩,
     ⟨rf3a.X24, rf3a.X25, rf3a.X26, rf3a.X27⟩, expM)
    ⟨hP3a.trans (congrArg pc64 (congrArg Red3aCkpt.pc hr3a)),
     mkAg _ _ _ _ _ _ rfl ((hR3a .sp).1.trans (congrArg Red3aCkpt.sp hr3a))
       (((hR3a .a0).1.trans (congrArg Red3aCkpt.a0 hr3a)).trans (BitVec.add_zero pOut))
       (((hR3a .a1).1.trans (congrArg Red3aCkpt.a1 hr3a)).trans (BitVec.add_zero pIn)),
     mem_matches_cast hm3a hM3a⟩ rfl
  have hr3b := congrArg Prod.fst hE3b; have hs3b := congrArg (fun t => t.2.1) hE3b
  obtain ⟨w0_3b, w1_3b, w2_3b, hm3b⟩ := mem_unpack_word3 (congrArg (fun t => t.2.2) hE3b)
  have h3bRa : st3b.mach.data.regs.get .ra = ra :=
    (hR3b .ra).1.trans ((congrArg Red3bCkpt.ra hr3b).trans h3aRa)
  have h3bT5 : st3b.mach.data.regs.get .t5 = 19#32 :=
    (hR3b .t5).1.trans ((congrArg Red3bCkpt.t5 hr3b).trans h3aT5)
  have h3bA5Lt : (st3b.mach.data.regs.get .a5).toNat < 2 ^ 25 := by
    rw [(hR3b .a5).1.trans (congrArg Red3bCkpt.a5 hr3b), show rf3a.X15 = 0x01ffffff#32 from h3aA5]
    exact bv32_and_m25_lt _
  have h3bA7Lt : (st3b.mach.data.regs.get .a7).toNat < 2 ^ 25 := by
    rw [(hR3b .a7).1.trans (congrArg Red3bCkpt.a7 hr3b)]; exact h3aA7Lt
  have h3bT0Lt : (st3b.mach.data.regs.get .t0).toNat < 2 ^ 25 := by
    rw [(hR3b .t0).1.trans (congrArg Red3bCkpt.t0 hr3b)]; exact h3aT0Lt
  have h3bW5Lt : (w1_3b 5).toNat < 3 * 2 ^ 24 := by
    have h := congrArg Red3bCkpt.w5 hr3b; dsimp only [sum3b] at h; rw [hm3b] at h
    dsimp only [wordAtIdx] at h
    rw [h]; exact bv32_add_lt_3m24_r (Nat.lt_trans h3aS4Lt (by decide)) h3aS0Lt
  have h3bW7Lt : (w1_3b 7).toNat < 2 ^ 25 := by
    have h := congrArg Red3bCkpt.w7 hr3b; dsimp only [sum3b] at h; rw [hm3b] at h
    dsimp only [wordAtIdx] at h
    rw [h]; exact h3aA3Lt
  have h3bS8 : st3b.mach.data.regs.get .s8 = rf0.get .s8 :=
    ((hR3b .s8).1.trans (congrArg RedS811.s8 hs3b)).trans h3aS8
  have h3bS9 : st3b.mach.data.regs.get .s9 = rf0.get .s9 :=
    ((hR3b .s9).1.trans (congrArg RedS811.s9 hs3b)).trans h3aS9
  have h3bS10 : st3b.mach.data.regs.get .s10 = rf0.get .s10 :=
    ((hR3b .s10).1.trans (congrArg RedS811.s10 hs3b)).trans h3aS10
  have h3bS11 : st3b.mach.data.regs.get .s11 = rf0.get .s11 :=
    ((hR3b .s11).1.trans (congrArg RedS811.s11 hs3b)).trans h3aS11
  -- Chunk 4a: 3 insns (0x6000f4f0 -> 0x6000f4fa)
  let rf3b := st3b.mach.data.regs
  let m3b : CryptoMemV2 :=
    ⟨.word spBase 8 w0_3b, .word pOut 10 w1_3b, .word pIn 20 w2_3b, .empty, .empty, .empty⟩
  let sum4ab (cs : CryptoSymStateV2) :=
    (cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
     (cs.regs.get .ra).eval, (cs.regs.get .a3).eval, (cs.regs.get .a5).eval,
     (cs.regs.get .a7).eval, (cs.regs.get .t0).eval, (cs.regs.get .t5).eval,
     getRedS811 cs.regs, cs.mem)
  obtain ⟨_, st4a, hB4a, _, ⟨hP4a, hR4a, hM4a⟩, hE4a⟩ := symV2_ckpt env tr_red_4a chk_red_4a
    (cs0 := ⟨0x6000f4f0#32, mkR rf3b 0#32, m3b⟩) sum4ab
    (0x6000f4fa#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf3b.X1, rf3b.X7 >>> 25,
      rf3b.X15, rf3b.X17, rf3b.X5, rf3b.X30, ⟨rf3b.X24, rf3b.X25, rf3b.X26, rf3b.X27⟩, m3b)
    ⟨hP3b.trans (congrArg pc64 (congrArg Red3bCkpt.pc hr3b)),
     mkAg _ _ _ _ _ _ rfl ((hR3b .sp).1.trans (congrArg Red3bCkpt.sp hr3b))
       (((hR3b .a0).1.trans (congrArg Red3bCkpt.a0 hr3b)).trans (BitVec.add_zero pOut))
       (((hR3b .a1).1.trans (congrArg Red3bCkpt.a1 hr3b)).trans (BitVec.add_zero pIn)),
     mem_matches_cast hm3b hM3b⟩ rfl
  have h4aA3Lt : (st4a.mach.data.regs.get .a3).toNat < 128 := by
    rw [(hR4a .a3).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE4a)]; exact bv32_shr25_lt _
  have h4aT5 : st4a.mach.data.regs.get .t5 = 19#32 :=
    (hR4a .t5).1.trans ((congrArg (fun t => t.2.2.2.2.2.2.2.2.2.1) hE4a).trans h3bT5)
  -- Chunk 4b: 5 insns (0x6000f4fa -> 0x6000f50a)
  let rf4a := st4a.mach.data.regs
  obtain ⟨_, st4b, hB4b, _, ⟨hP4b, hR4b, hM4b⟩, hE4b⟩ := symV2_ckpt env tr_red_4b chk_red_4b
    (cs0 := ⟨0x6000f4fa#32, mkR rf4a 0#32, m3b⟩) sum4ab
    (0x6000f50a#32, spBase + 0#32, pOut + 0#32, pIn + 0#32, rf4a.X1,
      rf4a.X13 * rf4a.X30 + rvMulhu rf4a.X12 rf4a.X30,
      rf4a.X15, rf4a.X17, rf4a.X5, rf4a.X30, ⟨rf4a.X24, rf4a.X25, rf4a.X26, rf4a.X27⟩, m3b)
    ⟨hP4a.trans (congrArg pc64 (congrArg Prod.fst hE4a)),
     mkAg _ _ _ _ _ _ rfl ((hR4a .sp).1.trans (congrArg (fun t => t.2.1) hE4a))
       (((hR4a .a0).1.trans (congrArg (fun t => t.2.2.1) hE4a)).trans (BitVec.add_zero pOut))
       (((hR4a .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE4a)).trans (BitVec.add_zero pIn)),
     mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2) hE4a) hM4a⟩ rfl
  have h4bRa : st4b.mach.data.regs.get .ra = ra :=
    (hR4b .ra).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE4b).trans
      ((hR4a .ra).1.trans ((congrArg (fun t => t.2.2.2.2.1) hE4a).trans h3bRa)))
  have h4bA3Lt : (st4b.mach.data.regs.get .a3).toNat < 2451 := by
    rw [(hR4b .a3).1.trans (congrArg (fun t => t.2.2.2.2.2.1) hE4b),
        show rf4a.X30 = 19#32 from h4aT5]
    exact bv32_mul19_carry_lt _ _ h4aA3Lt
  have h4bA5Lt : (st4b.mach.data.regs.get .a5).toNat < 2 ^ 25 := by
    rw [(hR4b .a5).1.trans (congrArg (fun t => t.2.2.2.2.2.2.1) hE4b),
        show rf4a.X15 = rf3b.X15 from (hR4a .a5).1.trans (congrArg (fun t => t.2.2.2.2.2.2.1) hE4a)]
    exact h3bA5Lt
  have h4bA7Lt : (st4b.mach.data.regs.get .a7).toNat < 2 ^ 25 := by
    rw [(hR4b .a7).1.trans (congrArg (fun t => t.2.2.2.2.2.2.2.1) hE4b),
        show rf4a.X17 = rf3b.X17 from (hR4a .a7).1.trans (congrArg
          (fun t => t.2.2.2.2.2.2.2.1) hE4a)]
    exact h3bA7Lt
  have h4bT0Lt : (st4b.mach.data.regs.get .t0).toNat < 2 ^ 25 := by
    rw [(hR4b .t0).1.trans (congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hE4b),
        show rf4a.X5 = rf3b.X5 from (hR4a .t0).1.trans (congrArg
          (fun t => t.2.2.2.2.2.2.2.2.1) hE4a)]
    exact h3bT0Lt
  have h4aS := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.1) hE4a
  have h4bS := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.1) hE4b
  have h4bS8 : st4b.mach.data.regs.get .s8 = rf0.get .s8 :=
    ((hR4b .s8).1.trans (congrArg RedS811.s8 h4bS)).trans
      (((hR4a .s8).1.trans (congrArg RedS811.s8 h4aS)).trans h3bS8)
  have h4bS9 : st4b.mach.data.regs.get .s9 = rf0.get .s9 :=
    ((hR4b .s9).1.trans (congrArg RedS811.s9 h4bS)).trans
      (((hR4a .s9).1.trans (congrArg RedS811.s9 h4aS)).trans h3bS9)
  have h4bS10 : st4b.mach.data.regs.get .s10 = rf0.get .s10 :=
    ((hR4b .s10).1.trans (congrArg RedS811.s10 h4bS)).trans
      (((hR4a .s10).1.trans (congrArg RedS811.s10 h4aS)).trans h3bS10)
  have h4bS11 : st4b.mach.data.regs.get .s11 = rf0.get .s11 :=
    ((hR4b .s11).1.trans (congrArg RedS811.s11 h4bS)).trans
      (((hR4a .s11).1.trans (congrArg RedS811.s11 h4aS)).trans h3bS11)
  -- Chunk 4c: 27 insns (0x6000f50a -> 0x6000f554) + ret -> 178 steps total!
  let rf4b := st4b.mach.data.regs
  let w1_exp := rf4b.X17 +
    ((((if rf4b.X29.ult rf4b.X12 then 1#32 else 0#32) + rf4b.X13) <<< 6) ||| (rf4b.X29 >>> 26))
  let sum4 (cs : CryptoSymStateV2) : Red4Ckpt × RedS811 × RedMemOk :=
    (⟨cs.pc, (cs.regs.get .ra).eval, wordAtIdx 1 cs.mem.r1, wordAtIdx 3 cs.mem.r1,
      wordAtIdx 5 cs.mem.r1, wordAtIdx 7 cs.mem.r1, wordAtIdx 9 cs.mem.r1⟩,
     getRedS811 cs.regs, getRedMemOk cs.mem)
  obtain ⟨cs4, st4, hB4c, _, ⟨hP4, hR4, hM4⟩, hE4⟩ := symV2_ckpt env tr_red_4c chk_red_4c
    (cs0 := ⟨0x6000f50a#32, mkR rf4b 0#32, m3b⟩)
    sum4 (⟨0x6000f554#32, rf4b.X1, w1_exp, rf4b.X5, w1_3b 5, w1_3b 7, rf4b.X15⟩,
          ⟨rf4b.X24, rf4b.X25, rf4b.X26, rf4b.X27⟩, expM)
    ⟨hP4b.trans (congrArg pc64 (congrArg Prod.fst hE4b)),
     mkAg _ _ _ _ _ _ rfl ((hR4b .sp).1.trans (congrArg (fun t => t.2.1) hE4b))
       (((hR4b .a0).1.trans (congrArg (fun t => t.2.2.1) hE4b)).trans (BitVec.add_zero pOut))
       (((hR4b .a1).1.trans (congrArg (fun t => t.2.2.2.1) hE4b)).trans (BitVec.add_zero pIn)),
     mem_matches_cast (congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2) hE4b) hM4b⟩ rfl
  have hr4 := congrArg Prod.fst hE4; have hs4 := congrArg (fun t => t.2.1) hE4
  obtain ⟨w0_4, w1_4, w2_4, hm4⟩ := mem_unpack_word3 (congrArg (fun t => t.2.2) hE4)
  obtain ⟨st5, hRet, _, _, hR5, hD5⟩ := boot0Step_ret env
    (hP4.trans (congrArg pc64 (congrArg Red4Ckpt.pc hr4)))
    ((hR4 .ra).1.trans ((congrArg Red4Ckpt.ra hr4).trans h4bRa)) hRaAl boot0_red_ret_f554
  have hSteps' : Boot0Steps env 178 st st5 :=
    (((((((hB1.trans hB2).trans hB3a1).trans hB3a2).trans hB3b).trans hB4a).trans
      hB4b).trans hB4c).trans (boot0Steps_one hRet)
  have hEqSt : st5 = stEnd := boot0Steps_det_v2 hSteps' hSteps
  subst hEqSt
  have hSep4 : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word pOut 10 w1_4).asSep ⋆
      ((CryptoRegionV2.word spBase 8 w0_4).asSep ⋆ (CryptoRegionV2.word pIn 20 w2_4).asSep ⋆
        frame) := by
    rw [hD5]
    have hm := (cryptoMemV2_mk3_unmatch (mem_matches_cast hm4 hM4)).2.2.2
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hm
    rw [Std.ExtHashMap.sep_comm_l] at hm
    rw [← Std.ExtHashMap.sep_assoc (CryptoRegionV2.word spBase 8 w0_4).asSep] at hm; exact hm
  have hSepE : st5.mach.data.dmem =⋆
      (CryptoRegionV2.word pOut 10 outW).asSep ⋆
      ((CryptoRegionV2.word spBase 8 stackW').asSep ⋆ (CryptoRegionV2.word pIn 20 inW').asSep ⋆
        frame) := by
    have hm := (cryptoMemV2_mk3_unmatch hMEnd).2.2.2
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hm
    rw [Std.ExtHashMap.sep_comm_l] at hm
    rw [← Std.ExtHashMap.sep_assoc (CryptoRegionV2.word spBase 8 stackW').asSep] at hm; exact hm
  have hLoad : ∀ idx < 10, outW idx = w1_4 idx := fun idx hi =>
    wordRegionV2_load_eq hi (by decide) hSepE hSep4
  have hO1 : (outW 1).toNat < 3 * 2 ^ 24 := by
    have h := congrArg Red4Ckpt.w1 hr4; dsimp only [sum4] at h; rw [hm4] at h
    dsimp only [wordAtIdx] at h
    rw [hLoad 1 (by decide), h]; dsimp only [w1_exp]
    exact bv32_add_lt_3m24 h4bA7Lt
      (Nat.lt_trans (bv32_carry_a7_lt _ _ _ h4bA3Lt) (by decide))
  have hO3 : (outW 3).toNat < 2 ^ 25 := by
    have h := congrArg Red4Ckpt.w3 hr4; dsimp only [sum4] at h; rw [hm4] at h
    dsimp only [wordAtIdx] at h
    rw [hLoad 3 (by decide), h]; exact h4bT0Lt
  have hO5 : (outW 5).toNat < 3 * 2 ^ 24 := by
    have h := congrArg Red4Ckpt.w5 hr4; dsimp only [sum4] at h; rw [hm4] at h
    dsimp only [wordAtIdx] at h
    rw [hLoad 5 (by decide), h]; exact h3bW5Lt
  have hO7 : (outW 7).toNat < 2 ^ 25 := by
    have h := congrArg Red4Ckpt.w7 hr4; dsimp only [sum4] at h; rw [hm4] at h
    dsimp only [wordAtIdx] at h
    rw [hLoad 7 (by decide), h]; exact h3bW7Lt
  have hO9 : (outW 9).toNat < 2 ^ 25 := by
    have h := congrArg Red4Ckpt.w9 hr4; dsimp only [sum4] at h; rw [hm4] at h
    dsimp only [wordAtIdx] at h
    rw [hLoad 9 (by decide), h]; exact h4bA5Lt
  refine ⟨fe2625TightBound_of_odds outW hBnd26 hO1 (Nat.lt_trans hO3 (by decide)) hO5
      (Nat.lt_trans hO7 (by decide)) (Nat.lt_trans hO9 (by decide)), hO9, ?_, ?_, ?_, ?_⟩
  · rw [hR5]; exact ((hR4 .s8).1.trans (congrArg RedS811.s8 hs4)).trans h4bS8
  · rw [hR5]; exact ((hR4 .s9).1.trans (congrArg RedS811.s9 hs4)).trans h4bS9
  · rw [hR5]; exact ((hR4 .s10).1.trans (congrArg RedS811.s10 hs4)).trans h4bS10
  · rw [hR5]; exact ((hR4 .s11).1.trans (congrArg RedS811.s11 hs4)).trans h4bS11

/-! ## 2. `FieldElement2625::to_bytes` (`0x6000_f124`, 358 `Boot0Steps` → Canonical 32B LE) -/

/-! ### Pure Canonicalization & 32-Byte Packing Algebra (`<= std3`, Zero 255-bit `omega`) -/

private theorem nat_div_pow_add (a b k m : Nat) :
    (a + b * 2 ^ k) / 2 ^ (k + m) = (b + a / 2 ^ k) / 2 ^ m := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
      Nat.add_comm]

private theorem nat_mod_mul_split (m n k : Nat) :
    m % (n * k) = m % n + n * (m / n % k) := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hk : k = 0
    · subst hk; simp only [Nat.mul_zero, Nat.mod_zero]
      rw [Nat.add_comm]; exact (Nat.div_add_mod m n).symm
    · have h2 := Nat.div_add_mod (m % (n * k)) n
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h2
      rw [← h2, Nat.add_comm]

private theorem nat_carry_mod_pow (a b k m : Nat) :
    a % 2 ^ k + ((b + a / 2 ^ k) % 2 ^ m) * 2 ^ k = (a + b * 2 ^ k) % 2 ^ (k + m) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.pow_add, nat_mod_mul_split, Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ hpos, Nat.add_comm (a / 2 ^ k) b, Nat.mul_comm (2 ^ k)]

private theorem fe2625Val_lt_two_p25519 (h : Fin 10 → BitVec 32)
    (hb : ∀ i : Fin 10, (h i).toNat < 2 ^ 26) (hb9 : (h ⟨9, by decide⟩).toNat < 2 ^ 25) :
    fe2625Val h < 2 * p25519 := by
  have hMul : ∀ (x s : Nat), x < 2 ^ 26 → x * 2 ^ s < 2 ^ (26 + s) := fun x s hx => by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)
  have hLe : ∀ (a b : Nat), a ≤ b → 2 ^ a ≤ 2 ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by decide) hab
  have t0 : (h ⟨0, by decide⟩).toNat < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hb ⟨0, by decide⟩) (hLe 26 230 (by decide))
  have t1 : (h ⟨1, by decide⟩).toNat * 2 ^ 26 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 26 (hb ⟨1, by decide⟩)) (hLe 52 230 (by decide))
  have t2 : (h ⟨2, by decide⟩).toNat * 2 ^ 51 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 51 (hb ⟨2, by decide⟩)) (hLe 77 230 (by decide))
  have t3 : (h ⟨3, by decide⟩).toNat * 2 ^ 77 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 77 (hb ⟨3, by decide⟩)) (hLe 103 230 (by decide))
  have t4 : (h ⟨4, by decide⟩).toNat * 2 ^ 102 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 102 (hb ⟨4, by decide⟩)) (hLe 128 230 (by decide))
  have t5 : (h ⟨5, by decide⟩).toNat * 2 ^ 128 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 128 (hb ⟨5, by decide⟩)) (hLe 154 230 (by decide))
  have t6 : (h ⟨6, by decide⟩).toNat * 2 ^ 153 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 153 (hb ⟨6, by decide⟩)) (hLe 179 230 (by decide))
  have t7 : (h ⟨7, by decide⟩).toNat * 2 ^ 179 < 2 ^ 230 :=
    Nat.lt_of_lt_of_le (hMul _ 179 (hb ⟨7, by decide⟩)) (hLe 205 230 (by decide))
  have t8 : (h ⟨8, by decide⟩).toNat * 2 ^ 204 < 2 ^ 230 := hMul _ 204 (hb ⟨8, by decide⟩)
  have t9 : (h ⟨9, by decide⟩).toNat * 2 ^ 230 < 2 ^ 255 := by
    rw [show (255 : Nat) = 25 + 230 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hb9 (Nat.two_pow_pos 230)
  have hSumLt : fe2625Val h < 9 * 2 ^ 230 + 2 ^ 255 := by
    unfold fe2625Val
    have h8 : (h ⟨0, by decide⟩).toNat + (h ⟨1, by decide⟩).toNat * 2 ^ 26 +
        (h ⟨2, by decide⟩).toNat * 2 ^ 51 + (h ⟨3, by decide⟩).toNat * 2 ^ 77 +
        (h ⟨4, by decide⟩).toNat * 2 ^ 102 + (h ⟨5, by decide⟩).toNat * 2 ^ 128 +
        (h ⟨6, by decide⟩).toNat * 2 ^ 153 + (h ⟨7, by decide⟩).toNat * 2 ^ 179 +
        (h ⟨8, by decide⟩).toNat * 2 ^ 204 < 9 * 2 ^ 230 := by
      have h9eq : 9 * 2 ^ 230 = 2 ^ 230 + 2 ^ 230 + 2 ^ 230 + 2 ^ 230 + 2 ^ 230 + 2 ^ 230 +
          2 ^ 230 + 2 ^ 230 + 2 ^ 230 := by
        simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
      rw [h9eq]
      exact Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
        (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add t0 t1) t2) t3) t4) t5) t6) t7) t8
    exact Nat.add_lt_add h8 t9
  have hBound : 9 * 2 ^ 230 + 2 ^ 255 ≤ 2 * p25519 := by
    have hp : p25519 + 19 = 2 ^ 255 := beq_iff_eq.mp (by decide)
    have h2p : 2 * p25519 + 38 = 2 ^ 255 + 2 ^ 255 := by
      rw [Nat.two_mul, show p25519 + p25519 + 38 = (p25519 + 19) + (p25519 + 19) by omega, hp]
    have h9 : 9 * 2 ^ 230 + 38 ≤ 2 ^ 255 := by
      have h10 : 10 * 2 ^ 230 ≤ 2 ^ 255 := by
        have h1 : 10 ≤ 2 ^ 25 := by decide
        rw [show (255 : Nat) = 25 + 230 from rfl, Nat.pow_add]
        exact Nat.mul_le_mul_right _ h1
      have h38 : 38 ≤ 2 ^ 230 := Nat.le_trans (by decide : 38 ≤ 2 ^ 6) (hLe 6 230 (by decide))
      have hsplit : 10 * 2 ^ 230 = 9 * 2 ^ 230 + 2 ^ 230 := by rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_left h38 _) (hsplit ▸ h10)
    have hTot : 9 * 2 ^ 230 + 2 ^ 255 + 38 ≤ 2 * p25519 + 38 := by
      rw [h2p, show 9 * 2 ^ 230 + 2 ^ 255 + 38 = (9 * 2 ^ 230 + 38) + 2 ^ 255 by
        rw [Nat.add_right_comm]]
      exact Nat.add_le_add_right h9 _
    exact Nat.le_of_add_le_add_right hTot
  exact Nat.lt_of_lt_of_le hSumLt hBound

private theorem canon_mod_p25519 (v : Nat) (hv : v < 2 * p25519) :
    (v + 19 * ((v + 19) / 2 ^ 255)) % 2 ^ 255 = v % p25519 ∧
    (v + 19 * ((v + 19) / 2 ^ 255)) % 2 ^ 255 < p25519 := by
  have hpEq : p25519 + 19 = 2 ^ 255 := beq_iff_eq.mp (by decide)
  have hpLt : p25519 < 2 ^ 255 := by rw [← hpEq]; exact Nat.lt_add_of_pos_right (by decide)
  by_cases hlt : v < p25519
  · have h19 : v + 19 < 2 ^ 255 := by rw [← hpEq]; exact Nat.add_lt_add_right hlt 19
    rw [Nat.div_eq_of_lt h19, Nat.mul_zero, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt hpLt), Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, hlt⟩
  · have hge : p25519 ≤ v := Nat.le_of_not_lt hlt
    let r := v - p25519
    have hvEq : v = r + p25519 := (Nat.sub_add_cancel hge).symm
    have hrLt : r < p25519 := by
      have h2 : 2 * p25519 = p25519 + p25519 := Nat.two_mul p25519
      rw [h2] at hv; exact Nat.sub_lt_left_of_lt_add hge hv
    have hrLt255 : r < 2 ^ 255 := Nat.lt_trans hrLt hpLt
    have h19 : v + 19 = r + 1 * 2 ^ 255 := by
      rw [hvEq, Nat.add_assoc, hpEq, Nat.one_mul]
    rw [h19, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hrLt255,
        Nat.zero_add, Nat.mul_one, h19, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt255,
        hvEq, show r + p25519 = r + 1 * p25519 by rw [Nat.one_mul],
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt]
    exact ⟨rfl, hrLt⟩

private theorem bv32_shr_byte (x : BitVec 32) (s : Nat) :
    ((x >>> s).setWidth 8).toNat = (x.toNat / 2 ^ s) % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_shl_shr_byte (x : BitVec 32) (k r : Nat) (hk : k ≤ 32) (hkr : k ≤ r)
    (hr : r ≤ 32) (h8 : 32 - r ≤ 8) :
    (((x <<< k) >>> r).setWidth 8).toNat = (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have hrk : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hkr]
  rw [h32, Nat.mul_mod_mul_right, hrk, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  have hlt : (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) < 256 := by
    have h1 : x.toNat % 2 ^ (32 - k) < 2 ^ (32 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ (32 - k) = 2 ^ (32 - r) * 2 ^ (r - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h3 : (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) < 2 ^ (32 - r) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_eq h1 h2)
    exact Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) h8)
  exact Nat.mod_eq_of_lt hlt

private theorem bv32_join_byte (x y : BitVec 32) (k r m : Nat) (hk : k ≤ 32) (hkr : k ≤ r)
    (hr : r ≤ 32) (hm : m = 32 - r) (hm8 : m ≤ 8) :
    ((((x <<< k) >>> r) ||| (y <<< m)).setWidth 8).toNat =
      (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) + (y.toNat % 2 ^ (8 - m)) * 2 ^ m := by
  have ha : ((x <<< k) >>> r).toNat = (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have h32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    have hrk : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hkr]
    rw [h32, Nat.mul_mod_mul_right, hrk, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  have haLt : ((x <<< k) >>> r).toNat < 2 ^ m := by
    rw [ha]; have h1 := Nat.mod_lt x.toNat (Nat.two_pow_pos (32 - k))
    have h2 : 2 ^ (32 - k) = 2 ^ m * 2 ^ (r - k) := by rw [← Nat.pow_add]; congr 1; omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_eq h1 h2)
  have hb : (y <<< m).toNat = (y.toNat % 2 ^ (32 - m)) * 2 ^ m := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h32 : 2 ^ 32 = 2 ^ (32 - m) * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
    rw [h32, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, Nat.or_comm, hb, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt haLt, Nat.shiftLeft_eq, ha]
  have h8 : 2 ^ 8 = 2 ^ m * 2 ^ (8 - m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hm8]
  have h32m : 2 ^ (8 - m) ∣ 2 ^ (32 - m) := Nat.pow_dvd_pow 2 (by omega)
  have haLt' : (x.toNat % 2 ^ (32 - k)) / 2 ^ (r - k) < 2 ^ m := ha ▸ haLt
  rw [Nat.add_comm, h8, nat_mod_mul_split,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haLt',
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt haLt', Nat.zero_add,
      Nat.mod_mod_of_dvd _ h32m, Nat.mul_comm (2 ^ m)]

private def le16 (f : Nat → Nat) : Nat :=
  f 0 + 256 * (f 1 + 256 * (f 2 + 256 * (f 3 + 256 * (f 4 + 256 * (f 5 + 256 * (f 6 +
  256 * (f 7 + 256 * (f 8 + 256 * (f 9 + 256 * (f 10 + 256 * (f 11 + 256 * (f 12 +
  256 * (f 13 + 256 * (f 14 + 256 * f 15))))))))))))))

private theorem leBytesToNat_append_v2 (l1 l2 : List UInt8) :
    leBytesToNat (l1 ++ l2) = leBytesToNat l1 + 256 ^ l1.length * leBytesToNat l2 := by
  induction l1 with
  | nil => simp [leBytesToNat]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, leBytesToNat, ih, Nat.mul_add, Nat.pow_succ,
               Nat.mul_comm (256 ^ bs.length) 256, Nat.mul_assoc, Nat.add_assoc]

private theorem leBytesToNat_32_split (b : Nat → UInt8) :
    leBytesToNat ((List.range 32).map b) =
      le16 (fun i => (b i).toNat) + 2 ^ 128 * le16 (fun i => (b (16 + i)).toNat) := by
  have h16 : ∀ f : Nat → UInt8,
      leBytesToNat ((List.range 16).map f) = le16 (fun i => (f i).toNat) := by
    intro f
    have hL : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
    rw [hL]; dsimp only [List.map, leBytesToNat, le16]; simp only [Nat.mul_zero, Nat.add_zero]
  have hR : List.range 32 = List.range 16 ++ (List.range 16).map (16 + ·) := by
    change List.range (16 + 16) = _; exact List.range_add
  have hP : 256 ^ 16 = 2 ^ 128 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [hR, List.map_append, List.map_map, leBytesToNat_append_v2, h16]
  have hC : (b ∘ fun x => 16 + x) = fun i => b (16 + i) := rfl
  rw [hC, h16, List.length_map, List.length_range, hP]

private theorem pack5_lo (d0 d1 d2 d3 d4 : Nat) (h4 : d4 < 2 ^ 26) :
    let b : Nat → Nat := fun
      | 0 => d0 % 256 | 1 => d0 / 256 % 256 | 2 => d0 / 2 ^ 16 % 256
      | 3 => d0 / 2 ^ 24 + d1 % 2 ^ 6 * 4 | 4 => d1 / 2 ^ 6 % 256 | 5 => d1 / 2 ^ 14 % 256
      | 6 => d1 / 2 ^ 22 + d2 % 2 ^ 5 * 8 | 7 => d2 / 2 ^ 5 % 256 | 8 => d2 / 2 ^ 13 % 256
      | 9 => d2 / 2 ^ 21 + d3 % 2 ^ 3 * 32 | 10 => d3 / 2 ^ 3 % 256 | 11 => d3 / 2 ^ 11 % 256
      | 12 => d3 / 2 ^ 19 + d4 % 2 ^ 2 * 64 | 13 => d4 / 2 ^ 2 % 256 | 14 => d4 / 2 ^ 10 % 256
      | _ => d4 / 2 ^ 18 % 256
    le16 b = d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 + d4 * 2 ^ 102 := by
  intro b
  change d0 % 256 + 256 * (d0 / 256 % 256 + 256 * (d0 / 2 ^ 16 % 256 + 256 * (d0 / 2 ^ 24 +
    d1 % 2 ^ 6 * 4 +
    256 * (d1 / 2 ^ 6 % 256 + 256 * (d1 / 2 ^ 14 % 256 + 256 * (d1 / 2 ^ 22 + d2 % 2 ^ 5 * 8 +
    256 * (d2 / 2 ^ 5 % 256 + 256 * (d2 / 2 ^ 13 % 256 + 256 * (d2 / 2 ^ 21 + d3 % 2 ^ 3 * 32 +
    256 * (d3 / 2 ^ 3 % 256 + 256 * (d3 / 2 ^ 11 % 256 + 256 * (d3 / 2 ^ 19 + d4 % 2 ^ 2 * 64 +
    256 * (d4 / 2 ^ 2 % 256 + 256 * (d4 / 2 ^ 10 % 256 + 256 * (d4 / 2 ^ 18 % 256))))))))))))))) = _
  have s4 : d4 % 4 + 4 * (d4 / 2 ^ 2 % 256 + 256 * (d4 / 2 ^ 10 % 256 +
    256 * (d4 / 2 ^ 18 % 256))) = d4 := by omega
  have g0 : ∀ r, d0 % 256 + 256 * (d0 / 256 % 256 + 256 * (d0 / 2 ^ 16 % 256 +
    256 * (d0 / 2 ^ 24 + d1 % 2 ^ 6 * 4 + 256 * r))) =
      d0 + 2 ^ 26 * (d1 % 64 + 64 * r) := fun r => by omega
  have g1 : ∀ r, d1 % 64 + 64 * (d1 / 2 ^ 6 % 256 + 256 * (d1 / 2 ^ 14 % 256 +
    256 * (d1 / 2 ^ 22 + d2 % 2 ^ 5 * 8 + 256 * r))) =
      d1 + 2 ^ 25 * (d2 % 32 + 32 * r) := fun r => by omega
  have g2 : ∀ r, d2 % 32 + 32 * (d2 / 2 ^ 5 % 256 + 256 * (d2 / 2 ^ 13 % 256 +
    256 * (d2 / 2 ^ 21 + d3 % 2 ^ 3 * 32 + 256 * r))) =
      d2 + 2 ^ 26 * (d3 % 8 + 8 * r) := fun r => by omega
  have g3 : ∀ r, d3 % 8 + 8 * (d3 / 2 ^ 3 % 256 + 256 * (d3 / 2 ^ 11 % 256 + 256 * (d3 / 2 ^ 19 +
    d4 % 2 ^ 2 * 64 + 256 * r))) =
      d3 + 2 ^ 25 * (d4 % 4 + 4 * r) := fun r => by omega
  rw [g0, g1, g2, g3, s4]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  rw [Nat.mul_comm (2 ^ 26) d1, show 2 ^ 26 * 2 ^ 25 = 2 ^ 51 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 51) d2, show 2 ^ 51 * 2 ^ 26 = 2 ^ 77 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 77) d3, show 2 ^ 77 * 2 ^ 25 = 2 ^ 102 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 102) d4]

private theorem pack5_hi (d5 d6 d7 d8 d9 : Nat) (h9 : d9 < 2 ^ 25) :
    let b : Nat → Nat := fun
      | 0 => d5 % 256 | 1 => d5 / 256 % 256 | 2 => d5 / 2 ^ 16 % 256
      | 3 => d5 / 2 ^ 24 + d6 % 2 ^ 7 * 2 | 4 => d6 / 2 ^ 7 % 256 | 5 => d6 / 2 ^ 15 % 256
      | 6 => d6 / 2 ^ 23 + d7 % 2 ^ 5 * 8 | 7 => d7 / 2 ^ 5 % 256 | 8 => d7 / 2 ^ 13 % 256
      | 9 => d7 / 2 ^ 21 + d8 % 2 ^ 4 * 16 | 10 => d8 / 2 ^ 4 % 256 | 11 => d8 / 2 ^ 12 % 256
      | 12 => d8 / 2 ^ 20 + d9 % 2 ^ 2 * 64 | 13 => d9 / 2 ^ 2 % 256 | 14 => d9 / 2 ^ 10 % 256
      | _ => d9 / 2 ^ 18
    le16 b = d5 + d6 * 2 ^ 25 + d7 * 2 ^ 51 + d8 * 2 ^ 76 + d9 * 2 ^ 102 := by
  intro b
  change d5 % 256 + 256 * (d5 / 256 % 256 + 256 * (d5 / 2 ^ 16 % 256 + 256 * (d5 / 2 ^ 24 +
    d6 % 2 ^ 7 * 2 +
    256 * (d6 / 2 ^ 7 % 256 + 256 * (d6 / 2 ^ 15 % 256 + 256 * (d6 / 2 ^ 23 + d7 % 2 ^ 5 * 8 +
    256 * (d7 / 2 ^ 5 % 256 + 256 * (d7 / 2 ^ 13 % 256 + 256 * (d7 / 2 ^ 21 + d8 % 2 ^ 4 * 16 +
    256 * (d8 / 2 ^ 4 % 256 + 256 * (d8 / 2 ^ 12 % 256 + 256 * (d8 / 2 ^ 20 + d9 % 2 ^ 2 * 64 +
    256 * (d9 / 2 ^ 2 % 256 + 256 * (d9 / 2 ^ 10 % 256 + 256 * (d9 / 2 ^ 18))))))))))))))) = _
  have s9 : d9 % 4 + 4 * (d9 / 2 ^ 2 % 256 + 256 * (d9 / 2 ^ 10 % 256 +
    256 * (d9 / 2 ^ 18))) = d9 := by omega
  have g5 : ∀ r, d5 % 256 + 256 * (d5 / 256 % 256 + 256 * (d5 / 2 ^ 16 % 256 +
    256 * (d5 / 2 ^ 24 + d6 % 2 ^ 7 * 2 + 256 * r))) =
      d5 + 2 ^ 25 * (d6 % 128 + 128 * r) := fun r => by omega
  have g6 : ∀ r, d6 % 128 + 128 * (d6 / 2 ^ 7 % 256 + 256 * (d6 / 2 ^ 15 % 256 +
    256 * (d6 / 2 ^ 23 + d7 % 2 ^ 5 * 8 + 256 * r))) =
      d6 + 2 ^ 26 * (d7 % 32 + 32 * r) := fun r => by omega
  have g7 : ∀ r, d7 % 32 + 32 * (d7 / 2 ^ 5 % 256 + 256 * (d7 / 2 ^ 13 % 256 +
    256 * (d7 / 2 ^ 21 + d8 % 2 ^ 4 * 16 + 256 * r))) =
      d7 + 2 ^ 25 * (d8 % 16 + 16 * r) := fun r => by omega
  have g8 : ∀ r, d8 % 16 + 16 * (d8 / 2 ^ 4 % 256 + 256 * (d8 / 2 ^ 12 % 256 +
    256 * (d8 / 2 ^ 20 + d9 % 2 ^ 2 * 64 + 256 * r))) =
      d8 + 2 ^ 26 * (d9 % 4 + 4 * r) := fun r => by omega
  rw [g5, g6, g7, g8, s9]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  rw [Nat.mul_comm (2 ^ 25) d6, show 2 ^ 25 * 2 ^ 26 = 2 ^ 51 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 51) d7, show 2 ^ 51 * 2 ^ 25 = 2 ^ 76 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 76) d8, show 2 ^ 76 * 2 ^ 26 = 2 ^ 102 by rw [← Nat.pow_add],
      Nat.mul_comm (2 ^ 102) d9]

private noncomputable def tr_fe_to_bytes_pre1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f124#32, 2, .ADDI .sp .sp (.int64 (-128))),
  (0x6000f126#32, 2, .SW .ra ⟨.sp, (.int64 124)⟩), (0x6000f128#32, 2, .SW .s0 ⟨.sp, (.int64 120)⟩),
  (0x6000f12a#32, 2, .ADD .s0 .x0 .a0), (0x6000f12c#32, 2, .LW .a0 ⟨.a1, (.int64 0)⟩),
  (0x6000f12e#32, 2, .LW .a2 ⟨.a1, (.int64 4)⟩), (0x6000f130#32, 2, .LW .a3 ⟨.a1, (.int64 8)⟩),
  (0x6000f132#32, 2, .LW .a4 ⟨.a1, (.int64 12)⟩), (0x6000f134#32, 2, .LW .a5 ⟨.a1, (.int64 16)⟩),
  (0x6000f136#32, 4, .LW .a6 ⟨.a1, (.int64 20)⟩), (0x6000f13a#32, 4, .LW .a7 ⟨.a1, (.int64 24)⟩),
  (0x6000f13e#32, 4, .LW .t0 ⟨.a1, (.int64 28)⟩), (0x6000f142#32, 4, .LW .t1 ⟨.a1, (.int64 32)⟩),
  (0x6000f146#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩)
]
private noncomputable def tr_fe_to_bytes_pre2a : List (BitVec 32 × Nat × Operation) := [
  (0x6000f148#32, 2, .SW .a0 ⟨.sp, (.int64 40)⟩), (0x6000f14a#32, 2, .SW .x0 ⟨.sp, (.int64 44)⟩),
  (0x6000f14c#32, 2, .SW .a2 ⟨.sp, (.int64 48)⟩), (0x6000f14e#32, 2, .SW .x0 ⟨.sp, (.int64 52)⟩),
  (0x6000f150#32, 2, .SW .a3 ⟨.sp, (.int64 56)⟩), (0x6000f152#32, 2, .SW .x0 ⟨.sp, (.int64 60)⟩),
  (0x6000f154#32, 2, .SW .a4 ⟨.sp, (.int64 64)⟩), (0x6000f156#32, 2, .SW .x0 ⟨.sp, (.int64 68)⟩),
  (0x6000f158#32, 2, .SW .a5 ⟨.sp, (.int64 72)⟩), (0x6000f15a#32, 2, .SW .x0 ⟨.sp, (.int64 76)⟩)
]
private noncomputable def tr_fe_to_bytes_pre2b : List (BitVec 32 × Nat × Operation) := [
  (0x6000f15c#32, 2, .SW .a6 ⟨.sp, (.int64 80)⟩), (0x6000f15e#32, 2, .SW .x0 ⟨.sp, (.int64 84)⟩),
  (0x6000f160#32, 2, .SW .a7 ⟨.sp, (.int64 88)⟩), (0x6000f162#32, 2, .SW .x0 ⟨.sp, (.int64 92)⟩),
  (0x6000f164#32, 2, .SW .t0 ⟨.sp, (.int64 96)⟩), (0x6000f166#32, 2, .SW .x0 ⟨.sp, (.int64 100)⟩),
  (0x6000f168#32, 2, .SW .t1 ⟨.sp, (.int64 104)⟩), (0x6000f16a#32, 2, .SW .x0 ⟨.sp, (.int64 108)⟩),
  (0x6000f16c#32, 2, .SW .a1 ⟨.sp, (.int64 112)⟩), (0x6000f16e#32, 2, .SW .x0 ⟨.sp, (.int64 116)⟩),
  (0x6000f170#32, 2, .ADD .a0 .x0 .sp), (0x6000f172#32, 2, .ADDI .a1 .sp (.int64 40)),
  (0x6000f174#32, 4, .AUIPC .ra (.int64 0x0)), (0x6000f178#32, 4, .JALR .ra .ra (.int64 434))
]
private noncomputable def tr_fe_to_bytes_q : List (BitVec 32 × Nat × Operation) := [
  (0x6000f17c#32, 2, .LW .a5 ⟨.sp, (.int64 0)⟩), (0x6000f17e#32, 2, .LW .a3 ⟨.sp, (.int64 4)⟩),
  (0x6000f180#32, 2, .LW .a2 ⟨.sp, (.int64 8)⟩), (0x6000f182#32, 2, .LW .a0 ⟨.sp, (.int64 12)⟩),
  (0x6000f184#32, 2, .LW .t3 ⟨.sp, (.int64 16)⟩), (0x6000f186#32, 2, .LW .t2 ⟨.sp, (.int64 20)⟩),
  (0x6000f188#32, 2, .LW .t1 ⟨.sp, (.int64 24)⟩), (0x6000f18a#32, 2, .LW .t0 ⟨.sp, (.int64 28)⟩),
  (0x6000f18c#32, 2, .LW .a7 ⟨.sp, (.int64 32)⟩), (0x6000f18e#32, 2, .LW .a6 ⟨.sp, (.int64 36)⟩),
  (0x6000f190#32, 2, .ADDI .a4 .x0 (.int64 19)), (0x6000f192#32, 4, .ADDI .a1 .a5 (.int64 19)),
  (0x6000f196#32, 2, .SRLI .a1 .a1 26), (0x6000f198#32, 2, .ADD .a1 .a1 .a3),
  (0x6000f19a#32, 2, .SRLI .a1 .a1 25), (0x6000f19c#32, 2, .ADD .a1 .a1 .a2),
  (0x6000f19e#32, 2, .SRLI .a1 .a1 26), (0x6000f1a0#32, 2, .ADD .a1 .a1 .a0),
  (0x6000f1a2#32, 2, .SRLI .a1 .a1 25), (0x6000f1a4#32, 2, .ADD .a1 .a1 .t3),
  (0x6000f1a6#32, 2, .SRLI .a1 .a1 26), (0x6000f1a8#32, 2, .ADD .a1 .a1 .t2),
  (0x6000f1aa#32, 2, .SRLI .a1 .a1 25), (0x6000f1ac#32, 2, .ADD .a1 .a1 .t1),
  (0x6000f1ae#32, 2, .SRLI .a1 .a1 26), (0x6000f1b0#32, 2, .ADD .a1 .a1 .t0),
  (0x6000f1b2#32, 2, .SRLI .a1 .a1 25), (0x6000f1b4#32, 2, .ADD .a1 .a1 .a7),
  (0x6000f1b6#32, 2, .SRLI .a1 .a1 26), (0x6000f1b8#32, 2, .ADD .a1 .a1 .a6),
  (0x6000f1ba#32, 2, .SRLI .a1 .a1 25), (0x6000f1bc#32, 4, .MUL .a1 .a1 .a4),
  (0x6000f1c0#32, 2, .ADD .a1 .a1 .a5), (0x6000f1c2#32, 4, .SRLI .a4 .a1 26),
  (0x6000f1c6#32, 4, .SLLI .a5 .a1 6), (0x6000f1ca#32, 2, .ADD .a3 .a3 .a4),
  (0x6000f1cc#32, 2, .SRLI .a5 .a5 30), (0x6000f1ce#32, 4, .SRLI .a4 .a3 25),
  (0x6000f1d2#32, 2, .ADD .a2 .a2 .a4), (0x6000f1d4#32, 4, .SLLI .a4 .a3 2),
  (0x6000f1d8#32, 2, .OR .a4 .a4 .a5), (0x6000f1da#32, 4, .SRLI .a5 .a1 8)
]
private noncomputable def tr_fe_to_bytes_pk1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f1de#32, 4, .SB .a1 ⟨.s0, (.int64 0)⟩), (0x6000f1e2#32, 2, .SRLI .a1 .a1 16),
  (0x6000f1e4#32, 4, .SB .a5 ⟨.s0, (.int64 1)⟩), (0x6000f1e8#32, 4, .SB .a1 ⟨.s0, (.int64 2)⟩),
  (0x6000f1ec#32, 4, .SLLI .a1 .a3 7), (0x6000f1f0#32, 2, .SRLI .a1 .a1 29),
  (0x6000f1f2#32, 4, .SB .a4 ⟨.s0, (.int64 3)⟩), (0x6000f1f6#32, 4, .SRLI .a4 .a2 26),
  (0x6000f1fa#32, 2, .ADD .a0 .a0 .a4), (0x6000f1fc#32, 4, .SLLI .a4 .a2 3),
  (0x6000f200#32, 2, .OR .a1 .a1 .a4), (0x6000f202#32, 4, .SRLI .a4 .a3 6),
  (0x6000f206#32, 2, .SRLI .a3 .a3 14), (0x6000f208#32, 4, .SB .a4 ⟨.s0, (.int64 4)⟩),
  (0x6000f20c#32, 4, .SB .a3 ⟨.s0, (.int64 5)⟩), (0x6000f210#32, 4, .SRLI .a3 .a2 5),
  (0x6000f214#32, 4, .SB .a1 ⟨.s0, (.int64 6)⟩), (0x6000f218#32, 4, .SLLI .a1 .a2 6),
  (0x6000f21c#32, 2, .SRLI .a1 .a1 27), (0x6000f21e#32, 4, .SB .a3 ⟨.s0, (.int64 7)⟩),
  (0x6000f222#32, 4, .SRLI .a3 .a0 25), (0x6000f226#32, 2, .ADD .a3 .a3 .t3),
  (0x6000f228#32, 4, .SLLI .a4 .a0 5), (0x6000f22c#32, 2, .OR .a1 .a1 .a4),
  (0x6000f22e#32, 2, .SRLI .a2 .a2 13), (0x6000f230#32, 4, .SB .a2 ⟨.s0, (.int64 8)⟩),
  (0x6000f234#32, 4, .SRLI .a2 .a0 3), (0x6000f238#32, 4, .SB .a1 ⟨.s0, (.int64 9)⟩),
  (0x6000f23c#32, 4, .SRLI .a1 .a0 11), (0x6000f240#32, 4, .SB .a2 ⟨.s0, (.int64 10)⟩),
  (0x6000f244#32, 2, .SLLI .a0 .a0 7), (0x6000f246#32, 2, .SRLI .a0 .a0 26),
  (0x6000f248#32, 4, .SB .a1 ⟨.s0, (.int64 11)⟩), (0x6000f24c#32, 4, .SRLI .a1 .a3 26),
  (0x6000f250#32, 2, .ADD .a1 .a1 .t2), (0x6000f252#32, 4, .SLLI .a2 .a3 6),
  (0x6000f256#32, 2, .OR .a0 .a0 .a2), (0x6000f258#32, 4, .SRLI .a2 .a3 2),
  (0x6000f25c#32, 4, .SB .a0 ⟨.s0, (.int64 12)⟩), (0x6000f260#32, 4, .SRLI .a0 .a3 10),
  (0x6000f264#32, 4, .SB .a2 ⟨.s0, (.int64 13)⟩), (0x6000f268#32, 2, .SRLI .a3 .a3 18),
  (0x6000f26a#32, 4, .SB .a0 ⟨.s0, (.int64 14)⟩), (0x6000f26e#32, 4, .SRLI .a0 .a1 25),
  (0x6000f272#32, 4, .SB .a3 ⟨.s0, (.int64 15)⟩), (0x6000f276#32, 4, .SLLI .a2 .a1 7),
  (0x6000f27a#32, 2, .ADD .a0 .a0 .t1), (0x6000f27c#32, 2, .SRLI .a2 .a2 31),
  (0x6000f27e#32, 4, .SRLI .a3 .a0 26)
]
private noncomputable def tr_fe_to_bytes_pk2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f282#32, 2, .ADD .a3 .a3 .t0), (0x6000f284#32, 4, .SLLI .a4 .a0 1),
  (0x6000f288#32, 2, .OR .a2 .a2 .a4), (0x6000f28a#32, 4, .SRLI .a4 .a1 8),
  (0x6000f28e#32, 4, .SB .a1 ⟨.s0, (.int64 16)⟩), (0x6000f292#32, 2, .SRLI .a1 .a1 16),
  (0x6000f294#32, 4, .SB .a4 ⟨.s0, (.int64 17)⟩), (0x6000f298#32, 4, .SB .a1 ⟨.s0, (.int64 18)⟩),
  (0x6000f29c#32, 4, .SLLI .a1 .a0 6), (0x6000f2a0#32, 2, .SRLI .a1 .a1 29),
  (0x6000f2a2#32, 4, .SB .a2 ⟨.s0, (.int64 19)⟩), (0x6000f2a6#32, 4, .SRLI .a2 .a3 25),
  (0x6000f2aa#32, 2, .ADD .a2 .a2 .a7), (0x6000f2ac#32, 4, .SLLI .a4 .a3 3),
  (0x6000f2b0#32, 2, .OR .a1 .a1 .a4), (0x6000f2b2#32, 4, .SRLI .a4 .a0 7),
  (0x6000f2b6#32, 2, .SRLI .a0 .a0 15), (0x6000f2b8#32, 4, .SB .a4 ⟨.s0, (.int64 20)⟩),
  (0x6000f2bc#32, 4, .SB .a0 ⟨.s0, (.int64 21)⟩), (0x6000f2c0#32, 4, .SRLI .a0 .a3 5),
  (0x6000f2c4#32, 4, .SB .a1 ⟨.s0, (.int64 22)⟩), (0x6000f2c8#32, 4, .SLLI .a1 .a3 7),
  (0x6000f2cc#32, 2, .SRLI .a1 .a1 28), (0x6000f2ce#32, 4, .SB .a0 ⟨.s0, (.int64 23)⟩),
  (0x6000f2d2#32, 4, .SRLI .a0 .a2 26), (0x6000f2d6#32, 2, .ADD .a0 .a0 .a6),
  (0x6000f2d8#32, 4, .SLLI .a4 .a2 4), (0x6000f2dc#32, 2, .OR .a1 .a1 .a4),
  (0x6000f2de#32, 2, .SRLI .a3 .a3 13), (0x6000f2e0#32, 4, .SB .a3 ⟨.s0, (.int64 24)⟩),
  (0x6000f2e4#32, 4, .SRLI .a3 .a2 4), (0x6000f2e8#32, 4, .SB .a1 ⟨.s0, (.int64 25)⟩),
  (0x6000f2ec#32, 4, .SRLI .a1 .a2 12), (0x6000f2f0#32, 4, .SB .a3 ⟨.s0, (.int64 26)⟩),
  (0x6000f2f4#32, 2, .SLLI .a2 .a2 6), (0x6000f2f6#32, 2, .SRLI .a2 .a2 26),
  (0x6000f2f8#32, 4, .SB .a1 ⟨.s0, (.int64 27)⟩), (0x6000f2fc#32, 4, .SLLI .a1 .a0 6),
  (0x6000f300#32, 2, .OR .a1 .a1 .a2), (0x6000f302#32, 4, .SRLI .a2 .a0 2),
  (0x6000f306#32, 4, .SB .a1 ⟨.s0, (.int64 28)⟩), (0x6000f30a#32, 4, .SRLI .a1 .a0 10),
  (0x6000f30e#32, 4, .SB .a2 ⟨.s0, (.int64 29)⟩), (0x6000f312#32, 2, .SLLI .a0 .a0 7),
  (0x6000f314#32, 2, .SRLI .a0 .a0 25), (0x6000f316#32, 4, .SB .a1 ⟨.s0, (.int64 30)⟩),
  (0x6000f31a#32, 4, .SB .a0 ⟨.s0, (.int64 31)⟩), (0x6000f31e#32, 2, .LW .ra ⟨.sp, (.int64 124)⟩),
  (0x6000f320#32, 2, .LW .s0 ⟨.sp, (.int64 120)⟩), (0x6000f322#32, 2, .ADDI .sp .sp (.int64 128))
]
private theorem chk_to_bytes_pre1 : boot0CheckTrace tr_fe_to_bytes_pre1 := by decide
private theorem chk_to_bytes_pre2a : boot0CheckTrace tr_fe_to_bytes_pre2a := by decide
private theorem chk_to_bytes_pre2b : boot0CheckTrace tr_fe_to_bytes_pre2b := by decide
private theorem chk_to_bytes_q : boot0CheckTrace tr_fe_to_bytes_q := by decide
private theorem chk_to_bytes_pk1 : boot0CheckTrace tr_fe_to_bytes_pk1 := by decide
private theorem chk_to_bytes_pk2 : boot0CheckTrace tr_fe_to_bytes_pk2 := by decide
private theorem boot0_to_bytes_ret_f324 :
    boot0FetchDecode 0x6000f324#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private structure Bytes8 where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  b6 : UInt8
  b7 : UInt8

private noncomputable def getBytes8 (off : Nat) (r : CryptoRegionV2) : Bytes8 :=
  ⟨byteAtIdx off r, byteAtIdx (off + 1) r, byteAtIdx (off + 2) r, byteAtIdx (off + 3) r,
   byteAtIdx (off + 4) r, byteAtIdx (off + 5) r, byteAtIdx (off + 6) r, byteAtIdx (off + 7) r⟩

private structure ToBytesQCkpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32

private structure ToBytesQCkpt2 where
  t2 : BitVec 32
  t3 : BitVec 32
  callee : CalleeRegs
  mem : CryptoMemV2

private structure ToBytesPk1Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  callee : CalleeRegs
  lo0 : Bytes8
  lo1 : Bytes8

private structure ToBytesPk2Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  ra : BitVec 32
  callee : CalleeRegs
  lo0 : Bytes8
  lo1 : Bytes8
  hi0 : Bytes8
  hi1 : Bytes8
  outMeta : Option (BitVec 32 × Nat)

private theorem u64Lo_zext32 (x : BitVec 32) : u64Lo (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_toNat_eq; unfold u64Lo
  change ((x.setWidth 64).extractLsb' 0 32).toNat = x.toNat
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]

private theorem u64Hi_zext32 (x : BitVec 32) : u64Hi (x.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_toNat_eq; unfold u64Hi
  change ((x.setWidth 64).extractLsb' 32 32).toNat = 0
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt x.isLt]

private theorem zext64_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem add_front10 (x a1 a2 a3 a4 a5 a6 a7 a8 a9 c : Nat) :
    (x + c) + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 =
      (x + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) + c := by omega

private theorem toBytes_canon_pack (h : Fin 10 → BitVec 32)
    (hb : ∀ i : Fin 10, (h i).toNat < 2 ^ 26) (hb9 : (h ⟨9, by decide⟩).toNat < 2 ^ 25)
    (outB : Nat → UInt8) :
    let h0 := h ⟨0, by decide⟩; let h1 := h ⟨1, by decide⟩; let h2 := h ⟨2, by decide⟩
    let h3 := h ⟨3, by decide⟩; let h4 := h ⟨4, by decide⟩; let h5 := h ⟨5, by decide⟩
    let h6 := h ⟨6, by decide⟩; let h7 := h ⟨7, by decide⟩; let h8 := h ⟨8, by decide⟩
    let h9 := h ⟨9, by decide⟩
    let q := (((((((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25)
      + h4) >>> 26) + h5) >>> 25) + h6) >>> 26) + h7) >>> 25) + h8) >>> 26) + h9) >>> 25
    let c0 := q * 19#32 + h0; let c1 := h1 + (c0 >>> 26); let c2 := h2 + (c1 >>> 25)
    let c3 := h3 + (c2 >>> 26); let c4 := (c3 >>> 25) + h4; let c5 := (c4 >>> 26) + h5
    let c6 := (c5 >>> 25) + h6; let c7 := (c6 >>> 26) + h7; let c8 := (c7 >>> 25) + h8
    let c9 := (c8 >>> 26) + h9
    (outB 0 = UInt8.ofBitVec (c0.setWidth 8) ∧
     outB 1 = UInt8.ofBitVec ((c0 >>> 8).setWidth 8) ∧
     outB 2 = UInt8.ofBitVec ((c0 >>> 16).setWidth 8) ∧
     outB 3 = UInt8.ofBitVec (((c1 <<< 2) ||| ((c0 <<< 6) >>> 30)).setWidth 8) ∧
     outB 4 = UInt8.ofBitVec ((c1 >>> 6).setWidth 8) ∧
     outB 5 = UInt8.ofBitVec ((c1 >>> 14).setWidth 8) ∧
     outB 6 = UInt8.ofBitVec ((((c1 <<< 7) >>> 29) ||| (c2 <<< 3)).setWidth 8) ∧
     outB 7 = UInt8.ofBitVec ((c2 >>> 5).setWidth 8) ∧
     outB 8 = UInt8.ofBitVec ((c2 >>> 13).setWidth 8) ∧
     outB 9 = UInt8.ofBitVec ((((c2 <<< 6) >>> 27) ||| (c3 <<< 5)).setWidth 8) ∧
     outB 10 = UInt8.ofBitVec ((c3 >>> 3).setWidth 8) ∧
     outB 11 = UInt8.ofBitVec ((c3 >>> 11).setWidth 8) ∧
     outB 12 = UInt8.ofBitVec ((((c3 <<< 7) >>> 26) ||| (c4 <<< 6)).setWidth 8) ∧
     outB 13 = UInt8.ofBitVec ((c4 >>> 2).setWidth 8) ∧
     outB 14 = UInt8.ofBitVec ((c4 >>> 10).setWidth 8) ∧
     outB 15 = UInt8.ofBitVec ((c4 >>> 18).setWidth 8)) →
    (outB 16 = UInt8.ofBitVec (c5.setWidth 8) ∧
     outB 17 = UInt8.ofBitVec ((c5 >>> 8).setWidth 8) ∧
     outB 18 = UInt8.ofBitVec ((c5 >>> 16).setWidth 8) ∧
     outB 19 = UInt8.ofBitVec ((((c5 <<< 7) >>> 31) ||| (c6 <<< 1)).setWidth 8) ∧
     outB 20 = UInt8.ofBitVec ((c6 >>> 7).setWidth 8) ∧
     outB 21 = UInt8.ofBitVec ((c6 >>> 15).setWidth 8) ∧
     outB 22 = UInt8.ofBitVec ((((c6 <<< 6) >>> 29) ||| (c7 <<< 3)).setWidth 8) ∧
     outB 23 = UInt8.ofBitVec ((c7 >>> 5).setWidth 8) ∧
     outB 24 = UInt8.ofBitVec ((c7 >>> 13).setWidth 8) ∧
     outB 25 = UInt8.ofBitVec ((((c7 <<< 7) >>> 28) ||| (c8 <<< 4)).setWidth 8) ∧
     outB 26 = UInt8.ofBitVec ((c8 >>> 4).setWidth 8) ∧
     outB 27 = UInt8.ofBitVec ((c8 >>> 12).setWidth 8) ∧
     outB 28 = UInt8.ofBitVec (((c9 <<< 6) ||| ((c8 <<< 6) >>> 26)).setWidth 8) ∧
     outB 29 = UInt8.ofBitVec ((c9 >>> 2).setWidth 8) ∧
     outB 30 = UInt8.ofBitVec ((c9 >>> 10).setWidth 8) ∧
     outB 31 = UInt8.ofBitVec (((c9 <<< 7) >>> 25).setWidth 8)) →
    leBytesToNat ((List.range 32).map outB) = fe2625Val h % p25519 ∧
    leBytesToNat ((List.range 32).map outB) < p25519 := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 q c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 hLo hHi
  have l0 : h0.toNat < 2 ^ 26 := hb ⟨0, by decide⟩; have l1 : h1.toNat < 2 ^ 26 := hb ⟨1, by decide⟩
  have l2 : h2.toNat < 2 ^ 26 := hb ⟨2, by decide⟩; have l3 : h3.toNat < 2 ^ 26 := hb ⟨3, by decide⟩
  have l4 : h4.toNat < 2 ^ 26 := hb ⟨4, by decide⟩; have l5 : h5.toNat < 2 ^ 26 := hb ⟨5, by decide⟩
  have l6 : h6.toNat < 2 ^ 26 := hb ⟨6, by decide⟩; have l7 : h7.toNat < 2 ^ 26 := hb ⟨7, by decide⟩
  have l8 : h8.toNat < 2 ^ 26 := hb ⟨8, by decide⟩; have l9 : h9.toNat < 2 ^ 25 := hb9
  have shrN : ∀ (x : BitVec 32) (s : Nat), (x >>> s).toNat = x.toNat / 2 ^ s := fun x s => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have addN : ∀ (x y : BitVec 32), x.toNat + y.toNat < 2 ^ 32 → (x + y).toNat = x.toNat + y.toNat :=
    bv32_add_toNat_noWrap
  -- 1. Show q.toNat = (fe2625Val h + 19) / 2^255 and q.toNat ≤ 1
  have h19N : (19#32 : BitVec 32).toNat = 19 := rfl
  have hq0 : ((h0 + 19#32) >>> 26).toNat = (h0.toNat + 19) / 2 ^ 26 := by
    rw [shrN, addN _ _ (by rw [h19N]; omega), h19N]
  have hq1 : ((((h0 + 19#32) >>> 26) + h1) >>> 25).toNat =
      (h1.toNat + (h0.toNat + 19) / 2 ^ 26) / 2 ^ 25 := by
    rw [shrN, addN _ _ (by rw [hq0]; omega), hq0, Nat.add_comm]
  have hq2 : ((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26).toNat =
      (h2.toNat + (h1.toNat + (h0.toNat + 19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26 := by
    rw [shrN, addN _ _ (by rw [hq1]; omega), hq1, Nat.add_comm]
  have hq3 : ((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25).toNat =
      (h3.toNat + (h2.toNat + (h1.toNat + (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25 := by
    rw [shrN, addN _ _ (by rw [hq2]; omega), hq2, Nat.add_comm]
  have hq4 : ((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25) +
    h4) >>> 26).toNat =
      (h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26 := by
    rw [shrN, addN _ _ (by rw [hq3]; omega), hq3, Nat.add_comm]
  have hq5 : ((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25) +
    h4) >>> 26) + h5) >>> 25).toNat =
      (h5.toNat + (h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25 := by
    rw [shrN, addN _ _ (by rw [hq4]; omega), hq4, Nat.add_comm]
  have hq6 : ((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25) +
    h4) >>> 26) + h5) >>> 25) + h6) >>> 26).toNat =
      (h6.toNat + (h5.toNat + (h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26 := by
    rw [shrN, addN _ _ (by rw [hq5]; omega), hq5, Nat.add_comm]
  have hq7 : ((((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25) +
    h4) >>> 26) + h5) >>> 25) + h6) >>> 26) + h7) >>> 25).toNat =
      (h7.toNat + (h6.toNat + (h5.toNat + (h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat +
        (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25 := by
    rw [shrN, addN _ _ (by rw [hq6]; omega), hq6, Nat.add_comm]
  have hq8 : ((((((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25) +
    h4) >>> 26) + h5) >>> 25) + h6) >>> 26) + h7) >>> 25) + h8) >>> 26).toNat =
      (h8.toNat + (h7.toNat + (h6.toNat + (h5.toNat + (h4.toNat + (h3.toNat + (h2.toNat +
        (h1.toNat + (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26
        := by
    rw [shrN, addN _ _ (by rw [hq7]; omega), hq7, Nat.add_comm]
  have hq9 : q.toNat =
      (h9.toNat + (h8.toNat + (h7.toNat + (h6.toNat + (h5.toNat + (h4.toNat + (h3.toNat +
        (h2.toNat + (h1.toNat + (h0.toNat +
        19) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^ 26) / 2 ^ 25) / 2 ^
        26) / 2 ^ 25 := by
    dsimp only [q]; rw [shrN, addN _ _ (by rw [hq8]; omega), hq8, Nat.add_comm]
  have hqLe : q.toNat ≤ 1 := by rw [hq9]; omega
  -- 2. Exact Nat values of c0..c9 (zero 32-bit wrap; computed BEFORE 255-bit hValFold!)
  have hq19 : (q * 19#32).toNat = 19 * q.toNat := by
    rw [BitVec.toNat_mul, h19N, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hc0 : c0.toNat = h0.toNat + 19 * q.toNat := by
    dsimp only [c0]; rw [addN _ _ (by rw [hq19]; omega), hq19, Nat.add_comm]
  have hc1 : c1.toNat = h1.toNat + c0.toNat / 2 ^ 26 := by
    dsimp only [c1]; rw [addN _ _ (by rw [shrN, hc0]; omega), shrN]
  have hc2 : c2.toNat = h2.toNat + c1.toNat / 2 ^ 25 := by
    dsimp only [c2]; rw [addN _ _ (by rw [shrN, hc1, hc0]; omega), shrN]
  have hc3 : c3.toNat = h3.toNat + c2.toNat / 2 ^ 26 := by
    dsimp only [c3]; rw [addN _ _ (by rw [shrN, hc2, hc1, hc0]; omega), shrN]
  have hc4 : c4.toNat = h4.toNat + c3.toNat / 2 ^ 25 := by
    dsimp only [c4]; rw [addN _ _ (by rw [shrN, hc3, hc2, hc1, hc0]; omega), shrN, Nat.add_comm]
  have hc5 : c5.toNat = h5.toNat + c4.toNat / 2 ^ 26 := by
    dsimp only [c5]
    rw [addN _ _ (by rw [shrN, hc4, hc3, hc2, hc1, hc0]; omega), shrN, Nat.add_comm]
  have hc6 : c6.toNat = h6.toNat + c5.toNat / 2 ^ 25 := by
    dsimp only [c6]
    rw [addN _ _ (by rw [shrN, hc5, hc4, hc3, hc2, hc1, hc0]; omega), shrN, Nat.add_comm]
  have hc7 : c7.toNat = h7.toNat + c6.toNat / 2 ^ 26 := by
    dsimp only [c7]
    rw [addN _ _ (by rw [shrN, hc6, hc5, hc4, hc3, hc2, hc1, hc0]; omega), shrN, Nat.add_comm]
  have hc8 : c8.toNat = h8.toNat + c7.toNat / 2 ^ 25 := by
    dsimp only [c8]
    rw [addN _ _ (by rw [shrN, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]; omega), shrN, Nat.add_comm]
  have hc9 : c9.toNat = h9.toNat + c8.toNat / 2 ^ 26 := by
    dsimp only [c9]
    rw [addN _ _ (by rw [shrN, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]; omega),
        shrN, Nat.add_comm]
  -- Telescope q.toNat = (fe2625Val h + 19) / 2 ^ 255 (NO `omega` after this!)
  have hValFold : fe2625Val h + 19 =
      (h0.toNat + 19) + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 51 + h3.toNat * 2 ^ 77 +
      h4.toNat * 2 ^ 102 + h5.toNat * 2 ^ 128 + h6.toNat * 2 ^ 153 + h7.toNat * 2 ^ 179 +
      h8.toNat * 2 ^ 204 + h9.toNat * 2 ^ 230 := by
    unfold fe2625Val; dsimp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact (add_front10 _ _ _ _ _ _ _ _ _ _ 19).symm
  have hqExact : q.toNat = (fe2625Val h + 19) / 2 ^ 255 := by
    rw [hq9, hValFold,
        show (255 : Nat) = 230 + 25 from rfl, nat_div_pow_add,
        show (230 : Nat) = 204 + 26 from rfl, nat_div_pow_add,
        show (204 : Nat) = 179 + 25 from rfl, nat_div_pow_add,
        show (179 : Nat) = 153 + 26 from rfl, nat_div_pow_add,
        show (153 : Nat) = 128 + 25 from rfl, nat_div_pow_add,
        show (128 : Nat) = 102 + 26 from rfl, nat_div_pow_add,
        show (102 : Nat) = 77 + 25 from rfl, nat_div_pow_add,
        show (77 : Nat) = 51 + 26 from rfl, nat_div_pow_add,
        show (51 : Nat) = 26 + 25 from rfl, nat_div_pow_add]
  -- 3. Match outB 0..31 to pack5_lo / pack5_hi on d_i = c_i.toNat % 2^w_i
  let d0 := c0.toNat % 2 ^ 26; let d1 := c1.toNat % 2 ^ 25; let d2 := c2.toNat % 2 ^ 26
  let d3 := c3.toNat % 2 ^ 25; let d4 := c4.toNat % 2 ^ 26; let d5 := c5.toNat % 2 ^ 25
  let d6 := c6.toNat % 2 ^ 26; let d7 := c7.toNat % 2 ^ 25; let d8 := c8.toNat % 2 ^ 26
  let d9 := c9.toNat % 2 ^ 25
  have hModDiv : ∀ (n k s : Nat), s + 8 ≤ k → (n / 2 ^ s) % 256 = ((n % 2 ^ k) / 2 ^ s) % 256 := by
    intro n k s hsk
    have h1 : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right s 8) hsk)]
    have h2 : 2 ^ 8 ∣ 2 ^ (k - s) := Nat.pow_dvd_pow 2 (Nat.le_sub_of_add_le' hsk)
    rw [h1, nat_mod_mul_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos s)), Nat.zero_add,
        Nat.mod_mod_of_dvd _ h2]
  have hModMod : ∀ (n k m : Nat), m ≤ k → n % 2 ^ m = (n % 2 ^ k) % 2 ^ m := fun n k m hmk =>
    (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hmk)).symm
  have hU8 : ∀ x : BitVec 8, (UInt8.ofBitVec x).toNat = x.toNat := fun _ => rfl
  rcases hLo with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9', hb10, hb11, hb12, hb13,
    hb14, hb15⟩
  rcases hHi with ⟨hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28,
    hb29, hb30, hb31⟩
  have hLoEq : le16 (fun i => (outB i).toNat) = d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 +
    d4 * 2 ^ 102 := by
    have hp := pack5_lo d0 d1 d2 d3 d4 (Nat.mod_lt _ (by decide))
    rw [← hp]; unfold le16
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9', hb10, hb11, hb12, hb13, hb14,
      hb15, hU8]
    rw [BitVec.or_comm (c1 <<< 2)]
    rw [BitVec.toNat_setWidth, bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c0 c1 6 30 2 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c1 c2 7 29 3 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c2 c3 6 27 5 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c3 c4 7 26 6 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte, bv32_shr_byte]
    dsimp only [d0, d1, d2, d3, d4]
    rw [hModMod c0.toNat 26 8 (by decide), hModDiv c0.toNat 26 8 (by decide),
        hModDiv c0.toNat 26 16 (by decide), hModMod c1.toNat 25 6 (by decide),
        hModDiv c1.toNat 25 6 (by decide), hModDiv c1.toNat 25 14 (by decide),
        hModMod c2.toNat 26 5 (by decide), hModDiv c2.toNat 26 5 (by decide),
        hModDiv c2.toNat 26 13 (by decide), hModMod c3.toNat 25 3 (by decide),
        hModDiv c3.toNat 25 3 (by decide), hModDiv c3.toNat 25 11 (by decide),
        hModMod c4.toNat 26 2 (by decide), hModDiv c4.toNat 26 2 (by decide),
        hModDiv c4.toNat 26 10 (by decide), hModDiv c4.toNat 26 18 (by decide)]
  have hHiEq : le16 (fun i => (outB (16 + i)).toNat) = d5 + d6 * 2 ^ 25 + d7 * 2 ^ 51 +
    d8 * 2 ^ 76 + d9 * 2 ^ 102 := by
    have hp := pack5_hi d5 d6 d7 d8 d9 (Nat.mod_lt _ (by decide))
    rw [← hp]; unfold le16
    simp only [hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29,
      hb30, hb31, hU8]
    rw [BitVec.or_comm (c9 <<< 6)]
    rw [BitVec.toNat_setWidth, bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c5 c6 7 31 1 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c6 c7 6 29 3 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c7 c8 7 28 4 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_join_byte c8 c9 6 26 6 (by decide) (by decide) (by decide) rfl (by decide),
        bv32_shr_byte, bv32_shr_byte,
        bv32_shl_shr_byte c9 7 25 (by decide) (by decide) (by decide) (by decide)]
    dsimp only [d5, d6, d7, d8, d9]
    rw [hModMod c5.toNat 25 8 (by decide), hModDiv c5.toNat 25 8 (by decide),
        hModDiv c5.toNat 25 16 (by decide), hModMod c6.toNat 26 7 (by decide),
        hModDiv c6.toNat 26 7 (by decide), hModDiv c6.toNat 26 15 (by decide),
        hModMod c7.toNat 25 5 (by decide), hModDiv c7.toNat 25 5 (by decide),
        hModDiv c7.toNat 25 13 (by decide), hModMod c8.toNat 26 4 (by decide),
        hModDiv c8.toNat 26 4 (by decide), hModDiv c8.toNat 26 12 (by decide),
        hModMod c9.toNat 25 2 (by decide), hModDiv c9.toNat 25 2 (by decide),
        hModDiv c9.toNat 25 10 (by decide)]
  -- 4. Combine halves and telescope carry chain mod 2^255 -> canonical mod p25519
  have hPack : leBytesToNat ((List.range 32).map outB) = (fe2625Val h +
    19 * q.toNat) % 2 ^ 255 := by
    rw [leBytesToNat_32_split, hLoEq, hHiEq]
    have hDist : d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 + d4 * 2 ^ 102 +
        2 ^ 128 * (d5 + d6 * 2 ^ 25 + d7 * 2 ^ 51 + d8 * 2 ^ 76 + d9 * 2 ^ 102) =
        d0 + d1 * 2 ^ 26 + d2 * 2 ^ 51 + d3 * 2 ^ 77 + d4 * 2 ^ 102 +
        d5 * 2 ^ 128 + d6 * 2 ^ 153 + d7 * 2 ^ 179 + d8 * 2 ^ 204 + d9 * 2 ^ 230 := by
      simp only [Nat.mul_add, ← Nat.add_assoc]
      rw [Nat.mul_comm (2 ^ 128) d5,
          show 2 ^ 128 * (d6 * 2 ^ 25) = d6 * 2 ^ 153 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d6, Nat.mul_assoc, ← Nat.pow_add],
          show 2 ^ 128 * (d7 * 2 ^ 51) = d7 * 2 ^ 179 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d7, Nat.mul_assoc, ← Nat.pow_add],
          show 2 ^ 128 * (d8 * 2 ^ 76) = d8 * 2 ^ 204 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d8, Nat.mul_assoc, ← Nat.pow_add],
          show 2 ^ 128 * (d9 * 2 ^ 102) = d9 * 2 ^ 230 by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 128) d9, Nat.mul_assoc, ← Nat.pow_add]]
    rw [hDist]; dsimp only [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
    have hTele : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat),
        let y0 := x0; let y1 := x1 + y0 / 2 ^ 26; let y2 := x2 + y1 / 2 ^ 25
        let y3 := x3 + y2 / 2 ^ 26; let y4 := x4 + y3 / 2 ^ 25; let y5 := x5 + y4 / 2 ^ 26
        let y6 := x6 + y5 / 2 ^ 25; let y7 := x7 + y6 / 2 ^ 26; let y8 := x8 + y7 / 2 ^ 25
        let y9 := x9 + y8 / 2 ^ 26
        y0 % 2 ^ 26 + y1 % 2 ^ 25 * 2 ^ 26 + y2 % 2 ^ 26 * 2 ^ 51 + y3 % 2 ^ 25 * 2 ^ 77 +
        y4 % 2 ^ 26 * 2 ^ 102 + y5 % 2 ^ 25 * 2 ^ 128 + y6 % 2 ^ 26 * 2 ^ 153 +
        y7 % 2 ^ 25 * 2 ^ 179 + y8 % 2 ^ 26 * 2 ^ 204 + y9 % 2 ^ 25 * 2 ^ 230 =
        (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
         x6 * 2 ^ 153 + x7 * 2 ^ 179 + x8 * 2 ^ 204 + x9 * 2 ^ 230) % 2 ^ 255 := by
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9
      have step1 : y0 % 2 ^ 26 + y1 % 2 ^ 25 * 2 ^ 26 = (x0 + x1 * 2 ^ 26) % 2 ^ 51 := by
        rw [show (51 : Nat) = 26 + 25 from rfl]; exact nat_carry_mod_pow x0 x1 26 25
      have d1' : y1 / 2 ^ 25 = (x0 + x1 * 2 ^ 26) / 2 ^ 51 := by
        dsimp only [y1, y0]; rw [show (51 : Nat) = 26 + 25 from rfl]
        exact (nat_div_pow_add x0 x1 26 25).symm
      have step2 : (x0 + x1 * 2 ^ 26) % 2 ^ 51 + y2 % 2 ^ 26 * 2 ^ 51 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51) % 2 ^ 77 := by
        dsimp only [y2]; rw [d1', show (77 : Nat) = 51 + 26 from rfl];
          exact nat_carry_mod_pow _ x2 51 26
      have d2' : y2 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51) / 2 ^ 77 := by
        dsimp only [y2]; rw [d1', show (77 : Nat) = 51 + 26 from rfl];
          exact (nat_div_pow_add _ x2 51 26).symm
      have step3 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51) % 2 ^ 77 + y3 % 2 ^ 25 * 2 ^ 77 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77) % 2 ^ 102 := by
        dsimp only [y3]; rw [d2', show (102 : Nat) = 77 + 25 from rfl];
          exact nat_carry_mod_pow _ x3 77 25
      have d3' : y3 / 2 ^ 25 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77) / 2 ^ 102 := by
        dsimp only [y3]; rw [d2', show (102 : Nat) = 77 + 25 from rfl];
          exact (nat_div_pow_add _ x3 77 25).symm
      have step4 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77) % 2 ^ 102 +
        y4 % 2 ^ 26 * 2 ^ 102 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102) % 2 ^ 128 := by
        dsimp only [y4]; rw [d3', show (128 : Nat) = 102 + 26 from rfl];
          exact nat_carry_mod_pow _ x4 102 26
      have d4' : y4 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 +
        x4 * 2 ^ 102) / 2 ^ 128 := by
        dsimp only [y4]; rw [d3', show (128 : Nat) = 102 + 26 from rfl];
          exact (nat_div_pow_add _ x4 102 26).symm
      have step5 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102) % 2 ^ 128 +
          y5 % 2 ^ 25 * 2 ^ 128 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
            x5 * 2 ^ 128) % 2 ^ 153 := by
        dsimp only [y5]; rw [d4', show (153 : Nat) = 128 + 25 from rfl];
          exact nat_carry_mod_pow _ x5 128 25
      have d5' : y5 / 2 ^ 25 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128) / 2 ^ 153 := by
        dsimp only [y5]; rw [d4', show (153 : Nat) = 128 + 25 from rfl];
          exact (nat_div_pow_add _ x5 128 25).symm
      have step6 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
        x5 * 2 ^ 128) % 2 ^ 153 +
          y6 % 2 ^ 26 * 2 ^ 153 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
            x6 * 2 ^ 153) % 2 ^ 179 := by
        dsimp only [y6]; rw [d5', show (179 : Nat) = 153 + 26 from rfl];
          exact nat_carry_mod_pow _ x6 153 26
      have d6' : y6 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128 + x6 * 2 ^ 153) / 2 ^ 179 := by
        dsimp only [y6]; rw [d5', show (179 : Nat) = 153 + 26 from rfl];
          exact (nat_div_pow_add _ x6 153 26).symm
      have step7 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
          x6 * 2 ^ 153) % 2 ^ 179 + y7 % 2 ^ 25 * 2 ^ 179 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
           x6 * 2 ^ 153 + x7 * 2 ^ 179) % 2 ^ 204 := by
        dsimp only [y7]; rw [d6', show (204 : Nat) = 179 + 25 from rfl];
          exact nat_carry_mod_pow _ x7 179 25
      have d7' : y7 / 2 ^ 25 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128 + x6 * 2 ^ 153 + x7 * 2 ^ 179) / 2 ^ 204 := by
        dsimp only [y7]; rw [d6', show (204 : Nat) = 179 + 25 from rfl];
          exact (nat_div_pow_add _ x7 179 25).symm
      have step8 : (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
          x6 * 2 ^ 153 + x7 * 2 ^ 179) % 2 ^ 204 + y8 % 2 ^ 26 * 2 ^ 204 =
          (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 + x5 * 2 ^ 128 +
           x6 * 2 ^ 153 + x7 * 2 ^ 179 + x8 * 2 ^ 204) % 2 ^ 230 := by
        dsimp only [y8]; rw [d7', show (230 : Nat) = 204 + 26 from rfl];
          exact nat_carry_mod_pow _ x8 204 26
      have d8' : y8 / 2 ^ 26 = (x0 + x1 * 2 ^ 26 + x2 * 2 ^ 51 + x3 * 2 ^ 77 + x4 * 2 ^ 102 +
          x5 * 2 ^ 128 + x6 * 2 ^ 153 + x7 * 2 ^ 179 + x8 * 2 ^ 204) / 2 ^ 230 := by
        dsimp only [y8]; rw [d7', show (230 : Nat) = 204 + 26 from rfl];
          exact (nat_div_pow_add _ x8 204 26).symm
      rw [step1, step2, step3, step4, step5, step6, step7, step8]
      dsimp only [y9]; rw [d8', show (255 : Nat) = 230 + 25 from rfl];
        exact nat_carry_mod_pow _ x9 230 25
    rw [hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]
    rw [hTele (h0.toNat +
      19 * q.toNat) h1.toNat h2.toNat h3.toNat h4.toNat h5.toNat h6.toNat h7.toNat h8.toNat
      h9.toNat]
    apply congrArg (· % 2 ^ 255)
    unfold fe2625Val; dsimp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    exact add_front10 _ _ _ _ _ _ _ _ _ _ (19 * q.toNat)
  rw [hPack, hqExact]
  exact canon_mod_p25519 (fe2625Val h) (fe2625Val_lt_two_p25519 h hb hb9)


private structure Pre1Ckpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t0 : BitVec 32
  t1 : BitVec 32

private structure Pre2Hdr where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  ra : BitVec 32
  callee : CalleeRegs
  r0M : Option (BitVec 32 × Nat)
  r1 : CryptoRegionV2
  r2 : CryptoRegionV2
  ok3 : Bool
  ok4 : Bool
  ok5 : Bool

private structure Words12 where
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
  w10 : BitVec 32
  w11 : BitVec 32

private theorem fe2625_to_bytes_pro1 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let spF := spBase + 32#32
    ∃ (st1b : MmioState 32) (fW1b : Nat → BitVec 32),
      Boot0Steps env 24 st st1b ∧ st1b.mmioLog = st.mmioLog ∧
      st1b.mach.pc = pc64 0x6000f15c#32 ∧ st1b.mach.data.regs.get .sp = spF ∧
      st1b.mach.data.regs.get .a1 = inW 9 ∧ st1b.mach.data.regs.get .a6 = inW 5 ∧
      st1b.mach.data.regs.get .a7 = inW 6 ∧ st1b.mach.data.regs.get .t0 = inW 7 ∧
      st1b.mach.data.regs.get .t1 = inW 8 ∧
      rfCalleeRegs st1b.mach.data.regs = { rfCalleeRegs st.mach.data.regs with s0 := pOut } ∧
      fW1b 10 = inW 0 ∧ fW1b 11 = 0#32 ∧ fW1b 12 = inW 1 ∧ fW1b 13 = 0#32 ∧
      fW1b 14 = inW 2 ∧ fW1b 15 = 0#32 ∧ fW1b 16 = inW 3 ∧ fW1b 17 = 0#32 ∧
      fW1b 18 = inW 4 ∧ fW1b 19 = 0#32 ∧ fW1b 30 = st.mach.data.regs.X8 ∧ fW1b 31 = ra ∧
      (CryptoMemV2.mk (.word spF 32 fW1b) (.word pIn 10 inW) (.byte pOut 32 outInit)
        .empty .empty .empty).Matches
        ((CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame) st1b.mach.data.dmem := by
  intro spF
  let rf0 := st.mach.data.regs
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpWrap : spBase.toNat + 160 ≤ 2 ^ 32 := hSpVal.2
  have hSpFNat : spF.toNat = spBase.toNat + 32 :=
    bv32_add_toNat_noWrap spBase 32#32 (by rw [show (32#32 : BitVec 32).toNat = 32 from rfl]; omega)
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 32 w).Valid := fun _ =>
    ⟨by rw [hSpFNat]; omega, by rw [hSpFNat]; omega⟩
  have hSpCVal : ∀ w, (CryptoRegionV2.word spBase 8 w).Valid := fun _ => ⟨hSpAl, by omega⟩
  have hSpAdd : spF + 128#32 = spBase + 160#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hSplit40 := wordRegionV2_split_at spBase 8 32 stackW (by decide)
  rw [hSplit40] at hMem
  let frameC : Mem 32 → Prop := (CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame
  let fW0 : Nat → BitVec 32 := fun i => stackW (8 + i)
  let m0 : CryptoMemV2 :=
    ⟨.word spF 32 fW0, .word pIn 10 inW, .byte pOut 32 outInit, .empty, .empty, .empty⟩
  have hM0 : m0.Matches frameC st.mach.data.dmem := by
    apply cryptoMemV2_mk3_matches (hSpFVal fW0) hInVal hOutVal
    dsimp only [frameC]; simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢
    rw [Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spBase 8 stackW).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spBase 8 stackW).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spBase 8 stackW).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.byte pOut 32 outInit).asSep] at hMem
    exact hMem
  -- 1a. tr_fe_to_bytes_pre1 (14 insns: sp-=128, sw ra/s0, load 10 input limbs)
  let r0 := mkCryptoRegsV2 rf0
    [(.sp, .ptr 0 spF 128#32), (.a0, .val pOut), (.a1, .ptr 1 pIn 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp.trans hSpAdd.symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hA1.trans (BitVec.add_zero pIn).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let sum1 (cs : CryptoSymStateV2) :=
    (Pre1Ckpt.mk cs.pc (cs.regs.get .sp).eval (cs.regs.get .a0).eval (cs.regs.get .a1).eval
      (cs.regs.get .a2).eval (cs.regs.get .a3).eval (cs.regs.get .a4).eval (cs.regs.get .a5).eval
      (cs.regs.get .a6).eval (cs.regs.get .a7).eval (cs.regs.get .t0).eval (cs.regs.get .t1).eval,
     (getCalleeRegs cs.regs, wordRegMeta cs.mem.r0, wordAtIdx 30 cs.mem.r0, wordAtIdx 31 cs.mem.r0,
      cs.mem.r1, cs.mem.r2, isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5))
  obtain ⟨cs1a, st1a, hB1a, hL1a, ⟨hP1a, hR1a, hM1a⟩, hE1a⟩ :=
    symV2_ckpt env tr_fe_to_bytes_pre1 chk_to_bytes_pre1 (cs0 := ⟨PC_FE2625_TO_BYTES, r0, m0⟩) sum1
      (⟨0x6000f148#32, spF + 0#32, inW 0, inW 9, inW 1, inW 2, inW 3, inW 4, inW 5, inW 6, inW 7,
        inW 8⟩,
       ({ rfCalleeRegs rf0 with s0 := 0#32 + pOut }, some (spF, 32), rf0.X8, ra,
        CryptoRegionV2.word pIn 10 inW, CryptoRegionV2.byte pOut 32 outInit, true, true, true))
      ⟨hPc, hAg0, hM0⟩ rfl
  have h1ah := congrArg Prod.fst hE1a; have h1ab := congrArg Prod.snd hE1a
  obtain ⟨fW1a, hfW1a⟩ := exists_word_of_meta (congrArg (fun t => t.2.1) h1ab)
  have hm1aEq : cs1a.mem = ⟨.word spF 32 fW1a, .word pIn 10 inW, .byte pOut 32 outInit,
      .empty, .empty, .empty⟩ := by
    have hr1 : cs1a.mem.r1 = .word pIn 10 inW := congrArg (fun t => t.2.2.2.2.1) h1ab
    have hr2 : cs1a.mem.r2 = .byte pOut 32 outInit := congrArg (fun t => t.2.2.2.2.2.1) h1ab
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2.1) h1ab)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2.2.1) h1ab)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2.2.2) h1ab)
    cases hm : cs1a.mem; simp only [hm] at hfW1a hr1 hr2 hr3 hr4 hr5
    rw [hfW1a, hr1, hr2, hr3, hr4, hr5]
  have h1aW30 : fW1a 30 = rf0.X8 := by
    have h := congrArg (fun t => t.2.2.1) h1ab; dsimp only [sum1] at h; rw [hfW1a] at h; exact h
  have h1aW31 : fW1a 31 = ra := by
    have h := congrArg (fun t => t.2.2.2.1) h1ab; dsimp only [sum1] at h; rw [hfW1a] at h; exact h
  have h1aCal : rfCalleeRegs st1a.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } := by
    have hc := calleeRegs_rf_eq hR1a (congrArg Prod.fst h1ab)
    dsimp only at hc; rw [BitVec.zero_add] at hc; exact hc
  -- 1b. tr_fe_to_bytes_pre2a (10 insns: first 10 zero-ext stores for limbs 0..4)
  let m1a : CryptoMemV2 :=
    ⟨.word spF 32 fW1a, .word pIn 10 inW, .byte pOut 32 outInit, .empty, .empty, .empty⟩
  let r1a := mkCryptoRegsV2 st1a.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.a0, .val (inW 0)), (.a1, .val (inW 9)), (.a2, .val (inW 1)),
     (.a3, .val (inW 2)), (.a4, .val (inW 3)), (.a5, .val (inW 4)), (.a6, .val (inW 5)),
     (.a7, .val (inW 6)), (.t0, .val (inW 7)), (.t1, .val (inW 8))]
  have hAg1a : r1a.agrees m1a st1a.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR1a .sp).1.trans (congrArg Pre1Ckpt.sp h1ah), rfl⟩
    · exact ⟨Reg.noConfusion, (hR1a .a0).1.trans (congrArg Pre1Ckpt.a0 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a1).1.trans (congrArg Pre1Ckpt.a1 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a2).1.trans (congrArg Pre1Ckpt.a2 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a3).1.trans (congrArg Pre1Ckpt.a3 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a4).1.trans (congrArg Pre1Ckpt.a4 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a5).1.trans (congrArg Pre1Ckpt.a5 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a6).1.trans (congrArg Pre1Ckpt.a6 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .a7).1.trans (congrArg Pre1Ckpt.a7 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .t0).1.trans (congrArg Pre1Ckpt.t0 h1ah), trivial⟩
    · exact ⟨Reg.noConfusion, (hR1a .t1).1.trans (congrArg Pre1Ckpt.t1 h1ah), trivial⟩
  let sum2a (cs : CryptoSymStateV2) : Pre1Ckpt × Words12 ×
      (CalleeRegs × Option (BitVec 32 × Nat) × CryptoRegionV2 × CryptoRegionV2 ×
        Bool × Bool × Bool) :=
    (⟨cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
      (cs.regs.get .a5).eval, (cs.regs.get .a6).eval, (cs.regs.get .a7).eval,
      (cs.regs.get .t0).eval, (cs.regs.get .t1).eval⟩,
     ⟨wordAtIdx 10 cs.mem.r0, wordAtIdx 11 cs.mem.r0, wordAtIdx 12 cs.mem.r0,
      wordAtIdx 13 cs.mem.r0, wordAtIdx 14 cs.mem.r0, wordAtIdx 15 cs.mem.r0,
      wordAtIdx 16 cs.mem.r0, wordAtIdx 17 cs.mem.r0, wordAtIdx 18 cs.mem.r0,
      wordAtIdx 19 cs.mem.r0, wordAtIdx 30 cs.mem.r0, wordAtIdx 31 cs.mem.r0⟩,
     (getCalleeRegs cs.regs, wordRegMeta cs.mem.r0, cs.mem.r1, cs.mem.r2,
      isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5))
  obtain ⟨cs1b, st1b, hB1b, hL1b, ⟨hP1b, hR1b, hM1b⟩, hE1b⟩ :=
    symV2_ckpt env tr_fe_to_bytes_pre2a chk_to_bytes_pre2a (cs0 := ⟨0x6000f148#32, r1a, m1a⟩)
      sum2a
      (⟨0x6000f15c#32, spF + 0#32, inW 0, inW 9, inW 1, inW 2, inW 3, inW 4, inW 5, inW 6, inW 7,
        inW 8⟩,
       ⟨inW 0, 0#32, inW 1, 0#32, inW 2, 0#32, inW 3, 0#32, inW 4, 0#32, fW1a 30, fW1a 31⟩,
       (rfCalleeRegs st1a.mach.data.regs, some (spF, 32), CryptoRegionV2.word pIn 10 inW,
        CryptoRegionV2.byte pOut 32 outInit, true, true, true))
      ⟨hP1a.trans (congrArg pc64 (congrArg Pre1Ckpt.pc h1ah)),
       hAg1a, mem_matches_cast hm1aEq hM1a⟩ rfl
  have h2ah := congrArg Prod.fst hE1b
  have h2aw := congrArg (fun t => t.2.1) hE1b
  have h2am := congrArg (fun t => t.2.2) hE1b
  obtain ⟨fW1b, hfW1b⟩ := exists_word_of_meta (congrArg (fun t => t.2.1) h2am)
  have hm1bEq : cs1b.mem = ⟨.word spF 32 fW1b, .word pIn 10 inW, .byte pOut 32 outInit,
      .empty, .empty, .empty⟩ := by
    have hr1 : cs1b.mem.r1 = .word pIn 10 inW := congrArg (fun t => t.2.2.1) h2am
    have hr2 : cs1b.mem.r2 = .byte pOut 32 outInit := congrArg (fun t => t.2.2.2.1) h2am
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.1) h2am)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.1) h2am)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2.2) h2am)
    cases hm : cs1b.mem; simp only [hm] at hfW1b hr1 hr2 hr3 hr4 hr5
    rw [hfW1b, hr1, hr2, hr3, hr4, hr5]
  have hW1bEq : ∀ k, wordAtIdx k cs1b.mem.r0 = fW1b k := fun k => by rw [hfW1b]; rfl
  have h1bCal : rfCalleeRegs st1b.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    (calleeRegs_rf_eq hR1b (congrArg Prod.fst h2am)).trans h1aCal
  exact ⟨st1b, fW1b, hB1a.trans hB1b, hL1b.trans hL1a,
    hP1b.trans (congrArg pc64 (congrArg Pre1Ckpt.pc h2ah)),
    ((hR1b .sp).1.trans (congrArg Pre1Ckpt.sp h2ah)).trans (BitVec.add_zero spF),
    (hR1b .a1).1.trans (congrArg Pre1Ckpt.a1 h2ah),
    (hR1b .a6).1.trans (congrArg Pre1Ckpt.a6 h2ah),
    (hR1b .a7).1.trans (congrArg Pre1Ckpt.a7 h2ah),
    (hR1b .t0).1.trans (congrArg Pre1Ckpt.t0 h2ah),
    (hR1b .t1).1.trans (congrArg Pre1Ckpt.t1 h2ah), h1bCal,
    (hW1bEq 10).symm.trans (congrArg Words12.w0 h2aw),
    (hW1bEq 11).symm.trans (congrArg Words12.w1 h2aw),
    (hW1bEq 12).symm.trans (congrArg Words12.w2 h2aw),
    (hW1bEq 13).symm.trans (congrArg Words12.w3 h2aw),
    (hW1bEq 14).symm.trans (congrArg Words12.w4 h2aw),
    (hW1bEq 15).symm.trans (congrArg Words12.w5 h2aw),
    (hW1bEq 16).symm.trans (congrArg Words12.w6 h2aw),
    (hW1bEq 17).symm.trans (congrArg Words12.w7 h2aw),
    (hW1bEq 18).symm.trans (congrArg Words12.w8 h2aw),
    (hW1bEq 19).symm.trans (congrArg Words12.w9 h2aw),
    ((hW1bEq 30).symm.trans (congrArg Words12.w10 h2aw)).trans h1aW30,
    ((hW1bEq 31).symm.trans (congrArg Words12.w11 h2aw)).trans h1aW31,
    mem_matches_cast hm1bEq hM1b⟩

private theorem fe2625_to_bytes_prologue (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let spF := spBase + 32#32
    let L : Fin 10 → BitVec 64 := fun i => (inW i.val).zeroExtend 64
    ∃ (st1 : MmioState 32) (w1 : Nat → BitVec 32),
      Boot0Steps env 38 st st1 ∧ st1.mmioLog = st.mmioLog ∧
      st1.mach.pc = pc64 PC_FE2625_REDUCE ∧ st1.mach.data.regs.get .sp = spBase + 32#32 ∧
      st1.mach.data.regs.get .a0 = spF ∧ st1.mach.data.regs.get .a1 = spF + 40#32 ∧
      st1.mach.data.regs.get .ra = 0x6000f17c#32 ∧
      rfCalleeRegs st1.mach.data.regs = { rfCalleeRegs st.mach.data.regs with s0 := pOut } ∧
      w1 30 = st.mach.data.regs.X8 ∧ w1 31 = ra ∧
      (∀ i : Fin 10, w1 (10 + 2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, w1 (10 + (2 * i.val + 1)) = u64Hi (L i)) ∧
      (CryptoMemV2.mk (.word spBase 8 stackW) (.word spF 10 w1)
        (.word (spF + 40#32) 20 (fun i => w1 (10 + i))) .empty .empty .empty).Matches
        ((CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆
         (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆ frame) st1.mach.data.dmem := by
  intro spF L
  let rf0 := st.mach.data.regs
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpWrap : spBase.toNat + 160 ≤ 2 ^ 32 := hSpVal.2
  have hSpFNat : spF.toNat = spBase.toNat + 32 :=
    bv32_add_toNat_noWrap spBase 32#32
      (by rw [show (32#32 : BitVec 32).toNat = 32 from rfl]; omega)
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 32 w).Valid := fun _ =>
    ⟨by rw [hSpFNat]; omega, by rw [hSpFNat]; omega⟩
  have hSpCVal : ∀ w, (CryptoRegionV2.word spBase 8 w).Valid := fun _ => ⟨hSpAl, by omega⟩
  let frameC : Mem 32 → Prop := (CryptoRegionV2.word spBase 8 stackW).asSep ⋆ frame
  obtain ⟨st1b, fW1b, hB1ab, hL1ab, hP1b, hSp1b, hA1_1b, hA6_1b, hA7_1b, hT0_1b, hT1_1b, h1bCal,
      h1b10, h1b11, h1b12, h1b13, h1b14, h1b15, h1b16, h1b17, h1b18, h1b19, h1b30, h1b31, hM1b⟩ :=
    fe2625_to_bytes_pro1 env st frame spBase pOut pIn ra stackW inW outInit
      hPc hSp hA0 hA1 hRa hSpVal hOutVal hInVal hMem
  -- 1c. tr_fe_to_bytes_pre2b (14 insns: last 10 zero-ext stores + call fe2625_reduce)
  let m1b : CryptoMemV2 :=
    ⟨.word spF 32 fW1b, .word pIn 10 inW, .byte pOut 32 outInit, .empty, .empty, .empty⟩
  let r1b := mkCryptoRegsV2 st1b.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.a1, .val (inW 9)), (.a6, .val (inW 5)), (.a7, .val (inW 6)),
     (.t0, .val (inW 7)), (.t1, .val (inW 8))]
  have hAg1b : r1b.agrees m1b st1b.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp1b.trans (BitVec.add_zero spF).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA1_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hA6_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hA7_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hT0_1b, trivial⟩
    · exact ⟨Reg.noConfusion, hT1_1b, trivial⟩
  let sumPre (cs : CryptoSymStateV2) : Pre2Hdr × Words12 × Words12 :=
    (⟨cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .ra).eval, getCalleeRegs cs.regs, wordRegMeta cs.mem.r0, cs.mem.r1, cs.mem.r2,
      isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5⟩,
     ⟨wordAtIdx 10 cs.mem.r0, wordAtIdx 11 cs.mem.r0, wordAtIdx 12 cs.mem.r0,
      wordAtIdx 13 cs.mem.r0, wordAtIdx 14 cs.mem.r0, wordAtIdx 15 cs.mem.r0,
      wordAtIdx 16 cs.mem.r0, wordAtIdx 17 cs.mem.r0, wordAtIdx 18 cs.mem.r0,
      wordAtIdx 19 cs.mem.r0, wordAtIdx 30 cs.mem.r0, wordAtIdx 31 cs.mem.r0⟩,
     ⟨wordAtIdx 20 cs.mem.r0, wordAtIdx 21 cs.mem.r0, wordAtIdx 22 cs.mem.r0,
      wordAtIdx 23 cs.mem.r0, wordAtIdx 24 cs.mem.r0, wordAtIdx 25 cs.mem.r0,
      wordAtIdx 26 cs.mem.r0, wordAtIdx 27 cs.mem.r0, wordAtIdx 28 cs.mem.r0,
      wordAtIdx 29 cs.mem.r0, 0#32, 0#32⟩)
  let expPre : Pre2Hdr × Words12 × Words12 :=
    (⟨PC_FE2625_REDUCE, spF + 0#32, spF + 0#32, spF + 40#32, 0x6000f17c#32,
      rfCalleeRegs st1b.mach.data.regs, some (spF, 32), CryptoRegionV2.word pIn 10 inW,
      CryptoRegionV2.byte pOut 32 outInit, true, true, true⟩,
     ⟨fW1b 10, fW1b 11, fW1b 12, fW1b 13, fW1b 14, fW1b 15, fW1b 16, fW1b 17, fW1b 18, fW1b 19,
      fW1b 30, fW1b 31⟩,
     ⟨inW 5, 0#32, inW 6, 0#32, inW 7, 0#32, inW 8, 0#32, inW 9, 0#32, 0#32, 0#32⟩)
  obtain ⟨cs1, st1, hB1c, hL1c, ⟨hP1, hR1, hM1⟩, hE1⟩ :=
    symV2_ckpt env tr_fe_to_bytes_pre2b chk_to_bytes_pre2b (cs0 := ⟨0x6000f15c#32, r1b, m1b⟩)
      sumPre expPre ⟨hP1b, hAg1b, hM1b⟩ rfl
  have hE1h := congrArg Prod.fst hE1
  have hE1a := congrArg (fun t => t.2.1) hE1; have hE1b := congrArg (fun t => t.2.2) hE1
  have h1Pc : st1.mach.pc = pc64 PC_FE2625_REDUCE :=
    hP1.trans (congrArg pc64 (congrArg Pre2Hdr.pc hE1h))
  have h1Sp : st1.mach.data.regs.get .sp = spBase + 32#32 :=
    ((hR1 .sp).1.trans (congrArg Pre2Hdr.sp hE1h)).trans (BitVec.add_zero spF)
  have h1A0 : st1.mach.data.regs.get .a0 = spF :=
    ((hR1 .a0).1.trans (congrArg Pre2Hdr.a0 hE1h)).trans (BitVec.add_zero spF)
  have h1A1 : st1.mach.data.regs.get .a1 = spF + 40#32 :=
    (hR1 .a1).1.trans (congrArg Pre2Hdr.a1 hE1h)
  have h1Ra : st1.mach.data.regs.get .ra = 0x6000f17c#32 :=
    (hR1 .ra).1.trans (congrArg Pre2Hdr.ra hE1h)
  have h1Cal : rfCalleeRegs st1.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    (calleeRegs_rf_eq hR1 (congrArg Pre2Hdr.callee hE1h)).trans h1bCal
  obtain ⟨w1, hw1⟩ := exists_word_of_meta (congrArg Pre2Hdr.r0M hE1h)
  have hm1Eq : cs1.mem = ⟨.word spF 32 w1, .word pIn 10 inW, .byte pOut 32 outInit,
      .empty, .empty, .empty⟩ := by
    have hr1 : cs1.mem.r1 = .word pIn 10 inW := congrArg Pre2Hdr.r1 hE1h
    have hr2 : cs1.mem.r2 = .byte pOut 32 outInit := congrArg Pre2Hdr.r2 hE1h
    have hr3 := eq_empty_of_isEmptyReg (congrArg Pre2Hdr.ok3 hE1h)
    have hr4 := eq_empty_of_isEmptyReg (congrArg Pre2Hdr.ok4 hE1h)
    have hr5 := eq_empty_of_isEmptyReg (congrArg Pre2Hdr.ok5 hE1h)
    cases hm : cs1.mem; simp only [hm] at hw1 hr1 hr2 hr3 hr4 hr5
    rw [hw1, hr1, hr2, hr3, hr4, hr5]
  have hW1Eq : ∀ k, wordAtIdx k cs1.mem.r0 = w1 k := fun k => by rw [hw1]; rfl
  have hW30 : w1 30 = rf0.X8 := ((hW1Eq 30).symm.trans (congrArg Words12.w10 hE1a)).trans h1b30
  have hW31 : w1 31 = ra := ((hW1Eq 31).symm.trans (congrArg Words12.w11 hE1a)).trans h1b31
  have hInLo : ∀ i : Fin 10, w1 (10 + 2 * i.val) = u64Lo (L i) :=
    fin10_cases
      (((hW1Eq 10).symm.trans (congrArg Words12.w0 hE1a)).trans (h1b10.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 12).symm.trans (congrArg Words12.w2 hE1a)).trans (h1b12.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 14).symm.trans (congrArg Words12.w4 hE1a)).trans (h1b14.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 16).symm.trans (congrArg Words12.w6 hE1a)).trans (h1b16.trans (u64Lo_zext32 _).symm))
      (((hW1Eq 18).symm.trans (congrArg Words12.w8 hE1a)).trans (h1b18.trans (u64Lo_zext32 _).symm))
      ((hW1Eq 20).symm.trans ((congrArg Words12.w0 hE1b).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 22).symm.trans ((congrArg Words12.w2 hE1b).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 24).symm.trans ((congrArg Words12.w4 hE1b).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 26).symm.trans ((congrArg Words12.w6 hE1b).trans (u64Lo_zext32 _).symm))
      ((hW1Eq 28).symm.trans ((congrArg Words12.w8 hE1b).trans (u64Lo_zext32 _).symm))
  have hInHi : ∀ i : Fin 10, w1 (10 + (2 * i.val + 1)) = u64Hi (L i) :=
    fin10_cases
      (((hW1Eq 11).symm.trans (congrArg Words12.w1 hE1a)).trans (h1b11.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 13).symm.trans (congrArg Words12.w3 hE1a)).trans (h1b13.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 15).symm.trans (congrArg Words12.w5 hE1a)).trans (h1b15.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 17).symm.trans (congrArg Words12.w7 hE1a)).trans (h1b17.trans (u64Hi_zext32 _).symm))
      (((hW1Eq 19).symm.trans (congrArg Words12.w9 hE1a)).trans (h1b19.trans (u64Hi_zext32 _).symm))
      ((hW1Eq 21).symm.trans ((congrArg Words12.w1 hE1b).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 23).symm.trans ((congrArg Words12.w3 hE1b).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 25).symm.trans ((congrArg Words12.w5 hE1b).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 27).symm.trans ((congrArg Words12.w7 hE1b).trans (u64Hi_zext32 _).symm))
      ((hW1Eq 29).symm.trans ((congrArg Words12.w9 hE1b).trans (u64Hi_zext32 _).symm))
  have hRedSep : (CryptoMemV2.mk (.word spBase 8 stackW) (.word spF 10 w1)
      (.word (spF + 40#32) 20 (fun i => w1 (10 + i))) .empty .empty .empty).Matches
      ((CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep ⋆
       (CryptoRegionV2.word pIn 10 inW).asSep ⋆
       (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆ frame) st1.mach.data.dmem := by
    have hm := (cryptoMemV2_mk3_unmatch (mem_matches_cast hm1Eq hM1)).2.2.2
    rw [wordRegionV2_split_at spF 10 22 w1 (by decide),
        wordRegionV2_split_at (spF + 40#32) 20 2 (fun i => w1 (10 + i)) (by decide)] at hm
    have hOff120 : (spF + 40#32) + BitVec.ofNat 32 (4 * 20) = spF + 120#32 := by
      rw [BitVec.add_assoc]; rfl
    rw [hOff120] at hm
    rw [wordRegionV2_congr (spF + 120#32) 2 (fun i => w1 (10 + (20 + i)))
      (fun i => w1 (30 + i)) (fun i _ => congrArg w1 (by omega))] at hm
    have hV10 : (CryptoRegionV2.word spF 10 w1).Valid := ⟨(hSpFVal w1).1, by rw [hSpFNat]; omega⟩
    have hV20 : (CryptoRegionV2.word (spF + 40#32) 20 (fun i => w1 (10 + i))).Valid := by
      have hN : (spF + 40#32).toNat = spBase.toNat + 72 := by
        rw [bv32_add_toNat_noWrap _ _
              (by rw [hSpFNat, show (40#32 : BitVec 32).toNat = 40 from rfl]; omega),
            hSpFNat]; rfl
      exact ⟨by rw [hN]; omega, by rw [hN]; omega⟩
    apply cryptoMemV2_mk3_matches (hSpCVal stackW) hV10 hV20
    simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
    let S := (CryptoRegionV2.word spBase 8 stackW).asSep
    let A := (CryptoRegionV2.word spF 10 w1).asSep
    let B := (CryptoRegionV2.word (spF + 40#32) 20 (fun i => w1 (10 + i))).asSep
    let C := (CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep
    let D := (CryptoRegionV2.word pIn 10 inW).asSep
    let E := (CryptoRegionV2.byte pOut 32 outInit).asSep
    change (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (S ⋆ frame)))))) st1.mach.data.dmem at hm
    change (S ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ frame)))))) st1.mach.data.dmem
    rw [Std.ExtHashMap.sep_comm_l E S, Std.ExtHashMap.sep_comm_l D S,
        Std.ExtHashMap.sep_comm_l C S, Std.ExtHashMap.sep_comm_l B S,
        Std.ExtHashMap.sep_comm_l A S] at hm
    exact hm
  exact ⟨st1, w1, hB1ab.trans hB1c, hL1c.trans hL1ab,
    h1Pc, h1Sp, h1A0, h1A1, h1Ra, h1Cal, hW30, hW31, hInLo, hInHi, hRedSep⟩

private theorem fe2625_to_bytes_pre_reduce (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    let spF := spBase + 32#32
    ∃ (st2 : MmioState 32) (stackW2 spPost hW : Nat → BitVec 32),
      Boot0Steps env 216 st st2 ∧ st2.mmioLog = st.mmioLog ∧
      st2.mach.pc = pc64 0x6000f17c#32 ∧ st2.mach.data.regs.get .sp = spF ∧
      rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs st.mach.data.regs with s0 := pOut } ∧
      (∀ i < 10, spPost i = hW i) ∧ spPost 30 = st.mach.data.regs.X8 ∧ spPost 31 = ra ∧
      (∀ i < 10, (hW i).toNat < 2 ^ 26) ∧ (hW 9).toNat < 2 ^ 25 ∧
      fe2625Val (fun i => hW i.val) % p25519 = fe2625Val (fun i => inW i.val) % p25519 ∧
      (CryptoMemV2.mk (.word spF 32 spPost) (.byte pOut 32 outInit)
        .empty .empty .empty .empty).Matches
        ((CryptoRegionV2.word spBase 8 stackW2).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) st2.mach.data.dmem := by
  intro spF
  let rf0 := st.mach.data.regs
  let L : Fin 10 → BitVec 64 := fun i => (inW i.val).zeroExtend 64
  have hSpAl : spBase.toNat % 4 = 0 := hSpVal.1
  have hSpWrap : spBase.toNat + 160 ≤ 2 ^ 32 := hSpVal.2
  have hSpFNat : spF.toNat = spBase.toNat + 32 :=
    bv32_add_toNat_noWrap spBase 32#32
      (by rw [show (32#32 : BitVec 32).toNat = 32 from rfl]; omega)
  have hSpFVal : ∀ w, (CryptoRegionV2.word spF 32 w).Valid := fun _ =>
    ⟨by rw [hSpFNat]; omega, by rw [hSpFNat]; omega⟩
  obtain ⟨st1, w1, hB1, hL1, h1Pc, h1Sp, h1A0, h1A1, h1Ra, h1Cal, hW30, hW31, hInLo, hInHi,
      hRedSep⟩ := fe2625_to_bytes_prologue env st frame spBase pOut pIn ra stackW inW outInit
    hPc hSp hA0 hA1 hRa hSpVal hOutVal hInVal hMem
  obtain ⟨st2, stackW2, hW, inW2, hB2, hL2, h2Pc, h2Sp, h2S07, hM2V1, _, h2Mod, h2Bnd⟩ :=
    bao1xBoot0_fe2625_reduce_mod_p25519 env st1 _ spBase spF (spF + 40#32) stackW w1
      (fun i => w1 (10 + i)) L 0x6000f17c#32 h1Pc h1Sp h1A0 h1A1 h1Ra (by decide)
      hInLo hInHi (fun i => by rw [zext64_toNat]; exact Nat.lt_trans (inW i.val).isLt (by decide))
      (cryptoMemV2_eq_v1_word3.mpr hRedSep)
  have hM2V2 := cryptoMemV2_eq_v1_word3.mp hM2V1
  obtain ⟨_, h2Bnd9, h2S8, h2S9, h2S10, h2S11⟩ := fe2625_reduce_tight_and_s8_11 env st1 st2 _
    spBase spF (spF + 40#32) 0x6000f17c#32 stackW w1 (fun i => w1 (10 + i)) stackW2 hW inW2
    h1Pc h1Sp h1A0 h1A1 h1Ra (by decide) hRedSep hB2 h2Bnd hM2V2
  have h2Cal : rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } := by
    have hEq21 : rfCalleeRegs st2.mach.data.regs = rfCalleeRegs st1.mach.data.regs := by
      unfold rfCalleeRegs
      change CalleeRegs.mk (st2.mach.data.regs.get .s0) (st2.mach.data.regs.get .s1)
        (st2.mach.data.regs.get .s2) (st2.mach.data.regs.get .s3) (st2.mach.data.regs.get .s4)
        (st2.mach.data.regs.get .s5) (st2.mach.data.regs.get .s6) (st2.mach.data.regs.get .s7)
        (st2.mach.data.regs.get .s8) (st2.mach.data.regs.get .s9) (st2.mach.data.regs.get .s10)
        (st2.mach.data.regs.get .s11) = _
      rw [h2S07 .s0 (by simp), h2S07 .s1 (by simp), h2S07 .s2 (by simp), h2S07 .s3 (by simp),
          h2S07 .s4 (by simp), h2S07 .s5 (by simp), h2S07 .s6 (by simp), h2S07 .s7 (by simp),
          h2S8, h2S9, h2S10, h2S11]; rfl
    exact hEq21.trans h1Cal
  let spPost : Nat → BitVec 32 := fun i =>
    if i < 10 then hW i else if i < 30 then inW2 (i - 10) else w1 i
  have hM2 : (CryptoMemV2.mk (.word spF 32 spPost) (.byte pOut 32 outInit)
      .empty .empty .empty .empty).Matches
      ((CryptoRegionV2.word spBase 8 stackW2).asSep ⋆
       (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) st2.mach.data.dmem := by
    apply cryptoMemV2_mk2_matches (hSpFVal spPost) hOutVal
    have hm := (cryptoMemV2_mk3_unmatch hM2V2).2.2.2
    have hC0 := wordRegionV2_congr spF 10 spPost hW (fun i hi => by dsimp only [spPost]; simp [hi])
    have hC1 := wordRegionV2_congr (spF + 40#32) 20 (fun i => spPost (10 + i)) inW2 (fun i hi => by
      dsimp only [spPost]; simp [show ¬(10 + i < 10) by omega, show 10 + i < 30 by omega])
    have hC2 := wordRegionV2_congr (spF + 120#32) 2 (fun i => spPost (10 + (20 + i)))
      (fun i => w1 (30 + i)) (fun i hi => by
        dsimp only [spPost]; rw [show 10 + (20 + i) = 30 + i by omega]
        simp [show ¬(30 + i < 10) by omega, show ¬(30 + i < 30) by omega])
    have hRe : (CryptoRegionV2.word spF 32 spPost).asSep =
        (CryptoRegionV2.word spF 10 hW).asSep ⋆
        (CryptoRegionV2.word (spF + 40#32) 20 inW2).asSep ⋆
        (CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep := by
      have hOff120 : (spF + 40#32) + BitVec.ofNat 32 (4 * 20) = spF + 120#32 := by
        rw [BitVec.add_assoc]; rfl
      rw [wordRegionV2_split_at spF 10 22 spPost (by decide),
          wordRegionV2_split_at (spF + 40#32) 20 2 (fun i => spPost (10 + i)) (by decide),
          hOff120, ← Std.ExtHashMap.sep_assoc, hC0, hC1, hC2]
    rw [hRe]; simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
    let S := (CryptoRegionV2.word spBase 8 stackW2).asSep
    let A := (CryptoRegionV2.word spF 10 hW).asSep
    let B := (CryptoRegionV2.word (spF + 40#32) 20 inW2).asSep
    let C := (CryptoRegionV2.word (spF + 120#32) 2 (fun i => w1 (30 + i))).asSep
    let D := (CryptoRegionV2.word pIn 10 inW).asSep
    let E := (CryptoRegionV2.byte pOut 32 outInit).asSep
    change (S ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ frame)))))) st2.mach.data.dmem at hm
    change (A ⋆ (B ⋆ (C ⋆ (E ⋆ (S ⋆ (D ⋆ frame)))))) st2.mach.data.dmem
    rw [Std.ExtHashMap.sep_comm_l S A, Std.ExtHashMap.sep_comm_l S B,
        Std.ExtHashMap.sep_comm_l S C, Std.ExtHashMap.sep_comm_l D E,
        Std.ExtHashMap.sep_comm_l S E] at hm
    exact hm
  have hVal64Eq : fe2625Val64 L = fe2625Val (fun i => inW i.val) := by
    unfold fe2625Val64 fe2625Val; dsimp only [L]; simp only [zext64_toNat]
  exact ⟨st2, stackW2, spPost, hW, hB1.trans hB2, hL2.trans hL1, h2Pc, h2Sp, h2Cal,
    fun i hi => by dsimp only [spPost]; simp [hi],
    by dsimp only [spPost]; simp; exact hW30, by dsimp only [spPost]; simp; exact hW31,
    h2Bnd, h2Bnd9, h2Mod.trans (congrArg (· % p25519) hVal64Eq), hM2⟩

private theorem fe2625_to_bytes_post_pack (env : MmioEnv 32)
    (st2 : MmioState 32) (frame2 : Mem 32 → Prop)
    (spF pOut ra : BitVec 32) (rf0 : RegFile 32)
    (spPost hW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (h2Pc : st2.mach.pc = pc64 0x6000f17c#32)
    (h2Sp : st2.mach.data.regs.get .sp = spF)
    (h2Cal : rfCalleeRegs st2.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut })
    (hRaAl : ra.toNat % 2 = 0)
    (hPostH : ∀ i < 10, spPost i = hW i) (hPost30 : spPost 30 = rf0.X8) (hPost31 : spPost 31 = ra)
    (h2Bnd : ∀ i < 10, (hW i).toNat < 2 ^ 26) (h2Bnd9 : (hW 9).toNat < 2 ^ 25)
    (hM2 : (CryptoMemV2.mk (.word spF 32 spPost) (.byte pOut 32 outInit)
      .empty .empty .empty .empty).Matches frame2 st2.mach.data.dmem) :
    ∃ (st6 : MmioState 32) (outB : Nat → UInt8),
      Boot0Steps env 142 st2 st6 ∧ st6.mmioLog = st2.mmioLog ∧ st6.mach.pc = pc64 ra ∧
      st6.mach.data.regs.get .sp = spF + 128#32 ∧
      (∀ r ∈ rvCalleeSaved, st6.mach.data.regs.get r = rf0.get r) ∧
      (st6.mach.data.dmem =⋆
        (CryptoRegionV2.word spF 32 spPost).asSep ⋆
        (CryptoRegionV2.byte pOut 32 outB).asSep ⋆ frame2) ∧
      leBytesToNat ((List.range 32).map outB) = fe2625Val (fun i => hW i.val) % p25519 ∧
      leBytesToNat ((List.range 32).map outB) < p25519 := by
  let m2 : CryptoMemV2 :=
    ⟨.word spF 32 spPost, .byte pOut 32 outInit, .empty, .empty, .empty, .empty⟩
  have h2S0 : st2.mach.data.regs.get .s0 = pOut := congrArg CalleeRegs.s0 h2Cal
  let h0 := hW 0; let h1 := hW 1; let h2 := hW 2; let h3 := hW 3; let h4 := hW 4
  let h5 := hW 5; let h6 := hW 6; let h7 := hW 7; let h8 := hW 8; let h9 := hW 9
  let q := (((((((((((((((((((h0 + 19#32) >>> 26) + h1) >>> 25) + h2) >>> 26) + h3) >>> 25)
    + h4) >>> 26) + h5) >>> 25) + h6) >>> 26) + h7) >>> 25) + h8) >>> 26) + h9) >>> 25
  let c0 := q * 19#32 + h0; let c1 := h1 + (c0 >>> 26); let c2 := h2 + (c1 >>> 25)
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .ptr 0 spF 0#32), (.s0, .ptr 1 pOut 0#32)]
  have hAg2 : r2.agrees m2 st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨Reg.noConfusion, h2Sp.trans (BitVec.add_zero spF).symm, rfl⟩
    · exact ⟨Reg.noConfusion, h2S0.trans (BitVec.add_zero pOut).symm, rfl⟩
  let sumQ (cs : CryptoSymStateV2) : ToBytesQCkpt × ToBytesQCkpt2 :=
    (⟨cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .a0).eval, (cs.regs.get .a1).eval,
      (cs.regs.get .a2).eval, (cs.regs.get .a3).eval, (cs.regs.get .a4).eval,
      (cs.regs.get .a5).eval, (cs.regs.get .a6).eval, (cs.regs.get .a7).eval,
      (cs.regs.get .t0).eval, (cs.regs.get .t1).eval⟩,
     ⟨(cs.regs.get .t2).eval, (cs.regs.get .t3).eval, getCalleeRegs cs.regs, cs.mem⟩)
  let expQ : ToBytesQCkpt × ToBytesQCkpt2 :=
    (⟨0x6000f1de#32, spF + 0#32, h3, c0, c2, c1, (c1 <<< 2) ||| ((c0 <<< 6) >>> 30), c0 >>> 8,
      h9, h8, h7, h6⟩, ⟨h5, h4, { rfCalleeRegs rf0 with s0 := pOut }, m2⟩)
  obtain ⟨_, st3, hB3, hL3, ⟨hP3, hR3, hM3⟩, hE3⟩ :=
    symV2_ckpt env tr_fe_to_bytes_q chk_to_bytes_q (cs0 := ⟨0x6000f17c#32, r2, m2⟩)
      sumQ expQ ⟨h2Pc, hAg2, hM2⟩ (by
        let p0 := spPost 0; let p1 := spPost 1; let p2 := spPost 2; let p3 := spPost 3
        let p4 := spPost 4; let p5 := spPost 5; let p6 := spPost 6; let p7 := spPost 7
        let p8 := spPost 8; let p9 := spPost 9
        let qp := (((((((((((((((((((p0 + 19#32) >>> 26) + p1) >>> 25) + p2) >>> 26) + p3) >>> 25)
          + p4) >>> 26) + p5) >>> 25) + p6) >>> 26) + p7) >>> 25) + p8) >>> 26) + p9) >>> 25
        let cp0 := qp * 19#32 + p0; let cp1 := p1 + (cp0 >>> 26); let cp2 := p2 + (cp1 >>> 25)
        have hRunQ : (cryptoSymTraceV2 tr_fe_to_bytes_q ⟨0x6000f17c#32, r2, m2⟩).map sumQ =
            some (⟨0x6000f1de#32, spF +
              0#32, p3, cp0, cp2, cp1, (cp1 <<< 2) ||| ((cp0 <<< 6) >>> 30),
                   cp0 >>> 8, p9, p8, p7, p6⟩,
                  ⟨p5, p4, { rfCalleeRegs st2.mach.data.regs with s0 := pOut + 0#32 }, m2⟩) := rfl
        rw [hRunQ, h2Cal, BitVec.add_zero pOut]
        dsimp only [expQ, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, qp, cp0, cp1, cp2,
                    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, q, c0, c1, c2]
        rw [hPostH 0 (by decide), hPostH 1 (by decide), hPostH 2 (by decide), hPostH 3 (by decide),
            hPostH 4 (by decide), hPostH 5 (by decide), hPostH 6 (by decide), hPostH 7 (by decide),
            hPostH 8 (by decide), hPostH 9 (by decide)])
  have hE3a := congrArg Prod.fst hE3; have hE3b := congrArg Prod.snd hE3
  have h3Pc : st3.mach.pc = pc64 0x6000f1de#32 :=
    hP3.trans (congrArg pc64 (congrArg ToBytesQCkpt.pc hE3a))
  have h3M : m2.Matches frame2 st3.mach.data.dmem :=
    mem_matches_cast (congrArg ToBytesQCkpt2.mem hE3b) hM3
  have h3Cal : rfCalleeRegs st3.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    calleeRegs_rf_eq hR3 (congrArg ToBytesQCkpt2.callee hE3b)
  let c3 := h3 + (c2 >>> 26); let c4 := (c3 >>> 25) + h4
  let c5 := (c4 >>> 26) + h5; let c6 := (c5 >>> 25) + h6
  let r3 := mkCryptoRegsV2 st3.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.s0, .ptr 1 pOut 0#32), (.a0, .val h3), (.a1, .val c0),
     (.a2, .val c2), (.a3, .val c1), (.a4, .val ((c1 <<< 2) ||| ((c0 <<< 6) >>> 30))),
     (.a5, .val (c0 >>> 8)), (.a6, .val h9), (.a7, .val h8), (.t0, .val h7), (.t1, .val h6),
     (.t2, .val h5), (.t3, .val h4)]
  have hAg3 : r3.agrees m2 st3.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR3 .sp).1.trans (congrArg ToBytesQCkpt.sp hE3a), rfl⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s0 h3Cal).trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, (hR3 .a0).1.trans (congrArg ToBytesQCkpt.a0 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a1).1.trans (congrArg ToBytesQCkpt.a1 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a2).1.trans (congrArg ToBytesQCkpt.a2 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a3).1.trans (congrArg ToBytesQCkpt.a3 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a4).1.trans (congrArg ToBytesQCkpt.a4 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a5).1.trans (congrArg ToBytesQCkpt.a5 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a6).1.trans (congrArg ToBytesQCkpt.a6 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .a7).1.trans (congrArg ToBytesQCkpt.a7 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t0).1.trans (congrArg ToBytesQCkpt.t0 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t1).1.trans (congrArg ToBytesQCkpt.t1 hE3a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t2).1.trans (congrArg ToBytesQCkpt2.t2 hE3b), trivial⟩
    · exact ⟨Reg.noConfusion, (hR3 .t3).1.trans (congrArg ToBytesQCkpt2.t3 hE3b), trivial⟩
  let expLo0 : Bytes8 :=
    ⟨UInt8.ofBitVec (c0.setWidth 8), UInt8.ofBitVec ((c0 >>> 8).setWidth 8),
     UInt8.ofBitVec ((c0 >>> 16).setWidth 8),
     UInt8.ofBitVec (((c1 <<< 2) ||| ((c0 <<< 6) >>> 30)).setWidth 8),
     UInt8.ofBitVec ((c1 >>> 6).setWidth 8), UInt8.ofBitVec ((c1 >>> 14).setWidth 8),
     UInt8.ofBitVec ((((c1 <<< 7) >>> 29) ||| (c2 <<< 3)).setWidth 8),
     UInt8.ofBitVec ((c2 >>> 5).setWidth 8)⟩
  let expLo1 : Bytes8 :=
    ⟨UInt8.ofBitVec ((c2 >>> 13).setWidth 8),
     UInt8.ofBitVec ((((c2 <<< 6) >>> 27) ||| (c3 <<< 5)).setWidth 8),
     UInt8.ofBitVec ((c3 >>> 3).setWidth 8), UInt8.ofBitVec ((c3 >>> 11).setWidth 8),
     UInt8.ofBitVec ((((c3 <<< 7) >>> 26) ||| (c4 <<< 6)).setWidth 8),
     UInt8.ofBitVec ((c4 >>> 2).setWidth 8), UInt8.ofBitVec ((c4 >>> 10).setWidth 8),
     UInt8.ofBitVec ((c4 >>> 18).setWidth 8)⟩
  let sumPk1 (cs : CryptoSymStateV2) :=
    (ToBytesPk1Ckpt.mk cs.pc (cs.regs.get .sp).eval (cs.regs.get .a0).eval (cs.regs.get .a1).eval
      (cs.regs.get .a2).eval (cs.regs.get .a3).eval (cs.regs.get .a6).eval (cs.regs.get .a7).eval
      (cs.regs.get .t0).eval (getCalleeRegs cs.regs) (getBytes8 0 cs.mem.r1)
        (getBytes8 8 cs.mem.r1),
     (cs.mem.r0, byteRegMeta cs.mem.r1, isEmptyReg cs.mem.r2, isEmptyReg cs.mem.r3,
      isEmptyReg cs.mem.r4, isEmptyReg cs.mem.r5))
  obtain ⟨cs4, st4, hB4, hL4, ⟨hP4, hR4, hM4⟩, hE4⟩ :=
    symV2_ckpt env tr_fe_to_bytes_pk1 chk_to_bytes_pk1 (cs0 := ⟨0x6000f1de#32, r3, m2⟩)
      sumPk1
      (⟨0x6000f282#32, spF + 0#32, c6, c5, (c5 <<< 7) >>> 31, c6 >>> 26, h9, h8, h7,
        { rfCalleeRegs rf0 with s0 := pOut }, expLo0, expLo1⟩,
       (.word spF 32 spPost, some (pOut, 32), true, true, true, true))
      ⟨h3Pc, hAg3, h3M⟩ (by
        have hRun1 : (cryptoSymTraceV2 tr_fe_to_bytes_pk1 ⟨0x6000f1de#32, r3, m2⟩).map sumPk1 =
            some (⟨0x6000f282#32, spF + 0#32, c6, c5, (c5 <<< 7) >>> 31, c6 >>> 26, h9, h8, h7,
                   { rfCalleeRegs st3.mach.data.regs with s0 := pOut + 0#32 }, expLo0, expLo1⟩,
                  (.word spF 32 spPost, some (pOut, 32), true, true, true, true)) := rfl
        rw [hRun1, h3Cal, BitVec.add_zero pOut])
  have hE4a := congrArg Prod.fst hE4; have hE4b := congrArg Prod.snd hE4
  obtain ⟨b4, hb4⟩ := exists_byte_of_meta (congrArg (fun t => t.2.1) hE4b)
  have hm4Eq : cs4.mem = ⟨.word spF 32 spPost, .byte pOut 32 b4, .empty, .empty, .empty,
    .empty⟩ := by
    have hr0 : cs4.mem.r0 = .word spF 32 spPost := congrArg Prod.fst hE4b
    have hr2 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.1) hE4b)
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.1) hE4b)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.1) hE4b)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2.2) hE4b)
    cases hm : cs4.mem; simp only [hm] at hr0 hb4 hr2 hr3 hr4 hr5
    rw [hr0, hb4, hr2, hr3, hr4, hr5]
  have h4Lo0 : getBytes8 0 (.byte pOut 32 b4) = expLo0 := by
    rw [← hb4]; exact congrArg ToBytesPk1Ckpt.lo0 hE4a
  have h4Lo1 : getBytes8 8 (.byte pOut 32 b4) = expLo1 := by
    rw [← hb4]; exact congrArg ToBytesPk1Ckpt.lo1 hE4a
  have h4Cal : rfCalleeRegs st4.mach.data.regs = { rfCalleeRegs rf0 with s0 := pOut } :=
    calleeRegs_rf_eq hR4 (congrArg ToBytesPk1Ckpt.callee hE4a)
  let c7 := (c6 >>> 26) + h7; let c8 := (c7 >>> 25) + h8; let c9 := (c8 >>> 26) + h9
  let m4 : CryptoMemV2 := ⟨.word spF 32 spPost, .byte pOut 32 b4, .empty, .empty, .empty, .empty⟩
  let r4 := mkCryptoRegsV2 st4.mach.data.regs
    [(.sp, .ptr 0 spF 0#32), (.s0, .ptr 1 pOut 0#32), (.a0, .val c6), (.a1, .val c5),
     (.a2, .val ((c5 <<< 7) >>> 31)), (.a3, .val (c6 >>> 26)), (.a6, .val h9), (.a7, .val h8),
     (.t0, .val h7)]
  have hAg4 : r4.agrees m4 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hR4 .sp).1.trans (congrArg ToBytesPk1Ckpt.sp hE4a), rfl⟩
    · exact ⟨Reg.noConfusion, (congrArg CalleeRegs.s0 h4Cal).trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, (hR4 .a0).1.trans (congrArg ToBytesPk1Ckpt.a0 hE4a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a1).1.trans (congrArg ToBytesPk1Ckpt.a1 hE4a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a2).1.trans (congrArg ToBytesPk1Ckpt.a2 hE4a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a3).1.trans (congrArg ToBytesPk1Ckpt.a3 hE4a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a6).1.trans (congrArg ToBytesPk1Ckpt.a6 hE4a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .a7).1.trans (congrArg ToBytesPk1Ckpt.a7 hE4a), trivial⟩
    · exact ⟨Reg.noConfusion, (hR4 .t0).1.trans (congrArg ToBytesPk1Ckpt.t0 hE4a), trivial⟩
  let expHi0 : Bytes8 :=
    ⟨UInt8.ofBitVec (c5.setWidth 8), UInt8.ofBitVec ((c5 >>> 8).setWidth 8),
     UInt8.ofBitVec ((c5 >>> 16).setWidth 8),
     UInt8.ofBitVec ((((c5 <<< 7) >>> 31) ||| (c6 <<< 1)).setWidth 8),
     UInt8.ofBitVec ((c6 >>> 7).setWidth 8), UInt8.ofBitVec ((c6 >>> 15).setWidth 8),
     UInt8.ofBitVec ((((c6 <<< 6) >>> 29) ||| (c7 <<< 3)).setWidth 8),
     UInt8.ofBitVec ((c7 >>> 5).setWidth 8)⟩
  let expHi1 : Bytes8 :=
    ⟨UInt8.ofBitVec ((c7 >>> 13).setWidth 8),
     UInt8.ofBitVec ((((c7 <<< 7) >>> 28) ||| (c8 <<< 4)).setWidth 8),
     UInt8.ofBitVec ((c8 >>> 4).setWidth 8), UInt8.ofBitVec ((c8 >>> 12).setWidth 8),
     UInt8.ofBitVec (((c9 <<< 6) ||| ((c8 <<< 6) >>> 26)).setWidth 8),
     UInt8.ofBitVec ((c9 >>> 2).setWidth 8), UInt8.ofBitVec ((c9 >>> 10).setWidth 8),
     UInt8.ofBitVec (((c9 <<< 7) >>> 25).setWidth 8)⟩
  let sumPk2 (cs : CryptoSymStateV2) :=
    (ToBytesPk2Ckpt.mk cs.pc (cs.regs.get .sp).eval (cs.regs.get .ra).eval (getCalleeRegs cs.regs)
      (getBytes8 0 cs.mem.r1) (getBytes8 8 cs.mem.r1) (getBytes8 16 cs.mem.r1)
        (getBytes8 24 cs.mem.r1)
      (byteRegMeta cs.mem.r1),
     (cs.mem.r0, isEmptyReg cs.mem.r2, isEmptyReg cs.mem.r3, isEmptyReg cs.mem.r4,
       isEmptyReg cs.mem.r5))
  obtain ⟨cs5, st5, hB5, hL5, ⟨hP5, hR5, hM5⟩, hE5⟩ :=
    symV2_ckpt env tr_fe_to_bytes_pk2 chk_to_bytes_pk2 (cs0 := ⟨0x6000f282#32, r4, m4⟩)
      sumPk2
      (⟨0x6000f324#32, spF + 128#32, ra, rfCalleeRegs rf0, expLo0, expLo1, expHi0, expHi1,
        some (pOut, 32)⟩,
       (.word spF 32 spPost, true, true, true, true))
      ⟨hP4.trans (congrArg pc64 (congrArg ToBytesPk1Ckpt.pc hE4a)), hAg4,
        mem_matches_cast hm4Eq hM4⟩ (by
        have hRun2 : (cryptoSymTraceV2 tr_fe_to_bytes_pk2 ⟨0x6000f282#32, r4, m4⟩).map sumPk2 =
            some (⟨0x6000f324#32, spF + 128#32, spPost 31,
                   { rfCalleeRegs st4.mach.data.regs with s0 := spPost 30 },
                   getBytes8 0 (.byte pOut 32 b4), getBytes8 8 (.byte pOut 32 b4),
                   expHi0, expHi1, some (pOut, 32)⟩,
                  (.word spF 32 spPost, true, true, true, true)) := rfl
        rw [hRun2, hPost30, hPost31, h4Cal, h4Lo0, h4Lo1]; rfl)
  have hE5a := congrArg Prod.fst hE5; have hE5b := congrArg Prod.snd hE5
  obtain ⟨outB, houtB⟩ := exists_byte_of_meta (congrArg ToBytesPk2Ckpt.outMeta hE5a)
  have hm5Eq : cs5.mem = ⟨.word spF 32 spPost, .byte pOut 32 outB, .empty, .empty, .empty,
    .empty⟩ := by
    have hr0 : cs5.mem.r0 = .word spF 32 spPost := congrArg Prod.fst hE5b
    have hr2 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.1) hE5b)
    have hr3 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.1) hE5b)
    have hr4 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.1) hE5b)
    have hr5 := eq_empty_of_isEmptyReg (congrArg (fun t => t.2.2.2.2) hE5b)
    cases hm : cs5.mem; simp only [hm] at hr0 houtB hr2 hr3 hr4 hr5
    rw [hr0, houtB, hr2, hr3, hr4, hr5]
  obtain ⟨st6, hRet, hL6, hPc6, hR6, hD6⟩ := boot0Step_ret env
    (hP5.trans (congrArg pc64 (congrArg ToBytesPk2Ckpt.pc hE5a)))
    ((hR5 .ra).1.trans (congrArg ToBytesPk2Ckpt.ra hE5a)) hRaAl boot0_to_bytes_ret_f324
  have hOutB0 : getBytes8 0 (.byte pOut 32 outB) = expLo0 := by
    rw [← houtB]; exact congrArg ToBytesPk2Ckpt.lo0 hE5a
  have hOutB1 : getBytes8 8 (.byte pOut 32 outB) = expLo1 := by
    rw [← houtB]; exact congrArg ToBytesPk2Ckpt.lo1 hE5a
  have hOutB2 : getBytes8 16 (.byte pOut 32 outB) = expHi0 := by
    rw [← houtB]; exact congrArg ToBytesPk2Ckpt.hi0 hE5a
  have hOutB3 : getBytes8 24 (.byte pOut 32 outB) = expHi1 := by
    rw [← houtB]; exact congrArg ToBytesPk2Ckpt.hi1 hE5a
  have hPack := toBytes_canon_pack (fun i => hW i.val) (fun i => h2Bnd i.val i.isLt) h2Bnd9 outB
    ⟨congrArg Bytes8.b0 hOutB0, congrArg Bytes8.b1 hOutB0, congrArg Bytes8.b2 hOutB0,
      congrArg Bytes8.b3 hOutB0,
     congrArg Bytes8.b4 hOutB0, congrArg Bytes8.b5 hOutB0, congrArg Bytes8.b6 hOutB0,
       congrArg Bytes8.b7 hOutB0,
     congrArg Bytes8.b0 hOutB1, congrArg Bytes8.b1 hOutB1, congrArg Bytes8.b2 hOutB1,
       congrArg Bytes8.b3 hOutB1,
     congrArg Bytes8.b4 hOutB1, congrArg Bytes8.b5 hOutB1, congrArg Bytes8.b6 hOutB1,
       congrArg Bytes8.b7 hOutB1⟩
    ⟨congrArg Bytes8.b0 hOutB2, congrArg Bytes8.b1 hOutB2, congrArg Bytes8.b2 hOutB2,
      congrArg Bytes8.b3 hOutB2,
     congrArg Bytes8.b4 hOutB2, congrArg Bytes8.b5 hOutB2, congrArg Bytes8.b6 hOutB2,
       congrArg Bytes8.b7 hOutB2,
     congrArg Bytes8.b0 hOutB3, congrArg Bytes8.b1 hOutB3, congrArg Bytes8.b2 hOutB3,
       congrArg Bytes8.b3 hOutB3,
     congrArg Bytes8.b4 hOutB3, congrArg Bytes8.b5 hOutB3, congrArg Bytes8.b6 hOutB3,
       congrArg Bytes8.b7 hOutB3⟩
  refine ⟨st6, outB, ((hB3.trans hB4).trans hB5).trans (boot0Steps_one hRet),
    hL6.trans (hL5.trans (hL4.trans hL3)), hPc6,
    by rw [hR6]; exact (hR5 .sp).1.trans (congrArg ToBytesPk2Ckpt.sp hE5a),
    fun r hr => by
      rw [hR6]
      exact calleeRegs_eq_of_agrees hR5 (congrArg ToBytesPk2Ckpt.callee hE5a) r hr,
    by rw [hD6]; exact (cryptoMemV2_mk2_unmatch (mem_matches_cast hm5Eq hM5)).2.2,
    hPack.1, hPack.2⟩

/-- **Machine-Code Proof of `FieldElement2625::to_bytes` (`0x6000_f124`) Directly on
`bao1x-boot0.img`:**
Executes `358` branchless `Boot0Steps` (composing `bao1xBoot0_fe2625_reduce_mod_p25519` +
canonical `q ∈ {0, 1}` reduction + 32-byte little-endian bit packing) with ZERO MMIO events,
restores `sp` and ALL callee-saved registers `s0..s11`, returns to `ra`, and writes `outB` to
`[pOut, pOut + 32)` with `leBytesToNat ((List.range 32).map outB) = fe2625Val inW % p25519`
and `leBytesToNat ((List.range 32).map outB) < p25519`. -/
public theorem bao1xBoot0_fe2625_to_bytes_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn ra : BitVec 32)
    (stackW inW : Nat → BitVec 32) (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_FE2625_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 160#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpVal : (CryptoRegionV2.word spBase 40 stackW).Valid)
    (hOutVal : (CryptoRegionV2.byte pOut 32 outInit).Valid)
    (hInVal : (CryptoRegionV2.word pIn 10 inW).Valid)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame)) :
    ∃ (st' : MmioState 32) (stackW' : Nat → BitVec 32) (outB : Nat → UInt8),
      Boot0Steps env 358 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 160#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 outB).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      leBytesToNat ((List.range 32).map outB) = fe2625Val (fun i => inW i.val) % p25519 ∧
      leBytesToNat ((List.range 32).map outB) < p25519 := by
  let spF := spBase + 32#32
  have hSpAdd : spF + 128#32 = spBase + 160#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  obtain ⟨st2, stackW2, spPost, hW, hB12, hL12, h2Pc, h2Sp, h2Cal, hPostH, hPost30, hPost31,
          h2Bnd, h2Bnd9, h2Mod, hM2⟩ :=
    fe2625_to_bytes_pre_reduce env st frame spBase pOut pIn ra stackW inW outInit
      hPc hSp hA0 hA1 hRa hSpVal hOutVal hInVal hMem
  obtain ⟨st6, outB, hB36, hL36, hPc6, hSp6, hCal6, hM6, hPack1, hPack2⟩ :=
    fe2625_to_bytes_post_pack env st2 _ spF pOut ra st.mach.data.regs spPost hW outInit
      h2Pc h2Sp h2Cal hRaAl hPostH hPost30 hPost31 h2Bnd h2Bnd9 hM2
  let stackW' : Nat → BitVec 32 := fun i => if i < 8 then stackW2 i else spPost (i - 8)
  have hOutSep : st6.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 40 stackW').asSep ⋆
      (CryptoRegionV2.byte pOut 32 outB).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame := by
    have hC0 :=
      wordRegionV2_congr spBase 8 stackW' stackW2 (fun i hi => by dsimp only [stackW']; simp [hi])
    have hC1 := wordRegionV2_congr spF 32 (fun i => stackW' (8 + i)) spPost (fun i hi => by
      dsimp only [stackW']; simp [show ¬(8 + i < 8) by omega])
    have hRe40 : (CryptoRegionV2.word spBase 40 stackW').asSep =
        (CryptoRegionV2.word spBase 8 stackW2).asSep ⋆
          (CryptoRegionV2.word spF 32 spPost).asSep := by
      rw [wordRegionV2_split_at spBase 8 32 stackW' (by decide), hC0, hC1]
    rw [hRe40]; simp only [Std.ExtHashMap.sep_assoc] at hM6 ⊢
    rw [Std.ExtHashMap.sep_comm_l (CryptoRegionV2.byte pOut 32 outB).asSep
          (CryptoRegionV2.word spBase 8 stackW2).asSep,
        Std.ExtHashMap.sep_comm_l (CryptoRegionV2.word spF 32 spPost).asSep
          (CryptoRegionV2.word spBase 8 stackW2).asSep] at hM6
    exact hM6
  exact ⟨st6, stackW', outB, hB12.trans hB36, hL36.trans hL12, hPc6, hSp6.trans hSpAdd,
    hCal6, hOutSep, hPack1.trans h2Mod, hPack2⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
