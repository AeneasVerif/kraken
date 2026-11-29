/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.WasmAriscaPilotTacticCore
import LeanQbeTest.T.WasmAriscaCircuitGen
meta import LeanQbeTest.T.WasmAriscaPilotTactic

/-!
# Ported ARiSCA Arithmetic Test Suite (`WasmAriscaBenchTest`)

Compact, parametric Lean `BitVec` test suite covering upstream `arisca/tests/test_arithmetic.rs`
and `arisca_certgen_cpp/tests/test_certgen.cpp` (adders, simple & truncated multipliers, MAC,
16-lane dot product, MBA / `iccad22a`, restoring division, `extractLsb'`/`++`/`<<<`/`-` up to
128 bits) proved end-to-end via `arisca_wasm_decide` (`<= std3` + per-goal `_leanqbe.arisca_wasm`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaBenchTest

open LeanQbeTest.T.WasmAriscaCircuitGen

/-! ## Adders (`adder` / carry-in / structural ripple & CLA) -/

theorem adder_three_64 (a b c : BitVec 64) : a + b + c = c + b + a := by
  arisca_wasm_decide

theorem adder_cin_1_64 (cin : BitVec 1) (a b : BitVec 64) :
    cin.setWidth 64 + a + b = a + b + cin.setWidth 64 := by
  arisca_wasm_decide

theorem adder_ripple_16 (a b : BitVec 16) : rippleAdd 16 a b 0#1 = a + b := by
  arisca_wasm_decide

theorem adder_ripple_32_cin (a b : BitVec 32) : rippleAdd 32 a b 1#1 = a + b + 1#32 := by
  arisca_wasm_decide

theorem adder_cla_8 (a b : BitVec 8) : claAdd 8 a b = a + b := by
  arisca_wasm_decide

theorem adder_cla_16 (a b : BitVec 16) : claAdd 16 a b = a + b := by
  arisca_wasm_decide

/-! ## Multipliers (`multiplier_simple`, `multiplier_truncated`, Aoki/GenMul/multgen styles) -/

theorem mul_comm_8 (a b : BitVec 8) : a * b = b * a := by
  arisca_wasm_decide

theorem mul_comm_32 (a b : BitVec 32) : a * b = b * a := by
  arisca_wasm_decide

theorem mul_comm_64 (a b : BitVec 64) : a * b = b * a := by
  arisca_wasm_decide

theorem mul_shift_add_16 (a b : BitVec 16) : shiftAddMul 16 a b = a * b := by
  arisca_wasm_decide

theorem mul_shift_add_32 (a b : BitVec 32) : shiftAddMul 32 a b = a * b := by
  arisca_wasm_decide

theorem mul_shift_add_64 (a b : BitVec 64) : shiftAddMul 64 a b = a * b := by
  arisca_wasm_decide

theorem mul_array_4 (a b : BitVec 4) : arrayMul 4 a b = a * b := by
  arisca_wasm_decide

theorem mul_split_limb_32 (a b : BitVec 32) : splitLimbMul 16 a b = a * b := by
  arisca_wasm_decide

theorem mul_split_limb_64 (a b : BitVec 64) : splitLimbMul 32 a b = a * b := by
  arisca_wasm_decide

theorem mul_karatsuba_32 (a b : BitVec 32) : karatsubaMul 16 a b = a * b := by
  arisca_wasm_decide

theorem mul_karatsuba_64 (a b : BitVec 64) : karatsubaMul 32 a b = a * b := by
  arisca_wasm_decide

theorem mul_booth4_16 (a b : BitVec 16) : booth4Mul 16 a b = a * b := by
  arisca_wasm_decide

theorem mul_booth4_32 (a b : BitVec 32) : booth4Mul 32 a b = a * b := by
  arisca_wasm_decide

theorem mul_trunc_63x65_128 (a : BitVec 63) (b : BitVec 65) :
    a.zeroExtend 128 * b.zeroExtend 128 = b.zeroExtend 128 * a.zeroExtend 128 := by
  arisca_wasm_decide

theorem mul_trunc_low_64_of_128 (a b : BitVec 64) :
    (a.zeroExtend 128 * b.zeroExtend 128).truncate 64 = a * b := by
  arisca_wasm_decide

/-! ## MAC & Multi-Lane Dot Product (`mac`, `dotproduct`) -/

theorem mac_63x65_128 (a : BitVec 63) (b : BitVec 65) (c : BitVec 128) :
    a.zeroExtend 128 * b.zeroExtend 128 + c = c + b.zeroExtend 128 * a.zeroExtend 128 := by
  arisca_wasm_decide

theorem mac_split_32 (a b c : BitVec 32) : splitLimbMul 16 a b + c = c + a * b := by
  arisca_wasm_decide

theorem dot_4x16 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 16) :
    dotProd4 a0 a1 a2 a3 b0 b1 b2 b3 = dotProd4 b3 b2 b1 b0 a3 a2 a1 a0 := by
  arisca_wasm_decide

theorem dot_16x8
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    dotProd16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
    dotProd16 b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0
      a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0 := by
  arisca_wasm_decide

/-! ## MBA & `iccad22a` Bitwise-Arithmetic Identities -/

theorem mba_add_64 (x y : BitVec 64) : (x ^^^ y) + 2#64 * (x &&& y) = x + y := by
  arisca_wasm_decide

theorem mba_sub_64 (x y : BitVec 64) :
    (x ^^^ ~~~y) + 2#64 * (x &&& ~~~y) + 1#64 = x - y := by
  arisca_wasm_decide

theorem mba_mul_64 (x y : BitVec 64) :
    ((x ||| y) + (x &&& y) - y) * ((x ^^^ y) + 2#64 * (x &&& y) - x) = x * y := by
  arisca_wasm_decide

theorem iccad22a_test17_shape_34 (a : BitVec 32) (b : BitVec 2) :
    ((~~~(a.zeroExtend 34) + 1#34) + b.signExtend 34) - 2#34 =
      -(a.zeroExtend 34) + b.signExtend 34 - 2#34 := by
  arisca_wasm_decide

/-! ## Restoring Division & Algebraic Shift-Mul / Slice Identities (`divider`) -/

theorem divider_restoring_4 (num den : BitVec 4) :
    (let qr := restoringDivRem 4 num den
     qr.1.zeroExtend 8 * den.zeroExtend 8 + qr.2.zeroExtend 8) = num.zeroExtend 8 := by
  arisca_wasm_decide

theorem divider_restoring_5 (num den : BitVec 5) :
    (let qr := restoringDivRem 5 num den
     qr.1.zeroExtend 10 * den.zeroExtend 10 + qr.2.zeroExtend 10) = num.zeroExtend 10 := by
  arisca_wasm_decide

theorem extract_append_roundtrip_32 (x : BitVec 32) :
    (x.extractLsb' 16 16) ++ (x.extractLsb' 0 16) = x := by
  arisca_wasm_decide

theorem shl1_eq_double_64 (x : BitVec 64) : (x <<< 1) = x + x := by
  arisca_wasm_decide

theorem neg_sub_64 (x y : BitVec 64) : -(x - y) = y - x := by
  arisca_wasm_decide

theorem mul3_shl_add_128 (x : BitVec 128) : x * 3#128 = (x <<< 1) + x := by
  arisca_wasm_decide

/-! ## Option-A Extended `UInt`/`Int` & Full `BVExpr` Operator Tests -/

theorem uint64_add_mul_distrib (a b : UInt64) : (a + b) * 3 - b = a * 3 + 2 * b := by
  arisca_wasm_decide

theorem uint64_bitwise_or_xor (a b : UInt64) : (a ||| b) ^^^ (a &&& b) = a ^^^ b := by
  arisca_wasm_decide

theorem uint32_shift_mul (a : UInt32) : (a <<< 2) + a = a * 5 := by
  arisca_wasm_decide

theorem uint16_bitwise_neg (a b : UInt16) : ~~~(a ||| b) = (~~~a) &&& (~~~b) := by
  arisca_wasm_decide

theorem uint8_shift_neg (a : UInt8) : (a <<< 2) + (~~~a) + 1 = a * 3 := by
  arisca_wasm_decide

theorem int64_neg_sub_cancel (a b : Int64) : -(a - b) + a = b := by
  arisca_wasm_decide

theorem int32_demorgan (a b : Int32) : ~~~(a &&& b) = (~~~a) ||| (~~~b) := by
  arisca_wasm_decide

theorem bv64_rotate_inv (x : BitVec 64) : (x.rotateLeft 13).rotateRight 13 = x := by
  arisca_wasm_decide

theorem bv32_reverse_inv (x : BitVec 32) : x.reverse.reverse = x := by
  arisca_wasm_decide

theorem bv16_clz_append_zero (x : BitVec 16) :
    (0#16 ++ x).clz = x.clz.setWidth 32 + 16#32 := by
  arisca_wasm_decide

theorem bv32_cpop_not (x : BitVec 32) : (~~~x).cpop + x.cpop = 32#32 := by
  arisca_wasm_decide

theorem bv8_cpop_reverse (x : BitVec 8) : x.reverse.cpop = x.cpop := by
  arisca_wasm_decide

theorem bv4_udiv_umod_decomp (a b : BitVec 4) : (a / b) * b + a % b = a := by
  arisca_wasm_decide

theorem bv32_var_shl_double (a : BitVec 32) (s : BitVec 5) :
    a <<< s + a <<< s = (a <<< 1) <<< s := by
  arisca_wasm_decide

theorem bv32_var_lshr_setwidth (a : BitVec 32) (s : BitVec 3) :
    a >>> s = a >>> s.setWidth 32 := by
  arisca_wasm_decide

theorem bv32_sshiftRight_const_var (a : BitVec 32) :
    a.sshiftRight 5 = a.sshiftRight' 5#5 := by
  arisca_wasm_decide

theorem bv16_replicate_append (x : BitVec 4) :
    BitVec.replicate 4 x = (x ++ x) ++ (x ++ x) := by
  arisca_wasm_decide

theorem bv64_let_or_sharing (x y : BitVec 64) :
    let t := (x ||| y) * (x ^^^ y)
    (t + 1#64) - 1#64 = (x ||| y) * (x ^^^ y) := by
  arisca_wasm_decide

#print axioms adder_three_64
#print axioms adder_cin_1_64
#print axioms adder_ripple_16
#print axioms adder_ripple_32_cin
#print axioms adder_cla_8
#print axioms adder_cla_16
#print axioms mul_comm_8
#print axioms mul_comm_32
#print axioms mul_comm_64
#print axioms mul_shift_add_16
#print axioms mul_shift_add_32
#print axioms mul_shift_add_64
#print axioms mul_array_4
#print axioms mul_split_limb_32
#print axioms mul_split_limb_64
#print axioms mul_karatsuba_32
#print axioms mul_karatsuba_64
#print axioms mul_booth4_16
#print axioms mul_booth4_32
#print axioms mul_trunc_63x65_128
#print axioms mul_trunc_low_64_of_128
#print axioms mac_63x65_128
#print axioms mac_split_32
#print axioms dot_4x16
#print axioms dot_16x8
#print axioms mba_add_64
#print axioms mba_sub_64
#print axioms mba_mul_64
#print axioms iccad22a_test17_shape_34
#print axioms divider_restoring_4
#print axioms divider_restoring_5
#print axioms extract_append_roundtrip_32
#print axioms shl1_eq_double_64
#print axioms neg_sub_64
#print axioms mul3_shl_add_128
#print axioms uint64_add_mul_distrib
#print axioms uint64_bitwise_or_xor
#print axioms uint32_shift_mul
#print axioms uint16_bitwise_neg
#print axioms uint8_shift_neg
#print axioms int64_neg_sub_cancel
#print axioms int32_demorgan
#print axioms bv64_rotate_inv
#print axioms bv32_reverse_inv
#print axioms bv16_clz_append_zero
#print axioms bv32_cpop_not
#print axioms bv8_cpop_reverse
#print axioms bv4_udiv_umod_decomp
#print axioms bv32_var_shl_double
#print axioms bv32_var_lshr_setwidth
#print axioms bv32_sshiftRight_const_var
#print axioms bv16_replicate_append
#print axioms bv64_let_or_sharing

end LeanQbeTest.T.WasmAriscaBenchTest
