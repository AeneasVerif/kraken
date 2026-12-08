/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Emit.Sv
import LeanQbe.T.Examples.Quartz.Emit.Cpp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Quartz.Syntax
meta import LeanQbe.T.Examples.Quartz.Transform
meta import LeanQbe.T.Examples.Quartz.Emit.Sv
meta import LeanQbe.T.Examples.Quartz.Emit.Cpp

/-!
# Quartz Emitter Parity & Simulation Test Suite (`EmitParityTest`)

Comprehensive test suite verifying:
1. All 45 positive non-processor upstream `mit-plv/quartz/test/test_*.v` tests:
   exact `QType.pack` hex output, `QFns.simplifyForEmit` soundness, and
   `EmitSv.ppUpstream` + `EmitCpp.ppUpstream` + `EmitCpp.ppCpp17` error-free
   generation including IEEE 1800-2017 context-width barriers (`$unsigned`,
   `$signed`, `z'(e1 * e2)`, `{e2, e1}`).
2. All 5 negative upstream reject tests (`test_array_unit`, `test_struct_unit`,
   `test_unit`, `test_either_unit_unit`, `test_bad_binder`) plus asymmetric
   SV vs. C++ rules (`$` in identifiers, mangled keyword structs, duplicate
   struct fields).
3. All 6 `Processor.v` submodule upstream tests (`test_fifo_processor`,
   `test_multiplier_processor`, `test_rfscored_processor`, `test_bht_processor`,
   `test_btb_processor`, `test_csrfile_processor`).
4. 8 real Quartz circuits (`Counter`, `Fifo1`, `Alu`, `ShiftReg`, `Mux`,
   `Arith`, `Structs`, `Arrays`) with `QSeqModule.Wf` (`quartz_wf`), multi-cycle
   `runTrace` parity, and `EmitCpp.ppSeqCpp17Driver` generation for external
   `g++ -std=c++17 -Wall -Wextra -Werror` simulation checks.
5. `#assert_std3` axiom audit on all headline theorems (`EmitSv`, `EmitCpp`,
   and `EmitParityTest`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.EmitParityTest

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Emit

/-! ## 1. Test Helpers & Expected Output Checker -/

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def hasSvErr (s : String) : Bool :=
  hasSubstr s "`error"

private def hasCpp17Err (s : String) : Bool :=
  hasSubstr s "static_assert(false,"

private def evalHex {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (inp : a.interp := a.default) : String :=
  Pp.ppBitsHex (b.pack ((fs QType.interp QType.interpFn).interp inp))

private def checkPos {b : QType}
    (fs : ∀ var fn, QFns var fn .unit b) (wantHex : String) : Bool :=
  let sv := EmitSv.ppUpstreamTestDriver (fs Pp.QVar Pp.QFnName)
  let cppU := EmitCpp.ppUpstreamTestDriver (fs Pp.QVar Pp.QFnName)
  let cpp17 := EmitCpp.ppCpp17TestDriver (fs Pp.QVar Pp.QFnName)
  evalHex fs == wantHex && !hasSvErr sv && !hasSvErr cppU && !hasCpp17Err cpp17

private def checkPosInp {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (wantHex : String) : Bool :=
  let sv := EmitSv.ppUpstreamTestDriver (fs Pp.QVar Pp.QFnName)
  let cppU := EmitCpp.ppUpstreamTestDriver (fs Pp.QVar Pp.QFnName)
  let cpp17 := EmitCpp.ppCpp17TestDriver (fs Pp.QVar Pp.QFnName)
  evalHex fs == wantHex && !hasSvErr sv && !hasSvErr cppU && !hasCpp17Err cpp17

private def mkPosCase {a b : QType} (name : String)
    (fs : ∀ var fn, QFns var fn a b) : String × String × String :=
  (name, EmitCpp.ppCpp17TestDriver (fs Pp.QVar Pp.QFnName), evalHex fs ++ "\n")

private def mkSeqCase {In State Out : QType} (name : String)
    (m : QSeqModule In State Out) (inputs : List In.interp) : String × String × String :=
  let driver := EmitCpp.ppSeqCpp17Driver m inputs
  let rec go (st : State.interp) : List In.interp → List String
    | [] => []
    | inp :: rest =>
        let (st', out) := m.stepFn st inp
        Pp.ppBitsHex (State.pack st') :: Pp.ppBitsHex (Out.pack out) :: go st' rest
  let want := String.intercalate "\n" (go m.initState.defaultState inputs) ++ "\n"
  (name, driver, want)

/-! ## 2. All 45 Positive Non-Processor Upstream `test_*.v` Parity Cases -/

-- 1. test_sanity
private def test_sanity (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_sanity_inner" "u" fun _ => (quartz| 10#32 + 32#32)

#guard checkPos test_sanity "32'h2a"

-- 2. test_xor
private def test_xor (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_xor_inner" "u" fun _ => (quartz| 0xc#4 ^^^ 0xa#4)

#guard checkPos test_xor "4'h6"

-- 3. test_add_context
private def test_add_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_add_context_inner" "u" fun _ => (quartz|
    let a := 255#8
    let b := 1#8
    zext(16, a + b))

#guard checkPos test_add_context "16'h0"
#guard hasSubstr (EmitSv.ppUpstream (test_add_context Pp.QVar Pp.QFnName)) "16'($unsigned("

-- 4. test_add_overflow_diff
private def test_add_overflow_diff (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_add_overflow_diff_inner" "u" fun _ => (quartz| zext(8, 15#4 + 1#4))

#guard checkPos test_add_overflow_diff "8'h0"

-- 5. test_not_context
private def test_not_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_not_context_inner" "u" fun _ => (quartz|
    let x := 0#8
    zext(16, ~~~x))

#guard checkPos test_not_context "16'hff"
#guard hasSubstr (EmitSv.ppUpstream (test_not_context Pp.QVar Pp.QFnName)) "16'($unsigned("

-- 6. test_and_sru_context
private def test_and_sru_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_and_sru_context_inner" "u" fun _ => (quartz|
    let a := 255#8
    let b := 255#8
    zext(16, (a &&& b) >>> 4#8))

#guard checkPos test_and_sru_context "16'hf"

-- 7. test_shift_context
private def test_shift_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_shift_context_inner" "u" fun _ => (quartz|
    let a := 0#8
    let b := 255#8
    let c := 12#8
    zext(32, (b <<< c) ++ a))

#guard checkPos test_shift_context "32'h0"

-- 8. test_shift_zero
private def test_shift_zero (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_shift_zero_inner" "u" fun _ => (quartz| 8#4 <<< 0#4)

#guard checkPos test_shift_zero "4'h8"

-- 9. test_srs_context
private def test_srs_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_srs_context_inner" "u" fun _ => (quartz|
    let a := 255#8
    let b := 1#8
    zext(16, a .>>> b))

#guard checkPos test_srs_context "16'hff"
#guard hasSubstr (EmitSv.ppUpstream (test_srs_context Pp.QVar Pp.QFnName)) "$unsigned(($signed("

-- 10. test_srs_lt
private def test_srs_lt (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "test_srs_lt_inner" "u" fun _ => (quartz| (8#4 .>>> 1#4) .< 0#4)

#guard checkPos test_srs_lt "1'h1"

-- 11. test_app_asym
private def test_app_asym (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 5) :=
  .retFn "test_app_asym_inner" "u" fun _ => (quartz| 5#3 ++ 1#2)

#guard checkPos test_app_asym "5'h15"
#guard hasSubstr (EmitSv.ppUpstream (test_app_asym Pp.QVar Pp.QFnName)) "{3'd5, 2'd1}"

-- 12. test_app_resize
private def test_app_resize (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_app_resize_inner" "u" fun _ => (quartz| zext(8, 5#3 ++ 1#2))

#guard checkPos test_app_resize "8'h15"

-- 13. test_app_shift
private def test_app_shift (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_app_shift_inner" "u" fun _ => (quartz| (3#2 ++ 3#2) >>> 1#4)

#guard checkPos test_app_shift "4'h7"

-- 14. test_mul_7bit
private def test_mul_7bit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 7) :=
  .retFn "test_mul_7bit_inner" "u" fun _ => (quartz| 100#7 * 100#7)

#guard checkPos test_mul_7bit "7'h10"

-- 15. test_mul_diff
private def test_mul_diff (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_mul_diff_inner" "u" fun _ => (quartz| mul(8, 15#4, 15#4))

#guard checkPos test_mul_diff "8'he1"
#guard hasSubstr (EmitSv.ppUpstream (test_mul_diff Pp.QVar Pp.QFnName))
  "8'($unsigned(4'd15) * $unsigned(4'd15))"

-- 16. test_mul_shift
private def test_mul_shift (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 3) :=
  .retFn "test_mul_shift_inner" "u" fun _ => (quartz| 1#3 <<< mul(3, 3#2, 3#2))

#guard checkPos test_mul_shift "3'h2"

-- 17. test_signed_app_compare
private def test_signed_app_compare (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "test_signed_app_compare_inner" "u" fun _ => (quartz|
    let a := 255#8
    let b := 255#8
    let ab := b ++ a
    let zero := 0#16
    ab .< zero)

#guard checkPos test_signed_app_compare "1'h1"

-- 18. test_signed_cmp_corner
private def test_signed_cmp_corner (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "test_signed_cmp_corner_inner" "u" fun _ => (quartz| 7#4 .< 8#4)

#guard checkPos test_signed_cmp_corner "1'h0"

-- 19. test_slice_mid
private def test_slice_mid (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_slice_mid_inner" "u" fun _ => (quartz| 0xb5#8[6:3])

#guard checkPos test_slice_mid "4'h6"

-- 20. test_slice_overrun
private def test_slice_overrun (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_slice_overrun_inner" "u" fun _ => (quartz| slice(0xb5#8, 5, 8))

#guard checkPos test_slice_overrun "8'h5"

-- 21. test_rotl3
private def test_rotl3 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_rotl3_inner" "u" fun _ => (quartz|
    let v := 42#32
    let sl := v <<< 3#32
    let sr := v >>> 29#32
    sl ||| sr)

#guard checkPos test_rotl3 "32'h150"

-- 22. test_safe_val
private def test_safe_val (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_safe_val_inner" "u" fun _ => (quartz|
    let v := 0#32
    let is_z := !v
    if is_z then 1#32 else v)

#guard checkPos test_safe_val "32'h1"

-- 23. test_make_tuple
private def test_make_tuple (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.pair (.pair (.bits 32) (.bits 32)) .bool) :=
  .retFn "test_make_tuple_inner" "u" fun _ => (quartz|
    let v := 42#32
    ((v, ~~~v), !v))

#guard checkPos test_make_tuple "65'h55ffffffaa"

-- 24. test_either_pack
private def test_either_pack (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either (.bits 1) (.bits 1)) :=
  .retFn "test_either_pack_inner" "u" fun _ => (quartz| inl 1#1)

#guard checkPos test_either_pack "2'h1"

-- 25. test_either_unit
private def test_either_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either .unit (.bits 4)) :=
  .retFn "test_either_unit_inner" "u" fun _ => (quartz| inl ())

#guard checkPos test_either_unit "5'h0"

-- 26. test_unit_cast
private def test_unit_cast (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either .unit .bool) :=
  .retFn "test_unit_cast_inner" "u" fun _ => (quartz| inr true)

#guard checkPos test_unit_cast "2'h3"

-- 27. test_wrap_value
private def test_wrap_value (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either (.bits 32) (.bits 8)) :=
  .retFn "test_wrap_value_inner" "u" fun _ => (quartz|
    let v := 0#32
    let is_z := !v
    if is_z then inl v else inr 255#8)

#guard checkPos test_wrap_value "33'h0"

-- 28. test_wrap_value2
private def test_wrap_value2 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either (.bits 32) (.bits 8)) :=
  .retFn "test_wrap_value2_inner" "u" fun _ => (quartz|
    let v := 1#32
    if !v then inl v else inr 255#8)

#guard checkPos test_wrap_value2 "33'h1000000ff"

-- Shared Pixel / MyPixel types for tests 29..32
private def pixelTy : QType :=
  .struct "Pixel" [("valid", .bool), ("red", .bits 8), ("green", .bits 8), ("blue", .bits 8)]

-- 29. test_pack_pixel
private def test_pack_pixel (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 25) :=
  .retFn "test_pack_pixel_inner" "u" fun _ =>
    QEExpr.pack pixelTy (.const (t := pixelTy) (1#1, (0xab#8, (0#8, (42#8, ())))))

#guard checkPos test_pack_pixel "25'h1ab002a"

-- 30. test_bitwidth_reproducer
private def myPixelTy : QType := .struct "MyPixel" [("my_red", .bits 8)]

private def test_bitwidth_reproducer (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit myPixelTy :=
  .retFn "test_bitwidth_reproducer_inner" "u" fun _ => (quartz|
    let p : myPixelTy := const((0#8, ()))
    p)

#guard checkPos test_bitwidth_reproducer "8'h0"

-- 31. test_invert_red
private def test_invert_red (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit pixelTy :=
  .retFn "test_invert_red_inner" "u" fun _ => (quartz|
    let p : pixelTy := const((1#1, (255#8, (0#8, (0#8, ())))))
    let cur_red := p.red
    let inv_red := ~~~cur_red
    let p_new := { p with red := inv_red }
    p_new)

#guard checkPos test_invert_red "25'h1000000"

-- 32. test_invert_red2
private def test_invert_red2 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit pixelTy :=
  .retFn "test_invert_red2_inner" "u" fun _ => (quartz|
    let p : pixelTy := const((1#1, (255#8, (0#8, (0#8, ())))))
    let cur_red := p.red
    let inv_red := ~~~cur_red
    let p_new := { p with red := inv_red }
    p_new)

#guard checkPos test_invert_red2 "25'h1000000"

-- 33. test_all_consts
private def miniStructTy : QType := .struct "MiniStruct" [("mini_a", .bits 4)]

private def allTypesTy : QType :=
  .struct "AllTypesRecord" [
    ("l_bits", .bits 8),
    ("l_pair", .pair (.bits 4) (.bits 4)),
    ("l_either", .either (.bits 4) (.bits 4)),
    ("l_struct", miniStructTy),
    ("l_array", .array (.bits 4) 2)
  ]

private def test_all_consts (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit allTypesTy :=
  .retFn "test_all_consts_inner" "u" fun _ => (quartz|
    { l_bits := 42#8
    , l_pair := const((1#4, 2#4))
    , l_either := const((Sum.inl 3#4 : (QType.either (.bits 4) (.bits 4)).interp))
    , l_struct := const((4#4, ()))
    , l_array := const((.cons 5#4 (.cons 6#4 .nil) : QVec (BitVec 4) 2)) })

#guard checkPos test_all_consts "33'h54243465"

-- 34. test_all_ops (all 26 operator fields!)
private def allOpsFields : QStruct := [
  ("r_opp", .bits 32), ("r_not", .bits 32), ("r_isz", .bool), ("r_ur", .bits 16),
  ("r_sr", .bits 16), ("r_add", .bits 32), ("r_sub", .bits 32), ("r_and", .bits 32),
  ("r_or", .bits 32), ("r_slu", .bits 32), ("r_sru", .bits 32), ("r_srs", .bits 32),
  ("r_eq", .bool), ("r_lt", .bool), ("r_gt", .bool), ("r_le", .bool), ("r_ge", .bool),
  ("r_lts", .bool), ("r_gts", .bool), ("r_les", .bool), ("r_ges", .bool),
  ("r_mul_full", .bits 64), ("r_mul_same", .bits 32),
  ("r_mul_no_integer_promotion", .bits 32), ("r_mul_big_small", .bits 40),
  ("r_mul_small_big", .bits 40), ("r_mul_trunc", .bits 8)
]

private def allOpsTy : QType := .struct "AllOpsRecord" allOpsFields

private def test_all_ops (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit allOpsTy :=
  .retFn "test_all_ops_inner" "u" fun _ => (quartz|
    let x : .unit := ()
    let _x2 := x ++ x
    let a := 0xdeadbeef#32
    let b := 0xbad1dea5#32
    let s := zext(16, a)
    let sh := zext(32, s)
    let m1 := 0xffff#16
    { r_opp := -a
    , r_not := ~~~a
    , r_isz := !a
    , r_ur := s
    , r_sr := sext(16, a)
    , r_add := a + b
    , r_sub := a - b
    , r_and := a &&& b
    , r_or := a ||| b
    , r_slu := a <<< sh
    , r_sru := a >>> sh
    , r_srs := a .>>> sh
    , r_eq := a == b
    , r_lt := a < b
    , r_gt := a > b
    , r_le := a <= b
    , r_ge := a >= b
    , r_lts := a .< b
    , r_gts := a .> b
    , r_les := a .<= b
    , r_ges := a .>= b
    , r_mul_full := mul(64, a, b)
    , r_mul_same := a * b
    , r_mul_no_integer_promotion := mul(32, m1, m1)
    , r_mul_big_small := mul(40, a, s)
    , r_mul_small_big := mul(40, s, b)
    , r_mul_trunc := mul(8, a, 0xfff9#16) })

#guard checkPos test_all_ops
  ("546'h85490444854904417ddf7ddf32ff3b2847b7c09535033d4bfdfbfdde0000000000000001fffffffe" ++
   "55a280ca3cb8ae520bb8ae520bfffe000114d7eaa321562d2d520b77")
#guard (allOpsTy.size == 546)

-- 35. test_array_rev_let
private def test_array_rev_let (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_array_rev_let_inner" "u" fun _ => (quartz|
    let arr_var : .array (.bits 4) 2 :=
      const((.cons 15#4 (.cons 0#4 .nil) : QVec (BitVec 4) 2))
    arr_var[0#1])

#guard checkPos test_array_rev_let "4'hf"

-- 36. test_out_of_bounds_read
private def test_out_of_bounds_read (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_out_of_bounds_read_inner" "u" fun _ => (quartz|
    let arr : .array (.bits 32) 4 := const(QVec.replicate 4 42#32)
    let i := 10#8
    let val := arr[i]
    val)

#guard checkPos test_out_of_bounds_read "32'h0"

-- 37. test_increment_element
private def test_increment_element (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.array (.bits 32) 4) :=
  .retFn "test_increment_element_inner" "u" fun _ => (quartz|
    let arr : .array (.bits 32) 4 := const(QVec.replicate 4 42#32)
    let i := 1#2
    let cur_val := arr[i]
    let next_val := cur_val + 1#32
    arr[i := next_val])

#guard checkPos test_increment_element "128'h2a0000002a0000002b0000002a"

-- 38. test_array_of_arrays
private def arr2x3Ty : QType := .array (.array (.bits 32) 3) 2

private def test_array_of_arrays (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit arr2x3Ty :=
  .retFn "test_array_of_arrays_inner" "u" fun _ => (quartz|
    let arr : arr2x3Ty := const(QVec.replicate 2 (QVec.replicate 3 42#32))
    let i := 1#1
    let j := 2#2
    let inner_arr := arr[i]
    let cur_val := inner_arr[j]
    let next_val := cur_val + 1#32
    let inner_arr_new := inner_arr[j := next_val]
    arr[i := inner_arr_new])

#guard checkPos test_array_of_arrays "192'h2b0000002a0000002a0000002a0000002a0000002a"

-- 39. test_huge_bits
private def test_huge_bits (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 100000) :=
  .retFn "test_huge_bits_inner" "u" fun _ => (quartz| 0#100000)

#guard checkPos test_huge_bits "100000'h0"

-- 40. test_huge_unroll
private def bigExpr {var : QType → Type} {fn : QType → QType → Type} :
    Nat → QExpr var fn (.bits 32) → QExpr var fn (.bits 32)
  | 0, acc => acc
  | n + 1, acc => bigExpr n (quartz| $acc + 1#32)

private def test_huge_unroll (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_huge_unroll_inner" "u" fun _ => (quartz| $(bigExpr 20 (quartz| 0#32)))

#guard checkPos test_huge_unroll "32'h14"

-- 41. test_global_fn
private def test_global_fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "succ" "x" (fun (x : var (.bits 8)) => (quartz| x + 1#8)) fun succFn =>
  .letFn "pred" "y" (fun (y : var (.bits 8)) => (quartz|
    let _u := succFn(zext(8, y))
    y + 0xff#8)) fun predFn =>
  .retFn "test_global_fn_inner" "z" fun z => (quartz|
    let r := predFn(succFn(z))
    r)

#guard checkPosInp test_global_fn "8'h0"

-- 42. test_global_polyfn
private def test_global_polyfn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "succ" "x" (fun (x : var (.bits 8)) => (quartz| x + 1#8)) fun succFn =>
  .letFn "pred_8" "y" (fun (y : var (.bits 8)) => (quartz|
    let _u := succFn(zext(8, y))
    y + 0xff#8)) fun predFn =>
  .retFn "test_global_polyfn_inner" "z" fun z => (quartz|
    let r := predFn(succFn(z))
    r)

#guard checkPosInp test_global_polyfn "8'h0"

-- 43. test_fn2fns_arity
private def test_fn2fns_arity (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 32) (.bits 12) :=
  .letFn "inner_extract" "inst"
    (fun (inst : var (.bits 32)) => (quartz| zext(12, inst))) fun extFn =>
  .retFn "test_fn2fns_arity_inner" "inst" fun inst => (quartz|
    let extracted := extFn(inst)
    extracted)

#guard checkPosInp test_fn2fns_arity "12'h0"

-- 44. test_let_record
private def test_let_record (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "my_let" "x" (fun (x : var (.bits 8)) => (quartz| x + 1#8)) fun f1 =>
  .letFn "my_let2" "x" (fun (x : var (.bits 8)) => (quartz|
    let res := f1(x)
    res + 2#8)) fun f2 =>
  .retFn "test_let_record_inner" "x" fun x => (quartz|
    let res := f1(x)
    let res2 := f2(res)
    res2)

#guard checkPosInp test_let_record "8'h4"

-- 45. test_fifo_poly
private def fifoPolyState (t : QType) : QType :=
  .struct "fifo1_state" [("valid", .bool), ("payload", t)]

private def fifoPolyEnqBody (t : QType) {var : QType → Type} {fn : QType → QType → Type}
    (p : var (.pair (fifoPolyState t) t)) : QEExpr var fn (fifoPolyState t) :=
  (quartz|
    let st := p.1
    let d := p.2
    let st1 := { st with valid := true }
    let st2 := { st1 with payload := d }
    st2)

private def test_fifo_poly (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (fifoPolyState (.bits 8)) (fifoPolyState .bool))
      (.pair (fifoPolyState (.bits 8)) (fifoPolyState .bool)) :=
  .letFn "enq_8" "p" (fifoPolyEnqBody (.bits 8)) fun enq8 =>
  .letFn "enq_1" "p" (fifoPolyEnqBody .bool) fun enq1 =>
  .retFn "test_fifo_poly_inner" "p" fun p => (quartz|
    let st1 := p.1
    let st2 := p.2
    let p1 := (st1, 42#8)
    let st1_new := enq8(p1)
    let p2 := (st2, true)
    let st2_new := enq1(p2)
    (st1_new, st2_new))

#guard checkPosInp test_fifo_poly "11'h4ab"

/-! ## 3. All 5 Negative Upstream Reject Tests + Asymmetric SV/C++ Guards -/

-- 46. test_array_unit (*! sv:reject *) -> SV rejects, C++ accepts!
private def test_array_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.array .unit 16) :=
  .retFn "test_array_unit_inner" "u" fun _ => (quartz| const(QVec.replicate 16 0#0))

#guard hasSvErr (EmitSv.ppUpstream (test_array_unit Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (test_array_unit Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (test_array_unit Pp.QVar Pp.QFnName))
#guard evalHex test_array_unit == "0'h0"

-- 47. test_struct_unit (*! sv:reject *) -> SV rejects, C++ accepts!
private def structUnitTy : QType := .struct "st" [("b", .bits 1), ("a", .unit)]

private def test_struct_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit structUnitTy :=
  .retFn "test_struct_unit_inner" "u" fun _ => (quartz| const((1#1, (0#0, ()))))

#guard hasSvErr (EmitSv.ppUpstream (test_struct_unit Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (test_struct_unit Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (test_struct_unit Pp.QVar Pp.QFnName))
#guard evalHex test_struct_unit == "1'h1"

-- 48. test_unit (*! sv:reject *) -> SV rejects, C++ accepts!
private def test_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .unit :=
  .retFn "test_unit_inner" "u" fun _ => (quartz| ())

#guard hasSvErr (EmitSv.ppUpstream (test_unit Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (test_unit Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (test_unit Pp.QVar Pp.QFnName))
#guard evalHex test_unit == "0'h0"

-- 49. test_either_unit_unit (*! sv:reject cpp:reject *) -> BOTH reject!
private def test_either_unit_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either .unit .unit) :=
  .retFn "test_either_unit_unit_inner" "u" fun _ => (quartz| inl ())

#guard hasSvErr (EmitSv.ppUpstream (test_either_unit_unit Pp.QVar Pp.QFnName))
#guard hasSvErr (EmitCpp.ppUpstream (test_either_unit_unit Pp.QVar Pp.QFnName))
#guard hasCpp17Err (EmitCpp.ppCpp17 (test_either_unit_unit Pp.QVar Pp.QFnName))

-- 50. test_bad_binder (*! cpp:reject sv:reject *) -> BOTH reject!
private def test_bad_binder (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_bad_binder_inner" "u" fun _ => (quartz|
    let x' := 42#8
    x')

#guard hasSvErr (EmitSv.ppUpstream (test_bad_binder Pp.QVar Pp.QFnName))
#guard hasSvErr (EmitCpp.ppUpstream (test_bad_binder Pp.QVar Pp.QFnName))
#guard hasCpp17Err (EmitCpp.ppCpp17 (test_bad_binder Pp.QVar Pp.QFnName))

-- Extra asymmetric SV vs C++ checks (`$` in ident, reserved struct names, pair of unit)
private def dollarBinder (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "dollar_test" "u" fun _ => .letE "x$1" (.const 7#8) fun x => .ret (.var x)

#guard !hasSvErr (EmitSv.ppUpstream (dollarBinder Pp.QVar Pp.QFnName))
#guard hasSvErr (EmitCpp.ppUpstream (dollarBinder Pp.QVar Pp.QFnName))
#guard hasCpp17Err (EmitCpp.ppCpp17 (dollarBinder Pp.QVar Pp.QFnName))

private def kwStructTy : QType := .struct "class" [("v", .bits 8)]

private def kwStructFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit kwStructTy :=
  .retFn "kw_struct_test" "u" fun _ => .ret (.const (t := kwStructTy) (9#8, ()))

#guard hasSvErr (EmitSv.ppUpstream (kwStructFn Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (kwStructFn Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (kwStructFn Pp.QVar Pp.QFnName))

private def dupFieldTy : QType := .struct "DupF" [("x", .bits 4), ("x", .bits 4)]

private def dupFieldFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit dupFieldTy :=
  .retFn "dup_field_test" "u" fun _ => .ret (.const (t := dupFieldTy) (1#4, (2#4, ())))

#guard hasSvErr (EmitSv.ppUpstream (dupFieldFn Pp.QVar Pp.QFnName))
#guard hasSvErr (EmitCpp.ppUpstream (dupFieldFn Pp.QVar Pp.QFnName))
#guard hasCpp17Err (EmitCpp.ppCpp17 (dupFieldFn Pp.QVar Pp.QFnName))

/-! ## 4. Processor Submodule Upstream Parity Tests (`Processor.v` Submodules) -/

-- 51. test_fifo_processor
private def fifoProcState : QType := .struct "fifo_proc_st" [("valid", .bool), ("data", .bits 8)]

private def fifoProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair fifoProcState (.bits 8))
      (.pair (.pair (.pair (.pair .bool .bool) (.bits 8)) fifoProcState) fifoProcState) :=
  .letFn "full" "st" (fun (st : var fifoProcState) => (quartz| st.valid)) fun fullFn =>
  .letFn "empty" "st" (fun (st : var fifoProcState) => (quartz| !st.valid)) fun emptyFn =>
  .letFn "first" "st" (fun (st : var fifoProcState) => (quartz| st.data)) fun firstFn =>
  .letFn "enq" "p" (fun (p : var (.pair fifoProcState (.bits 8))) => (quartz|
    let st := p.1
    let d := p.2
    if fullFn(st) then st
    else { st with valid := true, data := d })) fun enqFn =>
  .letFn "deq" "st" (fun (st : var fifoProcState) => (quartz|
    { st with valid := false })) fun deqFn =>
  .retFn "test_fifo_processor_inner" "p" fun p => (quartz|
    let st := p.1
    let is_empty := emptyFn(st)
    let is_full := fullFn(st)
    let first_val := firstFn(st)
    let st_enqed := enqFn(p)
    let st_deqed := deqFn(st)
    ((((is_empty, is_full), first_val), st_enqed), st_deqed))

#guard checkPosInp fifoProcFns "28'h8020000"

-- 52. test_multiplier_processor
private def mulReqTy : QType := .struct "mul_req" [("input_a", .bits 32), ("input_b", .bits 32)]
private def mulStTy : QType :=
  .struct "mul_st" [
    ("valid", .bool), ("op1", .bits 32), ("op2", .bits 32),
    ("result", .bits 64), ("nstep", .bits 4), ("finished", .bool)
  ]

private def mulProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair mulStTy mulReqTy)
      (.pair (.pair (.pair (.pair (.pair .bool .bool) (.bits 64)) mulStTy) mulStTy) mulStTy) :=
  .letFn "full" "st" (fun (st : var mulStTy) => (quartz| st.valid)) fun fullFn =>
  .letFn "respReady" "st" (fun (st : var mulStTy) => (quartz| st.finished)) fun rdyFn =>
  .letFn "peek" "st" (fun (st : var mulStTy) => (quartz| st.result)) fun peekFn =>
  .letFn "enq" "p" (fun (p : var (.pair mulStTy mulReqTy)) => (quartz|
    let st := p.1
    let d := p.2
    if fullFn(st) then st
    else { st with valid := true, op1 := d.input_a, op2 := d.input_b,
      finished := false, nstep := 0#4 })) fun enqFn =>
  .letFn "deq" "st" (fun (st : var mulStTy) => (quartz|
    if st.finished then { st with valid := false, finished := false }
    else st)) fun deqFn =>
  .letFn "tick" "st" (fun (st : var mulStTy) => (quartz|
    if st.valid && !st.finished then
      if !st.op1 || !st.op2 then
        { st with finished := true, result := 0#64 }
      else if st.nstep == ~~~0#4 then
        let op1 := st.op1
        let op2 := st.op2
        { st with finished := true, result := mul(64, op1, op2) }
      else
        { st with nstep := st.nstep + 1#4 }
    else st)) fun tickFn =>
  .retFn "test_multiplier_processor_inner" "p" fun p => (quartz|
    let st := p.1
    let is_full := fullFn(st)
    let is_ready := rdyFn(st)
    let peek_val := peekFn(st)
    let st_enqed := enqFn(p)
    let st_deqed := deqFn(st)
    let st_ticked := tickFn(st)
    (((((is_full, is_ready), peek_val), st_enqed), st_deqed), st_ticked))

#guard checkPosInp mulProcFns
  ("468'h20000000000000000000000000000000000000000000000000000000000000000000000000000000" ++
   "000000000000000000000")

-- 53. test_rfscored_processor
private def rfStTy : QType := .array (.pair .bool (.bits 8)) 4

private def rfProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rfStTy (.bits 2))
      (.pair (.pair (.pair (.pair .bool (.bits 8)) rfStTy) rfStTy) rfStTy) :=
  .letFn "isLocked" "p" (fun (p : var (.pair rfStTy (.bits 2))) => (quartz|
    let st := p.1
    let idx := p.2
    st[idx].1)) fun isLockedFn =>
  .letFn "read" "p" (fun (p : var (.pair rfStTy (.bits 2))) => (quartz|
    let st := p.1
    let idx := p.2
    if !idx then 0#8 else st[idx].2)) fun readFn =>
  .letFn "acquireLock" "p" (fun (p : var (.pair rfStTy (.bits 2))) => (quartz|
    let st := p.1
    let idx := p.2
    let data := st[idx].2
    st[idx := (true, data)])) fun acqFn =>
  .letFn "releaseLock" "p" (fun (p : var (.pair rfStTy (.bits 2))) => (quartz|
    let st := p.1
    let idx := p.2
    let data := st[idx].2
    st[idx := (false, data)])) fun relFn =>
  .letFn "writeAndRelease" "p" (fun (p : var (.pair rfStTy (.pair (.bits 2) (.bits 8)))) =>
    (quartz|
      let st := p.1
      let idx := p.2.1
      let val := p.2.2
      if st[idx].1 then st[idx := (false, val)] else st)) fun wrFn =>
  .retFn "test_rfscored_processor_inner" "p" fun p => (quartz|
    let st := p.1
    let idx := p.2
    let is_locked := isLockedFn(p)
    let read_val := readFn(p)
    let st_acq := acqFn(p)
    let st_rel := relFn(p)
    let st_wr := wrFn(st, idx, 42#8)
    ((((is_locked, read_val), st_acq), st_rel), st_wr))

#guard checkPosInp rfProcFns "117'h100000000000000000000"

-- 54. test_bht_processor
private def bhtStTy : QType := .array (.bits 2) 16

private def bhtProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair bhtStTy (.pair (.bits 32) (.bits 32))) (.pair bhtStTy (.bits 32)) :=
  .letFn "getIndex" "pc" (fun (pc : var (.bits 32)) => (quartz| zext(4, pc >>> 2#32)))
    fun idxFn =>
  .letFn "newDP" "p" (fun (p : var (.pair (.bits 2) .bool)) => (quartz|
    let dp := p.1
    let tk := p.2
    if tk then (if dp == 3#2 then dp else dp + 1#2)
    else (if !dp then dp else dp - 1#2))) fun newDpFn =>
  .letFn "update" "p" (fun (p : var (.pair bhtStTy (.pair (.bits 32) .bool))) => (quartz|
    let st := p.1
    let pc := p.2.1
    let tk := p.2.2
    let index := idxFn(pc)
    let entry := st[index]
    let dp_next := newDpFn(entry, tk)
    st[index := dp_next])) fun updFn =>
  .letFn "ppcDp" "p" (fun (p : var (.pair bhtStTy (.pair (.bits 32) (.bits 32)))) => (quartz|
    let st := p.1
    let pc := p.2.1
    let tpc := p.2.2
    let index := idxFn(pc)
    let entry := st[index]
    let dir := (entry == 3#2) || (entry == 2#2)
    if dir then tpc else pc + 4#32)) fun ppcFn =>
  .retFn "test_bht_processor_inner" "p" fun p => (quartz|
    let st := p.1
    let pc := p.2.1
    let st_upd := updFn(st, pc, true)
    let next_pc := ppcFn(p)
    (st_upd, next_pc))

#guard checkPosInp bhtProcFns "64'h100000004"

-- 55. test_btb_processor
private def btbStTy : QType :=
  .struct "btb_st" [
    ("targets", .array (.bits 32) 4), ("tags", .array (.bits 8) 4), ("valid", .array .bool 4)
  ]

private def btbProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair btbStTy (.pair (.bits 32) (.bits 32))) (.pair btbStTy (.bits 32)) :=
  .letFn "getIndex" "pc" (fun (pc : var (.bits 32)) => (quartz| pc[3:2])) fun idxFn =>
  .letFn "getTag" "pc" (fun (pc : var (.bits 32)) => (quartz| pc[31:24])) fun tagFn =>
  .letFn "predPc" "p" (fun (p : var (.pair btbStTy (.bits 32))) => (quartz|
    let st := p.1
    let pc := p.2
    let ix := idxFn(pc)
    let tg := tagFn(pc)
    let ltg := st.tags[ix]
    let lv := st.valid[ix]
    if (ltg == tg) && lv then st.targets[ix] else pc + 4#32)) fun predFn =>
  .letFn "update" "p" (fun (p : var (.pair btbStTy (.pair (.bits 32) (.bits 32)))) => (quartz|
    let st := p.1
    let pc := p.2.1
    let npc := p.2.2
    let ix := idxFn(pc)
    let tg := tagFn(pc)
    let v1 := st.valid[ix := true]
    let t1 := st.targets[ix := npc]
    let g1 := st.tags[ix := tg]
    { st with valid := v1, targets := t1, tags := g1 })) fun updFn =>
  .retFn "test_btb_processor_inner" "p" fun p => (quartz|
    let st := p.1
    let pc := p.2.1
    let st_upd := updFn(p)
    let pred_pc := predFn(st, pc)
    (st_upd, pred_pc))

#guard checkPosInp btbProcFns "196'h100000004"

-- 56. test_csrfile_processor
private def csrStTy : QType :=
  .struct "csr_st" [
    ("csr_mtvec", .bits 32), ("csr_mepc", .bits 32), ("csr_mcause", .bits 32),
    ("csr_mtval", .bits 32), ("csr_mie", .bits 32)
  ]

private def csrProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair csrStTy (.pair (.bits 12) (.bits 32))) (.pair csrStTy (.bits 32)) :=
  .letFn "readCsr" "p" (fun (p : var (.pair csrStTy (.bits 12))) => (quartz|
    let st := p.1
    let csr := p.2
    match csr with
    | 773#12 => st.csr_mtvec
    | 833#12 => st.csr_mepc
    | 834#12 => st.csr_mcause
    | 835#12 => st.csr_mtval
    | 0x304#12 => st.csr_mie
    | _ => 0#32)) fun rdFn =>
  .letFn "writeCsr" "p" (fun (p : var (.pair csrStTy (.pair (.bits 12) (.bits 32)))) => (quartz|
    let st := p.1
    let csr := p.2.1
    let val := p.2.2
    match csr with
    | 773#12 => { st with csr_mtvec := val }
    | 833#12 => { st with csr_mepc := val }
    | 834#12 => { st with csr_mcause := val }
    | 835#12 => { st with csr_mtval := val }
    | 0x304#12 => { st with csr_mie := val }
    | _ => st)) fun wrFn =>
  .retFn "test_csrfile_processor_inner" "p" fun p => (quartz|
    let st := p.1
    let csr := p.2.1
    let st_upd := wrFn(p)
    let rd_val := rdFn(st, csr)
    (st_upd, rd_val))

#guard checkPosInp csrProcFns "192'h0"

/-! ## 5. Real Quartz Circuits for C++17 & SV Simulation Parity -/

-- Circuit 1: Counter (enable + clear + 8-bit wrapping up-counter)
private def counterInTy : QType := .pair .bool .bool
private def counterMod : QSeqModule counterInTy (.bits 8) (.bits 8) where
  name := "Counter8"
  initState := .det 0#8
  step := fun _ _ => .retFn "counter_step" "si" fun si => (quartz|
    let st := si.1
    let inp := si.2
    let clr := inp.1
    let en := inp.2
    let nxt := if clr then 0#8 else if en then st + 1#8 else st
    (nxt, st))

-- Circuit 2: Fifo1 (mixed reset + enqueue/dequeue handshake)
private def fifo1StTy : QType := .struct "Fifo1St" [("valid", .bool), ("data", .bits 16)]
private def fifo1InTy : QType := .pair .bool (.pair .bool (.bits 16))
private def fifo1OutTy : QType := .pair .bool (.pair .bool (.bits 16))

private def fifo1Mod : QSeqModule fifo1InTy fifo1StTy fifo1OutTy where
  name := "Fifo1"
  initState := .struct "Fifo1St" (.cons (.det (t := .bool) 0#1) (.cons (.undef (.bits 16)) .nil))
  step := fun _ _ => .retFn "fifo1_step" "si" fun si => (quartz|
    let st := si.1
    let inp := si.2
    let enq_en := inp.1
    let deq_en := inp.2.1
    let enq_d := inp.2.2
    let is_full := st.valid
    let is_empty := !is_full
    let cur_d := st.data
    let do_deq := deq_en && is_full
    let do_enq := enq_en && is_empty
    let st_deq := { st with valid := false }
    let st_enq := { st with valid := true, data := enq_d }
    let nxt := if do_deq then st_deq else if do_enq then st_enq else st
    (nxt, (is_full, (is_empty, cur_d))))

-- Circuit 3: Alu (32-bit 8-op ALU with stateful accumulator)
private def aluInTy : QType := .pair (.bits 3) (.pair (.bits 32) (.bits 32))
private def aluMod : QSeqModule aluInTy (.bits 32) (.bits 32) where
  name := "Alu32"
  initState := .det 0#32
  step := fun _ _ => .retFn "alu_step" "si" fun si => (quartz|
    let acc := si.1
    let inp := si.2
    let op := inp.1
    let a := inp.2.1
    let b := inp.2.2
    let r0 := a + b
    let r1 := a - b
    let r2 := a &&& b
    let r3 := a ||| b
    let r4 := a ^^^ b
    let r5 := a <<< (b &&& 31#32)
    let r6 := a .>>> (b &&& 31#32)
    let r7 := acc + a
    let res :=
      match op with
      | 0#3 => r0
      | 1#3 => r1
      | 2#3 => r2
      | 3#3 => r3
      | 4#3 => r4
      | 5#3 => r5
      | 6#3 => r6
      | _ => r7
    (res, res))

-- Circuit 4: ShiftReg (8-bit serial-in parallel-out / shift-left register)
private def shiftInTy : QType := .pair .bool .bool
private def shiftMod : QSeqModule shiftInTy (.bits 8) (.bits 8) where
  name := "ShiftReg8"
  initState := .det 0#8
  step := fun _ _ => .retFn "shiftreg_step" "si" fun si => (quartz|
    let st := si.1
    let inp := si.2
    let en := inp.1
    let din := inp.2
    let lo7 := st[6:0]
    let shifted := lo7 ++ din
    let nxt := if en then shifted else st
    (nxt, nxt))

-- Circuit 5: Mux (4-way 16-bit stateful mux + latch)
private def muxInTy : QType := .pair (.bits 2) (.array (.bits 16) 4)
private def muxMod : QSeqModule muxInTy (.bits 16) (.bits 16) where
  name := "Mux4_16"
  initState := .det 0#16
  step := fun _ _ => .retFn "mux_step" "si" fun si => (quartz|
    let inp := si.2
    let sel := inp.1
    let vecs := inp.2
    let chosen := vecs[sel]
    (chosen, chosen))

-- Circuit 6: Arith (16x16 -> 32 MAC accumulator + signed compare)
private def arithInTy : QType := .pair (.bits 16) (.bits 16)
private def arithMod : QSeqModule arithInTy (.bits 32) (.pair (.bits 32) .bool) where
  name := "MacArith"
  initState := .det 0#32
  step := fun _ _ => .retFn "arith_step" "si" fun si => (quartz|
    let acc := si.1
    let inp := si.2
    let a := inp.1
    let b := inp.2
    let prod := mul(32, a, b)
    let nxt := acc + prod
    let neg := nxt .< 0#32
    (nxt, (nxt, neg)))

-- Circuit 7: Structs (packet pipeline stage with Either payload)
private def pktTy : QType :=
  .struct "Pkt" [("ok", .bool), ("tag", .bits 4), ("val", .either (.bits 8) (.bits 12))]

private def structsMod : QSeqModule pktTy pktTy (.bits 16) where
  name := "PktPipe"
  initState := .det pktTy.default
  step := fun _ _ => .retFn "structs_step" "si" fun si => (quartz|
    let inp := si.2
    let okv := inp.ok
    let tg := inp.tag
    match inp.val with
    | inl lv =>
      let ext := zext(12, lv)
      let out := if okv then tg ++ ext else 0#16
      (inp, out)
    | inr rv =>
      let out := if okv then tg ++ rv else 0#16
      (inp, out))

-- Circuit 8: Arrays (4-entry 16-bit write-enable register file)
private def rfInTy : QType := .pair .bool (.pair (.bits 2) (.pair (.bits 16) (.bits 2)))
private def rfSt4Ty : QType := .array (.bits 16) 4
private def arraysMod : QSeqModule rfInTy rfSt4Ty (.bits 16) where
  name := "RegFile4x16"
  initState := .det rfSt4Ty.default
  step := fun _ _ => .retFn "arrays_step" "si" fun si => (quartz|
    let st := si.1
    let inp := si.2
    let we := inp.1
    let waddr := inp.2.1
    let wdata := inp.2.2.1
    let raddr := inp.2.2.2
    let st_w := st[waddr := wdata]
    let nxt := if we then st_w else st
    let rdata := st[raddr]
    (nxt, rdata))

private theorem counterMod_wf : counterMod.Wf := by quartz_wf
private theorem fifo1Mod_wf : fifo1Mod.Wf := by quartz_wf
private theorem aluMod_wf : aluMod.Wf := by quartz_wf
private theorem shiftMod_wf : shiftMod.Wf := by quartz_wf
private theorem muxMod_wf : muxMod.Wf := by quartz_wf
private theorem arithMod_wf : arithMod.Wf := by quartz_wf
private theorem structsMod_wf : structsMod.Wf := by quartz_wf
private theorem arraysMod_wf : arraysMod.Wf := by quartz_wf

-- Concrete trace sanity checks in Lean kernel
example :
    (counterMod.runTrace 0#8 [(0#1, 1#1), (0#1, 1#1), (0#1, 0#1), (1#1, 1#1), (0#1, 1#1)]).2 =
    [0#8, 1#8, 2#8, 2#8, 0#8] := rfl

example :
    (fifo1Mod.runTrace fifo1Mod.initState.defaultState
      [(1#1, (0#1, 0x1234#16)), (0#1, (1#1, 0#16))]).2 =
    [(0#1, (1#1, 0#16)), (1#1, (0#1, 0x1234#16))] := rfl

example :
    (shiftMod.runTrace 0#8 [(1#1, 1#1), (1#1, 0#1), (1#1, 1#1), (0#1, 1#1)]).2 =
    [0b00000001#8, 0b00000010#8, 0b00000101#8, 0b00000101#8] := rfl

private def checkSeqEmit {In State Out : QType} (m : QSeqModule In State Out) : Bool :=
  let sv := EmitSv.ppUpstream (m.step Pp.QVar Pp.QFnName)
  let cppU := EmitCpp.ppUpstream (m.step Pp.QVar Pp.QFnName)
  let cpp17 := EmitCpp.ppCpp17 (m.step Pp.QVar Pp.QFnName)
  !hasSvErr sv && !hasSvErr cppU && !hasCpp17Err cpp17

#guard checkSeqEmit counterMod
#guard checkSeqEmit fifo1Mod
#guard checkSeqEmit aluMod
#guard checkSeqEmit shiftMod
#guard checkSeqEmit muxMod
#guard checkSeqEmit arithMod
#guard checkSeqEmit structsMod
#guard checkSeqEmit arraysMod

/-! ## 6. Exported Case Table for External `g++ -std=c++17` Differential Check -/

/-- `(name, cpp17Source, expectedStdout)` for positive combinational + sequential parity cases. -/
public def allCpp17ParityCases : List (String × String × String) := [
  mkPosCase "test_sanity" test_sanity,
  mkPosCase "test_xor" test_xor,
  mkPosCase "test_add_context" test_add_context,
  mkPosCase "test_add_overflow_diff" test_add_overflow_diff,
  mkPosCase "test_not_context" test_not_context,
  mkPosCase "test_and_sru_context" test_and_sru_context,
  mkPosCase "test_shift_context" test_shift_context,
  mkPosCase "test_shift_zero" test_shift_zero,
  mkPosCase "test_srs_context" test_srs_context,
  mkPosCase "test_srs_lt" test_srs_lt,
  mkPosCase "test_app_asym" test_app_asym,
  mkPosCase "test_app_resize" test_app_resize,
  mkPosCase "test_app_shift" test_app_shift,
  mkPosCase "test_mul_7bit" test_mul_7bit,
  mkPosCase "test_mul_diff" test_mul_diff,
  mkPosCase "test_mul_shift" test_mul_shift,
  mkPosCase "test_signed_app_compare" test_signed_app_compare,
  mkPosCase "test_signed_cmp_corner" test_signed_cmp_corner,
  mkPosCase "test_slice_mid" test_slice_mid,
  mkPosCase "test_slice_overrun" test_slice_overrun,
  mkPosCase "test_rotl3" test_rotl3,
  mkPosCase "test_safe_val" test_safe_val,
  mkPosCase "test_make_tuple" test_make_tuple,
  mkPosCase "test_either_pack" test_either_pack,
  mkPosCase "test_either_unit" test_either_unit,
  mkPosCase "test_unit_cast" test_unit_cast,
  mkPosCase "test_wrap_value" test_wrap_value,
  mkPosCase "test_wrap_value2" test_wrap_value2,
  mkPosCase "test_pack_pixel" test_pack_pixel,
  mkPosCase "test_bitwidth_reproducer" test_bitwidth_reproducer,
  mkPosCase "test_invert_red" test_invert_red,
  mkPosCase "test_invert_red2" test_invert_red2,
  mkPosCase "test_all_consts" test_all_consts,
  mkPosCase "test_all_ops" test_all_ops,
  mkPosCase "test_array_rev_let" test_array_rev_let,
  mkPosCase "test_out_of_bounds_read" test_out_of_bounds_read,
  mkPosCase "test_increment_element" test_increment_element,
  mkPosCase "test_array_of_arrays" test_array_of_arrays,
  mkPosCase "test_huge_bits" test_huge_bits,
  mkPosCase "test_huge_unroll" test_huge_unroll,
  mkPosCase "test_global_fn" test_global_fn,
  mkPosCase "test_global_polyfn" test_global_polyfn,
  mkPosCase "test_fn2fns_arity" test_fn2fns_arity,
  mkPosCase "test_let_record" test_let_record,
  mkPosCase "test_fifo_poly" test_fifo_poly,
  mkPosCase "test_array_unit" test_array_unit,
  mkPosCase "test_struct_unit" test_struct_unit,
  mkPosCase "test_unit" test_unit,
  mkPosCase "test_fifo_processor" fifoProcFns,
  mkPosCase "test_multiplier_processor" mulProcFns,
  mkPosCase "test_rfscored_processor" rfProcFns,
  mkPosCase "test_bht_processor" bhtProcFns,
  mkPosCase "test_btb_processor" btbProcFns,
  mkPosCase "test_csrfile_processor" csrProcFns,
  mkSeqCase "circuit_counter" counterMod
    [(0#1, 1#1), (0#1, 1#1), (0#1, 0#1), (1#1, 1#1), (0#1, 1#1)],
  mkSeqCase "circuit_fifo1" fifo1Mod
    [(1#1, (0#1, 0x1234#16)), (1#1, (0#1, 0x9999#16)), (0#1, (1#1, 0#16))],
  mkSeqCase "circuit_alu" aluMod [
    (0#3, (10#32, 20#32)), (1#3, (5#32, 12#32)), (2#3, (0xff#32, 0x0f#32)),
    (3#3, (0xf0#32, 0x0f#32)), (4#3, (0xaa#32, 0x55#32)), (5#3, (1#32, 4#32)),
    (6#3, (0x80000000#32, 4#32)), (7#3, (100#32, 0#32))
  ],
  mkSeqCase "circuit_shiftreg" shiftMod
    [(1#1, 1#1), (1#1, 0#1), (1#1, 1#1), (0#1, 1#1), (1#1, 1#1)],
  mkSeqCase "circuit_mux" muxMod [
    (0#2, (.cons 0x1111#16 (.cons 0x2222#16 (.cons 0x3333#16 (.cons 0x4444#16 .nil))))),
    (2#2, (.cons 0x1111#16 (.cons 0x2222#16 (.cons 0x3333#16 (.cons 0x4444#16 .nil))))),
    (3#2, (.cons 0xaaaa#16 (.cons 0xbbbb#16 (.cons 0xcccc#16 (.cons 0xdddd#16 .nil)))))
  ],
  mkSeqCase "circuit_arith" arithMod
    [(3#16, 7#16), (100#16, 200#16), (0xffff#16, 0xffff#16)],
  mkSeqCase "circuit_structs" structsMod [
    (1#1, (0xa#4, (Sum.inl 0x55#8, ()))),
    (1#1, (0xb#4, (Sum.inr 0xabc#12, ()))),
    (0#1, (0xf#4, (Sum.inr 0x123#12, ())))
  ],
  mkSeqCase "circuit_arrays" arraysMod [
    (1#1, (2#2, (0xbeef#16, 2#2))),
    (0#1, (0#2, (0x0000#16, 2#2))),
    (1#1, (1#2, (0xcafe#16, 1#2))),
    (0#1, (0#2, (0x0000#16, 1#2)))
  ]
]

/-- `(name, cpp17Source)` for negative C++ reject tests (`g++` must reject compilation). -/
public def cpp17RejectCases : List (String × String) := [
  ("test_either_unit_unit", EmitCpp.ppCpp17TestDriver (test_either_unit_unit Pp.QVar Pp.QFnName)),
  ("test_bad_binder", EmitCpp.ppCpp17TestDriver (test_bad_binder Pp.QVar Pp.QFnName))
]

/-! ## 7. Kernel `<= std3` Axiom Footprint Verification -/

#assert_std3 LeanQbe.T.Examples.Quartz.Emit.Pp.mangleType_bits_zero
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.Pp.natToHex_zero
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.Pp.ppBitsHex_zero
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.Pp.isSubterm_refl
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.validIdent_dollar_allowed
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.validIdent_empty_rejected
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppUpstream_simplify_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.validIdent_dollar_rejected
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.wrapPack_interp
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.wrapPack_simplifyForEmit_interp
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.wrapPack_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.counterMod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.fifo1Mod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.aluMod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.shiftMod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.muxMod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.arithMod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.structsMod_wf
#assert_std3 LeanQbeTest.T.Quartz.EmitParityTest.arraysMod_wf

end LeanQbeTest.T.Quartz.EmitParityTest
