/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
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
  .retFn "test_sanity_inner" "u" fun _ =>
    .ret (.binop .add (.const 10#32) (.const 32#32))

#guard checkPos test_sanity "32'h2a"

-- 2. test_xor
private def test_xor (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_xor_inner" "u" fun _ =>
    .ret (.binop .xor (.const 0xc#4) (.const 0xa#4))

#guard checkPos test_xor "4'h6"

-- 3. test_add_context
private def test_add_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_add_context_inner" "u" fun _ =>
    .letE "a" (.const 255#8) fun a =>
    .letE "b" (.const 1#8) fun b =>
    .ret (.unop (.resize false) (.binop .add (.var a) (.var b)))

#guard checkPos test_add_context "16'h0"
#guard hasSubstr (EmitSv.ppUpstream (test_add_context Pp.QVar Pp.QFnName)) "16'($unsigned("

-- 4. test_add_overflow_diff
private def test_add_overflow_diff (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_add_overflow_diff_inner" "u" fun _ =>
    .ret (.unop (.resize false) (.binop .add (.const 15#4) (.const 1#4)))

#guard checkPos test_add_overflow_diff "8'h0"

-- 5. test_not_context
private def test_not_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_not_context_inner" "u" fun _ =>
    .letE "x" (.const 0#8) fun x =>
    .ret (.unop (.resize false) (.unop .not (.var x)))

#guard checkPos test_not_context "16'hff"
#guard hasSubstr (EmitSv.ppUpstream (test_not_context Pp.QVar Pp.QFnName)) "16'($unsigned("

-- 6. test_and_sru_context
private def test_and_sru_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_and_sru_context_inner" "u" fun _ =>
    .letE "a" (.const 255#8) fun a =>
    .letE "b" (.const 255#8) fun b =>
    .ret (.unop (.resize false)
      (.binop .sru (.binop .and (.var a) (.var b)) (.const 4#8)))

#guard checkPos test_and_sru_context "16'hf"

-- 7. test_shift_context
private def test_shift_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_shift_context_inner" "u" fun _ =>
    .letE "a" (.const 0#8) fun a =>
    .letE "b" (.const 255#8) fun b =>
    .letE "c" (.const 12#8) fun c =>
    .ret (.unop (.resize false) (.binop .app (.var a) (.binop .slu (.var b) (.var c))))

#guard checkPos test_shift_context "32'h0"

-- 8. test_shift_zero
private def test_shift_zero (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_shift_zero_inner" "u" fun _ =>
    .ret (.binop .slu (.const 8#4) (.const 0#4))

#guard checkPos test_shift_zero "4'h8"

-- 9. test_srs_context
private def test_srs_context (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 16) :=
  .retFn "test_srs_context_inner" "u" fun _ =>
    .letE "a" (.const 255#8) fun a =>
    .letE "b" (.const 1#8) fun b =>
    .ret (.unop (.resize false) (.binop .srs (.var a) (.var b)))

#guard checkPos test_srs_context "16'hff"
#guard hasSubstr (EmitSv.ppUpstream (test_srs_context Pp.QVar Pp.QFnName)) "$unsigned(($signed("

-- 10. test_srs_lt
private def test_srs_lt (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "test_srs_lt_inner" "u" fun _ =>
    .ret (.binop (.compare true .lt)
      (.binop .srs (.const 8#4) (.const 1#4)) (.const 0#4))

#guard checkPos test_srs_lt "1'h1"

-- 11. test_app_asym
private def test_app_asym (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 5) :=
  .retFn "test_app_asym_inner" "u" fun _ =>
    .ret (.binop (.app (n := 2) (m := 3)) (.const 1#2) (.const 5#3))

#guard checkPos test_app_asym "5'h15"
#guard hasSubstr (EmitSv.ppUpstream (test_app_asym Pp.QVar Pp.QFnName)) "{3'd5, 2'd1}"

-- 12. test_app_resize
private def test_app_resize (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_app_resize_inner" "u" fun _ =>
    .ret (.unop (.resize false) (.binop .app (.const 1#2) (.const 5#3)))

#guard checkPos test_app_resize "8'h15"

-- 13. test_app_shift
private def test_app_shift (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_app_shift_inner" "u" fun _ =>
    .ret (.binop .sru (.binop (.app (n := 2) (m := 2)) (.const 3#2) (.const 3#2)) (.const 1#4))

#guard checkPos test_app_shift "4'h7"

-- 14. test_mul_7bit
private def test_mul_7bit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 7) :=
  .retFn "test_mul_7bit_inner" "u" fun _ =>
    .ret (.binop .mul (.const 100#7) (.const 100#7))

#guard checkPos test_mul_7bit "7'h10"

-- 15. test_mul_diff
private def test_mul_diff (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_mul_diff_inner" "u" fun _ =>
    .ret (.binop .mul (.const 15#4) (.const 15#4))

#guard checkPos test_mul_diff "8'he1"
#guard hasSubstr (EmitSv.ppUpstream (test_mul_diff Pp.QVar Pp.QFnName))
  "8'($unsigned(4'd15) * $unsigned(4'd15))"

-- 16. test_mul_shift
private def test_mul_shift (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 3) :=
  .retFn "test_mul_shift_inner" "u" fun _ =>
    .ret (.binop .slu (.const 1#3) (.binop .mul (.const 3#2) (.const 3#2)))

#guard checkPos test_mul_shift "3'h2"

-- 17. test_signed_app_compare
private def test_signed_app_compare (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "test_signed_app_compare_inner" "u" fun _ =>
    .letE "a" (.const 255#8) fun a =>
    .letE "b" (.const 255#8) fun b =>
    .letE "ab" (.binop .app (.var a) (.var b)) fun ab =>
    .letE "zero" (.const 0#16) fun zero =>
    .ret (.binop (.compare true .lt) (.var ab) (.var zero))

#guard checkPos test_signed_app_compare "1'h1"

-- 18. test_signed_cmp_corner
private def test_signed_cmp_corner (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "test_signed_cmp_corner_inner" "u" fun _ =>
    .ret (.binop (.compare true .lt) (.const 7#4) (.const 8#4))

#guard checkPos test_signed_cmp_corner "1'h0"

-- 19. test_slice_mid
private def test_slice_mid (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_slice_mid_inner" "u" fun _ =>
    .ret (.unop (.slice 3 4) (.const 0xb5#8))

#guard checkPos test_slice_mid "4'h6"

-- 20. test_slice_overrun
private def test_slice_overrun (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_slice_overrun_inner" "u" fun _ =>
    .ret (.unop (.slice 5 8) (.const 0xb5#8))

#guard checkPos test_slice_overrun "8'h5"

-- 21. test_rotl3
private def test_rotl3 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_rotl3_inner" "u" fun _ =>
    .letE "v" (.const 42#32) fun v =>
    .letE "sl" (.binop .slu (.var v) (.const 3#32)) fun sl =>
    .letE "sr" (.binop .sru (.var v) (.const 29#32)) fun sr =>
    .ret (.binop .or (.var sl) (.var sr))

#guard checkPos test_rotl3 "32'h150"

-- 22. test_safe_val
private def test_safe_val (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_safe_val_inner" "u" fun _ =>
    .letE "v" (.const 0#32) fun v =>
    .letE "is_z" (.unop .isZero (.var v)) fun isZ =>
    .ite (.var isZ) (.ret (.const 1#32)) (.ret (.var v))

#guard checkPos test_safe_val "32'h1"

-- 23. test_make_tuple
private def test_make_tuple (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.pair (.pair (.bits 32) (.bits 32)) .bool) :=
  .retFn "test_make_tuple_inner" "u" fun _ =>
    .letE "v" (.const 42#32) fun v =>
    .ret (.binop .mkPair (.binop .mkPair (.var v) (.unop .not (.var v))) (.unop .isZero (.var v)))

#guard checkPos test_make_tuple "65'h55ffffffaa"

-- 24. test_either_pack
private def test_either_pack (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either (.bits 1) (.bits 1)) :=
  .retFn "test_either_pack_inner" "u" fun _ =>
    .ret (.unop .left (.const 1#1))

#guard checkPos test_either_pack "2'h1"

-- 25. test_either_unit
private def test_either_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either .unit (.bits 4)) :=
  .retFn "test_either_unit_inner" "u" fun _ =>
    .ret (.unop .left (.const (t := .unit) 0#0))

#guard checkPos test_either_unit "5'h0"

-- 26. test_unit_cast
private def test_unit_cast (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either .unit .bool) :=
  .retFn "test_unit_cast_inner" "u" fun _ =>
    .ret (.unop .right (.const 1#1))

#guard checkPos test_unit_cast "2'h3"

-- 27. test_wrap_value
private def test_wrap_value (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either (.bits 32) (.bits 8)) :=
  .retFn "test_wrap_value_inner" "u" fun _ =>
    .letE "v" (.const 0#32) fun v =>
    .letE "is_z" (.unop .isZero (.var v)) fun isZ =>
    .ite (.var isZ) (.ret (.unop .left (.var v))) (.ret (.unop .right (.const 255#8)))

#guard checkPos test_wrap_value "33'h0"

-- 28. test_wrap_value2
private def test_wrap_value2 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either (.bits 32) (.bits 8)) :=
  .retFn "test_wrap_value2_inner" "u" fun _ =>
    .letE "v" (.const 1#32) fun v =>
    .ret (.ite (.unop .isZero (.var v)) (.unop .left (.var v)) (.unop .right (.const 255#8)))

#guard checkPos test_wrap_value2 "33'h1000000ff"

-- Shared Pixel / MyPixel types for tests 29..32
private def pixelTy : QType :=
  .struct "Pixel" [("valid", .bool), ("red", .bits 8), ("green", .bits 8), ("blue", .bits 8)]

private def pathPixelRed : QPath :=
  .struct "Pixel" [("valid", .bool)] "red" .hole [("green", .bits 8), ("blue", .bits 8)]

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
  .retFn "test_bitwidth_reproducer_inner" "u" fun _ =>
    .letE "p" (.const (t := myPixelTy) (0#8, ())) fun p => .ret (.var p)

#guard checkPos test_bitwidth_reproducer "8'h0"

-- 31. test_invert_red
private def test_invert_red (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit pixelTy :=
  .retFn "test_invert_red_inner" "u" fun _ =>
    .letE "p" (.const (t := pixelTy) (1#1, (255#8, (0#8, (0#8, ()))))) fun p =>
    .letE "cur_red" (.get pathPixelRed (.var p) .tt) fun curRed =>
    .letE "inv_red" (.unop .not (.var curRed)) fun invRed =>
    .bind "p_new" (.upd pathPixelRed .tt (.var p) (.var invRed)) fun pNew =>
    .ret (.var pNew)

#guard checkPos test_invert_red "25'h1000000"

-- 32. test_invert_red2
private def test_invert_red2 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit pixelTy :=
  .retFn "test_invert_red2_inner" "u" fun _ =>
    .letE "p" (.const (t := pixelTy) (1#1, (255#8, (0#8, (0#8, ()))))) fun p =>
    .letE "cur_red" (.get pathPixelRed (.var p) .tt) fun curRed =>
    .letE "inv_red" (.unop .not (.var curRed)) fun invRed =>
    .bind "p_new" (.upd pathPixelRed .tt (.var p) (.var invRed)) fun pNew =>
    .ret (.var pNew)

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

private def allPathBits : QPath :=
  .struct "AllTypesRecord" [] "l_bits" .hole [
    ("l_pair", .pair (.bits 4) (.bits 4)),
    ("l_either", .either (.bits 4) (.bits 4)),
    ("l_struct", miniStructTy),
    ("l_array", .array (.bits 4) 2)
  ]

private def allPathPair : QPath :=
  .struct "AllTypesRecord" [("l_bits", .bits 8)] "l_pair" .hole [
    ("l_either", .either (.bits 4) (.bits 4)),
    ("l_struct", miniStructTy),
    ("l_array", .array (.bits 4) 2)
  ]

private def allPathEither : QPath :=
  .struct "AllTypesRecord" [
    ("l_bits", .bits 8), ("l_pair", .pair (.bits 4) (.bits 4))
  ] "l_either" .hole [("l_struct", miniStructTy), ("l_array", .array (.bits 4) 2)]

private def allPathStruct : QPath :=
  .struct "AllTypesRecord" [
    ("l_bits", .bits 8),
    ("l_pair", .pair (.bits 4) (.bits 4)),
    ("l_either", .either (.bits 4) (.bits 4))
  ] "l_struct" .hole [("l_array", .array (.bits 4) 2)]

private def allPathArray : QPath :=
  .struct "AllTypesRecord" [
    ("l_bits", .bits 8),
    ("l_pair", .pair (.bits 4) (.bits 4)),
    ("l_either", .either (.bits 4) (.bits 4)),
    ("l_struct", miniStructTy)
  ] "l_array" .hole []

private def test_all_consts (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit allTypesTy :=
  .retFn "test_all_consts_inner" "u" fun _ =>
    .letE "rec0" (.const (t := allTypesTy) allTypesTy.default) fun r0 =>
    .bind "rec1" (.upd allPathBits .tt (.var r0) (.const 42#8)) fun r1 =>
    .bind "rec2" (.upd allPathPair .tt (.var r1)
      (.const (t := .pair (.bits 4) (.bits 4)) (1#4, 2#4))) fun r2 =>
    .bind "rec3" (.upd allPathEither .tt (.var r2)
      (.const (t := .either (.bits 4) (.bits 4)) (Sum.inl 3#4))) fun r3 =>
    .bind "rec4" (.upd allPathStruct .tt (.var r3)
      (.const (t := miniStructTy) (4#4, ()))) fun r4 =>
    .bind "rec5" (.upd allPathArray .tt (.var r4)
      (.const (t := .array (.bits 4) 2) (.cons 5#4 (.cons 6#4 .nil)))) fun r5 =>
    .ret (.var r5)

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

private def mkAllOpsPath (pfx : QStruct) (nm : String) (sfx : QStruct) : QPath :=
  .struct "AllOpsRecord" pfx nm .hole sfx

private def findFieldSplit (nm : String) : QStruct → QStruct × QStruct
  | [] => ([], [])
  | (fnm, fty) :: rest =>
      if fnm == nm then ([], rest)
      else
        let (l, r) := findFieldSplit nm rest
        ((fnm, fty) :: l, r)

private def setAllOpsField {var : QType → Type} {fn : QType → QType → Type}
    (nm : String) {t : QType} (v : QExpr var fn t)
    (k : var allOpsTy → QEExpr var fn allOpsTy)
    (hplug : allOpsTy =
      (mkAllOpsPath (findFieldSplit nm allOpsFields).1 nm (findFieldSplit nm allOpsFields).2).plug t
      := by rfl) :
    var allOpsTy → QEExpr var fn allOpsTy := fun r =>
  let sp := findFieldSplit nm allOpsFields
  let e : QEExpr var fn ((mkAllOpsPath sp.1 nm sp.2).plug t) :=
    .upd (mkAllOpsPath sp.1 nm sp.2) .tt (.var (hplug ▸ r)) v
  .bind ("rec_" ++ nm) (hplug ▸ e) k

private def test_all_ops (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit allOpsTy :=
  .retFn "test_all_ops_inner" "u" fun _ =>
    .letE "x" (.const (t := .unit) 0#0) fun x =>
    .letE "x2" (.binop .app (.var x) (.var x)) fun _ =>
    .letE "a" (.const 0xdeadbeef#32) fun a =>
    .letE "b" (.const 0xbad1dea5#32) fun b =>
    .letE "s" (.unop (.resize false (n := 32) (m := 16)) (.var a)) fun s =>
    .letE "sh" (.unop (.resize false (n := 16) (m := 32)) (.var s)) fun sh =>
    .letE "m1" (.const (0xffff#16)) fun m1 =>
    .letE "rec" (.const (t := allOpsTy) allOpsTy.default) fun r0 =>
    (setAllOpsField "r_opp" (.unop .opp (.var a)) <|
     setAllOpsField "r_not" (.unop .not (.var a)) <|
     setAllOpsField "r_isz" (.unop .isZero (.var a)) <|
     setAllOpsField "r_ur" (.var s) <|
     setAllOpsField "r_sr" (.unop (.resize true (n := 32) (m := 16)) (.var a)) <|
     setAllOpsField "r_add" (.binop .add (.var a) (.var b)) <|
     setAllOpsField "r_sub" (.binop .sub (.var a) (.var b)) <|
     setAllOpsField "r_and" (.binop .and (.var a) (.var b)) <|
     setAllOpsField "r_or" (.binop .or (.var a) (.var b)) <|
     setAllOpsField "r_slu" (.binop .slu (.var a) (.var sh)) <|
     setAllOpsField "r_sru" (.binop .sru (.var a) (.var sh)) <|
     setAllOpsField "r_srs" (.binop .srs (.var a) (.var sh)) <|
     setAllOpsField "r_mul_full" (.binop (.mul (n := 32) (m := 32) (z := 64)) (.var a) (.var b)) <|
     setAllOpsField "r_mul_same" (.binop (.mul (n := 32) (m := 32) (z := 32)) (.var a) (.var b)) <|
     setAllOpsField "r_mul_no_integer_promotion"
       (.binop (.mul (n := 16) (m := 16) (z := 32)) (.var m1) (.var m1)) <|
     setAllOpsField "r_mul_small_big"
       (.binop (.mul (n := 16) (m := 32) (z := 40)) (.var s) (.var b)) <|
     setAllOpsField "r_mul_big_small"
       (.binop (.mul (n := 32) (m := 16) (z := 40)) (.var a) (.var s)) <|
     setAllOpsField "r_mul_trunc"
       (.binop (.mul (n := 32) (m := 16) (z := 8)) (.var a) (.const 0xfff9#16)) <|
     setAllOpsField "r_eq" (.binop .eqBits (.var a) (.var b)) <|
     setAllOpsField "r_lt" (.binop (.compare false .lt) (.var a) (.var b)) <|
     setAllOpsField "r_gt" (.binop (.compare false .gt) (.var a) (.var b)) <|
     setAllOpsField "r_le" (.binop (.compare false .le) (.var a) (.var b)) <|
     setAllOpsField "r_ge" (.binop (.compare false .ge) (.var a) (.var b)) <|
     setAllOpsField "r_lts" (.binop (.compare true .lt) (.var a) (.var b)) <|
     setAllOpsField "r_gts" (.binop (.compare true .gt) (.var a) (.var b)) <|
     setAllOpsField "r_les" (.binop (.compare true .le) (.var a) (.var b)) <|
     setAllOpsField "r_ges" (.binop (.compare true .ge) (.var a) (.var b)) <|
     fun rf => .ret (.var rf)) r0

#guard checkPos test_all_ops
  ("546'h85490444854904417ddf7ddf32ff3b2847b7c09535033d4bfdfbfdde0000000000000001fffffffe" ++
   "55a280ca3cb8ae520bb8ae520bfffe000114d7eaa321562d2d520b77")
#guard (allOpsTy.size == 546)

-- 35. test_array_rev_let
private def test_array_rev_let (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 4) :=
  .retFn "test_array_rev_let_inner" "u" fun _ =>
    .letE "arr_var"
      (.const (t := .array (.bits 4) 2) (.cons 15#4 (.cons 0#4 .nil))) fun arr =>
    .ret (.get (.array 2 .hole 1) (.var arr) (.const (t := .pair (.bits 1) .unit) (0#1, 0#0)))

#guard checkPos test_array_rev_let "4'hf"

-- 36. test_out_of_bounds_read
private def test_out_of_bounds_read (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_out_of_bounds_read_inner" "u" fun _ =>
    .letE "arr" (.const (t := .array (.bits 32) 4) (QVec.replicate 4 42#32)) fun arr =>
    .letE "i" (.const 10#8) fun i =>
    .letE "val" (.get (.array 4 .hole 8) (.var arr) (.binop .mkPair (.var i) .tt)) fun val =>
    .ret (.var val)

#guard checkPos test_out_of_bounds_read "32'h0"

-- 37. test_increment_element
private def test_increment_element (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.array (.bits 32) 4) :=
  .retFn "test_increment_element_inner" "u" fun _ =>
    .letE "arr" (.const (t := .array (.bits 32) 4) (QVec.replicate 4 42#32)) fun arr =>
    .letE "i" (.const 1#2) fun i =>
    .letE "cur_val"
      (.get (.array 4 .hole 2) (.var arr) (.binop .mkPair (.var i) .tt)) fun curVal =>
    .letE "next_val" (.binop .add (.var curVal) (.const 1#32)) fun nextVal =>
    .bind "arr_new"
      (.upd (.array 4 .hole 2) (.binop .mkPair (.var i) .tt) (.var arr) (.var nextVal))
      fun arrNew =>
    .ret (.var arrNew)

#guard checkPos test_increment_element "128'h2a0000002a0000002b0000002a"

-- 38. test_array_of_arrays
private def arr2x3Ty : QType := .array (.array (.bits 32) 3) 2

private def test_array_of_arrays (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit arr2x3Ty :=
  .retFn "test_array_of_arrays_inner" "u" fun _ =>
    .letE "arr" (.const (t := arr2x3Ty) (QVec.replicate 2 (QVec.replicate 3 42#32))) fun arr =>
    .letE "i" (.const 1#1) fun i =>
    .letE "j" (.const 2#2) fun j =>
    .letE "inner_arr"
      (.get (.array 2 .hole 1) (.var arr) (.binop .mkPair (.var i) .tt)) fun innerArr =>
    .letE "cur_val"
      (.get (.array 3 .hole 2) (.var innerArr) (.binop .mkPair (.var j) .tt)) fun curVal =>
    .letE "next_val" (.binop .add (.var curVal) (.const 1#32)) fun nextVal =>
    .bind "inner_arr_new"
      (.upd (.array 3 .hole 2) (.binop .mkPair (.var j) .tt) (.var innerArr) (.var nextVal))
      fun innerArrNew =>
    .bind "arr_new"
      (.upd (.array 2 .hole 1) (.binop .mkPair (.var i) .tt) (.var arr) (.var innerArrNew))
      fun arrNew =>
    .ret (.var arrNew)

#guard checkPos test_array_of_arrays "192'h2b0000002a0000002a0000002a0000002a0000002a"

-- 39. test_huge_bits
private def test_huge_bits (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 100000) :=
  .retFn "test_huge_bits_inner" "u" fun _ =>
    .ret (.const 0#100000)

#guard checkPos test_huge_bits "100000'h0"

-- 40. test_huge_unroll
private def bigExpr {var : QType → Type} {fn : QType → QType → Type} :
    Nat → QExpr var fn (.bits 32) → QExpr var fn (.bits 32)
  | 0, acc => acc
  | n + 1, acc => bigExpr n (.binop .add acc (.const 1#32))

private def test_huge_unroll (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 32) :=
  .retFn "test_huge_unroll_inner" "u" fun _ =>
    .ret (bigExpr 20 (.const 0#32))

#guard checkPos test_huge_unroll "32'h14"

-- 41. test_global_fn
private def test_global_fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "succ" "x" (fun x => .ret (.binop .add (.var x) (.const 1#8))) fun succFn =>
  .letFn "pred" "y" (fun y =>
    .letE "_u" (.call succFn (.unop (.resize false) (.var y))) fun _ =>
    .ret (.binop .add (.var y) (.const 0xff#8))) fun predFn =>
  .retFn "test_global_fn_inner" "z" fun z =>
    .letE "r" (.call predFn (.call succFn (.var z))) fun r => .ret (.var r)

#guard checkPosInp test_global_fn "8'h0"

-- 42. test_global_polyfn
private def test_global_polyfn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "succ" "x" (fun x => .ret (.binop .add (.var x) (.const 1#8))) fun succFn =>
  .letFn "pred_8" "y" (fun y =>
    .letE "_u" (.call succFn (.unop (.resize false) (.var y))) fun _ =>
    .ret (.binop .add (.var y) (.const 0xff#8))) fun predFn =>
  .retFn "test_global_polyfn_inner" "z" fun z =>
    .letE "r" (.call predFn (.call succFn (.var z))) fun r => .ret (.var r)

#guard checkPosInp test_global_polyfn "8'h0"

-- 43. test_fn2fns_arity
private def test_fn2fns_arity (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 32) (.bits 12) :=
  .letFn "inner_extract" "inst"
    (fun inst => .ret (.unop (.resize false (n := 32) (m := 12)) (.var inst))) fun extFn =>
  .retFn "test_fn2fns_arity_inner" "inst" fun inst =>
    .letE "extracted" (.call extFn (.var inst)) fun e => .ret (.var e)

#guard checkPosInp test_fn2fns_arity "12'h0"

-- 44. test_let_record
private def test_let_record (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .letFn "my_let" "x" (fun x => .ret (.binop .add (.var x) (.const 1#8))) fun f1 =>
  .letFn "my_let2" "x" (fun x =>
    .letE "res" (.call f1 (.var x)) fun res =>
    .ret (.binop .add (.var res) (.const 2#8))) fun f2 =>
  .retFn "test_let_record_inner" "x" fun x =>
    .letE "res" (.call f1 (.var x)) fun res =>
    .letE "res2" (.call f2 (.var res)) fun res2 =>
    .ret (.var res2)

#guard checkPosInp test_let_record "8'h4"

-- 45. test_fifo_poly
private def fifoPolyState (t : QType) : QType :=
  .struct "fifo1_state" [("valid", .bool), ("payload", t)]

private def fifoPolyEnqBody (t : QType) {var : QType → Type} {fn : QType → QType → Type}
    (p : var (.pair (fifoPolyState t) t)) : QEExpr var fn (fifoPolyState t) :=
  let pV : QPath := .struct "fifo1_state" [] "valid" .hole [("payload", t)]
  let pP : QPath := .struct "fifo1_state" [("valid", .bool)] "payload" .hole []
  .letE "st" (.get (.pairL .hole t) (.var p) .tt) fun st =>
  .letE "d" (.get (.pairR (fifoPolyState t) .hole) (.var p) .tt) fun d =>
  .bind "st1" (.upd pV .tt (.var st) .btrue) fun st1 =>
  .bind "st2" (.upd pP .tt (.var st1) (.var d)) fun st2 =>
  .ret (.var st2)

private def test_fifo_poly (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (fifoPolyState (.bits 8)) (fifoPolyState .bool))
      (.pair (fifoPolyState (.bits 8)) (fifoPolyState .bool)) :=
  .letFn "enq_8" "p" (fifoPolyEnqBody (.bits 8)) fun enq8 =>
  .letFn "enq_1" "p" (fifoPolyEnqBody .bool) fun enq1 =>
  .retFn "test_fifo_poly_inner" "p" fun p =>
    .letE "st1" (.get (.pairL .hole (fifoPolyState .bool)) (.var p) .tt) fun st1 =>
    .letE "st2" (.get (.pairR (fifoPolyState (.bits 8)) .hole) (.var p) .tt) fun st2 =>
    .letE "p1" (.binop .mkPair (.var st1) (.const 42#8)) fun p1 =>
    .letE "st1_new" (.call enq8 (.var p1)) fun st1New =>
    .letE "p2" (.binop .mkPair (.var st2) .btrue) fun p2 =>
    .letE "st2_new" (.call enq1 (.var p2)) fun st2New =>
    .ret (.binop .mkPair (.var st1New) (.var st2New))

#guard checkPosInp test_fifo_poly "11'h4ab"

/-! ## 3. All 5 Negative Upstream Reject Tests + Asymmetric SV/C++ Guards -/

-- 46. test_array_unit (*! sv:reject *) -> SV rejects, C++ accepts!
private def test_array_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.array .unit 16) :=
  .retFn "test_array_unit_inner" "u" fun _ =>
    .ret (.const (t := .array .unit 16) (QVec.replicate 16 0#0))

#guard hasSvErr (EmitSv.ppUpstream (test_array_unit Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (test_array_unit Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (test_array_unit Pp.QVar Pp.QFnName))
#guard evalHex test_array_unit == "0'h0"

-- 47. test_struct_unit (*! sv:reject *) -> SV rejects, C++ accepts!
private def structUnitTy : QType := .struct "st" [("b", .bits 1), ("a", .unit)]

private def test_struct_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit structUnitTy :=
  .retFn "test_struct_unit_inner" "u" fun _ =>
    .ret (.const (t := structUnitTy) (1#1, (0#0, ())))

#guard hasSvErr (EmitSv.ppUpstream (test_struct_unit Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (test_struct_unit Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (test_struct_unit Pp.QVar Pp.QFnName))
#guard evalHex test_struct_unit == "1'h1"

-- 48. test_unit (*! sv:reject *) -> SV rejects, C++ accepts!
private def test_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .unit :=
  .retFn "test_unit_inner" "u" fun _ => .ret .tt

#guard hasSvErr (EmitSv.ppUpstream (test_unit Pp.QVar Pp.QFnName))
#guard !hasSvErr (EmitCpp.ppUpstream (test_unit Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17 (test_unit Pp.QVar Pp.QFnName))
#guard evalHex test_unit == "0'h0"

-- 49. test_either_unit_unit (*! sv:reject cpp:reject *) -> BOTH reject!
private def test_either_unit_unit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.either .unit .unit) :=
  .retFn "test_either_unit_unit_inner" "u" fun _ =>
    .ret (.unop .left .tt)

#guard hasSvErr (EmitSv.ppUpstream (test_either_unit_unit Pp.QVar Pp.QFnName))
#guard hasSvErr (EmitCpp.ppUpstream (test_either_unit_unit Pp.QVar Pp.QFnName))
#guard hasCpp17Err (EmitCpp.ppCpp17 (test_either_unit_unit Pp.QVar Pp.QFnName))

-- 50. test_bad_binder (*! cpp:reject sv:reject *) -> BOTH reject!
private def test_bad_binder (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "test_bad_binder_inner" "u" fun _ =>
    .letE "x'" (.const 42#8) fun x => .ret (.var x)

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
private def fifoProcPV : QPath := .struct "fifo_proc_st" [] "valid" .hole [("data", .bits 8)]
private def fifoProcPD : QPath := .struct "fifo_proc_st" [("valid", .bool)] "data" .hole []

private def fifoProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair fifoProcState (.bits 8))
      (.pair (.pair (.pair (.pair .bool .bool) (.bits 8)) fifoProcState) fifoProcState) :=
  .letFn "full" "st" (fun st => .ret (.get fifoProcPV (.var st) .tt)) fun fullFn =>
  .letFn "empty" "st" (fun st =>
    .ret (.unop .isZero (.get fifoProcPV (.var st) .tt))) fun emptyFn =>
  .letFn "first" "st" (fun st => .ret (.get fifoProcPD (.var st) .tt)) fun firstFn =>
  .letFn "enq" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 8)) (.var p) .tt) fun st =>
    .letE "d" (.get (.pairR fifoProcState .hole) (.var p) .tt) fun d =>
    .ite (.call fullFn (.var st)) (.ret (.var st))
      (.bind "st1" (.upd fifoProcPV .tt (.var st) .btrue) fun st1 =>
       .bind "st2" (.upd fifoProcPD .tt (.var st1) (.var d)) fun st2 =>
       .ret (.var st2))) fun enqFn =>
  .letFn "deq" "st" (fun st =>
    .bind "st_new" (.upd fifoProcPV .tt (.var st) .bfalse) fun stNew =>
    .ret (.var stNew)) fun deqFn =>
  .retFn "test_fifo_processor_inner" "p" fun p =>
    .letE "st" (.get (.pairL .hole (.bits 8)) (.var p) .tt) fun st =>
    .letE "is_empty" (.call emptyFn (.var st)) fun isEmpty =>
    .letE "is_full" (.call fullFn (.var st)) fun isFull =>
    .letE "first_val" (.call firstFn (.var st)) fun firstVal =>
    .letE "st_enqed" (.call enqFn (.var p)) fun stEnqed =>
    .letE "st_deqed" (.call deqFn (.var st)) fun stDeqed =>
    .ret (.binop .mkPair
      (.binop .mkPair (.binop .mkPair (.binop .mkPair (.var isEmpty) (.var isFull))
        (.var firstVal)) (.var stEnqed))
      (.var stDeqed))

#guard checkPosInp fifoProcFns "28'h8020000"

-- 52. test_multiplier_processor
private def mulReqTy : QType := .struct "mul_req" [("input_a", .bits 32), ("input_b", .bits 32)]
private def mulStTy : QType :=
  .struct "mul_st" [
    ("valid", .bool), ("op1", .bits 32), ("op2", .bits 32),
    ("result", .bits 64), ("nstep", .bits 4), ("finished", .bool)
  ]

private def mulPath (nm : String) : QPath :=
  let fs : QStruct := [
    ("valid", .bool), ("op1", .bits 32), ("op2", .bits 32),
    ("result", .bits 64), ("nstep", .bits 4), ("finished", .bool)
  ]
  let (l, r) := findFieldSplit nm fs
  .struct "mul_st" l nm .hole r

private def mulReqA : QPath := .struct "mul_req" [] "input_a" .hole [("input_b", .bits 32)]
private def mulReqB : QPath := .struct "mul_req" [("input_a", .bits 32)] "input_b" .hole []

private def mulProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair mulStTy mulReqTy)
      (.pair (.pair (.pair (.pair (.pair .bool .bool) (.bits 64)) mulStTy) mulStTy) mulStTy) :=
  .letFn "full" "st" (fun st => .ret (.get (mulPath "valid") (.var st) .tt)) fun fullFn =>
  .letFn "respReady" "st" (fun st => .ret (.get (mulPath "finished") (.var st) .tt)) fun rdyFn =>
  .letFn "peek" "st" (fun st => .ret (.get (mulPath "result") (.var st) .tt)) fun peekFn =>
  .letFn "enq" "p" (fun p =>
    .letE "st" (.get (.pairL .hole mulReqTy) (.var p) .tt) fun st =>
    .letE "d" (.get (.pairR mulStTy .hole) (.var p) .tt) fun d =>
    .ite (.call fullFn (.var st)) (.ret (.var st))
      (.bind "s1" (.upd (mulPath "valid") .tt (.var st) .btrue) fun s1 =>
       .bind "s2" (.upd (mulPath "op1") .tt (.var s1) (.get mulReqA (.var d) .tt)) fun s2 =>
       .bind "s3" (.upd (mulPath "op2") .tt (.var s2) (.get mulReqB (.var d) .tt)) fun s3 =>
       .bind "s4" (.upd (mulPath "finished") .tt (.var s3) .bfalse) fun s4 =>
       .bind "s5" (.upd (mulPath "nstep") .tt (.var s4) (.const 0#4)) fun s5 =>
       .ret (.var s5))) fun enqFn =>
  .letFn "deq" "st" (fun st =>
    .ite (.get (mulPath "finished") (.var st) .tt)
      (.bind "s1" (.upd (mulPath "valid") .tt (.var st) .bfalse) fun s1 =>
       .bind "s2" (.upd (mulPath "finished") .tt (.var s1) .bfalse) fun s2 =>
       .ret (.var s2))
      (.ret (.var st))) fun deqFn =>
  .letFn "tick" "st" (fun st =>
    .ite (.binop .and (.get (mulPath "valid") (.var st) .tt)
      (.unop .isZero (.get (mulPath "finished") (.var st) .tt)))
      (.ite (.binop .or (.unop .isZero (.get (mulPath "op1") (.var st) .tt))
          (.unop .isZero (.get (mulPath "op2") (.var st) .tt)))
        (.bind "s1" (.upd (mulPath "finished") .tt (.var st) .btrue) fun s1 =>
         .bind "s2" (.upd (mulPath "result") .tt (.var s1) (.const 0#64)) fun s2 =>
         .ret (.var s2))
        (.ite (.binop .eqBits (.get (mulPath "nstep") (.var st) .tt) (.unop .not (.const 0#4)))
          (.letE "op1" (.get (mulPath "op1") (.var st) .tt) fun o1 =>
           .letE "op2" (.get (mulPath "op2") (.var st) .tt) fun o2 =>
           .bind "s1" (.upd (mulPath "finished") .tt (.var st) .btrue) fun s1 =>
           .bind "s2" (.upd (mulPath "result") .tt (.var s1)
             (.binop (.mul (n := 32) (m := 32) (z := 64)) (.var o1) (.var o2))) fun s2 =>
           .ret (.var s2))
          (.bind "s1" (.upd (mulPath "nstep") .tt (.var st)
            (.binop .add (.get (mulPath "nstep") (.var st) .tt) (.const 1#4))) fun s1 =>
           .ret (.var s1))))
      (.ret (.var st))) fun tickFn =>
  .retFn "test_multiplier_processor_inner" "p" fun p =>
    .letE "st" (.get (.pairL .hole mulReqTy) (.var p) .tt) fun st =>
    .letE "is_full" (.call fullFn (.var st)) fun isFull =>
    .letE "is_ready" (.call rdyFn (.var st)) fun isRdy =>
    .letE "peek_val" (.call peekFn (.var st)) fun pk =>
    .letE "st_enqed" (.call enqFn (.var p)) fun stEnq =>
    .letE "st_deqed" (.call deqFn (.var st)) fun stDeq =>
    .letE "st_ticked" (.call tickFn (.var st)) fun stTick =>
    .ret (.binop .mkPair
      (.binop .mkPair (.binop .mkPair (.binop .mkPair (.binop .mkPair (.var isFull) (.var isRdy))
        (.var pk)) (.var stEnq)) (.var stDeq))
      (.var stTick))

#guard checkPosInp mulProcFns
  ("468'h20000000000000000000000000000000000000000000000000000000000000000000000000000000" ++
   "000000000000000000000")

-- 53. test_rfscored_processor
private def rfStTy : QType := .array (.pair .bool (.bits 8)) 4

private def rfProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rfStTy (.bits 2))
      (.pair (.pair (.pair (.pair .bool (.bits 8)) rfStTy) rfStTy) rfStTy) :=
  .letFn "isLocked" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 2)) (.var p) .tt) fun st =>
    .letE "idx" (.get (.pairR rfStTy .hole) (.var p) .tt) fun idx =>
    .ret (.get (.array 4 (.pairL .hole (.bits 8)) 2) (.var st) (.binop .mkPair (.var idx) .tt)))
    fun isLockedFn =>
  .letFn "read" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 2)) (.var p) .tt) fun st =>
    .letE "idx" (.get (.pairR rfStTy .hole) (.var p) .tt) fun idx =>
    .ite (.unop .isZero (.var idx)) (.ret (.const 0#8))
      (.ret (.get (.array 4 (.pairR .bool .hole) 2) (.var st) (.binop .mkPair (.var idx) .tt))))
    fun readFn =>
  .letFn "acquireLock" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 2)) (.var p) .tt) fun st =>
    .letE "idx" (.get (.pairR rfStTy .hole) (.var p) .tt) fun idx =>
    .letE "data" (.get (.array 4 (.pairR .bool .hole) 2) (.var st)
      (.binop .mkPair (.var idx) .tt)) fun d =>
    .bind "st1" (.upd (.array 4 .hole 2) (.binop .mkPair (.var idx) .tt)
      (.var st) (.binop .mkPair .btrue (.var d))) fun st1 =>
    .ret (.var st1)) fun acqFn =>
  .letFn "releaseLock" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 2)) (.var p) .tt) fun st =>
    .letE "idx" (.get (.pairR rfStTy .hole) (.var p) .tt) fun idx =>
    .letE "data" (.get (.array 4 (.pairR .bool .hole) 2) (.var st)
      (.binop .mkPair (.var idx) .tt)) fun d =>
    .bind "st1" (.upd (.array 4 .hole 2) (.binop .mkPair (.var idx) .tt)
      (.var st) (.binop .mkPair .bfalse (.var d))) fun st1 =>
    .ret (.var st1)) fun relFn =>
  .letFn "writeAndRelease" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 2) (.bits 8))) (.var p) .tt) fun st =>
    .letE "idx" (.get (.pairR rfStTy (.pairL .hole (.bits 8))) (.var p) .tt) fun idx =>
    .letE "data" (.get (.pairR rfStTy (.pairR (.bits 2) .hole)) (.var p) .tt) fun d =>
    .ite (.get (.array 4 (.pairL .hole (.bits 8)) 2) (.var st) (.binop .mkPair (.var idx) .tt))
      (.bind "st1" (.upd (.array 4 .hole 2) (.binop .mkPair (.var idx) .tt)
        (.var st) (.binop .mkPair .bfalse (.var d))) fun st1 => .ret (.var st1))
      (.ret (.var st))) fun wrFn =>
  .retFn "test_rfscored_processor_inner" "p" fun p =>
    .letE "st" (.get (.pairL .hole (.bits 2)) (.var p) .tt) fun st =>
    .letE "idx" (.get (.pairR rfStTy .hole) (.var p) .tt) fun idx =>
    .letE "is_locked" (.call isLockedFn (.var p)) fun il =>
    .letE "read_val" (.call readFn (.var p)) fun rv =>
    .letE "st_acq" (.call acqFn (.var p)) fun sa =>
    .letE "st_rel" (.call relFn (.var p)) fun sr =>
    .letE "st_wr" (.call wrFn (.binop .mkPair (.var st) (.binop .mkPair (.var idx) (.const 42#8))))
      fun sw =>
    .ret (.binop .mkPair (.binop .mkPair (.binop .mkPair (.binop .mkPair (.var il) (.var rv))
      (.var sa)) (.var sr)) (.var sw))

#guard checkPosInp rfProcFns "117'h100000000000000000000"

-- 54. test_bht_processor
private def bhtStTy : QType := .array (.bits 2) 16

private def bhtProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair bhtStTy (.pair (.bits 32) (.bits 32))) (.pair bhtStTy (.bits 32)) :=
  .letFn "getIndex" "pc" (fun pc =>
    .ret (.unop (.resize false (n := 32) (m := 4)) (.binop .sru (.var pc) (.const 2#32))))
    fun idxFn =>
  .letFn "newDP" "p" (fun p =>
    .letE "dp" (.get (.pairL .hole .bool) (.var p) .tt) fun dp =>
    .letE "tk" (.get (.pairR (.bits 2) .hole) (.var p) .tt) fun tk =>
    .ite (.var tk)
      (.ret (.ite (.binop .eqBits (.var dp) (.const 3#2)) (.var dp)
        (.binop .add (.var dp) (.const 1#2))))
      (.ret (.ite (.unop .isZero (.var dp)) (.var dp) (.binop .sub (.var dp) (.const 1#2)))))
    fun newDpFn =>
  .letFn "update" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 32) .bool)) (.var p) .tt) fun st =>
    .letE "pc" (.get (.pairR bhtStTy (.pairL .hole .bool)) (.var p) .tt) fun pc =>
    .letE "tk" (.get (.pairR bhtStTy (.pairR (.bits 32) .hole)) (.var p) .tt) fun tk =>
    .letE "index" (.call idxFn (.var pc)) fun ix =>
    .letE "entry" (.get (.array 16 .hole 4) (.var st) (.binop .mkPair (.var ix) .tt)) fun ent =>
    .letE "dp_next" (.call newDpFn (.binop .mkPair (.var ent) (.var tk))) fun dpNext =>
    .bind "st1" (.upd (.array 16 .hole 4) (.binop .mkPair (.var ix) .tt) (.var st) (.var dpNext))
      fun st1 => .ret (.var st1)) fun updFn =>
  .letFn "ppcDp" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 32) (.bits 32))) (.var p) .tt) fun st =>
    .letE "pc" (.get (.pairR bhtStTy (.pairL .hole (.bits 32))) (.var p) .tt) fun pc =>
    .letE "tpc" (.get (.pairR bhtStTy (.pairR (.bits 32) .hole)) (.var p) .tt) fun tpc =>
    .letE "index" (.call idxFn (.var pc)) fun ix =>
    .letE "entry" (.get (.array 16 .hole 4) (.var st) (.binop .mkPair (.var ix) .tt)) fun ent =>
    .letE "dir" (.binop .or (.binop .eqBits (.var ent) (.const 3#2))
      (.binop .eqBits (.var ent) (.const 2#2))) fun dir =>
    .ret (.ite (.var dir) (.var tpc) (.binop .add (.var pc) (.const 4#32)))) fun ppcFn =>
  .retFn "test_bht_processor_inner" "p" fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 32) (.bits 32))) (.var p) .tt) fun st =>
    .letE "pc" (.get (.pairR bhtStTy (.pairL .hole (.bits 32))) (.var p) .tt) fun pc =>
    .letE "st_upd" (.call updFn (.binop .mkPair (.var st) (.binop .mkPair (.var pc) .btrue)))
      fun stUpd =>
    .letE "next_pc" (.call ppcFn (.var p)) fun nextPc =>
    .ret (.binop .mkPair (.var stUpd) (.var nextPc))

#guard checkPosInp bhtProcFns "64'h100000004"

-- 55. test_btb_processor
private def btbStTy : QType :=
  .struct "btb_st" [
    ("targets", .array (.bits 32) 4), ("tags", .array (.bits 8) 4), ("valid", .array .bool 4)
  ]

private def btbTargets : QPath :=
  .struct "btb_st" [] "targets" .hole [("tags", .array (.bits 8) 4), ("valid", .array .bool 4)]
private def btbTags : QPath :=
  .struct "btb_st" [("targets", .array (.bits 32) 4)] "tags" .hole [("valid", .array .bool 4)]
private def btbValid : QPath :=
  .struct "btb_st" [("targets", .array (.bits 32) 4), ("tags", .array (.bits 8) 4)]
    "valid" .hole []

private def btbProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair btbStTy (.pair (.bits 32) (.bits 32))) (.pair btbStTy (.bits 32)) :=
  .letFn "getIndex" "pc" (fun pc => .ret (.unop (.slice 2 2) (.var pc))) fun idxFn =>
  .letFn "getTag" "pc" (fun pc => .ret (.unop (.slice 24 8) (.var pc))) fun tagFn =>
  .letFn "predPc" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 32)) (.var p) .tt) fun st =>
    .letE "pc" (.get (.pairR btbStTy .hole) (.var p) .tt) fun pc =>
    .letE "ix" (.call idxFn (.var pc)) fun ix =>
    .letE "tg" (.call tagFn (.var pc)) fun tg =>
    .letE "ltg" (.get (.struct "btb_st" [("targets", .array (.bits 32) 4)] "tags"
      (.array 4 .hole 2) [("valid", .array .bool 4)])
      (.var st) (.binop .mkPair (.var ix) .tt)) fun ltg =>
    .letE "lv" (.get (.struct "btb_st"
      [("targets", .array (.bits 32) 4), ("tags", .array (.bits 8) 4)]
      "valid" (.array 4 .hole 2) [])
      (.var st) (.binop .mkPair (.var ix) .tt)) fun lv =>
    .ite (.binop .and (.binop .eqBits (.var ltg) (.var tg)) (.var lv))
      (.ret (.get (.struct "btb_st" [] "targets" (.array 4 .hole 2)
        [("tags", .array (.bits 8) 4), ("valid", .array .bool 4)])
        (.var st) (.binop .mkPair (.var ix) .tt)))
      (.ret (.binop .add (.var pc) (.const 4#32)))) fun predFn =>
  .letFn "update" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 32) (.bits 32))) (.var p) .tt) fun st =>
    .letE "pc" (.get (.pairR btbStTy (.pairL .hole (.bits 32))) (.var p) .tt) fun pc =>
    .letE "npc" (.get (.pairR btbStTy (.pairR (.bits 32) .hole)) (.var p) .tt) fun npc =>
    .letE "ix" (.call idxFn (.var pc)) fun ix =>
    .letE "tg" (.call tagFn (.var pc)) fun tg =>
    .letE "v0" (.get btbValid (.var st) .tt) fun v0 =>
    .letE "t0" (.get btbTargets (.var st) .tt) fun t0 =>
    .letE "g0" (.get btbTags (.var st) .tt) fun g0 =>
    .bind "v1" (.upd (.array 4 .hole 2) (.binop .mkPair (.var ix) .tt) (.var v0) .btrue)
      fun v1 =>
    .bind "t1" (.upd (.array 4 .hole 2) (.binop .mkPair (.var ix) .tt) (.var t0) (.var npc))
      fun t1 =>
    .bind "g1" (.upd (.array 4 .hole 2) (.binop .mkPair (.var ix) .tt) (.var g0) (.var tg))
      fun g1 =>
    .bind "s1" (.upd btbValid .tt (.var st) (.var v1)) fun s1 =>
    .bind "s2" (.upd btbTargets .tt (.var s1) (.var t1)) fun s2 =>
    .bind "s3" (.upd btbTags .tt (.var s2) (.var g1)) fun s3 =>
    .ret (.var s3)) fun updFn =>
  .retFn "test_btb_processor_inner" "p" fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 32) (.bits 32))) (.var p) .tt) fun st =>
    .letE "pc" (.get (.pairR btbStTy (.pairL .hole (.bits 32))) (.var p) .tt) fun pc =>
    .letE "st_upd" (.call updFn (.var p)) fun stUpd =>
    .letE "pred_pc" (.call predFn (.binop .mkPair (.var st) (.var pc))) fun predPc =>
    .ret (.binop .mkPair (.var stUpd) (.var predPc))

#guard checkPosInp btbProcFns "196'h100000004"

-- 56. test_csrfile_processor
private def csrStTy : QType :=
  .struct "csr_st" [
    ("csr_mtvec", .bits 32), ("csr_mepc", .bits 32), ("csr_mcause", .bits 32),
    ("csr_mtval", .bits 32), ("csr_mie", .bits 32)
  ]

private def csrPath (nm : String) : QPath :=
  let fs : QStruct := [
    ("csr_mtvec", .bits 32), ("csr_mepc", .bits 32), ("csr_mcause", .bits 32),
    ("csr_mtval", .bits 32), ("csr_mie", .bits 32)
  ]
  let (l, r) := findFieldSplit nm fs
  .struct "csr_st" l nm .hole r

private def csrProcFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair csrStTy (.pair (.bits 12) (.bits 32))) (.pair csrStTy (.bits 32)) :=
  .letFn "readCsr" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.bits 12)) (.var p) .tt) fun st =>
    .letE "csr" (.get (.pairR csrStTy .hole) (.var p) .tt) fun csr =>
    .ite (.binop .eqBits (.var csr) (.const 773#12))
      (.ret (.get (csrPath "csr_mtvec") (.var st) .tt))
      (.ite (.binop .eqBits (.var csr) (.const 833#12))
        (.ret (.get (csrPath "csr_mepc") (.var st) .tt))
        (.ite (.binop .eqBits (.var csr) (.const 834#12))
          (.ret (.get (csrPath "csr_mcause") (.var st) .tt))
          (.ite (.binop .eqBits (.var csr) (.const 835#12))
            (.ret (.get (csrPath "csr_mtval") (.var st) .tt))
            (.ite (.binop .eqBits (.var csr) (.const 0x304#12))
              (.ret (.get (csrPath "csr_mie") (.var st) .tt))
              (.ret (.const 0#32))))))) fun rdFn =>
  .letFn "writeCsr" "p" (fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 12) (.bits 32))) (.var p) .tt) fun st =>
    .letE "csr" (.get (.pairR csrStTy (.pairL .hole (.bits 32))) (.var p) .tt) fun csr =>
    .letE "val" (.get (.pairR csrStTy (.pairR (.bits 12) .hole)) (.var p) .tt) fun v =>
    .ite (.binop .eqBits (.var csr) (.const 773#12))
      (.bind "s" (.upd (csrPath "csr_mtvec") .tt (.var st) (.var v)) fun s => .ret (.var s))
      (.ite (.binop .eqBits (.var csr) (.const 833#12))
        (.bind "s" (.upd (csrPath "csr_mepc") .tt (.var st) (.var v)) fun s => .ret (.var s))
        (.ite (.binop .eqBits (.var csr) (.const 834#12))
          (.bind "s" (.upd (csrPath "csr_mcause") .tt (.var st) (.var v)) fun s => .ret (.var s))
          (.ite (.binop .eqBits (.var csr) (.const 835#12))
            (.bind "s" (.upd (csrPath "csr_mtval") .tt (.var st) (.var v)) fun s => .ret (.var s))
            (.ite (.binop .eqBits (.var csr) (.const 0x304#12))
              (.bind "s" (.upd (csrPath "csr_mie") .tt (.var st) (.var v)) fun s => .ret (.var s))
              (.ret (.var st))))))) fun wrFn =>
  .retFn "test_csrfile_processor_inner" "p" fun p =>
    .letE "st" (.get (.pairL .hole (.pair (.bits 12) (.bits 32))) (.var p) .tt) fun st =>
    .letE "csr" (.get (.pairR csrStTy (.pairL .hole (.bits 32))) (.var p) .tt) fun csr =>
    .letE "st_upd" (.call wrFn (.var p)) fun stUpd =>
    .letE "rd_val" (.call rdFn (.binop .mkPair (.var st) (.var csr))) fun rdVal =>
    .ret (.binop .mkPair (.var stUpd) (.var rdVal))

#guard checkPosInp csrProcFns "192'h0"

/-! ## 5. Real Quartz Circuits for C++17 & SV Simulation Parity -/

-- Circuit 1: Counter (enable + clear + 8-bit wrapping up-counter)
private def counterInTy : QType := .pair .bool .bool
private def counterMod : QSeqModule counterInTy (.bits 8) (.bits 8) where
  name := "Counter8"
  initState := .det 0#8
  step := fun _ _ => .retFn "counter_step" "si" fun si =>
    .letE "st" (.get (.pairL .hole counterInTy) (.var si) .tt) fun st =>
    .letE "inp" (.get (.pairR (.bits 8) .hole) (.var si) .tt) fun inp =>
    .letE "clr" (.get (.pairL .hole .bool) (.var inp) .tt) fun clr =>
    .letE "en" (.get (.pairR .bool .hole) (.var inp) .tt) fun en =>
    .letE "nxt" (.ite (.var clr) (.const 0#8)
      (.ite (.var en) (.binop .add (.var st) (.const 1#8)) (.var st))) fun nxt =>
    .ret (.binop .mkPair (.var nxt) (.var st))

-- Circuit 2: Fifo1 (mixed reset + enqueue/dequeue handshake)
private def fifo1StTy : QType := .struct "Fifo1St" [("valid", .bool), ("data", .bits 16)]
private def fifo1PV : QPath := .struct "Fifo1St" [] "valid" .hole [("data", .bits 16)]
private def fifo1PD : QPath := .struct "Fifo1St" [("valid", .bool)] "data" .hole []
private def fifo1InTy : QType := .pair .bool (.pair .bool (.bits 16))
private def fifo1OutTy : QType := .pair .bool (.pair .bool (.bits 16))

private def fifo1Mod : QSeqModule fifo1InTy fifo1StTy fifo1OutTy where
  name := "Fifo1"
  initState := .struct "Fifo1St" (.cons (.det (t := .bool) 0#1) (.cons (.undef (.bits 16)) .nil))
  step := fun _ _ => .retFn "fifo1_step" "si" fun si =>
    .letE "st" (.get (.pairL .hole fifo1InTy) (.var si) .tt) fun st =>
    .letE "inp" (.get (.pairR fifo1StTy .hole) (.var si) .tt) fun inp =>
    .letE "enq_en" (.get (.pairL .hole (.pair .bool (.bits 16))) (.var inp) .tt) fun enqEn =>
    .letE "deq_en" (.get (.pairR .bool (.pairL .hole (.bits 16))) (.var inp) .tt) fun deqEn =>
    .letE "enq_d" (.get (.pairR .bool (.pairR .bool .hole)) (.var inp) .tt) fun enqD =>
    .letE "is_full" (.get fifo1PV (.var st) .tt) fun isFull =>
    .letE "is_empty" (.unop .isZero (.var isFull)) fun isEmpty =>
    .letE "cur_d" (.get fifo1PD (.var st) .tt) fun curD =>
    .letE "do_deq" (.binop .and (.var deqEn) (.var isFull)) fun doDeq =>
    .letE "do_enq" (.binop .and (.var enqEn) (.var isEmpty)) fun doEnq =>
    .bind "st_deq" (.upd fifo1PV .tt (.var st) .bfalse) fun stDeq =>
    .bind "st_e0" (.upd fifo1PV .tt (.var st) .btrue) fun stE0 =>
    .bind "st_enq" (.upd fifo1PD .tt (.var stE0) (.var enqD)) fun stEnq =>
    .letE "nxt" (.ite (.var doDeq) (.var stDeq)
      (.ite (.var doEnq) (.var stEnq) (.var st))) fun nxt =>
    .ret (.binop .mkPair (.var nxt)
      (.binop .mkPair (.var isFull) (.binop .mkPair (.var isEmpty) (.var curD))))

-- Circuit 3: Alu (32-bit 8-op ALU with stateful accumulator)
private def aluInTy : QType := .pair (.bits 3) (.pair (.bits 32) (.bits 32))
private def aluMod : QSeqModule aluInTy (.bits 32) (.bits 32) where
  name := "Alu32"
  initState := .det 0#32
  step := fun _ _ => .retFn "alu_step" "si" fun si =>
    .letE "acc" (.get (.pairL .hole aluInTy) (.var si) .tt) fun acc =>
    .letE "inp" (.get (.pairR (.bits 32) .hole) (.var si) .tt) fun inp =>
    .letE "op" (.get (.pairL .hole (.pair (.bits 32) (.bits 32))) (.var inp) .tt) fun op =>
    .letE "a" (.get (.pairR (.bits 3) (.pairL .hole (.bits 32))) (.var inp) .tt) fun a =>
    .letE "b" (.get (.pairR (.bits 3) (.pairR (.bits 32) .hole)) (.var inp) .tt) fun b =>
    .letE "r0" (.binop .add (.var a) (.var b)) fun r0 =>
    .letE "r1" (.binop .sub (.var a) (.var b)) fun r1 =>
    .letE "r2" (.binop .and (.var a) (.var b)) fun r2 =>
    .letE "r3" (.binop .or (.var a) (.var b)) fun r3 =>
    .letE "r4" (.binop .xor (.var a) (.var b)) fun r4 =>
    .letE "r5" (.binop .slu (.var a) (.binop .and (.var b) (.const 31#32))) fun r5 =>
    .letE "r6" (.binop .srs (.var a) (.binop .and (.var b) (.const 31#32))) fun r6 =>
    .letE "r7" (.binop .add (.var acc) (.var a)) fun r7 =>
    .letE "res"
      (.ite (.binop .eqBits (.var op) (.const 0#3)) (.var r0)
      (.ite (.binop .eqBits (.var op) (.const 1#3)) (.var r1)
      (.ite (.binop .eqBits (.var op) (.const 2#3)) (.var r2)
      (.ite (.binop .eqBits (.var op) (.const 3#3)) (.var r3)
      (.ite (.binop .eqBits (.var op) (.const 4#3)) (.var r4)
      (.ite (.binop .eqBits (.var op) (.const 5#3)) (.var r5)
      (.ite (.binop .eqBits (.var op) (.const 6#3)) (.var r6) (.var r7)))))))) fun res =>
    .ret (.binop .mkPair (.var res) (.var res))

-- Circuit 4: ShiftReg (8-bit serial-in parallel-out / shift-left register)
private def shiftInTy : QType := .pair .bool .bool
private def shiftMod : QSeqModule shiftInTy (.bits 8) (.bits 8) where
  name := "ShiftReg8"
  initState := .det 0#8
  step := fun _ _ => .retFn "shiftreg_step" "si" fun si =>
    .letE "st" (.get (.pairL .hole shiftInTy) (.var si) .tt) fun st =>
    .letE "inp" (.get (.pairR (.bits 8) .hole) (.var si) .tt) fun inp =>
    .letE "en" (.get (.pairL .hole .bool) (.var inp) .tt) fun en =>
    .letE "din" (.get (.pairR .bool .hole) (.var inp) .tt) fun din =>
    .letE "lo7" (.unop (.slice 0 7) (.var st)) fun lo7 =>
    .letE "shifted" (.binop .app (.var din) (.var lo7)) fun shifted =>
    .letE "nxt" (.ite (.var en) (.var shifted) (.var st)) fun nxt =>
    .ret (.binop .mkPair (.var nxt) (.var nxt))

-- Circuit 5: Mux (4-way 16-bit stateful mux + latch)
private def muxInTy : QType := .pair (.bits 2) (.array (.bits 16) 4)
private def muxMod : QSeqModule muxInTy (.bits 16) (.bits 16) where
  name := "Mux4_16"
  initState := .det 0#16
  step := fun _ _ => .retFn "mux_step" "si" fun si =>
    .letE "inp" (.get (.pairR (.bits 16) .hole) (.var si) .tt) fun inp =>
    .letE "sel" (.get (.pairL .hole (.array (.bits 16) 4)) (.var inp) .tt) fun sel =>
    .letE "vecs" (.get (.pairR (.bits 2) .hole) (.var inp) .tt) fun vecs =>
    .letE "chosen" (.get (.array 4 .hole 2) (.var vecs) (.binop .mkPair (.var sel) .tt)) fun ch =>
    .ret (.binop .mkPair (.var ch) (.var ch))

-- Circuit 6: Arith (16x16 -> 32 MAC accumulator + signed compare)
private def arithInTy : QType := .pair (.bits 16) (.bits 16)
private def arithMod : QSeqModule arithInTy (.bits 32) (.pair (.bits 32) .bool) where
  name := "MacArith"
  initState := .det 0#32
  step := fun _ _ => .retFn "arith_step" "si" fun si =>
    .letE "acc" (.get (.pairL .hole arithInTy) (.var si) .tt) fun acc =>
    .letE "inp" (.get (.pairR (.bits 32) .hole) (.var si) .tt) fun inp =>
    .letE "a" (.get (.pairL .hole (.bits 16)) (.var inp) .tt) fun a =>
    .letE "b" (.get (.pairR (.bits 16) .hole) (.var inp) .tt) fun b =>
    .letE "prod" (.binop (.mul (n := 16) (m := 16) (z := 32)) (.var a) (.var b)) fun prod =>
    .letE "nxt" (.binop .add (.var acc) (.var prod)) fun nxt =>
    .letE "neg" (.binop (.compare true .lt) (.var nxt) (.const 0#32)) fun neg =>
    .ret (.binop .mkPair (.var nxt) (.binop .mkPair (.var nxt) (.var neg)))

-- Circuit 7: Structs (packet pipeline stage with Either payload)
private def pktTy : QType :=
  .struct "Pkt" [("ok", .bool), ("tag", .bits 4), ("val", .either (.bits 8) (.bits 12))]
private def pktPOk : QPath :=
  .struct "Pkt" [] "ok" .hole [("tag", .bits 4), ("val", .either (.bits 8) (.bits 12))]
private def pktPVal : QPath :=
  .struct "Pkt" [("ok", .bool), ("tag", .bits 4)] "val" .hole []

private def structsMod : QSeqModule pktTy pktTy (.bits 16) where
  name := "PktPipe"
  initState := .det pktTy.default
  step := fun _ _ => .retFn "structs_step" "si" fun si =>
    .letE "inp" (.get (.pairR pktTy .hole) (.var si) .tt) fun inp =>
    .letE "okv" (.get pktPOk (.var inp) .tt) fun okv =>
    .letE "tg" (.get (.struct "Pkt" [("ok", .bool)] "tag" .hole
      [("val", .either (.bits 8) (.bits 12))]) (.var inp) .tt) fun tg =>
    .case (.get pktPVal (.var inp) .tt)
      (fun lv =>
        .letE "ext" (.unop (.resize false (n := 8) (m := 12)) (.var lv)) fun ext =>
        .letE "out" (.ite (.var okv) (.binop .app (.var ext) (.var tg)) (.const 0#16)) fun out =>
        .ret (.binop .mkPair (.var inp) (.var out)))
      (fun rv =>
        .letE "out" (.ite (.var okv) (.binop .app (.var rv) (.var tg)) (.const 0#16)) fun out =>
        .ret (.binop .mkPair (.var inp) (.var out)))

-- Circuit 8: Arrays (4-entry 16-bit write-enable register file)
private def rfInTy : QType := .pair .bool (.pair (.bits 2) (.pair (.bits 16) (.bits 2)))
private def rfSt4Ty : QType := .array (.bits 16) 4
private def arraysMod : QSeqModule rfInTy rfSt4Ty (.bits 16) where
  name := "RegFile4x16"
  initState := .det rfSt4Ty.default
  step := fun _ _ => .retFn "arrays_step" "si" fun si =>
    .letE "st" (.get (.pairL .hole rfInTy) (.var si) .tt) fun st =>
    .letE "inp" (.get (.pairR rfSt4Ty .hole) (.var si) .tt) fun inp =>
    .letE "we" (.get (.pairL .hole (.pair (.bits 2) (.pair (.bits 16) (.bits 2))))
      (.var inp) .tt) fun we =>
    .letE "waddr" (.get (.pairR .bool (.pairL .hole (.pair (.bits 16) (.bits 2))))
      (.var inp) .tt) fun wa =>
    .letE "wdata" (.get (.pairR .bool (.pairR (.bits 2) (.pairL .hole (.bits 2))))
      (.var inp) .tt) fun wd =>
    .letE "raddr" (.get (.pairR .bool (.pairR (.bits 2) (.pairR (.bits 16) .hole)))
      (.var inp) .tt) fun ra =>
    .bind "st_w" (.upd (.array 4 .hole 2) (.binop .mkPair (.var wa) .tt) (.var st) (.var wd))
      fun stW =>
    .letE "nxt" (.ite (.var we) (.var stW) (.var st)) fun nxt =>
    .letE "rdata" (.get (.array 4 .hole 2) (.var st) (.binop .mkPair (.var ra) .tt)) fun rd =>
    .ret (.binop .mkPair (.var nxt) (.var rd))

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
