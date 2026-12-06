/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S39 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS39

open LeanQbe.T.Wasm

@[expose] def wf_264_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨368, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨372, 2⟩, .store .i64 .w64 ⟨8, 2⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 380#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_264_s1 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨168, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .call 167, .drop]

@[expose] def wf_264_s2 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨364, 0⟩, .br_if 0,
  .local_get 3, .i32_const 172#32, .binop .i32 .add, .local_get 1, .local_get 2, .call 174,
  .local_get 3, .load .i32 .w8 false ⟨336, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 1,
  .local_get 3, .load .i32 .w32 false ⟨172, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 3,
  .load .i64 .w64 false ⟨176, 2⟩, .local_set 5, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨176, 2⟩, .local_get 3, .local_get 5, .store .i64 .w64 ⟨8, 2⟩, .local_get 3,
  .local_get 3, .load .i64 .w64 false ⟨184, 2⟩, .store .i64 .w64 ⟨16, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨192, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨24, 2⟩, .local_get 3,
  .load .i64 .w64 false ⟨196, 2⟩, .local_set 5, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨196, 2⟩, .local_get 3, .local_get 5, .store .i64 .w64 ⟨28, 2⟩, .local_get 3,
  .local_get 3, .load .i64 .w64 false ⟨204, 2⟩, .store .i64 .w64 ⟨36, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨212, 2⟩, .store .i32 .w32 ⟨44, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨212, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨204, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨216, 2⟩,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨220, 2⟩,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 3]

@[expose] def wf_264_s3 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨224, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨56, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨228, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨232, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨228, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 3, .load .i32 .w32 false ⟨236, 2⟩, .local_set 1,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨240, 2⟩,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨244, 2⟩,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨240, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨244, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨248, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨248, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨80, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨252, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨256, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨252, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨256, 2⟩, .local_get 3, .load .i32 .w32 false ⟨260, 2⟩, .local_set 1,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨260, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨92, 2⟩]

@[expose] def wf_264_s4 : List WInstr := [.local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨264, 2⟩, .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨268, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨264, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨268, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨272, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨272, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨276, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨280, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨276, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨280, 2⟩, .local_get 3, .load .i32 .w32 false ⟨284, 2⟩, .local_set 1,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨288, 2⟩,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨292, 2⟩,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨288, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨292, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨296, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨296, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨300, 2⟩, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨304, 2⟩, .store .i32 .w32 ⟨136, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨300, 2⟩]

@[expose] def wf_264_s5 : List WInstr := [.local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨304, 2⟩, .local_get 3, .load .i32 .w32 false ⟨308, 2⟩, .local_set 1,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨308, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨312, 2⟩,
  .store .i32 .w32 ⟨144, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨316, 2⟩,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨312, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨316, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨320, 2⟩, .local_set 1, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨320, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨152, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨324, 2⟩, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 3, .local_get 3, .load .i64 .w64 false ⟨328, 2⟩, .store .i64 .w64 ⟨160, 2⟩,
  .local_get 3, .i32_const 1#32, .store .i32 .w8 ⟨168, 0⟩, .local_get 4, .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .call 175, .drop, .block (.empty) (wf_264_s1),
  .local_get 3, .load .i32 .w8 false ⟨336, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .local_get 3, .i32_const 172#32, .binop .i32 .add, .call 167, .drop]

@[expose] def wf_264_s6 : List WInstr :=
  wf_264_s2 ++ wf_264_s3 ++ wf_264_s4 ++ wf_264_s5

@[expose] def wf_264_s7 : List WInstr := [.block (.empty) (wf_264_s6), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨12, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨8, 0⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0,
  .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_264_s8 : List WInstr := [.block (.empty) (wf_264_s0), .local_get 1,
  .i32_const 200#32, .binop .i32 .add, .local_set 4, .block (.empty) (wf_264_s7), .local_get 1,
  .i32_const 1#32, .store .i32 .w8 ⟨368, 0⟩, .local_get 1, .local_get 3,
  .load .i64 .w64 false ⟨340, 2⟩, .local_tee 5, .store .i64 .w64 ⟨372, 2⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 5, .store .i64 .w64 ⟨8, 2⟩, .local_get 1,
  .i32_const 380#32, .binop .i32 .add, .local_get 3, .i32_const 348#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_264_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 352#32, .binop .i32 .sub, .local_tee 3, .local_set 6, .i32_const 1020#32,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_264_s8), .local_get 3,
  .i32_const 352#32, .binop .i32 .add, .local_set 6, .i32_const 1020#32, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_264 : WFunc where
  name := "wasm_fn_263"
  typeIdx := 5
  locals := [.i32, .i32, .i64, .i32]
  body := wf_264_s9

@[expose] def wf_265_s0 : List WInstr := [.i32_const 80#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .i32_const 0#32, .i32_const 80#32, .memory_fill]

@[expose] def wf_265_s1 : List WInstr := [
  .block (.empty) [.local_get 3, .br_table [3, 1, 2, 0] 4], .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨188, 2⟩, .local_tee 3, .store .i32 .w32 ⟨204, 2⟩, .local_get 5,
  .local_get 1, .load .i32 .w32 false ⟨192, 2⟩, .local_get 3, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨208, 2⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨204, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 5, .i32_const 212#32,
  .binop .i32 .add, .local_get 2, .local_get 4, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .call 267, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 5,
  .load .i32 .w32 false ⟨212, 2⟩, .local_set 2, .local_get 5, .load .i32 .w32 false ⟨216, 2⟩,
  .local_set 3, .block (.empty) (wf_265_s0), .local_get 0, .local_get 3,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨84, 2⟩, .local_get 0,
  .local_get 3, .local_get 2, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 5, .load .i32 .w32 false ⟨220, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .br 4]

@[expose] def wf_265_s2 : List WInstr := [.i32_const 80#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .i32_const 0#32, .i32_const 80#32, .memory_fill]

@[expose] def wf_265_s3 : List WInstr := [.block (.empty) (wf_265_s1), .local_get 5,
  .i32_const 192#32, .binop .i32 .add, .local_get 2, .local_get 4, .call 254, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 5, .load .i32 .w32 false ⟨192, 2⟩,
  .local_set 2, .local_get 5, .load .i32 .w32 false ⟨196, 2⟩, .local_set 3,
  .block (.empty) (wf_265_s2), .local_get 0, .local_get 3, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 0, .local_get 2, .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 3,
  .local_get 2, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨200, 2⟩, .store .i32 .w32 ⟨92, 2⟩, .br 3]

@[expose] def wf_265_s4 : List WInstr := [.i32_const 80#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .i32_const 0#32, .i32_const 80#32, .memory_fill]

@[expose] def wf_265_s5 : List WInstr := [.block (.empty) (wf_265_s3), .local_get 5,
  .i32_const 180#32, .binop .i32 .add, .local_get 2, .local_get 4, .call 256, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 5, .load .i32 .w32 false ⟨180, 2⟩,
  .local_set 2, .local_get 5, .load .i32 .w32 false ⟨184, 2⟩, .local_set 3,
  .block (.empty) (wf_265_s4), .local_get 0, .local_get 3, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 0, .local_get 2, .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 3,
  .local_get 2, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨188, 2⟩, .store .i32 .w32 ⟨92, 2⟩, .br 2]

@[expose] def wf_265_s6 : List WInstr := [.block (.empty) (wf_265_s5), .local_get 5,
  .i32_const 96#32, .binop .i32 .add, .local_get 2, .call 268, .local_set 2, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .store .i32 .w32 ⟨16, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨24, 3⟩, .store .i64 .w64 ⟨28, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨36, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨44, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨84, 2⟩, .local_get 0, .i32_const 92#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨56, 3⟩, .store .i64 .w64 ⟨60, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨64, 3⟩, .store .i64 .w64 ⟨68, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨72, 3⟩, .store .i64 .w64 ⟨76, 2⟩, .local_get 0, .local_get 3,
  .local_get 4, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨96, 2⟩,
  .br 1]

@[expose] def wf_265_s7 : List WInstr := [.block (.empty) (wf_265_s6), .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .local_get 2, .call 268, .local_set 2, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .store .i32 .w32 ⟨16, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨24, 3⟩, .store .i64 .w64 ⟨28, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨36, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨44, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨84, 2⟩, .local_get 0, .i32_const 92#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨56, 3⟩, .store .i64 .w64 ⟨60, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨64, 3⟩, .store .i64 .w64 ⟨68, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨72, 3⟩, .store .i64 .w64 ⟨76, 2⟩, .local_get 0, .local_get 3,
  .local_get 4, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨96, 2⟩]

@[expose] def wf_265_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 224#32, .binop .i32 .sub, .local_tee 5, .local_set 6,
  .i32_const 1020#32, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 12#32,
  .binop .i32 .add, .local_set 2, .block (.empty) (wf_265_s7), .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 5, .i32_const 224#32, .binop .i32 .add, .local_set 6,
  .i32_const 1020#32, .local_get 6, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_265 : WFunc where
  name := "wasm_fn_264"
  typeIdx := 2
  locals := [.i32, .i32, .i32]
  body := wf_265_s8

@[expose] def wf_266_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 8, .local_get 7, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0,
  .local_get 7, .local_get 8, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_266_s1 : List WInstr := [.local_get 8, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .le_u, .br_if 0, .i32_const 1#32, .local_set 7,
  .br 1]

@[expose] def wf_266_s2 : List WInstr := [.block (.empty) (wf_266_s1), .local_get 7,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_u,
  .br_if 1, .i32_const 2#32, .local_set 7]

@[expose] def wf_266_s3 : List WInstr := [.block (.empty) (wf_266_s2), .local_get 0,
  .local_get 7, .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .br 3]

@[expose] def wf_266_s4 : List WInstr := [.local_get 2, .local_get 2, .local_get 7,
  .local_get 6, .i32_const 46#32, .binop .i32 .add, .local_get 6, .i32_const 40#32,
  .binop .i32 .add, .local_get 6, .i32_const 36#32, .binop .i32 .add, .local_set 11,
  .local_set 10, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 11, .store .i32 .w32 ⟨8, 2⟩,
  .call 270, .i32_const 1020#32, .local_get 9, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .eqz .i32, .br_if 0, .local_get 0, .i32_const 512#32,
  .store .i32 .w16 ⟨0, 0⟩, .br 3]

@[expose] def wf_266_s5 : List WInstr := [.block (.empty) (wf_266_s0),
  .block (.empty) (wf_266_s3), .local_get 6, .local_get 2, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 6, .local_get 1, .store .i32 .w32 ⟨12, 2⟩, .local_get 6, .local_get 4,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 6, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨24, 2⟩, .local_get 6, .local_get 6, .i32_const 47#32,
  .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩, .local_get 6, .i32_const 12#32, .binop .i32 .add,
  .call 235, .eqz .i32, .br_if 1, .block (.empty) (wf_266_s4), .local_get 6, .i32_const 10#32,
  .binop .i32 .add, .local_get 1, .local_get 2, .local_get 3, .local_get 4, .local_get 5,
  .local_set 11, .local_set 10, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .call 271, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .load .i32 .w8 false ⟨10, 0⟩, .br_if 0]

@[expose] def wf_266_s6 : List WInstr := [.loop (.empty) (wf_266_s5), .local_get 0,
  .local_get 6, .load .i32 .w8 false ⟨11, 0⟩, .store .i32 .w8 ⟨1, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_266_s7 : List WInstr := [.block (.empty) (wf_266_s6), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩]

@[expose] def wf_266_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 6, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨296, 2⟩,
  .local_set 7, .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨47, 0⟩, .local_get 6,
  .i32_const 0#32, .store .i32 .w8 ⟨46, 0⟩, .local_get 6, .local_get 7,
  .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨36, 2⟩, .block (.empty) (wf_266_s7), .local_get 6, .i32_const 48#32,
  .binop .i32 .add, .local_set 9, .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_266 : WFunc where
  name := "wasm_fn_265"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_266_s8

@[expose] def wf_267_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 6, .local_get 7, .binop .i32 .sub, .local_tee 6, .call 289, .local_set 5,
  .local_get 6, .eqz .i32, .br_if 0, .local_get 5, .local_get 7, .local_get 6, .memory_copy]

@[expose] def wf_267_s1 : List WInstr := [.local_get 7, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .relop .i32 .lt_u, .br_if 0, .local_get 8,
  .local_set 11, .br 4]

@[expose] def wf_267_s2 : List WInstr := [.local_get 7, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 11, .br_if 0, .block (.empty) (wf_267_s1), .local_get 7, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 12, .br 1]

@[expose] def wf_267_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 10, .local_get 7, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 12,
  .relop .i32 .gt_u, .br_if 0, .local_get 8, .local_set 11, .br 5]

@[expose] def wf_267_s4 : List WInstr := [.block (.empty) (wf_267_s2),
  .block (.empty) (wf_267_s3), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10]

@[expose] def wf_267_s5 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0,
  .block (.empty) (wf_267_s4), .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 10,
  .local_get 12, .binop .i32 .add, .local_get 7, .local_get 11, .select, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 10]

@[expose] def wf_267_s6 : List WInstr := [.block (.empty) (wf_267_s5), .local_get 4,
  .i32_const 40#32, .binop .i32 .add, .local_get 10, .i32_const 2#32, .local_get 10,
  .i32_const 2#32, .relop .i32 .lt_u, .select, .i32_const 12#32, .binop .i32 .mul,
  .binop .i32 .add, .local_set 11, .local_get 7, .i32_const 0#32, .relop .i32 .lt_s, .br_if 1,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10]

@[expose] def wf_267_s7 : List WInstr := [.local_get 7, .local_get 10, .relop .i32 .lt_u,
  .br_if 0, .i32_const 0#32, .local_set 10, .br 4]

@[expose] def wf_267_s8 : List WInstr := [.block (.empty) (wf_267_s6),
  .block (.empty) (wf_267_s7), .local_get 7, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 12, .br 2]

@[expose] def wf_267_s9 : List WInstr := [.block (.empty) (wf_267_s8), .local_get 7,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 12, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 10]

@[expose] def wf_267_s10 : List WInstr := [.local_get 10, .local_get 12, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .local_set 10, .br 2]

@[expose] def wf_267_s11 : List WInstr := [.block (.empty) (wf_267_s9),
  .block (.empty) (wf_267_s10), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10]

@[expose] def wf_267_s12 : List WInstr := [.block (.empty) (wf_267_s11), .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 10, .local_get 12, .binop .i32 .add, .local_get 7,
  .local_get 7, .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10]

@[expose] def wf_267_s13 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7, .i32_const 2#32, .local_set 10, .block (.empty) (wf_267_s12), .local_get 4,
  .local_get 7, .store .i32 .w32 ⟨36, 2⟩, .local_get 4, .local_get 10, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 4, .local_get 4, .load .i64 .w64 false ⟨32, 2⟩, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 11, .local_get 4, .i32_const 16#32, .binop .i32 .add, .call 269, .local_get 6,
  .i32_const 4#32, .binop .i32 .add, .local_tee 6, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_267_s14 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_267_s13)]

@[expose] def wf_267_s15 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .local_get 0, .i32_const 0#32, .local_get 7, .local_get 6, .binop .i32 .sub,
  .local_tee 6, .call 303, .local_tee 7, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 7, .local_get 6, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_267_s16 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 12, .local_get 4, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 13, .local_set 6, .local_get 12, .local_set 10, .br 1]

@[expose] def wf_267_s17 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 11, .local_get 4, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 14, .local_set 6, .local_get 11, .local_set 10, .br 1]

@[expose] def wf_267_s18 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ge_u,
  .br_if 0, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 6,
  .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_set 6]

@[expose] def wf_267_s19 : List WInstr := [.block (.empty) (wf_267_s18), .local_get 6,
  .local_get 7, .relop .i32 .lt_u, .local_set 9, .local_get 7, .i32_const 4294967292#32,
  .binop .i32 .add, .local_set 7, .local_get 9, .br_if 0]

@[expose] def wf_267_s20 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 7, .relop .i32 .ge_u,
  .br_if 0, .local_get 7, .i32_const 4294967292#32, .binop .i32 .add, .local_set 7,
  .loop (.empty) (wf_267_s19)]

@[expose] def wf_267_s21 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .call 292]

@[expose] def wf_267_s22 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_267_s23 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 10,
  .call 292]

@[expose] def wf_267_s24 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .call 292]

@[expose] def wf_267_s25 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 10, .local_get 4, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 7, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_267_s16), .block (.empty) (wf_267_s17),
  .block (.empty) (wf_267_s20), .block (.empty) (wf_267_s21), .block (.empty) (wf_267_s22),
  .block (.empty) (wf_267_s23), .block (.empty) (wf_267_s24), .local_get 4, .i32_const 80#32,
  .binop .i32 .add, .local_set 19, .i32_const 1020#32, .local_get 19, .store .i32 .w32 ⟨0, 2⟩,
  .return_]

@[expose] def wf_267_s26 : List WInstr := [.local_get 10, .local_get 9, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 17, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .local_get 16, .wrap_i64, .local_tee 18, .relop .i32 .gt_u, .br_if 0, .local_get 7,
  .local_set 6, .local_get 8, .local_get 18, .relop .i32 .lt_u, .br_if 1, .local_get 7,
  .local_set 6, .local_get 10, .local_get 7, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩, .local_get 17, .load .i32 .w32 false ⟨4, 2⟩,
  .relop .i32 .ge_s, .br_if 1]

@[expose] def wf_267_s27 : List WInstr := [.local_get 9, .i32_const 1#32, .binop .i32 .or,
  .local_tee 9, .local_get 11, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_267_s26),
  .local_get 9, .local_set 6]

@[expose] def wf_267_s28 : List WInstr := [.local_get 10, .local_get 6, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 18, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .local_get 10, .local_get 12, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 17, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .lt_u, .br_if 0,
  .local_get 8, .local_get 9, .relop .i32 .lt_u, .br_if 1, .local_get 18,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 17, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ge_s,
  .br_if 1]

@[expose] def wf_267_s29 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ge_u,
  .br_if 0, .block (.empty) (wf_267_s28), .local_get 12, .local_set 6]

@[expose] def wf_267_s30 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .eq,
  .br_if 0, .local_get 10, .local_get 7, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 7, .load .i64 .w64 false ⟨0, 2⟩, .local_set 16, .local_get 7, .local_get 10,
  .local_get 6, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 12,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 12, .local_get 16,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .local_set 7, .br 1]

@[expose] def wf_267_s31 : List WInstr := [.local_get 7, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 9, .i32_const 2#32, .binop .i32 .add, .local_set 12, .block (.empty) (wf_267_s27),
  .block (.empty) (wf_267_s29), .block (.empty) (wf_267_s30)]

@[expose] def wf_267_s32 : List WInstr := [.local_get 7, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_267_s33 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_267_s34 : List WInstr := [.block (.empty) (wf_267_s32),
  .block (.empty) (wf_267_s33), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_267_s35 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .binop .i32 .sub,
  .local_tee 6, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 9, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_267_s34), .local_get 0, .local_get 10, .local_get 7,
  .local_get 11, .local_get 7, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 7, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 7, .local_get 6, .binop .i32 .add, .local_set 7]

@[expose] def wf_267_s36 : List WInstr := [.local_get 15, .i64_const 0#64, .relop .i64 .lt_s,
  .local_tee 6, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .local_get 12, .relop .i32 .le_u, .br_if 4, .local_get 12, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 11, .br 1]

@[expose] def wf_267_s37 : List WInstr := [.block (.empty) (wf_267_s36), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 12, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 11, .relop .i32 .le_u, .br_if 3, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10]

@[expose] def wf_267_s38 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_267_s37), .local_get 7, .local_get 10, .local_get 11, .binop .i32 .add,
  .local_get 12, .local_get 6, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .br 1]

@[expose] def wf_267_s39 : List WInstr := [.local_get 9, .local_get 6, .local_get 7,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_tee 10, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 12, .relop .i32 .ge_s, .br_if 0,
  .local_get 10, .i32_const 1#32, .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_267_s40 : List WInstr := [.block (.empty) (wf_267_s39), .local_get 10,
  .local_set 6, .local_get 11, .local_get 12, .relop .i32 .le_s, .br_if 2]

@[expose] def wf_267_s41 : List WInstr := [.block (.empty) (wf_267_s40), .local_get 7,
  .local_get 6, .relop .i32 .ge_u, .br_if 2, .br 0]

@[expose] def wf_267_s42 : List WInstr := [.block (.empty) (wf_267_s38), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 9, .relop .i32 .eq, .br_if 1, .local_get 7, .local_get 9, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 6, .i32_const 0#32, .local_set 7,
  .loop (.empty) (wf_267_s41)]

@[expose] def wf_267_s43 : List WInstr := [.local_get 6, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .relop .i32 .lt_u, .br_if 0, .local_get 14,
  .local_set 8, .br 4]

@[expose] def wf_267_s44 : List WInstr := [.local_get 6, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 8, .br_if 0, .block (.empty) (wf_267_s43), .local_get 6, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 11, .br 1]

@[expose] def wf_267_s45 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 12, .local_get 6, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 11,
  .relop .i32 .gt_u, .br_if 0, .local_get 14, .local_set 8, .br 5]

@[expose] def wf_267_s46 : List WInstr := [.block (.empty) (wf_267_s44),
  .block (.empty) (wf_267_s45), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12]

@[expose] def wf_267_s47 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0,
  .block (.empty) (wf_267_s46), .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 12,
  .local_get 11, .binop .i32 .add, .local_get 6, .local_get 8, .select, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 12]

@[expose] def wf_267_s48 : List WInstr := [.block (.empty) (wf_267_s47), .local_get 4,
  .i32_const 40#32, .binop .i32 .add, .local_get 12, .i32_const 2#32, .local_get 12,
  .i32_const 2#32, .relop .i32 .lt_u, .select, .i32_const 12#32, .binop .i32 .mul,
  .binop .i32 .add, .local_set 8, .local_get 6, .i32_const 0#32, .relop .i32 .lt_s, .br_if 1,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12]

@[expose] def wf_267_s49 : List WInstr := [.local_get 6, .local_get 12, .relop .i32 .lt_u,
  .br_if 0, .i32_const 0#32, .local_set 12, .br 4]

@[expose] def wf_267_s50 : List WInstr := [.block (.empty) (wf_267_s48),
  .block (.empty) (wf_267_s49), .local_get 6, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 11, .br 2]

@[expose] def wf_267_s51 : List WInstr := [.block (.empty) (wf_267_s50), .local_get 6,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 11, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 12]

@[expose] def wf_267_s52 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .local_set 12, .br 2]

@[expose] def wf_267_s53 : List WInstr := [.block (.empty) (wf_267_s51),
  .block (.empty) (wf_267_s52), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12]

@[expose] def wf_267_s54 : List WInstr := [.block (.empty) (wf_267_s53), .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 12, .local_get 11, .binop .i32 .add, .local_get 6,
  .local_get 6, .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12]

@[expose] def wf_267_s55 : List WInstr := [.local_get 6, .br_if 0, .i32_const 2#32,
  .local_set 12, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 11, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6,
  .block (.empty) (wf_267_s54), .local_get 4, .local_get 6, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 4, .local_get 12, .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 4,
  .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 8, .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .call 269, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩,
  .local_set 12]

@[expose] def wf_267_s56 : List WInstr := [.local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨44, 2⟩, .local_get 7, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 6,
  .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 6, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_267_s55), .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 10, .i32_const 1#32,
  .binop .i32 .add, .local_tee 10, .local_get 12, .local_get 9, .binop .i32 .add,
  .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ge_u, .br_if 1, .br 0]

@[expose] def wf_267_s57 : List WInstr := [.local_get 4, .i32_const 40#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_267_s25), .local_get 6, .local_get 7,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 10, .load .i64 .w64 false ⟨0, 2⟩, .local_set 15, .local_get 10, .local_get 7,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 16, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .local_get 10, .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .local_set 11,
  .i32_const 0#32, .local_set 7, .i32_const 0#32, .local_set 6, .loop (.empty) (wf_267_s31),
  .local_get 15, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .local_set 12,
  .block (.empty) (wf_267_s35), .local_get 7, .local_get 12, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 7, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_267_s42), .local_get 10, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 12, .local_get 10,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 9, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩,
  .relop .i32 .ge_u, .br_if 0, .local_get 10, .i32_const 2#32, .binop .i32 .shl, .local_set 7,
  .loop (.empty) (wf_267_s56)]

@[expose] def wf_267_s58 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 4, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 5,
  .block (.empty) (wf_267_s0), .local_get 4, .i32_const 72#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 64#32, .binop .i32 .add,
  .local_tee 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 56#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 48#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨40, 3⟩, .block (.empty) (wf_267_s14), .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .block (.empty) (wf_267_s15), .local_get 4, .i32_const 40#32, .binop .i32 .add,
  .i32_const 12#32, .binop .i32 .add, .local_set 13, .local_get 4, .i32_const 64#32,
  .binop .i32 .add, .local_set 14, .loop (.empty) (wf_267_s57)]

@[expose] def wf_267 : WFunc where
  name := "wasm_fn_266"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32,
    .i32, .i32]
  body := wf_267_s58

@[expose] def wf_268_s0 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 4, .local_get 3, .memory_copy]

@[expose] def wf_268_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 3, .local_get 4, .binop .i32 .sub, .local_tee 3, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 5, .local_get 3, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_268_s0), .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_268_s2 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 4, .local_get 3, .memory_copy]

@[expose] def wf_268_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 3, .local_get 4, .binop .i32 .sub, .local_tee 3, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 0, .local_get 5, .local_get 3, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨28, 2⟩, .block (.empty) (wf_268_s2), .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_268_s4 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 4, .local_get 3, .memory_copy]

@[expose] def wf_268_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 3, .local_get 4, .binop .i32 .sub, .local_tee 3, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨36, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 0, .local_get 5, .local_get 3, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_268_s4), .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_268_s6 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 4, .local_get 3, .memory_copy]

@[expose] def wf_268_s7 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 3, .local_get 4, .binop .i32 .sub, .local_tee 3, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 0, .local_get 5, .local_get 3, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_268_s6), .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨48, 2⟩]

@[expose] def wf_268_s8 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 4, .local_get 3, .memory_copy]

@[expose] def wf_268_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 3, .local_get 4, .binop .i32 .sub, .local_tee 3, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 0, .local_get 5, .local_get 3, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨64, 2⟩, .block (.empty) (wf_268_s8), .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨60, 2⟩]

@[expose] def wf_268_s10 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 5, .local_get 1, .memory_copy]

@[expose] def wf_268_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 3, .local_get 5, .binop .i32 .sub, .local_tee 1, .call 289,
  .local_tee 3, .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 0, .local_get 3, .local_get 1, .binop .i32 .add, .local_tee 4,
  .store .i32 .w32 ⟨76, 2⟩, .block (.empty) (wf_268_s10), .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨72, 2⟩]

@[expose] def wf_268_s12 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 2, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨12, 2⟩, .block (.empty) (wf_268_s1), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨28, 2⟩,
  .block (.empty) (wf_268_s3), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨32, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_268_s5),
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_268_s7), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩,
  .block (.empty) (wf_268_s9), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨68, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨76, 2⟩, .block (.empty) (wf_268_s11),
  .local_get 0]

@[expose] def wf_268 : WFunc where
  name := "wasm_fn_267"
  typeIdx := 6
  locals := [.i64, .i32, .i32, .i32, .i32]
  body := wf_268_s12

@[expose] def wf_269_s0 : List WInstr := [.local_get 1, .local_get 3, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_269_s1 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_269_s2 : List WInstr := [.block (.empty) (wf_269_s0),
  .block (.empty) (wf_269_s1), .local_get 4, .i32_const 2#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_269_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_tee 4, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_269_s2), .local_get 0, .local_get 3, .local_get 1,
  .local_get 6, .local_get 1, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 1, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 1, .local_get 4, .binop .i32 .add, .local_tee 1,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_269_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 3, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5,
  .i32_const 1#32, .binop .i32 .shr_u, .local_tee 3, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 6,
  .local_get 4, .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .relop .i32 .lt_u, .br_if 0, .local_get 6, .local_get 7, .relop .i32 .lt_u, .br_if 2,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .relop .i32 .ge_s, .br_if 2]

@[expose] def wf_269_s5 : List WInstr := [.local_get 3, .i32_const 3#32, .binop .i32 .shl,
  .local_set 4, .block (.empty) (wf_269_s4), .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 2, .local_get 1, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .local_get 2, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_269_s6 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 3, .eqz .i32, .br_if 0,
  .loop (.empty) (wf_269_s5)]

@[expose] def wf_269_s7 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 2, .block (.empty) (wf_269_s3), .local_get 1, .local_get 2,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 8#32, .binop .i32 .add, .local_tee 1, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_269_s6)]

@[expose] def wf_269 : WFunc where
  name := "wasm_fn_268"
  typeIdx := 4
  locals := [.i64, .i32, .i32, .i32, .i32, .i32]
  body := wf_269_s7

@[expose] def wf_270_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 4, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 1,
  .load .i32 .w32 false ⟨244, 2⟩, .local_set 2, .br 1]

@[expose] def wf_270_s1 : List WInstr := [.block (.empty) (wf_270_s0), .i32_const 0#32,
  .local_set 3, .local_get 0, .load .i32 .w8 false ⟨300, 0⟩, .i32_const 1#32, .relop .i32 .ne,
  .br_if 1, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 0, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .i32_const 50000#32, .relop .i32 .lt_u,
  .br_if 1, .i32_const 1#32, .local_set 3, .local_get 1, .load .i32 .w32 false ⟨244, 2⟩,
  .local_tee 2, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .i32_const 100#32,
  .binop .i32 .mul, .local_get 1, .load .i32 .w32 false ⟨240, 2⟩, .local_tee 1, .i32_const 1#32,
  .local_get 1, .i32_const 1#32, .relop .i32 .gt_u, .select, .relop .i32 .lt_u, .br_if 1,
  .local_get 4, .local_get 0, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_270_s2 : List WInstr := [.block (.empty) (wf_270_s1), .local_get 5,
  .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 3]

@[expose] def wf_270_s3 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 6,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .block (.empty) (wf_270_s2), .local_get 3]

@[expose] def wf_270 : WFunc where
  name := "wasm_fn_269"
  typeIdx := 3
  locals := [.i32, .i32, .i32]
  body := wf_270_s3

@[expose] def wf_271_s0 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨288, 0⟩, .br_if 0,
  .local_get 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_tee 8, .i32_const 4#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_271_s1 : List WInstr := [.block (.empty) (wf_271_s0), .local_get 6,
  .i32_const 0#32, .store .i32 .w8 ⟨40, 0⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w8 ⟨36, 0⟩, .local_get 6, .local_get 7, .i32_const 4294967292#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨32, 2⟩, .local_get 6,
  .local_get 2, .store .i32 .w32 ⟨28, 2⟩, .local_get 6, .local_get 2,
  .load .i32 .w32 false ⟨296, 2⟩, .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 1,
  .local_get 6, .i32_const 28#32, .binop .i32 .add, .call 272, .br 1]

@[expose] def wf_271_s2 : List WInstr := [.block (.empty) (wf_271_s1), .local_get 6,
  .local_get 4, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 8, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨24, 2⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 1,
  .local_get 2, .local_get 3, .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_get 5,
  .local_set 11, .local_set 10, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .call 273, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_271_s3 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 6, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 7, .block (.empty) (wf_271_s2), .local_get 6, .i32_const 48#32, .binop .i32 .add,
  .local_set 9, .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_271 : WFunc where
  name := "wasm_fn_270"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_271_s3

@[expose] def funcsS39 : List WFunc := [wf_264, wf_265, wf_266, wf_267, wf_268, wf_269, wf_270,
  wf_271]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS39
