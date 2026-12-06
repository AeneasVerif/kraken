/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S34 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS34

open LeanQbe.T.Wasm

@[expose] def wf_231_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨288, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 1, .load .i32 .w8 false ⟨1, 0⟩,
  .store .i32 .w8 ⟨304, 0⟩, .br 1]

@[expose] def wf_231_s1 : List WInstr := [.local_get 2, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨248, 3⟩,
  .store .i64 .w64 ⟨248, 3⟩, .local_get 1, .load .i64 .w64 false ⟨256, 3⟩, .local_set 4,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨256, 2⟩, .local_get 0, .local_get 4,
  .store .i64 .w64 ⟨256, 3⟩, .local_get 1, .load .i64 .w64 false ⟨264, 3⟩, .local_set 4,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨260, 2⟩, .local_get 0, .local_get 4,
  .store .i64 .w64 ⟨264, 3⟩]

@[expose] def wf_231_s2 : List WInstr := [.block (.empty) (wf_231_s0), .local_get 0,
  .local_get 3, .local_get 2, .call 234, .local_tee 1, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .load .i32 .w32 false ⟨40, 2⟩, .local_set 2,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 1, .load .i64 .w64 false ⟨44, 2⟩, .local_set 4,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 0, .local_get 4,
  .store .i64 .w64 ⟨44, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 1,
  .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨60, 2⟩,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩,
  .local_get 1, .load .i64 .w64 false ⟨64, 3⟩, .local_set 4, .local_get 1]

@[expose] def wf_231_s3 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 0, .local_get 4, .store .i64 .w64 ⟨64, 3⟩, .local_get 1,
  .load .i64 .w64 false ⟨72, 3⟩, .local_set 4, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨68, 2⟩, .local_get 0, .local_get 4, .store .i64 .w64 ⟨72, 3⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨80, 3⟩, .store .i64 .w64 ⟨80, 3⟩, .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨80, 3⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨92, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨96, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨104, 2⟩, .local_set 2, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 1, .load .i32 .w32 false ⟨120, 2⟩, .local_set 2,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 0]

@[expose] def wf_231_s4 : List WInstr := [.local_get 2, .store .i32 .w32 ⟨120, 2⟩, .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨124, 2⟩, .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨128, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 1, .load .i32 .w32 false ⟨132, 2⟩, .local_set 2,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 1, .load .i32 .w8 false ⟨144, 0⟩,
  .store .i32 .w8 ⟨144, 0⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨148, 2⟩,
  .store .i64 .w64 ⟨148, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨156, 2⟩,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨160, 2⟩,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨160, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨164, 2⟩, .local_set 2, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨164, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨164, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨168, 2⟩, .store .i32 .w32 ⟨168, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨172, 2⟩, .store .i32 .w32 ⟨172, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨168, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 1, .load .i32 .w32 false ⟨176, 2⟩, .local_set 2,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨176, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨176, 2⟩, .local_get 0]

@[expose] def wf_231_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨180, 2⟩,
  .store .i32 .w32 ⟨180, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨184, 2⟩,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨180, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨184, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨188, 2⟩, .local_set 2, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨188, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨192, 2⟩, .store .i32 .w32 ⟨192, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨196, 2⟩, .store .i32 .w32 ⟨196, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨192, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 1, .load .i32 .w32 false ⟨200, 2⟩, .local_set 2,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨200, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨204, 2⟩,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨208, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨204, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨208, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨212, 2⟩, .local_set 2, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨212, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨212, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨216, 2⟩, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨220, 2⟩, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨216, 2⟩, .local_get 1]

@[expose] def wf_231_s6 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨224, 2⟩, .local_set 2, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨224, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨228, 2⟩, .store .i32 .w32 ⟨228, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨232, 2⟩, .store .i32 .w32 ⟨232, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨228, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 1, .load .i32 .w32 false ⟨236, 2⟩, .local_set 2,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨236, 2⟩, .local_get 1, .load .i64 .w64 false ⟨240, 3⟩, .local_set 4,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨248, 0⟩, .local_get 0, .local_get 4,
  .store .i64 .w64 ⟨240, 3⟩, .local_get 0, .local_get 1, .load .i32 .w8 false ⟨272, 0⟩,
  .local_tee 2, .store .i32 .w8 ⟨272, 0⟩, .block (.empty) (wf_231_s1), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨304, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨288, 0⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨276, 2⟩,
  .store .i32 .w32 ⟨276, 2⟩, .local_get 1, .load .i64 .w64 false ⟨280, 3⟩, .local_set 4,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩, .local_get 0, .local_get 4,
  .store .i64 .w64 ⟨280, 3⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨276, 2⟩,
  .local_get 1, .call 218, .drop]

@[expose] def wf_231_s7 : List WInstr :=
  wf_231_s2 ++ wf_231_s3 ++ wf_231_s4 ++ wf_231_s5 ++ wf_231_s6

@[expose] def wf_231_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 288#32, .binop .i32 .sub, .local_tee 3, .local_set 5, .i32_const 1020#32,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_231_s7), .local_get 3,
  .i32_const 288#32, .binop .i32 .add, .local_set 5, .i32_const 1020#32, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_231 : WFunc where
  name := "wasm_fn_230"
  typeIdx := 5
  locals := [.i32, .i64, .i32]
  body := wf_231_s8

@[expose] def wf_232_s0 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_232_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 3, .binop .i32 .sub, .local_tee 2, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4, .local_get 2,
  .binop .i32 .add, .local_tee 5, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_232_s0),
  .local_get 0, .local_get 5, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_232_s2 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_232_s1), .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨24, 0⟩, .return_]

@[expose] def wf_232_s3 : List WInstr := [.block (.empty) (wf_232_s2), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨24, 0⟩]

@[expose] def wf_232 : WFunc where
  name := "wasm_fn_231"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32]
  body := wf_232_s3

@[expose] def wf_233_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 8, .local_get 7, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0,
  .local_get 7, .local_get 8, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_233_s1 : List WInstr := [.local_get 8, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .le_u, .br_if 0, .i32_const 1#32, .local_set 7,
  .br 1]

@[expose] def wf_233_s2 : List WInstr := [.block (.empty) (wf_233_s1), .local_get 7,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_u,
  .br_if 1, .i32_const 2#32, .local_set 7]

@[expose] def wf_233_s3 : List WInstr := [.block (.empty) (wf_233_s2), .local_get 0,
  .local_get 7, .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .br 3]

@[expose] def wf_233_s4 : List WInstr := [.block (.empty) (wf_233_s0),
  .block (.empty) (wf_233_s3), .local_get 6, .local_get 2, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 6, .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 6, .local_get 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 6, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨12, 2⟩, .local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨16, 2⟩, .local_get 6, .local_get 6, .i32_const 31#32,
  .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .call 235, .eqz .i32, .br_if 1, .local_get 6, .i32_const 2#32, .binop .i32 .add, .local_get 1,
  .local_get 2, .local_get 3, .local_get 4, .local_get 5, .local_set 11, .local_set 10,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .call 236,
  .i32_const 1020#32, .local_get 9, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 6, .load .i32 .w8 false ⟨2, 0⟩, .br_if 0]

@[expose] def wf_233_s5 : List WInstr := [.loop (.empty) (wf_233_s4), .local_get 0,
  .local_get 6, .load .i32 .w8 false ⟨3, 0⟩, .store .i32 .w8 ⟨1, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_233_s6 : List WInstr := [.block (.empty) (wf_233_s5), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩]

@[expose] def wf_233_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 6, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨296, 2⟩,
  .local_set 7, .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨31, 0⟩,
  .block (.empty) (wf_233_s6), .local_get 6, .i32_const 32#32, .binop .i32 .add, .local_set 9,
  .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_233 : WFunc where
  name := "wasm_fn_232"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_233_s7

@[expose] def wf_234_s0 : List WInstr := [.local_get 3, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨248, 3⟩,
  .store .i64 .w64 ⟨248, 3⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨264, 3⟩,
  .store .i64 .w64 ⟨264, 3⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨256, 3⟩,
  .store .i64 .w64 ⟨256, 3⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨264, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨256, 3⟩]

@[expose] def wf_234_s1 : List WInstr := [.local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 32#32,
  .binop .i32 .add, .local_get 1, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨44, 2⟩, .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 1]

@[expose] def wf_234_s2 : List WInstr := [.load .i32 .w32 false ⟨64, 2⟩,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨80, 2⟩,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨84, 2⟩,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨88, 2⟩,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨92, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨96, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨104, 2⟩,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨108, 2⟩,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩]

@[expose] def wf_234_s3 : List WInstr := [.store .i32 .w32 ⟨116, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨120, 2⟩, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨124, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨128, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨132, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w8 false ⟨144, 0⟩, .store .i32 .w8 ⟨144, 0⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨148, 2⟩, .store .i64 .w64 ⟨148, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨164, 2⟩, .store .i64 .w64 ⟨164, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨172, 2⟩, .store .i64 .w64 ⟨172, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨164, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨172, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨180, 2⟩, .store .i32 .w32 ⟨180, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨184, 2⟩, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨188, 2⟩, .store .i32 .w32 ⟨188, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨180, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨188, 2⟩,
  .local_get 0, .local_get 1]

@[expose] def wf_234_s4 : List WInstr := [.load .i32 .w32 false ⟨192, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨196, 2⟩,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨200, 2⟩,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨192, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨196, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨156, 2⟩,
  .store .i64 .w64 ⟨156, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨204, 2⟩,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨208, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨212, 2⟩,
  .store .i32 .w32 ⟨212, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨156, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨204, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨212, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨216, 2⟩, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨220, 2⟩, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨224, 2⟩, .store .i32 .w32 ⟨224, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨216, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨224, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨228, 2⟩, .store .i32 .w32 ⟨228, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨232, 2⟩, .store .i32 .w32 ⟨232, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨236, 2⟩, .store .i32 .w32 ⟨236, 2⟩]

@[expose] def wf_234_s5 : List WInstr := [.local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩, .local_get 1,
  .load .i64 .w64 false ⟨240, 3⟩, .local_set 2, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨248, 0⟩, .local_get 0, .local_get 2, .store .i64 .w64 ⟨240, 3⟩, .local_get 0,
  .local_get 1, .load .i32 .w8 false ⟨272, 0⟩, .local_tee 3, .store .i32 .w8 ⟨272, 0⟩,
  .block (.empty) (wf_234_s0), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨284, 2⟩,
  .store .i32 .w32 ⟨284, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨276, 2⟩,
  .store .i64 .w64 ⟨276, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨276, 2⟩, .local_get 0]

@[expose] def wf_234_s6 : List WInstr :=
  wf_234_s1 ++ wf_234_s2 ++ wf_234_s3 ++ wf_234_s4 ++ wf_234_s5

@[expose] def wf_234 : WFunc where
  name := "wasm_fn_233"
  typeIdx := 6
  locals := [.i64, .i32]
  body := wf_234_s6

@[expose] def wf_235_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .load .i32 .w8 false ⟨144, 0⟩, .br_if 0, .local_get 6,
  .load .i32 .w32 false ⟨228, 2⟩, .local_get 6, .load .i32 .w32 false ⟨232, 2⟩, .relop .i32 .ne,
  .br_if 1, .i32_const 0#32, .local_set 0, .br 2]

@[expose] def wf_235_s1 : List WInstr := [.block (.empty) (wf_235_s0), .local_get 6,
  .load .i32 .w32 false ⟨220, 2⟩, .local_get 6, .load .i32 .w32 false ⟨216, 2⟩, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 0, .br 1]

@[expose] def wf_235_s2 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨144, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 6, .load .i32 .w32 false ⟨220, 2⟩,
  .local_get 6, .load .i32 .w32 false ⟨216, 2⟩, .local_tee 7, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 8, .br 1]

@[expose] def wf_235_s3 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨228, 2⟩,
  .local_get 6, .load .i32 .w32 false ⟨232, 2⟩, .local_tee 0, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 7, .br 1]

@[expose] def wf_235_s4 : List WInstr := [.block (.empty) (wf_235_s2),
  .block (.empty) (wf_235_s3), .local_get 0, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 7, .i32_const 1#32, .local_set 8]

@[expose] def wf_235_s5 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨28, 2⟩, .br_if 0,
  .local_get 9, .local_set 10, .br 1]

@[expose] def wf_235_s6 : List WInstr := [.local_get 0, .local_get 5,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 15, .relop .i32 .lt_u, .br_if 0, .i32_const 2#32,
  .local_set 14, .br 3]

@[expose] def wf_235_s7 : List WInstr := [.local_get 13, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 14, .br_if 0,
  .block (.empty) (wf_235_s6), .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 16, .br 1]

@[expose] def wf_235_s8 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 16, .relop .i32 .gt_u,
  .br_if 0, .i32_const 2#32, .local_set 14, .br 2]

@[expose] def wf_235_s9 : List WInstr := [.block (.empty) (wf_235_s7),
  .block (.empty) (wf_235_s8), .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_set 15]

@[expose] def wf_235_s10 : List WInstr := [.block (.empty) (wf_235_s9), .local_get 5,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_get 15, .local_get 16,
  .binop .i32 .add, .local_get 0, .local_get 14, .select, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 14]

@[expose] def wf_235_s11 : List WInstr := [.local_get 10, .local_get 9, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 10, .br 1]

@[expose] def wf_235_s12 : List WInstr := [.local_get 14, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 16, .binop .i32 .add, .local_set 10, .br 1]

@[expose] def wf_235_s13 : List WInstr := [.block (.empty) (wf_235_s11),
  .block (.empty) (wf_235_s12), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 10]

@[expose] def wf_235_s14 : List WInstr := [.local_get 10, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 10, .local_get 9,
  .binop .i32 .sub, .local_tee 14, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0,
  .local_get 14, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 16, .i32_const 1#32,
  .binop .i32 .add, .local_set 15, .block (.empty) (wf_235_s13), .local_get 2, .local_get 9,
  .local_get 10, .local_get 15, .local_get 10, .local_get 15, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 10, .call 303, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 9, .local_get 10, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 14, .binop .i32 .add, .local_set 10]

@[expose] def wf_235_s15 : List WInstr := [.local_get 14, .local_get 3,
  .load .i32 .w8 false ⟨0, 0⟩, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_235_s14),
  .local_get 10, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 10,
  .i32_const 4#32, .binop .i32 .add, .local_tee 10, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_235_s16 : List WInstr := [.block (.empty) (wf_235_s10),
  .block (.empty) (wf_235_s15), .local_get 13, .i32_const 4#32, .binop .i32 .add, .local_set 13,
  .local_get 12, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 12, .br_if 0]

@[expose] def wf_235_s17 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0,
  .loop (.empty) (wf_235_s16), .local_get 9, .local_get 10, .relop .i32 .ne, .br_if 2]

@[expose] def wf_235_s18 : List WInstr := [.local_get 2, .local_get 9, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 11, .local_set 12, .local_get 9, .local_set 10, .local_get 7, .local_set 13,
  .block (.empty) (wf_235_s17), .local_get 3, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 0,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 1, .local_get 3, .local_get 0, .i32_const 1#32,
  .binop .i32 .add, .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .br 0]

@[expose] def wf_235_s19 : List WInstr := [.loop (.empty) (wf_235_s18)]

@[expose] def wf_235_s20 : List WInstr := [.block (.empty) (wf_235_s5), .local_get 8,
  .i32_const 2#32, .binop .i32 .shl, .local_set 11, .block (.empty) (wf_235_s19), .local_get 9,
  .local_get 10, .relop .i32 .ne, .br_if 1]

@[expose] def wf_235_s21 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_235_s22 : List WInstr := [.local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .local_get 10, .binop .i32 .sub,
  .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_235_s21), .local_get 2, .local_get 0,
  .call 289, .local_tee 9, .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 9, .local_get 0, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_235_s23 : List WInstr := [.local_get 8, .br_if 0, .local_get 9, .local_set 10,
  .br 1]

@[expose] def wf_235_s24 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 9,
  .local_get 7, .local_get 0, .memory_copy]

@[expose] def wf_235_s25 : List WInstr := [.block (.empty) (wf_235_s20), .local_get 2,
  .local_get 9, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_235_s22),
  .block (.empty) (wf_235_s23), .block (.empty) (wf_235_s24), .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .local_get 0, .binop .i32 .add, .local_tee 10,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_235_s26 : List WInstr := [.block (.empty) (wf_235_s1), .i32_const 0#32,
  .local_set 0, .local_get 6, .load .i32 .w32 false ⟨76, 2⟩, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 6, .call 237, .eqz .i32, .br_if 0, .block (.empty) (wf_235_s4), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .block (.empty) (wf_235_s25), .i32_const 1#32,
  .local_set 0, .local_get 6, .load .i32 .w8 false ⟨288, 0⟩, .br_if 0, .local_get 10,
  .local_get 9, .binop .i32 .sub, .i32_const 5#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .local_get 4, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .local_get 4, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 5, .local_get 6, .local_get 1, .local_get 2, .call 238]

@[expose] def wf_235_s27 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 1, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_set 3, .local_get 0,
  .load .i64 .w64 false ⟨8, 2⟩, .local_set 4, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .block (.empty) (wf_235_s26), .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .local_set 17, .i32_const 1020#32, .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 0]

@[expose] def wf_235 : WFunc where
  name := "wasm_fn_234"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32]
  body := wf_235_s27

@[expose] def wf_236_s0 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨288, 0⟩, .br_if 0,
  .local_get 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_tee 8, .i32_const 4#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_236_s1 : List WInstr := [.block (.empty) (wf_236_s0), .local_get 6,
  .i32_const 0#32, .store .i32 .w8 ⟨28, 0⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w8 ⟨24, 0⟩, .local_get 0, .local_get 1, .local_get 2, .local_get 7,
  .i32_const 4294967292#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6,
  .i32_const 24#32, .binop .i32 .add, .local_set 10, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .call 239,
  .i32_const 1020#32, .local_get 9, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_236_s2 : List WInstr := [.block (.empty) (wf_236_s1), .local_get 6,
  .local_get 4, .store .i32 .w32 ⟨16, 2⟩, .local_get 6, .local_get 8, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 1,
  .local_get 2, .local_get 3, .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_get 5,
  .local_set 11, .local_set 10, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .call 240, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_236_s3 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 6, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 7, .block (.empty) (wf_236_s2), .local_get 6, .i32_const 32#32, .binop .i32 .add,
  .local_set 9, .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_236 : WFunc where
  name := "wasm_fn_235"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_236_s3

@[expose] def wf_237_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨144, 0⟩, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨228, 2⟩, .local_get 1, .load .i32 .w32 false ⟨232, 2⟩,
  .relop .i32 .ne, .local_set 2, .br 1]

@[expose] def wf_237_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨220, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨216, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 2, .br 1]

@[expose] def wf_237_s2 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 11, .br_if 0, .local_get 10,
  .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 12, .relop .i32 .ge_u, .br_if 2,
  .local_get 10, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 13, .br 1]

@[expose] def wf_237_s3 : List WInstr := [.block (.empty) (wf_237_s2), .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 10, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 13, .relop .i32 .le_u, .br_if 1, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 12]

@[expose] def wf_237_s4 : List WInstr := [.block (.empty) (wf_237_s3), .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 12, .local_get 13, .binop .i32 .add, .local_get 10,
  .local_get 11, .select, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 1, .local_get 10, .call 98,
  .br_if 1]

@[expose] def wf_237_s5 : List WInstr := [.local_get 3, .local_get 7, .binop .i32 .sub,
  .local_tee 11, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .local_set 8, .br 1]

@[expose] def wf_237_s6 : List WInstr := [.local_get 3, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_237_s7 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 3, .br 1]

@[expose] def wf_237_s8 : List WInstr := [.block (.empty) (wf_237_s6),
  .block (.empty) (wf_237_s7), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_set 3]

@[expose] def wf_237_s9 : List WInstr := [.local_get 3, .local_get 8, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_237_s5), .local_get 11, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 13, .i32_const 1#32, .binop .i32 .add, .local_set 12, .block (.empty) (wf_237_s8),
  .local_get 7, .local_get 3, .local_get 12, .local_get 3, .local_get 12, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 3, .call 303, .local_tee 7,
  .local_get 3, .binop .i32 .add, .local_set 8, .local_get 7, .local_get 11, .binop .i32 .add,
  .local_set 3]

@[expose] def wf_237_s10 : List WInstr := [.block (.empty) (wf_237_s4),
  .block (.empty) (wf_237_s9), .local_get 3, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3]

@[expose] def wf_237_s11 : List WInstr := [.block (.empty) (wf_237_s10), .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 9, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_237_s12 : List WInstr := [.local_get 7, .local_get 3, .relop .i32 .ne,
  .br_if 0, .local_get 6, .local_set 2, .br 2]

@[expose] def wf_237_s13 : List WInstr := [.local_get 5, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .call 241, .local_get 10, .i32_const 4#32, .binop .i32 .add,
  .local_tee 10, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_237_s14 : List WInstr := [.local_get 5, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨220, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨216, 2⟩, .local_tee 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 6, .br 1]

@[expose] def wf_237_s15 : List WInstr := [.block (.empty) (wf_237_s14), .local_get 1,
  .load .i32 .w32 false ⟨228, 2⟩, .local_get 1, .load .i32 .w32 false ⟨232, 2⟩, .local_tee 3,
  .relop .i32 .eq, .br_if 2, .local_get 3, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 4, .i32_const 1#32, .local_set 6]

@[expose] def wf_237_s16 : List WInstr := [.local_get 6, .eqz .i32, .br_if 1, .local_get 6,
  .i32_const 2#32, .binop .i32 .shl, .local_set 9, .local_get 7, .local_set 3,
  .loop (.empty) (wf_237_s11), .local_get 7, .local_set 10, .block (.empty) (wf_237_s12),
  .loop (.empty) (wf_237_s13), .block (.empty) (wf_237_s15), .local_get 6, .br_if 0]

@[expose] def wf_237_s17 : List WInstr := [.loop (.empty) (wf_237_s16)]

@[expose] def wf_237_s18 : List WInstr := [.block (.empty) (wf_237_s0),
  .block (.empty) (wf_237_s1), .local_get 1, .i32_const 144#32, .binop .i32 .add, .local_set 5,
  .local_get 3, .local_get 4, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 6, .i32_const 0#32, .local_set 2, .i32_const 0#32, .local_set 7, .i32_const 0#32,
  .local_set 8, .block (.empty) (wf_237_s17), .local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_237_s19 : List WInstr := [.block (.empty) (wf_237_s18), .local_get 2,
  .i32_const 0#32, .relop .i32 .ne]

@[expose] def wf_237 : WFunc where
  name := "wasm_fn_236"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_237_s19

@[expose] def wf_238_s0 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 6, .i32_const 0#32, .local_set 7, .br 1]

@[expose] def wf_238_s1 : List WInstr := [.block (.empty) (wf_238_s0), .i32_const 0#32,
  .local_get 4, .local_get 5, .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shl, .local_tee 8,
  .call 303, .local_tee 6, .local_get 8, .binop .i32 .add, .local_set 7, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5]

@[expose] def wf_238_s2 : List WInstr := [.local_get 5, .local_get 4, .relop .i32 .ne, .br_if 0,
  .local_get 6, .local_set 9, .br 1]

@[expose] def wf_238_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_get 8, .i32_const 4294967295#32,
  .binop .i32 .xor, .binop .i32 .add, .local_get 8, .local_get 8, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .local_tee 12, .i32_const 112#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 13, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0,
  .local_get 13, .load .i32 .w32 false ⟨20, 2⟩, .local_get 13, .load .i32 .w32 false ⟨16, 2⟩,
  .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s, .local_set 10]

@[expose] def wf_238_s4 : List WInstr := [.local_get 7, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 10, .br 1]

@[expose] def wf_238_s5 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 10, .br 1]

@[expose] def wf_238_s6 : List WInstr := [.block (.empty) (wf_238_s4),
  .block (.empty) (wf_238_s5), .local_get 8, .i32_const 2#32, .binop .i32 .shr_u, .local_set 10]

@[expose] def wf_238_s7 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 9, .binop .i32 .sub, .local_tee 8, .i32_const 4294967288#32,
  .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 10,
  .i32_const 1#32, .binop .i32 .add, .local_set 6, .block (.empty) (wf_238_s6), .local_get 9,
  .local_get 10, .local_get 6, .local_get 10, .local_get 6, .relop .i32 .gt_u, .select,
  .i32_const 3#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 9, .local_get 6,
  .binop .i32 .add, .local_set 7, .local_get 9, .local_get 8, .binop .i32 .add, .local_set 6]

@[expose] def wf_238_s8 : List WInstr := [.i32_const 0#32, .local_set 10, .local_get 1,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .call 99, .local_set 11,
  .block (.empty) (wf_238_s3), .i64_const 4294967295#64, .i32_const 4294967295#32,
  .local_get 11, .extend_i32_u, .local_get 10, .extend_i32_u, .binop .i64 .mul, .local_tee 14,
  .wrap_i64, .local_get 14, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .select,
  .extend_i32_u, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 12, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i64 .w32 false ⟨0, 2⟩, .binop .i64 .mul,
  .local_tee 14, .i64_const 4294967295#64, .binop .i64 .and, .local_get 14, .i64_const 32#64,
  .binop .i64 .shr_u, .wrap_i64, .select, .local_get 8, .extend_i32_u, .i64_const 32#64,
  .binop .i64 .shl, .binop .i64 .or, .local_set 14, .block (.empty) (wf_238_s7), .local_get 6,
  .local_get 14, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .local_set 6, .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_tee 5, .local_get 4,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_238_s9 : List WInstr := [.block (.empty) (wf_238_s2), .local_get 6,
  .local_set 9, .loop (.empty) (wf_238_s8)]

@[expose] def wf_238_s10 : List WInstr := [.local_get 9, .local_get 8, .local_get 5, .call 242,
  .local_get 8, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_238_s11 : List WInstr := [.local_get 9, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 14, .local_get 9, .local_get 8, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .local_get 14, .store .i64 .w64 ⟨0, 2⟩, .local_get 9,
  .i32_const 0#32, .local_get 10, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 10,
  .call 242, .local_get 8, .i32_const 4294967288#32, .binop .i32 .add, .local_set 8,
  .local_get 10, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_238_s12 : List WInstr := [.local_get 6, .local_get 9, .binop .i32 .sub,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 8, .loop (.empty) (wf_238_s10), .local_get 5, .i32_const 3#32,
  .binop .i32 .shl, .local_get 9, .binop .i32 .add, .i32_const 4294967288#32, .binop .i32 .add,
  .local_set 8, .local_get 5, .local_set 10, .loop (.empty) (wf_238_s11)]

@[expose] def wf_238_s13 : List WInstr := [.local_get 6, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .local_set 8, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5, .br_if 0, .br 2]

@[expose] def wf_238_s14 : List WInstr := [.local_get 6, .local_get 9, .relop .i32 .eq,
  .br_if 0, .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .loop (.empty) (wf_238_s13)]

@[expose] def wf_238_s15 : List WInstr := [.block (.empty) (wf_238_s14), .local_get 9,
  .eqz .i32, .br_if 1]

@[expose] def wf_238_s16 : List WInstr := [.block (.empty) (wf_238_s15), .local_get 9,
  .call 292]

@[expose] def wf_238_s17 : List WInstr := [.block (.empty) (wf_238_s1),
  .block (.empty) (wf_238_s9), .block (.empty) (wf_238_s12), .block (.empty) (wf_238_s16)]

@[expose] def wf_238 : WFunc where
  name := "wasm_fn_237"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_238_s17

@[expose] def funcsS34 : List WFunc := [wf_231, wf_232, wf_233, wf_234, wf_235, wf_236, wf_237,
  wf_238]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS34
