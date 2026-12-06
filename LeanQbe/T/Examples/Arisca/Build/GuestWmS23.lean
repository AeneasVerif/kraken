/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S23 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS23

open LeanQbe.T.Wasm

@[expose] def wf_156_s0 : List WInstr := [.local_get 0, .local_get 1, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 5, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 6,
  .local_get 0, .local_get 4, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 7, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 8, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 9, .local_get 5, .local_set 8, .local_get 6, .br_if 1, .br 2]

@[expose] def wf_156_s1 : List WInstr := [.block (.empty) (wf_156_s0), .local_get 6,
  .local_get 8, .relop .i32 .lt_u, .local_set 7, .br 2]

@[expose] def wf_156_s2 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .ne,
  .br_if 1, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 6, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_156_s3 : List WInstr := [.loop (.empty) (wf_156_s2), .br 1]

@[expose] def wf_156_s4 : List WInstr := [.block (.empty) (wf_156_s1),
  .block (.empty) (wf_156_s3), .local_get 10, .local_get 11, .relop .i32 .lt_u, .local_set 7,
  .i32_const 1#32, .local_set 9]

@[expose] def wf_156_s5 : List WInstr := [.block (.empty) (wf_156_s4), .local_get 9,
  .local_get 7, .binop .i32 .and, .local_set 7]

@[expose] def wf_156_s6 : List WInstr := [.local_get 0, .local_get 6, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 10,
  .local_get 0, .local_get 3, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 8, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 11, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 9, .local_get 10, .br_if 1, .br 2]

@[expose] def wf_156_s7 : List WInstr := [.block (.empty) (wf_156_s6), .local_get 10,
  .local_get 11, .relop .i32 .lt_u, .local_set 7, .br 2]

@[expose] def wf_156_s8 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 1, .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 8,
  .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 10, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 10, .br_if 0]

@[expose] def wf_156_s9 : List WInstr := [.loop (.empty) (wf_156_s8), .br 1]

@[expose] def wf_156_s10 : List WInstr := [.block (.empty) (wf_156_s7),
  .block (.empty) (wf_156_s9), .local_get 11, .local_get 4, .relop .i32 .lt_u, .local_set 7,
  .i32_const 1#32, .local_set 9]

@[expose] def wf_156_s11 : List WInstr := [.block (.empty) (wf_156_s10), .local_get 9,
  .local_get 7, .binop .i32 .and, .local_set 7]

@[expose] def wf_156_s12 : List WInstr := [.local_get 3, .i32_const 2#32, .binop .i32 .add,
  .local_tee 3, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_156_s11),
  .local_get 3, .local_get 6, .local_get 7, .select, .local_set 6]

@[expose] def wf_156_s13 : List WInstr := [.block (.empty) (wf_156_s5), .local_get 4,
  .local_get 1, .local_get 7, .select, .local_set 6, .block (.empty) (wf_156_s12), .local_get 6,
  .local_get 1, .relop .i32 .eq, .br_if 1, .local_get 5, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 12, .local_get 5, .local_get 0, .local_get 6, .i32_const 28#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 7, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 5, .i32_const 24#32, .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .local_get 8, .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_tee 11,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .local_tee 8, .load .i64 .w64 false ⟨0, 2⟩, .local_set 13, .local_get 8,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_tee 8,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 14, .local_get 8, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_tee 5, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .local_get 12, .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .local_get 10,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 1, .local_get 13, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .local_get 14, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .local_set 1, .local_get 6,
  .i32_const 1#32, .binop .i32 .shl, .local_tee 3]

@[expose] def wf_156_s14 : List WInstr := [.i32_const 1#32, .binop .i32 .or, .local_tee 4,
  .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_156_s15 : List WInstr :=
  wf_156_s13 ++ wf_156_s14

@[expose] def wf_156_s16 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 3, .i32_const 1#32, .binop .i32 .or, .local_tee 4, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .loop (.empty) (wf_156_s15)]

@[expose] def wf_156_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .drop, .block (.empty) (wf_156_s16)]

@[expose] def wf_156 : WFunc where
  name := "wasm_fn_155"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64]
  body := wf_156_s17

@[expose] def wf_157_s0 : List WInstr := [.local_get 0, .local_get 1, .call 158, .local_get 0,
  .local_get 1, .call 159]

@[expose] def wf_157 : WFunc where
  name := "wasm_fn_156"
  typeIdx := 4
  locals := []
  body := wf_157_s0

@[expose] def wf_158_s0 : List WInstr := [.local_get 3, .local_get 18, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .local_get 16, .relop .i32 .ge_u, .br_if 3, .local_get 15,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 20,
  .local_get 3, .local_set 21, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_set 4,
  .br 1]

@[expose] def wf_158_s1 : List WInstr := [.local_get 4, .local_get 16, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_set 21, .local_get 13,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 20, .br 1]

@[expose] def wf_158_s2 : List WInstr := [.local_get 21, .local_get 23, .relop .i32 .le_u,
  .br_if 0, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_set 4, .local_get 3,
  .local_set 21, .local_get 22, .local_set 20, .br 2]

@[expose] def wf_158_s3 : List WInstr := [.local_get 13, .local_get 3, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 20, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 21, .local_get 15, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 22, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 23,
  .relop .i32 .lt_u, .br_if 0, .block (.empty) (wf_158_s2), .local_get 4, .i32_const 1#32,
  .binop .i32 .add, .local_set 4]

@[expose] def wf_158_s4 : List WInstr := [.block (.empty) (wf_158_s0),
  .block (.empty) (wf_158_s1), .block (.empty) (wf_158_s3), .local_get 3, .i32_const 1#32,
  .binop .i32 .add, .local_set 21]

@[expose] def wf_158_s5 : List WInstr := [.block (.empty) (wf_158_s4), .local_get 17,
  .local_get 6, .relop .i32 .eq, .br_if 2, .local_get 19, .local_get 20,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .i32_const 4#32,
  .binop .i32 .add, .local_set 19, .local_get 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .local_get 21, .local_set 3, .br 0]

@[expose] def wf_158_s6 : List WInstr := [.loop (.empty) (wf_158_s5)]

@[expose] def wf_158_s7 : List WInstr := [.local_get 3, .local_get 19, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_158_s8 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 3, .br 1]

@[expose] def wf_158_s9 : List WInstr := [.block (.empty) (wf_158_s7),
  .block (.empty) (wf_158_s8), .local_get 20, .i32_const 1#32, .binop .i32 .shl, .local_set 3]

@[expose] def wf_158_s10 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 19, .binop .i32 .sub, .local_tee 6, .i32_const 28#32,
  .binop .i32 .div_s, .local_set 20, .local_get 6, .i32_const 4294967268#32, .relop .i32 .eq,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .add, .local_set 21,
  .block (.empty) (wf_158_s9), .local_get 4, .local_get 19, .local_get 3, .local_get 21,
  .local_get 3, .local_get 21, .relop .i32 .gt_u, .select, .i32_const 28#32, .binop .i32 .mul,
  .local_tee 20, .call 303, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 3,
  .local_get 20, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 3,
  .local_get 6, .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_158_s11 : List WInstr := [.block (.empty) (wf_158_s6), .local_get 2,
  .local_get 6, .store .i32 .w8 ⟨24, 0⟩, .block (.empty) (wf_158_s10), .local_get 3,
  .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_get 11, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 10, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 28#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_158_s12 : List WInstr := [.local_get 10, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 11, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 12, .binop .i32 .add, .local_get 14,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 15,
  .load .i32 .w8 false ⟨24, 0⟩, .local_set 16, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 6#32, .local_get 3, .i32_const 6#32, .relop .i32 .lt_u, .select,
  .local_set 17, .local_get 13, .load .i32 .w8 false ⟨24, 0⟩, .local_set 18, .local_get 2,
  .local_set 19, .i32_const 0#32, .local_set 3, .i32_const 0#32, .local_set 4, .i32_const 0#32,
  .local_set 6, .block (.empty) (wf_158_s11), .local_get 14, .i32_const 1#32, .binop .i32 .add,
  .local_tee 14, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_158_s13 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 9, .binop .i32 .add, .local_get 8, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_set 13, .i32_const 0#32, .local_set 14,
  .loop (.empty) (wf_158_s12)]

@[expose] def wf_158_s14 : List WInstr := [.block (.empty) (wf_158_s13), .local_get 8,
  .i32_const 1#32, .binop .i32 .add, .local_tee 8, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_158_s15 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 4, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 6, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7,
  .i32_const 0#32, .local_set 8, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3,
  .local_get 4, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 28#32,
  .binop .i32 .mul, .local_set 9, .local_get 2, .i32_const 8#32, .binop .i32 .add,
  .local_set 10, .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_set 11, .local_get 3,
  .local_get 6, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 28#32,
  .binop .i32 .mul, .local_set 12, .loop (.empty) (wf_158_s14)]

@[expose] def wf_158_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 24, .i32_const 1020#32,
  .local_get 24, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_158_s15), .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_set 24,
  .i32_const 1020#32, .local_get 24, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_158 : WFunc where
  name := "wasm_fn_157"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_158_s16

@[expose] def wf_159_s0 : List WInstr := [.local_get 5, .local_get 7, .local_get 6, .call 156,
  .local_get 7, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_159_s1 : List WInstr := [.local_get 5, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 8, .local_get 5, .local_get 7, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 24#32, .binop .i32 .add, .local_tee 9,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .local_get 9, .local_get 7, .i32_const 24#32,
  .binop .i32 .add, .local_tee 4, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_tee 9, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 11, .local_get 9, .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_tee 3,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 8#32,
  .binop .i32 .add, .local_tee 9, .load .i64 .w64 false ⟨0, 2⟩, .local_set 12, .local_get 9,
  .local_get 7, .i32_const 8#32, .binop .i32 .add, .local_tee 13, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .local_get 8, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .local_get 10, .store .i32 .w8 ⟨0, 0⟩, .local_get 3, .local_get 11, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 13, .local_get 12, .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 0#32,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6, .call 156,
  .local_get 7, .i32_const 4294967268#32, .binop .i32 .add, .local_set 7, .local_get 6,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_159_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .local_tee 6, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 6,
  .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32, .binop .i32 .add, .local_set 7,
  .loop (.empty) (wf_159_s0), .local_get 6, .i32_const 28#32, .binop .i32 .mul, .local_get 5,
  .binop .i32 .add, .i32_const 4294967268#32, .binop .i32 .add, .local_set 7,
  .loop (.empty) (wf_159_s1), .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5]

@[expose] def wf_159_s3 : List WInstr := [.local_get 5, .local_get 4, .relop .i32 .ne, .br_if 0,
  .local_get 3, .local_set 7, .br 1]

@[expose] def wf_159_s4 : List WInstr := [.local_get 5, .i32_const 28#32, .binop .i32 .add,
  .local_tee 7, .local_get 4, .relop .i32 .ne, .br_if 0, .local_get 3, .local_set 7, .br 1]

@[expose] def wf_159_s5 : List WInstr := [.local_get 5, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 1, .local_get 9, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_tee 7, .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_159_s6 : List WInstr := [.local_get 5, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 7, .local_get 10, .load .i32 .w8 false ⟨52, 0⟩, .relop .i32 .ne, .br_if 0,
  .local_get 7, .eqz .i32, .br_if 1, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .local_set 9, .i32_const 0#32, .local_set 7, .loop (.empty) (wf_159_s5)]

@[expose] def wf_159_s7 : List WInstr := [.local_get 5, .local_get 10, .relop .i32 .eq,
  .br_if 0, .local_get 7, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_get 6, .i32_const 24#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_159_s8 : List WInstr := [.block (.empty) (wf_159_s6), .local_get 5,
  .i32_const 28#32, .binop .i32 .add, .local_set 7, .block (.empty) (wf_159_s7), .local_get 7,
  .local_set 5]

@[expose] def wf_159_s9 : List WInstr := [.local_get 6, .local_set 10, .local_get 7,
  .local_set 6, .block (.empty) (wf_159_s8), .local_get 6, .i32_const 28#32, .binop .i32 .add,
  .local_tee 7, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_159_s10 : List WInstr := [.block (.empty) (wf_159_s4), .local_get 5,
  .local_set 6, .loop (.empty) (wf_159_s9), .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 7, .load .i32 .w32 false ⟨4, 2⟩, .local_set 4]

@[expose] def wf_159_s11 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .local_get 9, .binop .i32 .add, .local_tee 7, .local_get 4, .local_get 5,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 5,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 24#32,
  .binop .i32 .add, .local_get 5, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .local_get 5, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 9, .i32_const 28#32,
  .binop .i32 .add, .local_set 9, .local_get 15, .local_get 6, .binop .i32 .add, .local_set 5,
  .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_set 6, .local_get 10, .i32_const 1#32,
  .binop .i32 .add, .local_tee 10, .local_get 13, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_159_s12 : List WInstr := [.local_get 5, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .local_tee 6, .local_get 14, .binop .i32 .add, .local_tee 5, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .local_get 10, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .local_tee 13, .relop .i32 .ge_u, .br_if 0, .local_get 6,
  .i32_const 28#32, .binop .i32 .mul, .local_set 9, .local_get 6, .local_get 14,
  .binop .i32 .add, .local_set 10, .local_get 14, .i32_const 1#32, .binop .i32 .add,
  .local_set 15, .loop (.empty) (wf_159_s11), .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 7, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_set 9]

@[expose] def wf_159_s13 : List WInstr := [.block (.empty) (wf_159_s3),
  .block (.empty) (wf_159_s10), .local_get 4, .local_get 5, .i32_const 28#32, .binop .i32 .add,
  .local_tee 5, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 14,
  .local_get 4, .local_get 5, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_159_s12),
  .local_get 3, .local_get 9, .i32_const 0#32, .local_get 14, .binop .i32 .sub,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4]

@[expose] def wf_159_s14 : List WInstr := [.local_get 4, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .i32_const 0#32, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6, .local_get 6, .local_get 5,
  .relop .i32 .gt_u, .select, .local_tee 5, .relop .i32 .le_u, .br_if 0, .local_get 7,
  .local_get 9, .local_get 5, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_159_s15 : List WInstr := [.local_get 7, .local_get 9, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_159_s16 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .shr_u, .local_get 16, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_159_s17 : List WInstr := [.block (.empty) (wf_159_s15),
  .block (.empty) (wf_159_s16), .local_get 16, .i32_const 1#32, .binop .i32 .shl, .local_set 7]

@[expose] def wf_159_s18 : List WInstr := [.local_get 7, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967268#32, .relop .i32 .eq, .br_if 0, .local_get 16, .i32_const 1#32,
  .binop .i32 .add, .local_set 10, .block (.empty) (wf_159_s17), .local_get 0, .local_get 9,
  .local_get 7, .local_get 10, .local_get 7, .local_get 10, .relop .i32 .gt_u, .select,
  .i32_const 28#32, .binop .i32 .mul, .local_tee 10, .call 303, .local_tee 7,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 7, .local_get 10, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 7, .local_get 6, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_159_s19 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .relop .i32 .ne, .br_if 0, .local_get 5,
  .local_set 7, .br 1]

@[expose] def wf_159_s20 : List WInstr := [.local_get 7, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_159_s21 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_159_s22 : List WInstr := [.block (.empty) (wf_159_s20),
  .block (.empty) (wf_159_s21), .local_get 15, .i32_const 1#32, .binop .i32 .shl, .local_set 7]

@[expose] def wf_159_s23 : List WInstr := [.local_get 6, .i32_const 4294967268#32,
  .relop .i32 .eq, .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .add, .local_set 14,
  .block (.empty) (wf_159_s22), .local_get 0, .local_get 13, .local_get 7, .local_get 14,
  .local_get 7, .local_get 14, .relop .i32 .gt_u, .select, .i32_const 28#32, .binop .i32 .mul,
  .local_tee 15, .call 303, .local_tee 7, .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 7,
  .local_get 15, .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 7,
  .local_get 6, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_159_s24 : List WInstr := [.local_get 7, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .i32_const 32#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_tee 10, .local_get 5,
  .i32_const 24#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .local_tee 4, .local_get 5, .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 32#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .local_tee 3, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 5,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨32, 3⟩, .local_get 7, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_tee 13, .binop .i32 .sub, .local_tee 6,
  .i32_const 28#32, .binop .i32 .div_s, .local_set 15, .block (.empty) (wf_159_s23),
  .local_get 7, .local_get 2, .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_get 4,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .i32_const 28#32, .binop .i32 .add, .local_set 7,
  .br 1]

@[expose] def wf_159_s25 : List WInstr := [.block (.empty) (wf_159_s24), .local_get 7,
  .local_get 5, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .i32_const 24#32, .binop .i32 .add, .local_get 5, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .local_get 5, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .i32_const 28#32, .binop .i32 .add, .local_set 7]

@[expose] def wf_159_s26 : List WInstr := [.block (.empty) (wf_159_s25), .local_get 0,
  .local_get 7, .store .i32 .w32 ⟨36, 2⟩, .local_get 5, .i32_const 28#32, .binop .i32 .add,
  .local_tee 5, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_159_s27 : List WInstr := [.block (.empty) (wf_159_s19),
  .loop (.empty) (wf_159_s26), .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 7]

@[expose] def wf_159_s28 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 2, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_159_s2),
  .block (.empty) (wf_159_s13), .block (.empty) (wf_159_s14), .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 7, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 9, .binop .i32 .sub, .local_tee 6, .i32_const 28#32, .binop .i32 .div_s,
  .local_set 16, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .block (.empty) (wf_159_s18), .local_get 7, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 7, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 1#32,
  .store .i32 .w8 ⟨24, 0⟩, .local_get 7, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 20#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .i32_const 28#32, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨36, 2⟩,
  .block (.empty) (wf_159_s27), .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 7, .local_get 5, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .i32_const 1#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 64#32]

@[expose] def wf_159_s29 : List WInstr := [.binop .i32 .add, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_159_s30 : List WInstr :=
  wf_159_s28 ++ wf_159_s29

@[expose] def wf_159 : WFunc where
  name := "wasm_fn_158"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i64, .i64, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_159_s30

@[expose] def wf_160_s0 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_160_s1 : List WInstr := [.local_get 0, .local_get 5, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 3, .local_get 5,
  .i32_const 1#32, .binop .i32 .add, .local_tee 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_160_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 5, .local_get 0, .i32_const 0#32, .local_get 3,
  .local_get 4, .binop .i32 .sub, .local_tee 4, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 3, .i32_const 4#32, .local_get 3, .i32_const 4#32, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .local_get 6, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_160_s0), .local_get 0, .local_get 2,
  .local_get 4, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_set 0,
  .loop (.empty) (wf_160_s1)]

@[expose] def wf_160_s3 : List WInstr := [.local_get 2, .local_get 3, .local_get 0,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 5, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_set 5, .local_get 1, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_160_s4 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .local_set 1, .i32_const 4294967294#32, .local_get 4, .i32_const 3#32, .binop .i32 .mul,
  .binop .i32 .sub, .local_set 5, .i32_const 0#32, .local_set 0, .loop (.empty) (wf_160_s3)]

@[expose] def wf_160_s5 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 5#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_160_s4), .local_get 4,
  .i32_const 1#32, .binop .i32 .add, .local_set 4]

@[expose] def wf_160_s6 : List WInstr := [.block (.empty) (wf_160_s5), .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_tee 3, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_160_s7 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 4, .loop (.empty) (wf_160_s6)]

@[expose] def wf_160_s8 : List WInstr := [.i32_const 0#32, .local_set 2, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_160_s2), .block (.empty) (wf_160_s7)]

@[expose] def wf_160 : WFunc where
  name := "wasm_fn_159"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_160_s8

@[expose] def wf_161_s0 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 9, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 48#32,
  .binop .i32 .sub, .local_tee 7, .local_set 9, .i32_const 1020#32, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 5, .store .i32 .w8 ⟨44, 0⟩, .local_get 7,
  .local_get 4, .store .i32 .w32 ⟨40, 2⟩, .local_get 7, .local_get 3, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 7, .local_get 2, .store .i32 .w32 ⟨32, 2⟩, .local_get 7, .local_get 1,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 7, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩,
  .local_tee 8, .store .i64 .w64 ⟨8, 3⟩, .local_get 7, .local_get 8, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 0, .local_get 7, .i32_const 28#32, .binop .i32 .add, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .call 162, .local_get 7, .i32_const 48#32, .binop .i32 .add, .local_set 9,
  .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_161 : WFunc where
  name := "wasm_fn_160"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_161_s0

@[expose] def wf_162_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .br_if 0,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 2#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 28#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_162_s1 : List WInstr := [.local_get 9, .br_if 0, .i64_const 0#64, .local_set 7,
  .i64_const 0#64, .local_set 8, .br 1]

@[expose] def wf_162_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 9, .i32_const 127#32, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_162_s1),
  .local_get 3, .i32_const 64#32, .binop .i32 .add, .i64_const 18446744073709551615#64,
  .i64_const 18446744073709551615#64, .local_get 9, .call 297, .local_get 3,
  .load .i64 .w64 false ⟨72, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 8, .local_get 3, .load .i64 .w64 false ⟨64, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 7]

@[expose] def wf_162_s3 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 10, .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 11, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 13, .i32_const 0#32,
  .local_set 14, .br 1]

@[expose] def wf_162_s4 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .local_get 12,
  .i32_const 0#32, .local_get 15, .memory_fill]

@[expose] def wf_162_s5 : List WInstr := [.local_get 10, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 10, .i32_const 4#32, .binop .i32 .add, .local_set 10, .local_get 11, .local_get 9,
  .i32_const 1#32, .binop .i32 .add, .local_tee 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s6 : List WInstr := [.block (.empty) (wf_162_s3), .i32_const 0#32,
  .local_set 9, .i32_const 0#32, .local_get 10, .local_get 11, .binop .i32 .sub, .local_tee 15,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11, .i32_const 4#32, .local_get 11,
  .i32_const 4#32, .relop .i32 .gt_u, .select, .local_tee 16, .i32_const 2#32, .binop .i32 .shl,
  .call 303, .local_set 12, .block (.empty) (wf_162_s4), .local_get 12, .local_set 10,
  .loop (.empty) (wf_162_s5), .local_get 12, .local_get 15, .binop .i32 .add, .local_set 13,
  .local_get 12, .local_get 16, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 14]

@[expose] def wf_162_s7 : List WInstr := [.local_get 12, .local_get 11, .local_get 10,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9, .local_get 15, .local_get 10,
  .i32_const 4#32, .binop .i32 .add, .local_tee 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s8 : List WInstr := [.local_get 11, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl,
  .local_set 15, .i32_const 4294967294#32, .local_get 16, .i32_const 3#32, .binop .i32 .mul,
  .binop .i32 .sub, .local_set 9, .i32_const 0#32, .local_set 10, .loop (.empty) (wf_162_s7)]

@[expose] def wf_162_s9 : List WInstr := [.local_get 11, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 5#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_162_s8), .local_get 16,
  .i32_const 1#32, .binop .i32 .add, .local_set 16]

@[expose] def wf_162_s10 : List WInstr := [.block (.empty) (wf_162_s9), .local_get 11,
  .i32_const 24#32, .binop .i32 .add, .local_tee 11, .local_get 17, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s11 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 17, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 16, .loop (.empty) (wf_162_s10)]

@[expose] def wf_162_s12 : List WInstr := [.local_get 13, .local_get 12, .relop .i32 .ne,
  .br_if 0, .i64_const 0#64, .local_set 7, .i64_const 0#64, .local_set 8, .br 1]

@[expose] def wf_162_s13 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0, .local_get 11, .local_get 10,
  .i32_const 1#32, .binop .i32 .add, .local_tee 10, .local_get 11, .local_get 10,
  .relop .i32 .gt_u, .select, .local_set 11, .br 1]

@[expose] def wf_162_s14 : List WInstr := [.block (.empty) (wf_162_s13), .local_get 15,
  .i32_const 0#32, .local_get 10, .binop .i32 .sub, .local_tee 10, .local_get 15, .local_get 10,
  .relop .i32 .gt_u, .select, .local_set 15]

@[expose] def wf_162_s15 : List WInstr := [.block (.empty) (wf_162_s14), .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .local_tee 9, .local_get 13, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s16 : List WInstr := [.block (.empty) (wf_162_s12), .local_get 16,
  .local_set 11, .i32_const 0#32, .local_set 15, .local_get 12, .local_set 9,
  .loop (.empty) (wf_162_s15), .local_get 15, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl,
  .local_set 7, .local_get 11, .extend_i32_u, .local_set 8]

@[expose] def wf_162_s17 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨560, 2⟩,
  .local_tee 9, .local_get 3, .load .i32 .w32 false ⟨564, 2⟩, .local_tee 10, .relop .i32 .ne,
  .br_if 0, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .relop .i32 .ne,
  .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_get 6, .call 123, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 3⟩, .br 1]

@[expose] def wf_162_s18 : List WInstr := [.local_get 9, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 9,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .eqz .i32,
  .br_if 0, .local_get 11, .call 292]

@[expose] def wf_162_s19 : List WInstr := [.block (.empty) (wf_162_s18), .local_get 9,
  .i32_const 64#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 12, .local_get 3, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 12, .local_set 9, .loop (.empty) (wf_162_s19)]

@[expose] def wf_162_s21 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_162_s22 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨164, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s23 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 10, .i32_const 6#32, .relop .i32 .ne, .br_if 0, .i32_const 2000000#32,
  .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 9, .i32_const 10#32, .binop .i32 .mul,
  .local_tee 10, .i32_const 2000000#32, .local_get 10, .i32_const 2000000#32, .relop .i32 .lt_u,
  .select, .local_get 9, .i32_const 429496729#32, .relop .i32 .gt_u, .select, .local_set 9,
  .br 1]

@[expose] def wf_162_s24 : List WInstr := [.block (.empty) (wf_162_s23), .i32_const 512#32,
  .local_set 9, .local_get 10, .i32_const 4294967295#32, .binop .i32 .add, .i32_const 255#32,
  .binop .i32 .and, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .i32_const 512#32,
  .i32_const 8192#32, .local_get 10, .i32_const 3#32, .relop .i32 .eq, .select, .local_set 9]

@[expose] def wf_162_s25 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨540, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .i32_const 376#32, .binop .i32 .add,
  .call 167, .drop, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨540, 0⟩]

@[expose] def wf_162_s26 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨364, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s27 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨348, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s28 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨360, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_162_s27), .local_get 3,
  .i32_const 0#32, .store .i32 .w8 ⟨360, 0⟩]

@[expose] def wf_162_s29 : List WInstr := [.local_get 9, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 9,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .eqz .i32,
  .br_if 0, .local_get 11, .call 292]

@[expose] def wf_162_s30 : List WInstr := [.block (.empty) (wf_162_s29), .local_get 9,
  .i32_const 64#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s31 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨288, 2⟩,
  .local_tee 9, .local_get 3, .load .i32 .w32 false ⟨292, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_162_s30), .local_get 3, .load .i32 .w32 false ⟨288, 2⟩,
  .local_set 9]

@[expose] def wf_162_s32 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_162_s33 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨256, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s34 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨208, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s35 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨196, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s36 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨184, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_162_s37 : List WInstr := [.block (.empty) (wf_162_s17), .local_get 3,
  .i32_const 96#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 3,
  .i32_const 560#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 96#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 560#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 96#32, .binop .i32 .add, .i32_const 40#32,
  .binop .i32 .add, .local_get 3, .i32_const 560#32, .binop .i32 .add, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .local_get 14, .store .i32 .w32 ⟨172, 2⟩, .local_get 3, .local_get 13,
  .store .i32 .w32 ⟨168, 2⟩, .local_get 3, .local_get 12, .store .i32 .w32 ⟨164, 2⟩,
  .local_get 3, .local_get 10, .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .local_get 9,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .load .i32 .w32 false ⟨568, 2⟩, .local_set 9,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨568, 2⟩, .local_get 3, .local_get 9,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨560, 3⟩,
  .local_get 3, .local_get 3, .load .i64 .w64 false ⟨576, 3⟩, .store .i64 .w64 ⟨112, 3⟩,
  .local_get 3, .local_get 7, .local_get 8, .binop .i64 .or, .store .i64 .w64 ⟨152, 3⟩,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .local_get 3, .i32_const 640#32]

@[expose] def wf_162_s38 : List WInstr := [.binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_get 3, .i32_const 640#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨648, 3⟩,
  .store .i64 .w64 ⟨40, 3⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨640, 3⟩,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨152, 3⟩,
  .store .i64 .w64 ⟨24, 3⟩, .local_get 3, .i32_const 176#32, .binop .i32 .add, .local_get 1,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 164#32,
  .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add, .local_get 3,
  .i32_const 96#32, .binop .i32 .add, .local_set 20, .local_set 19, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 19, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 18, .local_get 20, .store .i32 .w32 ⟨8, 2⟩, .call 164, .i32_const 1020#32,
  .local_get 18, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_162_s20), .block (.empty) (wf_162_s21), .block (.empty) (wf_162_s22),
  .block (.empty) (wf_162_s24), .local_get 3, .local_get 2, .load .i64 .w64 false ⟨0, 2⟩,
  .local_tee 7, .store .i64 .w64 ⟨88, 3⟩, .local_get 3, .local_get 7, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 3, .i32_const 176#32]

@[expose] def wf_162_s39 : List WInstr := [.binop .i32 .add, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_get 4, .local_get 9, .call 165, .local_get 3, .local_get 7,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .local_get 7, .store .i64 .w64 ⟨80, 3⟩, .local_get 0,
  .local_get 3, .i32_const 176#32, .binop .i32 .add, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 9, .local_get 4, .local_set 19, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 19, .store .i32 .w32 ⟨0, 2⟩,
  .call 166, .i32_const 1020#32, .local_get 18, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_162_s25), .block (.empty) (wf_162_s26),
  .block (.empty) (wf_162_s28), .local_get 3, .i32_const 336#32, .binop .i32 .add, .call 168,
  .drop, .block (.empty) (wf_162_s31), .block (.empty) (wf_162_s32),
  .block (.empty) (wf_162_s33), .block (.empty) (wf_162_s34), .block (.empty) (wf_162_s35),
  .block (.empty) (wf_162_s36), .i32_const 0#32, .local_set 12]

@[expose] def wf_162_s40 : List WInstr :=
  wf_162_s37 ++ wf_162_s38 ++ wf_162_s39

@[expose] def wf_162_s41 : List WInstr := [.local_get 9, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 9,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .eqz .i32,
  .br_if 0, .local_get 11, .call 292]

@[expose] def wf_162_s42 : List WInstr := [.block (.empty) (wf_162_s41), .local_get 9,
  .i32_const 64#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_162_s43 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨560, 2⟩,
  .local_tee 9, .local_get 3, .load .i32 .w32 false ⟨564, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_162_s42), .local_get 3, .load .i32 .w32 false ⟨560, 2⟩,
  .local_set 9]

@[expose] def wf_162_s44 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_162_s45 : List WInstr := [.block (.empty) (wf_162_s0), .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 4, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 5, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6,
  .i64_const 18446744073709551615#64, .local_set 7, .i64_const 18446744073709551615#64,
  .local_set 8, .block (.empty) (wf_162_s2), .local_get 3, .local_get 7,
  .store .i64 .w64 ⟨640, 3⟩, .local_get 3, .local_get 7, .store .i64 .w64 ⟨656, 3⟩,
  .local_get 3, .local_get 8, .store .i64 .w64 ⟨648, 3⟩, .local_get 3, .local_get 9,
  .i32_const 65#32, .relop .i32 .lt_u, .store .i32 .w8 ⟨664, 0⟩, .block (.empty) (wf_162_s6),
  .block (.empty) (wf_162_s11), .local_get 13, .local_get 12, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 16, .block (.empty) (wf_162_s16), .local_get 3, .local_get 16,
  .store .i32 .w32 ⟨628, 2⟩, .local_get 3, .local_get 12, .store .i32 .w32 ⟨624, 2⟩,
  .local_get 3, .local_get 5, .store .i32 .w32 ⟨620, 2⟩, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨632, 2⟩, .local_get 3, .local_get 3,
  .i32_const 640#32, .binop .i32 .add, .store .i32 .w32 ⟨636, 2⟩, .local_get 3,
  .i32_const 560#32, .binop .i32 .add, .local_get 3, .i32_const 620#32, .binop .i32 .add,
  .call 163, .block (.empty) (wf_162_s40), .block (.empty) (wf_162_s43),
  .block (.empty) (wf_162_s44), .local_get 12, .eqz .i32, .br_if 0, .local_get 12, .call 292]

@[expose] def wf_162_s46 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 672#32, .binop .i32 .sub, .local_tee 3, .local_set 18, .i32_const 1020#32,
  .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_162_s45), .local_get 3,
  .i32_const 672#32, .binop .i32 .add, .local_set 18, .i32_const 1020#32, .local_get 18,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_162 : WFunc where
  name := "wasm_fn_161"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32]
  body := wf_162_s46

@[expose] def wf_163_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .br_table [1, 1, 0] 2]

@[expose] def wf_163_s1 : List WInstr := [.block (.empty) (wf_163_s0), .local_get 2,
  .local_get 1, .load .i64 .w64 false ⟨4, 2⟩, .local_tee 4, .store .i64 .w64 ⟨40, 3⟩,
  .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_set 3, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 2, .local_get 4,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 2, .local_get 3, .local_get 2,
  .i32_const 52#32, .binop .i32 .add, .call 169, .br 1]

@[expose] def wf_163_s2 : List WInstr := [.block (.empty) (wf_163_s1), .local_get 2,
  .local_get 1, .load .i64 .w64 false ⟨4, 2⟩, .local_tee 4, .store .i64 .w64 ⟨32, 3⟩,
  .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_set 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .local_get 2, .local_get 4,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .local_get 2, .i32_const 8#32, .binop .i32 .add,
  .local_get 3, .local_get 5, .local_get 2, .i32_const 52#32, .binop .i32 .add, .local_set 8,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩, .call 170, .i32_const 1020#32, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_163_s3 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_163_s4 : List WInstr := [.block (.empty) (wf_163_s3), .local_get 1,
  .i32_const 64#32, .binop .i32 .add, .local_tee 1, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_163_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_163_s4), .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 1]

@[expose] def wf_163_s6 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_163_s7 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_163_s8 : List WInstr := [.block (.empty) (wf_163_s7), .local_get 1,
  .i32_const 64#32, .binop .i32 .add, .local_tee 1, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_163_s9 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 1, .local_get 2, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_163_s8), .local_get 2, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 1]

@[expose] def wf_163_s10 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_163_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 2, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨52, 2⟩,
  .block (.empty) (wf_163_s2), .local_get 2, .local_get 2, .load .i32 .w32 false ⟨52, 2⟩,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .load .i64 .w64 false ⟨56, 2⟩, .local_set 4,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨60, 2⟩, .local_get 2, .local_get 4,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨52, 2⟩,
  .local_get 0, .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .call 72, .block (.empty) (wf_163_s5),
  .block (.empty) (wf_163_s6), .block (.empty) (wf_163_s9), .block (.empty) (wf_163_s10),
  .local_get 2, .i32_const 64#32, .binop .i32 .add, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_163 : WFunc where
  name := "wasm_fn_162"
  typeIdx := 4
  locals := [.i32, .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_163_s11

@[expose] def funcsS23 : List WFunc := [wf_156, wf_157, wf_158, wf_159, wf_160, wf_161, wf_162,
  wf_163]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS23
