/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S01 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS01

open LeanQbe.T.Wasm

@[expose] def wf_8_s0 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_8_s1 : List WInstr := [.local_get 8, .local_get 0, .i32_const 24#32,
  .binop .i32 .mul, .local_tee 0, .binop .i32 .add, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 4,
  .br_if 0, .i32_const 1#32, .local_set 0, .br 1]

@[expose] def wf_8_s2 : List WInstr := [.local_get 0, .local_get 6, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .local_get 0,
  .local_get 3, .relop .i32 .gt_u, .select, .local_set 0, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .local_set 4, .local_get 2, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 2, .br_if 0]

@[expose] def wf_8_s3 : List WInstr := [.block (.empty) (wf_8_s1), .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .local_set 2, .local_get 9, .local_get 0, .binop .i32 .add,
  .local_set 4, .i32_const 0#32, .local_set 0, .loop (.empty) (wf_8_s2), .local_get 0,
  .i32_const 1#32, .binop .i32 .add, .local_set 0]

@[expose] def wf_8_s4 : List WInstr := [.local_get 7, .local_get 1, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 10, .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_8_s3), .local_get 6,
  .local_get 11, .binop .i32 .add, .local_get 0, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_8_s5 : List WInstr := [.block (.empty) (wf_8_s4), .local_get 1,
  .i32_const 1#32, .binop .i32 .add, .local_tee 1, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_8_s6 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .eqz .i32, .br_if 0, .local_get 0, .local_get 5,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 289, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .local_get 4, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_8_s0), .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .i32_const 1#32, .relop .i32 .eq, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4#32, .binop .i32 .add,
  .local_set 9, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .i32_const 1#32, .local_set 1,
  .loop (.empty) (wf_8_s5)]

@[expose] def wf_8_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 12, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_8_s6)]

@[expose] def wf_8 : WFunc where
  name := "wasm_fn_7"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_8_s7

@[expose] def wf_9_s0 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_9_s1 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_9_s2 : List WInstr := [.block (.empty) (wf_9_s0), .block (.empty) (wf_9_s1),
  .local_get 7, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_9_s3 : List WInstr := [.local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967276#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_9_s2), .local_get 3, .local_get 5,
  .local_get 4, .local_get 8, .local_get 4, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 20#32, .binop .i32 .mul, .local_tee 8, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 4, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_9_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_get 0, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0,
  .block (.empty) (wf_9_s3), .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 4, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 1#32,
  .store .i32 .w8 ⟨16, 0⟩, .local_get 4, .i32_const 12#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨28, 2⟩,
  .i32_const 20#32, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩, .br 1]

@[expose] def wf_9_s5 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_9_s6 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_9_s7 : List WInstr := [.block (.empty) (wf_9_s5), .block (.empty) (wf_9_s6),
  .local_get 7, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_9_s8 : List WInstr := [.local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967276#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_9_s7), .local_get 3, .local_get 5,
  .local_get 4, .local_get 8, .local_get 4, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 20#32, .binop .i32 .mul, .local_tee 8, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 4, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_9_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 8,
  .load .i32 .w8 false ⟨2, 0⟩, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0,
  .block (.empty) (wf_9_s8), .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 4, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 1#32,
  .store .i32 .w8 ⟨16, 0⟩, .local_get 4, .i32_const 12#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨28, 2⟩,
  .i32_const 20#32, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩, .br 2]

@[expose] def wf_9_s10 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_9_s11 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_9_s12 : List WInstr := [.block (.empty) (wf_9_s10), .block (.empty) (wf_9_s11),
  .local_get 7, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_9_s13 : List WInstr := [.local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967276#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_9_s12), .local_get 3, .local_get 5,
  .local_get 4, .local_get 8, .local_get 4, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 20#32, .binop .i32 .mul, .local_tee 8, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 4, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_9_s14 : List WInstr := [.local_get 8, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 9, .br_if 0, .block (.empty) (wf_9_s13), .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨28, 2⟩,
  .i32_const 20#32, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩, .br 1]

@[expose] def wf_9_s15 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_9_s16 : List WInstr := [.local_get 7, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 8, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32,
  .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and, .local_tee 10, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .binop .i32 .sub, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 10, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 3, .i32_const 4294967295#32, .relop .i32 .eq, .select, .local_tee 10,
  .i32_const 20#32, .binop .i32 .mul, .local_tee 3, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 6, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_9_s15),
  .local_get 4, .local_get 3, .call 289, .local_tee 6, .store .i32 .w32 ⟨4, 2⟩, .local_get 4,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6, .local_get 3,
  .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_9_s17 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 6,
  .local_get 5, .local_get 11, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add,
  .local_get 3, .memory_copy]

@[expose] def wf_9_s18 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0,
  .block (.empty) (wf_9_s17), .local_get 4, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 3, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_9_s19 : List WInstr := [.local_get 9, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .br 1]

@[expose] def wf_9_s20 : List WInstr := [.local_get 4, .local_get 3, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 3, .load .i64 .w64 false ⟨4, 2⟩, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 4, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_9_s21 : List WInstr := [.block (.empty) (wf_9_s20), .local_get 8, .eqz .i32,
  .br_if 0, .local_get 8, .call 292, .local_get 1, .load .i32 .w32 false ⟨48, 2⟩, .local_set 4]

@[expose] def wf_9_s22 : List WInstr := [.local_get 2, .local_get 3, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 2, .local_get 4, .local_get 3, .binop .i32 .sub, .i32_const 20#32,
  .binop .i32 .div_s, .store .i32 .w32 ⟨44, 2⟩, .local_get 2, .local_get 1,
  .load .i64 .w64 false ⟨36, 2⟩, .local_tee 12, .store .i64 .w64 ⟨24, 3⟩, .local_get 2,
  .local_get 1, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 4, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 3, .binop .i32 .sub, .i32_const 20#32,
  .binop .i32 .div_s, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .local_tee 8, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .binop .i32 .sub, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_get 8, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 4, .i32_const 4294967295#32,
  .relop .i32 .eq, .select, .store .i32 .w32 ⟨36, 2⟩, .local_get 2, .local_get 3, .local_get 9,
  .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 4, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_set 3, .local_get 1, .load .i32 .w8 false ⟨33, 0⟩, .local_set 8, .local_get 1,
  .load .i32 .w8 false ⟨32, 0⟩, .local_set 9, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 10, .local_get 2, .local_get 2, .load .i64 .w64 false ⟨40, 2⟩,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 2, .local_get 2, .load .i64 .w64 false ⟨32, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩]

@[expose] def wf_9_s23 : List WInstr := [.local_get 2, .local_get 12, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_get 4, .local_get 3, .local_get 9, .local_get 8, .local_get 2,
  .local_get 10, .local_set 17, .local_set 16, .local_set 15, .local_set 14, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub,
  .local_tee 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 13, .local_get 14, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 13, .local_get 15, .store .i32 .w32 ⟨8, 2⟩, .local_get 13, .local_get 16,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 13, .local_get 17, .store .i32 .w32 ⟨24, 2⟩, .call 10,
  .i32_const 1020#32, .local_get 13, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 9, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 11, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .block (.empty) (wf_9_s21), .local_get 3,
  .local_get 9, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .local_get 4]

@[expose] def wf_9_s24 : List WInstr := [.load .i32 .w32 false ⟨4, 2⟩, .local_tee 4,
  .relop .i32 .eq, .br_if 1, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6,
  .local_get 5, .local_set 8, .local_get 5, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 5, .local_get 8, .br_if 0]

@[expose] def wf_9_s25 : List WInstr :=
  wf_9_s22 ++ wf_9_s23 ++ wf_9_s24

@[expose] def wf_9_s26 : List WInstr := [.block (.empty) (wf_9_s19), .local_get 8,
  .i32_const 8#32, .binop .i32 .add, .local_set 6, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .i32_const 4294967288#32, .binop .i32 .add, .local_set 5, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3, .loop (.empty) (wf_9_s25)]

@[expose] def wf_9_s27 : List WInstr := [.block (.empty) (wf_9_s14), .local_get 1,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 4, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_9_s16), .block (.empty) (wf_9_s18),
  .local_get 1, .load .i32 .w32 false ⟨48, 2⟩, .local_set 3, .block (.empty) (wf_9_s26),
  .local_get 1, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 6, .i32_const 24#32, .binop .i32 .add,
  .local_get 6, .load .i32 .w32 false ⟨28, 2⟩, .local_get 3, .local_get 4, .call 11, .drop]

@[expose] def wf_9_s28 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_9_s29 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_9_s30 : List WInstr := [.block (.empty) (wf_9_s28), .block (.empty) (wf_9_s29),
  .local_get 8, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_9_s31 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 4, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 5, .binop .i32 .sub, .local_tee 6, .i32_const 20#32,
  .binop .i32 .div_s, .local_set 8, .local_get 6, .i32_const 4294967276#32, .relop .i32 .eq,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 9,
  .block (.empty) (wf_9_s30), .local_get 3, .local_get 5, .local_get 4, .local_get 9,
  .local_get 4, .local_get 9, .relop .i32 .gt_u, .select, .i32_const 20#32, .binop .i32 .mul,
  .local_tee 8, .call 303, .local_tee 4, .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 4,
  .local_get 8, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 4,
  .local_get 6, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_9_s32 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 0, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_9_s9), .block (.empty) (wf_9_s27), .block (.empty) (wf_9_s31),
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 4, .local_get 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 1#32, .store .i32 .w8 ⟨16, 0⟩, .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨28, 2⟩, .i32_const 20#32, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩, .br 1]

@[expose] def wf_9_s33 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_9_s34 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_9_s35 : List WInstr := [.block (.empty) (wf_9_s33), .block (.empty) (wf_9_s34),
  .local_get 7, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_9_s36 : List WInstr := [.local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967276#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_9_s35), .local_get 3, .local_get 5,
  .local_get 4, .local_get 8, .local_get 4, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 20#32, .binop .i32 .mul, .local_tee 8, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 4, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_9_s37 : List WInstr := [.block (.empty) (wf_9_s4), .block (.empty) (wf_9_s32),
  .block (.empty) (wf_9_s36), .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨28, 2⟩, .i32_const 20#32, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_9_s38 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 2, .local_set 13, .i32_const 1020#32,
  .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 4, .local_get 3,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 5, .binop .i32 .sub, .local_tee 6, .i32_const 20#32,
  .binop .i32 .div_s, .local_set 7, .block (.empty) (wf_9_s37), .local_get 1,
  .load .i32 .w32 false ⟨44, 2⟩, .local_tee 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 0,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .binop .i32 .add, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_get 4,
  .binop .i32 .add, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .binop .i32 .sub, .i32_const 20#32, .binop .i32 .div_s,
  .local_get 7, .binop .i32 .sub, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 48#32,
  .binop .i32 .add, .local_set 13, .i32_const 1020#32, .local_get 13, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_9 : WFunc where
  name := "wasm_fn_8"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_9_s38

@[expose] def wf_10_s0 : List WInstr := [.local_get 0, .local_get 1, .local_get 2, .local_get 8,
  .i32_const 55#32, .binop .i32 .add, .call 13, .local_get 1, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 1, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_10_s1 : List WInstr := [.local_get 0, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 9, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_tee 12,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 13, .local_get 12, .local_get 1, .i32_const 16#32,
  .binop .i32 .add, .local_tee 11, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .local_tee 12, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 10, .local_get 12, .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_tee 14,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .local_get 9,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .local_get 13, .store .i32 .w8 ⟨0, 0⟩, .local_get 14,
  .local_get 10, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 0#32, .local_get 2,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2, .local_get 8, .i32_const 55#32,
  .binop .i32 .add, .call 13, .local_get 1, .i32_const 4294967276#32, .binop .i32 .add,
  .local_set 1, .local_get 2, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_10_s2 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 11, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .binop .i32 .sub,
  .i32_const 20#32, .binop .i32 .div_s, .local_tee 2, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 1, .loop (.empty) (wf_10_s0), .local_get 2, .i32_const 20#32,
  .binop .i32 .mul, .local_get 0, .binop .i32 .add, .i32_const 4294967276#32, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_10_s1), .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 0, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .local_set 11]

@[expose] def wf_10_s3 : List WInstr := [.local_get 5, .br_if 0, .local_get 0, .local_set 1,
  .br 1]

@[expose] def wf_10_s4 : List WInstr := [.local_get 0, .local_get 11, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_set 1, .br 1]

@[expose] def wf_10_s5 : List WInstr := [.local_get 0, .i32_const 20#32, .binop .i32 .add,
  .local_tee 1, .local_get 11, .relop .i32 .ne, .br_if 0, .local_get 0, .local_set 1, .br 1]

@[expose] def wf_10_s6 : List WInstr := [.local_get 0, .local_get 1, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .local_get 1, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 1, .local_get 12, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_tee 1, .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_10_s7 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 1, .local_get 13, .load .i32 .w8 false ⟨36, 0⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .eqz .i32, .br_if 1, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_set 12, .i32_const 0#32, .local_set 1, .loop (.empty) (wf_10_s6)]

@[expose] def wf_10_s8 : List WInstr := [.local_get 0, .local_get 13, .relop .i32 .eq, .br_if 0,
  .local_get 1, .local_get 2, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 1, .i32_const 16#32, .binop .i32 .add, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .local_get 2, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_10_s9 : List WInstr := [.block (.empty) (wf_10_s7), .local_get 0,
  .i32_const 20#32, .binop .i32 .add, .local_set 1, .block (.empty) (wf_10_s8), .local_get 1,
  .local_set 0]

@[expose] def wf_10_s10 : List WInstr := [.local_get 2, .local_set 13, .local_get 1,
  .local_set 2, .block (.empty) (wf_10_s9), .local_get 2, .i32_const 20#32, .binop .i32 .add,
  .local_tee 1, .local_get 11, .relop .i32 .ne, .br_if 0]

@[expose] def wf_10_s11 : List WInstr := [.block (.empty) (wf_10_s5), .local_get 0,
  .local_set 2, .loop (.empty) (wf_10_s10), .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 1, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .local_set 11]

@[expose] def wf_10_s12 : List WInstr := [.block (.empty) (wf_10_s4),
  .block (.empty) (wf_10_s11), .local_get 0, .i32_const 20#32, .binop .i32 .add, .local_set 0]

@[expose] def wf_10_s13 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .local_get 1, .binop .i32 .add, .local_tee 2, .local_get 11, .local_get 12,
  .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 12,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_get 12, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 20#32,
  .binop .i32 .add, .local_set 1, .local_get 5, .local_get 0, .binop .i32 .add, .local_set 12,
  .local_get 0, .i32_const 1#32, .binop .i32 .add, .local_set 0, .local_get 13, .i32_const 1#32,
  .binop .i32 .add, .local_tee 13, .local_get 14, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_10_s14 : List WInstr := [.local_get 0, .local_get 1, .binop .i32 .sub,
  .i32_const 20#32, .binop .i32 .div_s, .local_tee 0, .local_get 15, .binop .i32 .add,
  .local_tee 12, .local_get 11, .local_get 1, .binop .i32 .sub, .i32_const 20#32,
  .binop .i32 .div_s, .local_tee 14, .relop .i32 .ge_u, .br_if 0, .local_get 0,
  .i32_const 20#32, .binop .i32 .mul, .local_set 1, .local_get 0, .local_get 15,
  .binop .i32 .add, .local_set 13, .local_get 15, .i32_const 1#32, .binop .i32 .add,
  .local_set 5, .loop (.empty) (wf_10_s13), .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 1, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .local_set 11]

@[expose] def wf_10_s15 : List WInstr := [.block (.empty) (wf_10_s3),
  .block (.empty) (wf_10_s12), .local_get 11, .local_get 0, .binop .i32 .sub, .i32_const 20#32,
  .binop .i32 .div_s, .local_set 15, .local_get 11, .local_get 0, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_10_s14), .local_get 7, .local_get 11, .i32_const 0#32, .local_get 15,
  .binop .i32 .sub, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 11,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_10_s16 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 11,
  .local_get 1, .binop .i32 .sub, .i32_const 20#32, .binop .i32 .div_s, .local_get 3,
  .relop .i32 .le_u, .br_if 0, .local_get 8, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩,
  .local_tee 9, .store .i64 .w64 ⟨24, 3⟩, .local_get 8, .local_get 9, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 7, .local_get 8, .call 14, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 1, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .local_set 11]

@[expose] def wf_10_s17 : List WInstr := [.local_get 11, .local_get 1, .binop .i32 .sub,
  .i32_const 20#32, .binop .i32 .div_s, .local_get 3, .relop .i32 .le_u, .br_if 0, .local_get 7,
  .local_get 1, .local_get 3, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_10_s18 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 16, .local_get 16, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 16,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 16, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 16, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 80#32, .binop .i32 .sub, .local_tee 8, .local_set 16,
  .i32_const 1020#32, .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 0,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 9, .store .i64 .w64 ⟨40, 3⟩, .local_get 8,
  .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 10, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 8, .local_get 9, .store .i64 .w64 ⟨16, 3⟩, .local_get 8, .local_get 10,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 8, .i32_const 16#32, .binop .i32 .add, .local_get 8,
  .i32_const 8#32, .binop .i32 .add, .local_get 2, .local_get 5, .local_get 7, .local_set 17,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 16, .local_get 17,
  .store .i32 .w32 ⟨0, 2⟩, .call 12, .i32_const 1020#32, .local_get 16, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_10_s2),
  .block (.empty) (wf_10_s15), .block (.empty) (wf_10_s16), .block (.empty) (wf_10_s17),
  .local_get 8, .i32_const 80#32, .binop .i32 .add, .local_set 16, .i32_const 1020#32,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_10 : WFunc where
  name := "wasm_fn_9"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_10_s18

@[expose] def wf_11_s0 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 5, .binop .i32 .add, .i32_const 0#32, .local_get 4, .select,
  .return_]

@[expose] def wf_11_s1 : List WInstr := [.local_get 1, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_11_s2 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_11_s3 : List WInstr := [.block (.empty) (wf_11_s1), .block (.empty) (wf_11_s2),
  .local_get 11, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_11_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 4, .binop .i32 .sub, .local_tee 7, .i32_const 20#32, .binop .i32 .div_s,
  .local_tee 8, .local_get 3, .local_get 2, .binop .i32 .sub, .local_tee 9, .i32_const 20#32,
  .binop .i32 .div_s, .binop .i32 .add, .local_tee 3, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 1, .local_get 4, .binop .i32 .sub, .local_tee 10,
  .i32_const 20#32, .binop .i32 .div_s, .local_tee 11, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_11_s3), .local_get 0, .local_get 4, .local_get 1, .local_get 3,
  .local_get 1, .local_get 3, .relop .i32 .gt_u, .select, .i32_const 20#32, .binop .i32 .mul,
  .local_tee 3, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4,
  .local_get 3, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4,
  .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_11_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 3, .binop .i32 .add, .local_tee 4, .local_get 9, .binop .i32 .add, .local_tee 1,
  .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 8#32,
  .binop .i32 .add, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 4294967276#32,
  .binop .i32 .add, .local_set 3, .local_get 8, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 8, .local_get 6, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_11_s6 : List WInstr := [.local_get 6, .local_get 8, .relop .i32 .ge_u,
  .br_if 0, .local_get 8, .i32_const 20#32, .binop .i32 .mul, .i32_const 4294967276#32,
  .binop .i32 .add, .local_set 3, .loop (.empty) (wf_11_s5), .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 4]

@[expose] def wf_11_s7 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 5, .binop .i32 .add, .local_get 2, .local_get 9, .memory_copy]

@[expose] def wf_11_s8 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub, .local_tee 5, .i32_const 20#32,
  .binop .i32 .div_s, .local_set 6, .block (.empty) (wf_11_s0), .block (.empty) (wf_11_s4),
  .block (.empty) (wf_11_s6), .block (.empty) (wf_11_s7), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 7, .binop .i32 .add, .local_get 9,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .local_get 5, .binop .i32 .add]

@[expose] def wf_11 : WFunc where
  name := "wasm_fn_10"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_11_s8

@[expose] def wf_12_s0 : List WInstr := [.local_get 6, .local_get 0, .local_get 2, .local_get 3,
  .local_get 4, .local_set 11, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .call 22,
  .i32_const 1020#32, .local_get 10, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add, .local_set 0,
  .local_get 1, .i32_const 4294967276#32, .binop .i32 .add, .local_tee 1, .br_if 0]

@[expose] def wf_12_s1 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0,
  .loop (.empty) (wf_12_s0)]

@[expose] def wf_12_s2 : List WInstr := [.local_get 8, .local_set 1, .local_get 9, .local_set 0,
  .block (.empty) (wf_12_s1), .local_get 6, .i32_const 20#32, .binop .i32 .add, .local_tee 6,
  .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_12_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .local_get 5, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add, .local_set 5,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 7, .i32_const 20#32, .binop .i32 .mul,
  .local_set 8, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9,
  .loop (.empty) (wf_12_s2)]

@[expose] def wf_12_s4 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_12_s3)]

@[expose] def wf_12 : WFunc where
  name := "wasm_fn_11"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_12_s4

@[expose] def wf_13_s0 : List WInstr := [.local_get 0, .local_get 1, .i32_const 20#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 6, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 7,
  .local_get 0, .local_get 5, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 8, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 9, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 10, .local_get 6, .local_set 9, .local_get 7, .br_if 1, .br 2]

@[expose] def wf_13_s1 : List WInstr := [.block (.empty) (wf_13_s0), .local_get 7, .local_get 9,
  .relop .i32 .lt_u, .local_set 8, .br 2]

@[expose] def wf_13_s2 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .relop .i32 .ne,
  .br_if 1, .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_set 9, .local_get 8,
  .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 7, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_13_s3 : List WInstr := [.loop (.empty) (wf_13_s2), .br 1]

@[expose] def wf_13_s4 : List WInstr := [.block (.empty) (wf_13_s1), .block (.empty) (wf_13_s3),
  .local_get 11, .local_get 12, .relop .i32 .lt_u, .local_set 8, .i32_const 1#32, .local_set 10]

@[expose] def wf_13_s5 : List WInstr := [.block (.empty) (wf_13_s4), .local_get 10,
  .local_get 8, .binop .i32 .and, .local_set 8]

@[expose] def wf_13_s6 : List WInstr := [.local_get 0, .local_get 7, .i32_const 20#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 8, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 11,
  .local_get 0, .local_get 4, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 9, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 12, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 10, .local_get 11, .br_if 1, .br 2]

@[expose] def wf_13_s7 : List WInstr := [.block (.empty) (wf_13_s6), .local_get 11,
  .local_get 12, .relop .i32 .lt_u, .local_set 8, .br 2]

@[expose] def wf_13_s8 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 12, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .ne,
  .br_if 1, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .local_set 9, .local_get 11, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 11, .br_if 0]

@[expose] def wf_13_s9 : List WInstr := [.loop (.empty) (wf_13_s8), .br 1]

@[expose] def wf_13_s10 : List WInstr := [.block (.empty) (wf_13_s7),
  .block (.empty) (wf_13_s9), .local_get 12, .local_get 5, .relop .i32 .lt_u, .local_set 8,
  .i32_const 1#32, .local_set 10]

@[expose] def wf_13_s11 : List WInstr := [.block (.empty) (wf_13_s10), .local_get 10,
  .local_get 8, .binop .i32 .and, .local_set 8]

@[expose] def wf_13_s12 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_13_s11),
  .local_get 4, .local_get 7, .local_get 8, .select, .local_set 7]

@[expose] def wf_13_s13 : List WInstr := [.block (.empty) (wf_13_s5), .local_get 5,
  .local_get 1, .local_get 8, .select, .local_set 7, .block (.empty) (wf_13_s12), .local_get 7,
  .local_get 1, .relop .i32 .eq, .br_if 1, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 13, .local_get 6, .local_get 0, .local_get 7, .i32_const 20#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 8, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_tee 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 11, .local_get 9, .local_get 8, .i32_const 16#32, .binop .i32 .add, .local_tee 12,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .local_tee 9, .load .i64 .w64 false ⟨0, 2⟩, .local_set 14, .local_get 9,
  .local_get 8, .i32_const 8#32, .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .local_get 13, .store .i64 .w64 ⟨0, 2⟩, .local_get 12,
  .local_get 11, .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .local_get 14, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .local_set 1, .local_get 7, .i32_const 1#32, .binop .i32 .shl, .local_tee 4,
  .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_13_s14 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .loop (.empty) (wf_13_s13)]

@[expose] def wf_13_s15 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .drop, .block (.empty) (wf_13_s14)]

@[expose] def wf_13 : WFunc where
  name := "wasm_fn_12"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64]
  body := wf_13_s15

@[expose] def wf_14_s0 : List WInstr := [.local_get 0, .local_get 1, .local_get 3, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .call 23, .local_get 1, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 1, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_14_s1 : List WInstr := [.local_get 0, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 4, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_tee 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .local_get 5, .local_get 1, .i32_const 16#32,
  .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .local_tee 5, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 8, .local_get 5, .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_tee 9,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .local_get 4,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .local_get 6, .store .i32 .w8 ⟨0, 0⟩, .local_get 9,
  .local_get 8, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 0#32, .local_get 3,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 3, .local_get 2, .i32_const 4#32,
  .binop .i32 .add, .call 23, .local_get 1, .i32_const 4294967276#32, .binop .i32 .add,
  .local_set 1, .local_get 3, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_14_s2 : List WInstr := [.local_get 3, .local_get 0, .binop .i32 .sub,
  .i32_const 20#32, .binop .i32 .div_s, .local_tee 3, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 1, .loop (.empty) (wf_14_s0), .local_get 3, .i32_const 20#32,
  .binop .i32 .mul, .local_get 0, .binop .i32 .add, .i32_const 4294967276#32, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_14_s1)]

@[expose] def wf_14_s3 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 10, .i32_const 1020#32,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 0, .local_get 2,
  .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_14_s2), .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_set 10, .i32_const 1020#32, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_14 : WFunc where
  name := "wasm_fn_13"
  typeIdx := 4
  locals := [.i32, .i32, .i64, .i32, .i32, .i32, .i64, .i32, .i32]
  body := wf_14_s3

@[expose] def wf_15_s0 : List WInstr := [.local_get 8, .eqz .i32, .local_tee 10, .br_if 0,
  .local_get 6, .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_15_s1 : List WInstr := [.local_get 10, .br_if 0, .local_get 6, .i32_const 0#32,
  .local_get 8, .memory_fill]

@[expose] def wf_15_s2 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .eq,
  .local_tee 9, .br_if 0, .local_get 0, .local_get 8, .call 289, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .local_get 8, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_15_s0), .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 8, .call 289, .local_tee 6,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 6, .local_get 8, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨20, 2⟩, .block (.empty) (wf_15_s1), .local_get 0,
  .local_get 7, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_15_s3 : List WInstr := [.local_get 9, .br_if 0, .local_get 0, .i32_const 0#32,
  .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 20#32, .binop .i32 .mul,
  .local_tee 7, .call 303, .local_tee 6, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 6, .local_get 7, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩]

@[expose] def wf_15_s4 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 11, .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_15_s5 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 7, .memory_fill]

@[expose] def wf_15_s6 : List WInstr := [.block (.empty) (wf_15_s4), .local_get 7, .call 289,
  .local_set 6, .block (.empty) (wf_15_s5), .local_get 6, .local_get 7, .binop .i32 .add,
  .local_set 11]

@[expose] def wf_15_s7 : List WInstr := [.local_get 6, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_tee 8, .local_get 10, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_15_s8 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_15_s7)]

@[expose] def wf_15_s9 : List WInstr := [.local_get 8, .local_get 5, .i32_const 28#32,
  .binop .i32 .add, .call 9, .local_get 7, .local_get 8, .i32_const 1#32, .binop .i32 .add,
  .local_tee 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_15_s10 : List WInstr := [.local_get 9, .br_if 0, .loop (.empty) (wf_15_s9),
  .local_get 5, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_15_s11 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_15_s12 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 10,
  .call 292]

@[expose] def wf_15_s13 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_15_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 12, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 144#32, .binop .i32 .sub, .local_tee 5,
  .local_set 12, .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 7, .binop .i32 .sub,
  .local_set 8, .block (.empty) (wf_15_s2), .block (.empty) (wf_15_s3), .local_get 8,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 7, .block (.empty) (wf_15_s6),
  .block (.empty) (wf_15_s8), .local_get 5, .local_get 6, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 5, .local_get 11, .local_get 6, .binop .i32 .sub, .local_tee 10,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 5, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨116, 2⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_get 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨120, 2⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8]

@[expose] def wf_15_s15 : List WInstr := [.store .i32 .w32 ⟨124, 2⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 8, .binop .i32 .sub, .i32_const 24#32,
  .binop .i32 .div_s, .store .i32 .w32 ⟨128, 2⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨108, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨116, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨124, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 5, .i32_const 132#32,
  .binop .i32 .add, .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_get 5, .local_get 4, .local_set 13,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 13,
  .store .i32 .w32 ⟨0, 2⟩, .call 8, .i32_const 1020#32, .local_get 12, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 8, .local_get 5,
  .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨96, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨84, 2⟩, .local_get 5, .local_get 4,
  .store .i32 .w8 ⟨60, 0⟩, .local_get 5, .local_get 3, .store .i32 .w32 ⟨56, 2⟩, .local_get 5,
  .local_get 10, .store .i32 .w32 ⟨48, 2⟩, .local_get 5, .local_get 6, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 5, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_15_s16 : List WInstr := [.local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .store .i32 .w32 ⟨36, 2⟩, .local_get 5,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 10, .binop .i32 .sub, .i32_const 24#32,
  .binop .i32 .div_s, .store .i32 .w32 ⟨32, 2⟩, .local_get 5, .local_get 2,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 5, .local_get 2, .i32_const 3#32, .relop .i32 .gt_u,
  .local_get 4, .binop .i32 .or, .store .i32 .w8 ⟨61, 0⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_get 3, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨40, 2⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨132, 2⟩, .local_tee 10, .store .i32 .w32 ⟨64, 2⟩, .local_get 5,
  .local_get 0, .store .i32 .w32 ⟨72, 2⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨136, 2⟩, .local_get 10, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨68, 2⟩, .local_get 5, .local_get 5, .i32_const 84#32,
  .binop .i32 .add, .store .i32 .w32 ⟨80, 2⟩, .local_get 5, .local_get 5, .i32_const 96#32,
  .binop .i32 .add, .store .i32 .w32 ⟨76, 2⟩, .block (.empty) (wf_15_s10),
  .block (.empty) (wf_15_s11), .block (.empty) (wf_15_s12), .block (.empty) (wf_15_s13),
  .local_get 5, .i32_const 144#32, .binop .i32 .add, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_15_s17 : List WInstr :=
  wf_15_s14 ++ wf_15_s15 ++ wf_15_s16

@[expose] def wf_15 : WFunc where
  name := "wasm_fn_14"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_15_s17

@[expose] def funcsS01 : List WFunc := [wf_8, wf_9, wf_10, wf_11, wf_12, wf_13, wf_14, wf_15]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS01
