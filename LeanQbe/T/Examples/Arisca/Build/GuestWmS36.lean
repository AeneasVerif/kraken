/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S36 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS36

open LeanQbe.T.Wasm

@[expose] def wf_247_s0 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 6, .br_if 0, .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .relop .i32 .ge_u, .br_if 2,
  .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 8, .br 1]

@[expose] def wf_247_s1 : List WInstr := [.block (.empty) (wf_247_s0), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 8, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7]

@[expose] def wf_247_s2 : List WInstr := [.block (.empty) (wf_247_s1), .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .local_get 8, .binop .i32 .add, .local_get 3,
  .local_get 6, .select, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0,
  .local_get 0, .local_get 3, .call 77]

@[expose] def wf_247_s3 : List WInstr := [.block (.empty) (wf_247_s2), .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_set 5, .local_get 4, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 4, .br_if 0]

@[expose] def wf_247_s4 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .i32_const 2#32, .binop .i32 .shl,
  .local_set 4, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_set 5,
  .loop (.empty) (wf_247_s3)]

@[expose] def wf_247_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .ge_u, .br_if 2, .local_get 3,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 4, .br 1]

@[expose] def wf_247_s6 : List WInstr := [.block (.empty) (wf_247_s5), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 4, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5]

@[expose] def wf_247_s7 : List WInstr := [.block (.empty) (wf_247_s6), .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 5, .local_get 4, .binop .i32 .add, .local_get 3,
  .local_get 3, .i32_const 0#32, .relop .i32 .lt_s, .select, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 0, .call 80]

@[expose] def wf_247_s8 : List WInstr := [.local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .call 186, .local_get 0, .i32_const 40#32,
  .binop .i32 .add, .local_get 3, .i32_const 40#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 32#32,
  .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨16, 3⟩, .block (.empty) (wf_247_s4),
  .block (.empty) (wf_247_s7)]

@[expose] def wf_247 : WFunc where
  name := "wasm_fn_246"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_247_s8

@[expose] def wf_248_s0 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_248_s1 : List WInstr := [.block (.empty) (wf_248_s0), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_248_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_248_s1), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_248_s3 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_248_s4 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .block (.empty) (wf_248_s2), .block (.empty) (wf_248_s3), .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 1,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 1, .i32_const 32#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 40#32, .binop .i32 .add, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .return_]

@[expose] def wf_248_s5 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨48, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_248_s4), .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 40#32, .binop .i32 .add, .local_get 1,
  .i32_const 40#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 0,
  .i32_const 32#32, .binop .i32 .add, .local_get 1, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨48, 0⟩, .local_get 0, .return_]

@[expose] def wf_248_s6 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_248_s7 : List WInstr := [.block (.empty) (wf_248_s6), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_248_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_248_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_248_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_248_s10 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w8 false ⟨48, 0⟩, .local_set 2,
  .block (.empty) (wf_248_s5), .local_get 2, .i32_const 1#32, .binop .i32 .and, .eqz .i32,
  .br_if 0, .block (.empty) (wf_248_s8), .block (.empty) (wf_248_s9), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨48, 0⟩]

@[expose] def wf_248_s11 : List WInstr := [.block (.empty) (wf_248_s10), .local_get 0]

@[expose] def wf_248 : WFunc where
  name := "wasm_fn_247"
  typeIdx := 6
  locals := [.i32, .i32, .i32]
  body := wf_248_s11

@[expose] def wf_249_s0 : List WInstr := [.local_get 10, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .ge_u, .local_tee 3, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 10, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 1]

@[expose] def wf_249_s1 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 22, .br_if 0, .local_get 7,
  .local_get 11, .relop .i32 .ge_u, .br_if 2, .local_get 7, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 23, .br 1]

@[expose] def wf_249_s2 : List WInstr := [.block (.empty) (wf_249_s1), .local_get 18,
  .local_get 7, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 23, .relop .i32 .le_u,
  .br_if 1]

@[expose] def wf_249_s3 : List WInstr := [.block (.empty) (wf_249_s2), .local_get 17,
  .local_get 23, .local_get 11, .binop .i32 .add, .local_get 7, .local_get 22, .select,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 21,
  .i32_const 4#32, .relop .i32 .gt_u, .br_if 5, .local_get 21, .i32_const 1#32,
  .binop .i32 .add, .local_set 21]

@[expose] def wf_249_s4 : List WInstr := [.block (.empty) (wf_249_s3), .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 20, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 20, .br_if 0]

@[expose] def wf_249_s5 : List WInstr := [.local_get 16, .local_get 19, .local_get 13,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 3, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 15, .local_get 3, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .relop .i32 .le_u, .br_if 0, .local_get 7,
  .local_get 3, .binop .i32 .sub, .local_set 20, .local_get 12, .load .i32 .w32 false ⟨36, 2⟩,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 3,
  .i32_const 0#32, .local_set 21, .loop (.empty) (wf_249_s4)]

@[expose] def wf_249_s6 : List WInstr := [.block (.empty) (wf_249_s5), .local_get 13,
  .i32_const 1#32, .binop .i32 .add, .local_tee 13, .local_get 14, .relop .i32 .ne, .br_if 0]

@[expose] def wf_249_s7 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 12, .eqz .i32, .br_if 0, .local_get 3, .br_if 0, .local_get 12,
  .load .i32 .w32 false ⟨48, 2⟩, .eqz .i32, .br_if 0, .local_get 12,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 10, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 14, .relop .i32 .ge_u, .br_if 0, .local_get 12,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 15, .i32_const 4#32, .binop .i32 .add,
  .local_set 16, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 17, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 18, .local_get 12, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 19, .loop (.empty) (wf_249_s6)]

@[expose] def wf_249_s8 : List WInstr := [.local_get 10, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ge_u, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 10, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_249_s9 : List WInstr := [.local_get 6, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 20, .br 1]

@[expose] def wf_249_s10 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 20, .br 1]

@[expose] def wf_249_s11 : List WInstr := [.block (.empty) (wf_249_s9),
  .block (.empty) (wf_249_s10), .local_get 3, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 20]

@[expose] def wf_249_s12 : List WInstr := [.local_get 6, .local_get 5, .relop .i32 .ne,
  .br_if 0, .local_get 6, .local_get 4, .binop .i32 .sub, .local_tee 3,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32, .binop .i32 .add, .local_set 7,
  .block (.empty) (wf_249_s11), .local_get 4, .local_get 20, .local_get 7, .local_get 20,
  .local_get 7, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 7,
  .call 303, .local_tee 4, .local_get 7, .binop .i32 .add, .local_set 5, .local_get 4,
  .local_get 3, .binop .i32 .add, .local_set 6]

@[expose] def wf_249_s13 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 1#32, .relop .i32 .lt_s, .br_if 0, .block (.empty) (wf_249_s0),
  .block (.empty) (wf_249_s7), .local_get 2, .local_get 10, .call 111, .local_get 2,
  .load .i32 .w32 false ⟨76, 2⟩, .relop .i32 .ge_u, .br_if 0, .local_get 2, .local_get 10,
  .call 112, .block (.empty) (wf_249_s8), .block (.empty) (wf_249_s12), .local_get 6,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_set 6]

@[expose] def wf_249_s14 : List WInstr := [.block (.empty) (wf_249_s13), .local_get 8,
  .i32_const 4#32, .binop .i32 .add, .local_tee 8, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_249_s15 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .local_get 7, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 9,
  .i32_const 0#32, .local_set 6, .i32_const 0#32, .local_set 5, .i32_const 0#32, .local_set 4,
  .loop (.empty) (wf_249_s14)]

@[expose] def wf_249_s16 : List WInstr := [.i32_const 0#32, .local_set 4, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 5, .i32_const 0#32, .local_set 6,
  .block (.empty) (wf_249_s15), .local_get 0, .local_get 5, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_249 : WFunc where
  name := "wasm_fn_248"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_249_s16

@[expose] def wf_250_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨24, 0⟩, .br_if 0,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_250_s1 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .extend_i32_u, .i64_const 1000#64, .binop .i64 .mul, .local_get 2,
  .load .i64 .w32 false ⟨24, 2⟩, .i64_const 1000#64, .binop .i64 .add, .local_get 2,
  .load .i64 .w32 false ⟨20, 2⟩, .binop .i64 .mul, .relop .i64 .ge_u, .br_if 0, .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_250_s2 : List WInstr := [.block (.empty) (wf_250_s0),
  .block (.empty) (wf_250_s1), .local_get 3, .local_get 3, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨120, 2⟩, .local_get 5, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 3,
  .i32_const 48#32, .binop .i32 .add, .local_get 3, .local_get 4, .local_get 1, .local_get 2,
  .local_set 8, .local_set 7, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .call 252, .i32_const 1020#32, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_250_s3 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32,
  .br_if 0, .local_get 1, .call 292]

@[expose] def wf_250_s4 : List WInstr := [.block (.empty) (wf_250_s3), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_250_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_250_s4), .local_get 3, .load .i32 .w32 false ⟨48, 2⟩,
  .local_set 2]

@[expose] def wf_250_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_250_s7 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .eqz .i32,
  .br_if 0, .local_get 3, .i32_const 116#32, .binop .i32 .add, .local_get 1, .call 76,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 5,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 3, .local_get 2, .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨120, 2⟩, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨108, 2⟩, .local_get 3,
  .i32_const 48#32, .binop .i32 .add, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .local_get 3,
  .i32_const 100#32, .binop .i32 .add, .call 247, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 3, .local_get 2, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 3, .local_get 3, .i32_const 48#32, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .i32_const 20#32, .binop .i32 .add, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .i32_const 36#32, .binop .i32 .add, .call 110,
  .block (.empty) (wf_250_s2), .block (.empty) (wf_250_s5), .block (.empty) (wf_250_s6),
  .local_get 3, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 2, .eqz .i32, .br_if 1, .local_get 2,
  .call 292, .br 1]

@[expose] def wf_250_s8 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨52, 0⟩, .br_if 0,
  .i32_const 0#32, .local_set 2, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .i32_const 1#32, .local_set 1, .br 1]

@[expose] def wf_250_s9 : List WInstr := [.block (.empty) (wf_250_s8), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .i32_const 0#32, .local_set 1, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .i32_const 1#32, .local_set 2]

@[expose] def wf_250_s10 : List WInstr := [.block (.empty) (wf_250_s7), .local_get 3,
  .local_get 4, .store .i32 .w32 ⟨108, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 3, .local_get 2, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .i32_const 48#32, .binop .i32 .add, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .i32_const 100#32, .binop .i32 .add, .call 110,
  .block (.empty) (wf_250_s9), .local_get 0, .local_get 1, .store .i32 .w8 ⟨36, 0⟩,
  .local_get 0, .local_get 2, .store .i32 .w8 ⟨32, 0⟩]

@[expose] def wf_250_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 128#32, .binop .i32 .sub, .local_tee 3, .local_set 6, .i32_const 1020#32,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 5, .local_get 4, .local_get 5, .relop .i32 .lt_u, .select, .local_set 4,
  .block (.empty) (wf_250_s10), .local_get 3, .i32_const 128#32, .binop .i32 .add, .local_set 6,
  .i32_const 1020#32, .local_get 6, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_250 : WFunc where
  name := "wasm_fn_249"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_250_s11

@[expose] def wf_251_s0 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 5, .binop .i32 .add, .i32_const 0#32, .local_get 4, .select,
  .return_]

@[expose] def wf_251_s1 : List WInstr := [.local_get 9, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_251_s2 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_251_s3 : List WInstr := [.block (.empty) (wf_251_s1),
  .block (.empty) (wf_251_s2), .local_get 10, .i32_const 2#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_251_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 4, .binop .i32 .sub, .local_tee 7, .i32_const 3#32, .binop .i32 .shr_s,
  .local_tee 1, .local_get 3, .local_get 2, .binop .i32 .sub, .local_tee 8, .i32_const 3#32,
  .binop .i32 .shr_s, .binop .i32 .add, .local_tee 3, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 9, .local_get 4, .binop .i32 .sub, .local_tee 10,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 11, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_251_s3), .local_get 0, .local_get 4, .local_get 9, .local_get 3,
  .local_get 9, .local_get 3, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 3, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4,
  .local_get 3, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4,
  .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_251_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .binop .i32 .add, .local_tee 3, .local_get 8, .binop .i32 .add, .local_get 3,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 4294967288#32,
  .binop .i32 .add, .local_set 4, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 1, .local_get 6, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_251_s6 : List WInstr := [.local_get 6, .local_get 1, .relop .i32 .ge_u,
  .br_if 0, .local_get 1, .i32_const 3#32, .binop .i32 .shl, .i32_const 4294967288#32,
  .binop .i32 .add, .local_set 4, .loop (.empty) (wf_251_s5), .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 4]

@[expose] def wf_251_s7 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 5, .binop .i32 .add, .local_get 2, .local_get 8, .memory_copy]

@[expose] def wf_251_s8 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub, .local_set 5,
  .block (.empty) (wf_251_s0), .local_get 5, .i32_const 3#32, .binop .i32 .shr_s, .local_set 6,
  .block (.empty) (wf_251_s4), .block (.empty) (wf_251_s6), .block (.empty) (wf_251_s7),
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 7,
  .binop .i32 .add, .local_get 8, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 4,
  .local_get 5, .binop .i32 .add]

@[expose] def wf_251 : WFunc where
  name := "wasm_fn_250"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_251_s8

@[expose] def wf_252_s0 : List WInstr := [.local_get 7, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .ge_u, .local_tee 12, .br_if 0,
  .local_get 10, .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 1]

@[expose] def wf_252_s1 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 12, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 23, .br_if 0, .local_get 12,
  .local_get 11, .relop .i32 .ge_u, .br_if 2, .local_get 12, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 24, .br 1]

@[expose] def wf_252_s2 : List WInstr := [.block (.empty) (wf_252_s1), .local_get 19,
  .local_get 12, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 24, .relop .i32 .le_u,
  .br_if 1]

@[expose] def wf_252_s3 : List WInstr := [.block (.empty) (wf_252_s2), .local_get 18,
  .local_get 24, .local_get 11, .binop .i32 .add, .local_get 12, .local_get 23, .select,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 22,
  .i32_const 4#32, .relop .i32 .gt_u, .br_if 5, .local_get 22, .i32_const 1#32,
  .binop .i32 .add, .local_set 22]

@[expose] def wf_252_s4 : List WInstr := [.block (.empty) (wf_252_s3), .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 21, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 21, .br_if 0]

@[expose] def wf_252_s5 : List WInstr := [.local_get 17, .local_get 20, .local_get 14,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .local_get 16, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .relop .i32 .le_u, .br_if 0, .local_get 12,
  .local_get 7, .binop .i32 .sub, .local_set 21, .local_get 13, .load .i32 .w32 false ⟨36, 2⟩,
  .local_get 7, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 7,
  .i32_const 0#32, .local_set 22, .loop (.empty) (wf_252_s4)]

@[expose] def wf_252_s6 : List WInstr := [.block (.empty) (wf_252_s5), .local_get 14,
  .i32_const 1#32, .binop .i32 .add, .local_tee 14, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_252_s7 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 13, .eqz .i32, .br_if 0, .local_get 12, .br_if 0, .local_get 13,
  .load .i32 .w32 false ⟨48, 2⟩, .eqz .i32, .br_if 0, .local_get 13,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .local_get 7,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 15, .relop .i32 .ge_u, .br_if 0, .local_get 13,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 16, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .local_get 10, .load .i32 .w32 false ⟨8, 2⟩, .local_set 18, .local_get 10,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 19, .local_get 13, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 20, .loop (.empty) (wf_252_s6)]

@[expose] def wf_252_s8 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .i32_const 1#32, .relop .i32 .lt_s, .br_if 0, .block (.empty) (wf_252_s0),
  .block (.empty) (wf_252_s7), .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .call 88, .i32_const 1#32, .local_set 7, .local_get 6,
  .i32_const 1#32, .store .i32 .w8 ⟨68, 0⟩, .local_get 6, .local_get 3,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 6, .local_get 1, .store .i32 .w32 ⟨60, 2⟩, .local_get 6,
  .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨56, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 12, .eqz .i32,
  .br_if 3, .local_get 6, .local_get 12, .store .i32 .w32 ⟨72, 2⟩, .br 4]

@[expose] def wf_252_s9 : List WInstr := [.block (.empty) (wf_252_s8), .local_get 8,
  .i32_const 4#32, .binop .i32 .add, .local_tee 8, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_252_s10 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .local_get 7, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 9, .local_get 5,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 10, .loop (.empty) (wf_252_s9)]

@[expose] def wf_252_s11 : List WInstr := [.block (.empty) (wf_252_s10), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .br 2]

@[expose] def wf_252_s12 : List WInstr := [.block (.empty) (wf_252_s11), .i32_const 0#32,
  .local_set 7, .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨72, 0⟩]

@[expose] def wf_252_s13 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨32, 0⟩, .br_if 0,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_252_s14 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 18,
  .local_get 23, .local_get 12, .memory_copy]

@[expose] def wf_252_s15 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 12, .local_get 7, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 23, .relop .i32 .eq,
  .br_if 0, .local_get 6, .local_get 12, .local_get 23, .binop .i32 .sub, .local_tee 12,
  .call 289, .local_tee 18, .store .i32 .w32 ⟨40, 2⟩, .local_get 6, .local_get 18,
  .local_get 12, .binop .i32 .add, .local_tee 24, .store .i32 .w32 ⟨48, 2⟩,
  .block (.empty) (wf_252_s14), .local_get 6, .local_get 24, .store .i32 .w32 ⟨44, 2⟩]

@[expose] def wf_252_s16 : List WInstr := [.local_get 7, .local_get 21, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_252_s17 : List WInstr := [.local_get 11, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 22, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 22, .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_252_s18 : List WInstr := [.block (.empty) (wf_252_s16),
  .block (.empty) (wf_252_s17), .local_get 11, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 7]

@[expose] def wf_252_s19 : List WInstr := [.local_get 7, .local_get 23, .relop .i32 .ne,
  .br_if 0, .local_get 7, .local_get 21, .binop .i32 .sub, .local_tee 11,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 22, .i32_const 1#32, .binop .i32 .add, .local_set 23,
  .block (.empty) (wf_252_s18), .local_get 21, .local_get 7, .local_get 23, .local_get 7,
  .local_get 23, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 7,
  .call 303, .local_tee 21, .local_get 7, .binop .i32 .add, .local_set 23, .local_get 21,
  .local_get 11, .binop .i32 .add, .local_set 7]

@[expose] def wf_252_s20 : List WInstr := [.local_get 12, .load .i64 .w32 false ⟨0, 2⟩,
  .i64_const 32#64, .binop .i64 .shl, .i64_const 1#64, .binop .i64 .or, .local_set 25,
  .block (.empty) (wf_252_s19), .local_get 7, .local_get 25, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 8#32, .binop .i32 .add, .local_set 7, .local_get 12, .i32_const 4#32,
  .binop .i32 .add, .local_tee 12, .local_get 24, .relop .i32 .ne, .br_if 0]

@[expose] def wf_252_s21 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 12, .local_get 6, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 24, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_252_s20), .local_get 6, .load .i32 .w32 false ⟨24, 2⟩,
  .local_set 24, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩, .local_set 12]

@[expose] def wf_252_s22 : List WInstr := [.block (.empty) (wf_252_s12), .local_get 6,
  .local_get 7, .store .i32 .w8 ⟨76, 0⟩, .local_get 6, .i32_const 32#32, .binop .i32 .add,
  .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_get 6, .i32_const 56#32, .binop .i32 .add,
  .call 120, .block (.empty) (wf_252_s13), .i32_const 0#32, .local_set 18, .i32_const 0#32,
  .i32_const 16#32, .call 303, .local_tee 21, .local_get 5, .load .i64 .w32 false ⟨12, 2⟩,
  .i64_const 32#64, .binop .i64 .shl, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨40, 3⟩,
  .local_get 6, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨32, 3⟩, .block (.empty) (wf_252_s15),
  .local_get 21, .i32_const 16#32, .binop .i32 .add, .local_set 23, .local_get 6, .local_get 7,
  .load .i32 .w32 false ⟨20, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 6, .local_get 2,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 25, .store .i64 .w64 ⟨8, 3⟩, .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 7, .local_get 6, .local_get 25,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 20#32, .binop .i32 .add, .local_get 6,
  .i32_const 32#32, .binop .i32 .add, .local_get 7, .local_get 6, .call 249, .local_get 21,
  .i32_const 8#32, .binop .i32 .add, .local_set 7, .block (.empty) (wf_252_s21), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨28, 2⟩]

@[expose] def wf_252_s23 : List WInstr := [.store .i32 .w32 ⟨28, 2⟩, .local_get 0,
  .local_get 24, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 12,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 23, .store .i32 .w32 ⟨16, 2⟩, .local_get 0,
  .local_get 7, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 21, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_252_s24 : List WInstr :=
  wf_252_s22 ++ wf_252_s23

@[expose] def wf_252_s25 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 26, .local_get 26, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 26,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 6, .local_set 26, .i32_const 1020#32,
  .local_get 26, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_252_s24), .local_get 6,
  .i32_const 80#32, .binop .i32 .add, .local_set 26, .i32_const 1020#32, .local_get 26,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_252 : WFunc where
  name := "wasm_fn_251"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_252_s25

@[expose] def wf_253_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 5, .i32_const 0#32, .local_set 7, .br 1]

@[expose] def wf_253_s1 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 7,
  .local_get 6, .local_get 5, .memory_copy]

@[expose] def wf_253_s2 : List WInstr := [.block (.empty) (wf_253_s0), .local_get 5,
  .local_get 6, .binop .i32 .sub, .local_tee 5, .call 289, .local_set 7,
  .block (.empty) (wf_253_s1), .local_get 7, .local_get 5, .binop .i32 .add, .local_set 5]

@[expose] def wf_253_s3 : List WInstr := [.local_get 7, .local_get 5, .local_get 8,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .call 52, .local_get 5,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_253_s4 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 7, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .i32_const 0#32, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .call 52, .local_get 5,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 5, .local_get 6, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_253_s5 : List WInstr := [.local_get 5, .local_get 7, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 8, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 5, .loop (.empty) (wf_253_s3), .local_get 8, .i32_const 2#32,
  .binop .i32 .shl, .local_get 7, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 5, .local_get 8, .local_set 6, .loop (.empty) (wf_253_s4)]

@[expose] def wf_253_s6 : List WInstr := [.local_get 13, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 5, .br_if 0, .i32_const 0#32, .local_set 15, .br 1]

@[expose] def wf_253_s7 : List WInstr := [.local_get 6, .local_get 5, .relop .i32 .le_u,
  .br_if 1, .local_get 6, .local_get 5, .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 5, .binop .i32 .add, .local_tee 3, .i32_const 1#32, .binop .i32 .add, .local_get 5,
  .local_get 7, .local_get 3, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 17, .local_get 9, .relop .i32 .lt_u, .local_tee 18,
  .select, .local_set 5, .local_get 6, .local_get 3, .local_get 6, .local_get 9, .local_get 17,
  .relop .i32 .lt_u, .select, .local_get 18, .select, .local_set 6, .local_get 9, .local_get 17,
  .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_253_s8 : List WInstr := [.loop (.empty) (wf_253_s7)]

@[expose] def wf_253_s9 : List WInstr := [.block (.empty) (wf_253_s8), .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_get 15, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 12, .local_get 9, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 15,
  .i32_const 1#32, .binop .i32 .add, .local_set 15]

@[expose] def wf_253_s10 : List WInstr := [.local_get 13, .local_tee 5, .i32_const 4#32,
  .binop .i32 .add, .local_set 13, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32,
  .binop .i32 .shr_u, .local_set 9, .i32_const 0#32, .local_set 5, .local_get 8, .local_set 6,
  .block (.empty) (wf_253_s9), .local_get 13, .local_get 16, .relop .i32 .ne, .br_if 0]

@[expose] def wf_253_s11 : List WInstr := [.block (.empty) (wf_253_s6), .local_get 13,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 16,
  .i32_const 0#32, .local_set 15, .loop (.empty) (wf_253_s10)]

@[expose] def wf_253_s12 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 13, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 12, .local_get 5,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14, .block (.empty) (wf_253_s11), .local_get 4, .local_get 15,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 4, .load .i64 .w64 false ⟨8, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 14, .local_get 4, .call 203]

@[expose] def wf_253_s13 : List WInstr := [.block (.empty) (wf_253_s12), .local_get 10,
  .i32_const 4#32, .binop .i32 .add, .local_tee 10, .local_get 11, .relop .i32 .ne, .br_if 0]

@[expose] def wf_253_s14 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 10, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 11, .relop .i32 .eq,
  .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12,
  .loop (.empty) (wf_253_s13)]

@[expose] def wf_253_s15 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_253_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 4, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_253_s2),
  .block (.empty) (wf_253_s5), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 32#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 3⟩, .block (.empty) (wf_253_s14), .block (.empty) (wf_253_s15),
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_253 : WFunc where
  name := "wasm_fn_252"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_253_s16

@[expose] def funcsS36 : List WFunc := [wf_247, wf_248, wf_249, wf_250, wf_251, wf_252, wf_253]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS36
