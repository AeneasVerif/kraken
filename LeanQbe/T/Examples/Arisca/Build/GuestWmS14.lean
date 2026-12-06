/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S14 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS14

open LeanQbe.T.Wasm

@[expose] def wf_99_s0 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 3, .local_get 4, .i32_const 28#32, .binop .i32 .add,
  .local_set 4, .local_get 2, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_tee 3,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_99_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .local_get 3, .local_get 0, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s,
  .local_set 2, .i32_const 0#32, .local_set 3, .local_get 0, .local_set 4,
  .loop (.empty) (wf_99_s0)]

@[expose] def wf_99_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_99_s1), .i32_const 0#32, .return_]

@[expose] def wf_99_s3 : List WInstr := [.local_get 0, .local_get 3, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 2, .local_get 4, .i32_const 1#32, .binop .i32 .add,
  .local_get 6, .binop .i32 .and, .local_tee 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_99_s4 : List WInstr := [.block (.empty) (wf_99_s2), .i32_const 0#32,
  .local_set 5, .local_get 2, .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 6,
  .local_get 1, .i32_const 16#32, .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor,
  .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 3, .i32_const 13#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .i32_const 3266489909#32,
  .binop .i32 .mul, .local_tee 3, .i32_const 16#32, .binop .i32 .shr_u, .local_get 3,
  .binop .i32 .xor, .binop .i32 .and, .local_tee 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 1, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_set 0,
  .loop (.empty) (wf_99_s3)]

@[expose] def wf_99_s5 : List WInstr := [.block (.empty) (wf_99_s4), .local_get 0, .local_get 3,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 5]

@[expose] def wf_99_s6 : List WInstr := [.block (.empty) (wf_99_s5), .local_get 5]

@[expose] def wf_99 : WFunc where
  name := "wasm_fn_98"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_99_s6

@[expose] def wf_100_s0 : List WInstr := [.local_get 2, .local_tee 3, .i32_const 1#32,
  .binop .i32 .shl, .local_set 2, .local_get 3, .local_get 1, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_100_s1 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_100_s2 : List WInstr := [.local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨88, 2⟩, .local_get 1, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_100_s1), .local_get 0,
  .local_get 3, .i32_const 3#32, .binop .i32 .shl, .local_tee 2, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 0, .local_get 1, .local_get 2, .binop .i32 .add,
  .store .i32 .w32 ⟨88, 2⟩, .br 1]

@[expose] def wf_100_s3 : List WInstr := [.block (.empty) (wf_100_s2), .local_get 3, .eqz .i32,
  .br_if 1]

@[expose] def wf_100_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_get 2, .binop .i32 .add, .i64_const 4294967295#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_set 2, .local_get 1,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1, .br_if 0]

@[expose] def wf_100_s5 : List WInstr := [.block (.empty) (wf_100_s3), .i32_const 0#32,
  .local_set 2, .local_get 3, .local_set 1, .loop (.empty) (wf_100_s4), .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨80, 2⟩, .local_tee 1, .local_get 3, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨84, 2⟩]

@[expose] def wf_100_s6 : List WInstr := [.local_get 1, .local_get 2, .i32_const 1#32,
  .binop .i32 .add, .local_get 4, .binop .i32 .and, .local_tee 2, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_100_s7 : List WInstr := [.local_get 1, .local_get 4, .local_get 7, .wrap_i64,
  .binop .i32 .and, .local_tee 2, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_100_s6)]

@[expose] def wf_100_s8 : List WInstr := [.local_get 5, .local_get 0, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 2, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 7, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64,
  .local_set 8, .block (.empty) (wf_100_s7), .local_get 3, .local_get 8,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 0, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_100_s9 : List WInstr := [.block (.empty) (wf_100_s8), .local_get 0,
  .i32_const 1#32, .binop .i32 .add, .local_tee 0, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_100_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 5, .binop .i32 .sub, .i32_const 40#32, .binop .i32 .div_s,
  .local_set 6, .i32_const 0#32, .local_set 0, .loop (.empty) (wf_100_s9)]

@[expose] def wf_100_s11 : List WInstr := [.i32_const 16#32, .local_set 2,
  .loop (.empty) (wf_100_s0), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 1, .store .i32 .w32 ⟨84, 2⟩, .block (.empty) (wf_100_s5), .local_get 0,
  .local_get 3, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4,
  .store .i32 .w32 ⟨92, 2⟩, .block (.empty) (wf_100_s10)]

@[expose] def wf_100 : WFunc where
  name := "wasm_fn_99"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_100_s11

@[expose] def wf_101_s0 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 6, .i32_const 4#32,
  .binop .i32 .add, .local_set 6, .local_get 1, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 1, .br_if 0]

@[expose] def wf_101_s1 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .local_get 0, .select, .local_set 6,
  .local_get 10, .local_set 1, .local_get 11, .local_set 0, .loop (.empty) (wf_101_s0)]

@[expose] def wf_101_s2 : List WInstr := [.local_get 5, .local_get 4, .local_get 8,
  .local_get 0, .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .and, .local_tee 1, .binop .i32 .sub, .local_get 4,
  .binop .i32 .and, .local_get 6, .local_get 1, .binop .i32 .sub, .local_get 4,
  .binop .i32 .and, .relop .i32 .ge_u, .br_if 0, .local_get 3, .local_get 5, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 5, .local_get 0, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .local_get 3, .local_get 6, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 6, .local_set 5]

@[expose] def wf_101_s3 : List WInstr := [.block (.empty) (wf_101_s2), .local_get 3,
  .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_get 4, .binop .i32 .and, .local_tee 6,
  .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_101_s4 : List WInstr := [.local_get 3, .local_get 5, .i32_const 1#32,
  .binop .i32 .add, .local_get 4, .binop .i32 .and, .local_tee 6, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .loop (.empty) (wf_101_s3)]

@[expose] def wf_101_s5 : List WInstr := [.local_get 3, .local_get 5, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩, .local_get 7,
  .relop .i32 .ne, .br_if 0, .local_get 8, .local_get 6, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 6, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 0, .local_get 6,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 1,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 0, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 0, .select, .local_get 9, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_101_s1), .block (.empty) (wf_101_s4), .local_get 3, .local_get 5,
  .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .i64_const 4294967295#64,
  .store .i64 .w64 ⟨0, 2⟩, .br 2]

@[expose] def wf_101_s6 : List WInstr := [.block (.empty) (wf_101_s5), .local_get 3,
  .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_get 4, .binop .i32 .and, .local_tee 5,
  .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_101_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨84, 2⟩, .relop .i32 .eq, .br_if 0,
  .local_get 3, .local_get 0, .load .i32 .w32 false ⟨92, 2⟩, .local_tee 4, .local_get 2,
  .wrap_i64, .binop .i32 .and, .local_tee 5, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 0, .local_get 2, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64,
  .local_set 7, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 9, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 10, .select, .local_set 11,
  .local_get 9, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 8, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_get 10, .select, .local_tee 9, .i32_const 2#32,
  .binop .i32 .shl, .local_set 10, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_set 8,
  .loop (.empty) (wf_101_s6)]

@[expose] def wf_101_s8 : List WInstr := [.block (.empty) (wf_101_s7)]

@[expose] def wf_101 : WFunc where
  name := "wasm_fn_100"
  typeIdx := 10
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_101_s8

@[expose] def wf_102_s0 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 2, .local_get 6, .i32_const 28#32, .binop .i32 .add,
  .local_set 6, .local_get 3, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_tee 4,
  .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_102_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 4, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 2, .local_get 4,
  .local_get 5, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 3,
  .i32_const 0#32, .local_set 4, .local_get 5, .local_set 6, .loop (.empty) (wf_102_s0)]

@[expose] def wf_102_s2 : List WInstr := [.local_get 5, .local_get 4, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 3, .local_get 6, .i32_const 1#32, .binop .i32 .add,
  .local_get 7, .binop .i32 .and, .local_tee 6, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_102_s3 : List WInstr := [.block (.empty) (wf_102_s1), .local_get 3,
  .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 7, .local_get 1, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 4, .i32_const 13#32, .binop .i32 .shr_u, .local_get 4,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 4, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 4, .binop .i32 .xor, .binop .i32 .and, .local_tee 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 5, .loop (.empty) (wf_102_s2)]

@[expose] def wf_102_s4 : List WInstr := [.block (.empty) (wf_102_s3), .local_get 5,
  .local_get 4, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .br_if 0, .local_get 2, .local_get 0,
  .local_get 1, .call 95, .local_get 2, .load .i32 .w8 false ⟨28, 0⟩, .i32_const 1#32,
  .relop .i32 .ne, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_102_s5 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_102_s4), .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_102 : WFunc where
  name := "wasm_fn_101"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_102_s5

@[expose] def wf_103_s0 : List WInstr := [.local_get 6, .local_get 3, .relop .i32 .ne, .br_if 0,
  .local_get 6, .local_set 1, .br 1]

@[expose] def wf_103_s1 : List WInstr := [.local_get 2, .local_get 8, .relop .i32 .eq, .br_if 0,
  .local_get 3, .local_get 8, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_get 9,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 3, .local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6]

@[expose] def wf_103_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 3, .local_get 1, .binop .i32 .add, .local_tee 9, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 10, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 10,
  .i32_const 2147483647#32, .binop .i32 .and, .local_get 9, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_103_s1),
  .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 8]

@[expose] def wf_103_s3 : List WInstr := [.block (.empty) (wf_103_s2), .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .local_set 1, .local_get 2, .i32_const 1#32,
  .binop .i32 .add, .local_tee 2, .local_get 6, .local_get 3, .binop .i32 .sub, .local_tee 10,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 9, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_103_s4 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .ge_u,
  .br_if 0, .local_get 3, .local_get 8, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_103_s5 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .gt_u,
  .br_if 0, .local_get 6, .local_set 1, .br 2]

@[expose] def wf_103_s6 : List WInstr := [.local_get 1, .local_get 3, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_103_s7 : List WInstr := [.local_get 2, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_103_s8 : List WInstr := [.block (.empty) (wf_103_s6),
  .block (.empty) (wf_103_s7), .local_get 2, .i32_const 2#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_103_s9 : List WInstr := [.local_get 8, .local_get 5,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 1, .local_get 3, .binop .i32 .sub, .local_tee 2,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 9, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_103_s8), .local_get 5, .local_get 3, .local_get 1, .local_get 8,
  .local_get 1, .local_get 8, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 1, .call 303, .local_tee 3, .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .local_get 3,
  .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 3, .local_get 10,
  .binop .i32 .add, .local_set 6]

@[expose] def wf_103_s10 : List WInstr := [.local_get 8, .i32_const 3#32, .binop .i32 .shl,
  .local_get 6, .binop .i32 .sub, .local_get 3, .binop .i32 .add, .i32_const 4294967288#32,
  .binop .i32 .add, .i32_const 4294967288#32, .binop .i32 .and, .i32_const 8#32,
  .binop .i32 .add, .local_tee 3, .eqz .i32, .br_if 0, .local_get 6, .i32_const 0#32,
  .local_get 3, .memory_fill]

@[expose] def wf_103_s11 : List WInstr := [.block (.empty) (wf_103_s4),
  .block (.empty) (wf_103_s5), .block (.empty) (wf_103_s9), .local_get 6, .local_get 3,
  .local_get 8, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .relop .i32 .eq, .br_if 0, .block (.empty) (wf_103_s10), .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_103_s12 : List WInstr := [.block (.empty) (wf_103_s0), .i32_const 0#32,
  .local_set 1, .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 2,
  .loop (.empty) (wf_103_s3), .block (.empty) (wf_103_s11), .local_get 5, .local_get 1,
  .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_103_s13 : List WInstr := [.local_get 1, .local_get 3, .relop .i32 .eq,
  .br_if 0, .local_get 9, .eqz .i32, .br_if 0, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .local_get 3, .local_get 9, .memory_copy]

@[expose] def wf_103_s14 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_103_s15 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 1, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0,
  .i32_const 4294967295#32, .local_get 1, .i32_const 1#32, .binop .i32 .shl, .local_tee 1,
  .i32_const 16#32, .binop .i32 .add, .local_tee 3, .local_get 3, .local_get 1,
  .relop .i32 .lt_u, .select, .local_get 5, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 6,
  .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 5, .i32_const 12#32,
  .binop .i32 .add, .local_set 7, .block (.empty) (wf_103_s12), .local_get 1, .local_get 3,
  .binop .i32 .sub, .local_tee 9, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 2,
  .i32_const 2#32, .relop .i32 .gt_u, .br_if 0, .local_get 4, .i32_const 24#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 3⟩, .block (.empty) (wf_103_s13), .block (.empty) (wf_103_s14),
  .local_get 5, .local_get 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 7, .local_get 4,
  .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 4, .i32_const 16#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_103_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 4, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .call 93, .local_tee 5,
  .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨12, 2⟩, .local_get 4,
  .local_get 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 4,
  .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 4, .call 104,
  .block (.empty) (wf_103_s15), .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_set 11,
  .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_103 : WFunc where
  name := "wasm_fn_102"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_103_s16

@[expose] def wf_104_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 2, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0, .local_get 0, .local_get 2,
  .i32_const 1#32, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 2,
  .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .return_]

@[expose] def wf_104_s1 : List WInstr := [.local_get 2, .i32_const 2#32, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .i32_const 32#32, .call 303, .local_tee 2, .local_get 0,
  .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .local_get 0,
  .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨8, 2⟩, .local_get 2, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨16, 2⟩, .local_get 0, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .i32_const 4294967295#32, .store .i32 .w32 ⟨8, 2⟩,
  .return_]

@[expose] def wf_104_s2 : List WInstr := [.local_get 2, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_104_s3 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_104_s4 : List WInstr := [.block (.empty) (wf_104_s2),
  .block (.empty) (wf_104_s3), .local_get 1, .i32_const 2#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_104_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_tee 1, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_104_s4), .local_get 0, .local_get 4, .local_get 2,
  .local_get 6, .local_get 2, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 2, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 2, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 0, .local_get 2, .local_get 1, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_104_s6 : List WInstr := [.block (.empty) (wf_104_s0),
  .block (.empty) (wf_104_s1), .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .local_set 3,
  .block (.empty) (wf_104_s5), .local_get 2, .local_get 3, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 8#32, .binop .i32 .add,
  .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_104 : WFunc where
  name := "wasm_fn_103"
  typeIdx := 4
  locals := [.i32, .i64, .i32, .i32, .i32]
  body := wf_104_s6

@[expose] def wf_105_s0 : List WInstr := [.local_get 7, .local_tee 5, .i32_const 1#32,
  .binop .i32 .shl, .local_set 7, .local_get 5, .local_get 6, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_105_s1 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_105_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_tee 5, .i32_const 1025#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .i32_const 5#32,
  .binop .i32 .shr_s, .local_set 6, .i32_const 64#32, .local_set 7, .loop (.empty) (wf_105_s0),
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u,
  .br_if 1, .block (.empty) (wf_105_s1), .local_get 2, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 7, .call 289, .local_tee 8, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 8, .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 3, .br 2]

@[expose] def wf_105_s3 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .return_]

@[expose] def wf_105_s4 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .local_set 5, .local_get 6, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_105_s5 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 14,
  .i32_const 28#32, .binop .i32 .add, .local_get 6, .local_get 15, .select, .local_set 5,
  .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_set 6, .local_get 11, .local_get 16,
  .local_get 17, .select, .local_set 7, .loop (.empty) (wf_105_s4)]

@[expose] def wf_105_s6 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 10, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 12, .binop .i64 .add, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩,
  .binop .i64 .and, .local_set 12, .i64_const 0#64, .local_set 18, .br 1]

@[expose] def wf_105_s7 : List WInstr := [.block (.empty) (wf_105_s6), .local_get 10,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 14, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add,
  .local_get 10, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 18, .local_get 12, .binop .i64 .add,
  .local_tee 12, .local_get 18, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add,
  .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and, .local_set 18, .local_get 12,
  .local_get 0, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .and, .local_set 12]

@[expose] def wf_105_s8 : List WInstr := [.local_get 4, .local_get 13, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 12, .relop .i64 .ne, .br_if 0, .local_get 14, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 5, .local_get 14, .load .i32 .w32 false ⟨32, 2⟩, .local_get 14,
  .load .i32 .w32 false ⟨28, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 5, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 15, .select,
  .local_tee 7, .local_get 10, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 5, .local_get 10,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 10, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 16,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 5, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 17, .select, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_105_s5), .local_get 14, .load .i64 .w64 false ⟨0, 3⟩, .local_set 12,
  .block (.empty) (wf_105_s7), .local_get 14, .local_get 12, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 14, .local_get 18, .store .i64 .w64 ⟨8, 3⟩, .br 3]

@[expose] def wf_105_s9 : List WInstr := [.block (.empty) (wf_105_s8), .local_get 13,
  .i32_const 1#32, .binop .i32 .add, .local_tee 13, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_105_s10 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 8, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 10,
  .i32_const 28#32, .binop .i32 .add, .local_set 11, .local_get 10,
  .load .i64 .w64 false ⟨16, 3⟩, .local_set 12, .i32_const 0#32, .local_set 13,
  .loop (.empty) (wf_105_s9)]

@[expose] def wf_105_s11 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨24, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_105_s12 : List WInstr := [.local_get 4, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 5, .local_get 7, .load .i64 .w64 false ⟨28, 2⟩, .store .i64 .w64 ⟨28, 2⟩,
  .local_get 5, .i32_const 44#32, .binop .i32 .add, .local_get 7, .i32_const 44#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .i32_const 36#32, .binop .i32 .add, .local_get 7, .i32_const 36#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_105_s13 : List WInstr := [.local_get 9, .local_get 8, .relop .i32 .eq,
  .br_if 0, .local_get 4, .local_get 9, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 5, .local_get 4, .local_get 8, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 7, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 8#32,
  .binop .i32 .add, .local_get 7, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 24#32,
  .binop .i32 .add, .local_set 6, .block (.empty) (wf_105_s11), .local_get 5, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .store .i32 .w32 ⟨24, 2⟩,
  .block (.empty) (wf_105_s12), .local_get 5, .local_get 7, .load .i64 .w64 false ⟨28, 2⟩,
  .store .i64 .w64 ⟨28, 2⟩, .local_get 5, .local_get 7, .load .i32 .w32 false ⟨36, 2⟩,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 6, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_105_s14 : List WInstr := [.block (.empty) (wf_105_s10),
  .block (.empty) (wf_105_s13), .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 3]

@[expose] def wf_105_s15 : List WInstr := [.block (.empty) (wf_105_s14), .local_get 8,
  .i32_const 1#32, .binop .i32 .add, .local_tee 8, .local_get 3, .local_get 4, .binop .i32 .sub,
  .i32_const 6#32, .binop .i32 .shr_s, .relop .i32 .lt_u, .br_if 0, .br 4]

@[expose] def wf_105_s16 : List WInstr := [.block (.empty) (wf_105_s2),
  .block (.empty) (wf_105_s3), .i32_const 0#32, .local_set 9, .i32_const 0#32, .local_set 8,
  .loop (.empty) (wf_105_s15)]

@[expose] def wf_105_s17 : List WInstr := [.block (.empty) (wf_105_s16), .local_get 5,
  .eqz .i32, .br_if 1, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_set 7]

@[expose] def wf_105_s18 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 8,
  .i32_const 255#32, .local_get 7, .memory_fill]

@[expose] def wf_105_s19 : List WInstr := [.block (.empty) (wf_105_s17),
  .block (.empty) (wf_105_s18), .local_get 2, .local_get 8, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_105_s20 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .return_]

@[expose] def wf_105_s21 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .local_set 5, .local_get 6, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_105_s22 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 14,
  .i32_const 28#32, .binop .i32 .add, .local_get 6, .local_get 17, .select, .local_set 5,
  .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_set 6, .local_get 19, .local_get 11,
  .local_get 20, .select, .local_set 7, .loop (.empty) (wf_105_s21)]

@[expose] def wf_105_s23 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 13, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 12, .binop .i64 .add, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩,
  .binop .i64 .and, .local_set 12, .i64_const 0#64, .local_set 18, .br 1]

@[expose] def wf_105_s24 : List WInstr := [.block (.empty) (wf_105_s23), .local_get 13,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 14, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add,
  .local_get 13, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 18, .local_get 12, .binop .i64 .add,
  .local_tee 12, .local_get 18, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add,
  .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and, .local_set 18, .local_get 12,
  .local_get 0, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .and, .local_set 12]

@[expose] def wf_105_s25 : List WInstr := [.local_get 4, .local_get 5, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 12, .relop .i64 .ne, .br_if 0, .local_get 14, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 5, .local_get 14, .load .i32 .w32 false ⟨32, 2⟩, .local_get 14,
  .load .i32 .w32 false ⟨28, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 5, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 17, .select,
  .local_tee 7, .local_get 13, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 5, .local_get 13,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 13, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 11,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 5, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 20, .select, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_105_s22), .local_get 14, .load .i64 .w64 false ⟨0, 3⟩, .local_set 12,
  .block (.empty) (wf_105_s24), .local_get 14, .local_get 12, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 14, .local_get 18, .store .i64 .w64 ⟨8, 3⟩, .br 3]

@[expose] def wf_105_s26 : List WInstr := [.block (.empty) (wf_105_s25), .local_get 8,
  .local_get 10, .i32_const 1#32, .binop .i32 .add, .local_get 15, .binop .i32 .and,
  .local_tee 10, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_105_s27 : List WInstr := [.local_get 8, .local_get 15, .local_get 4,
  .local_get 16, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 13,
  .load .i64 .w64 false ⟨16, 3⟩, .local_tee 12, .wrap_i64, .binop .i32 .and, .local_tee 10,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 13,
  .i32_const 28#32, .binop .i32 .add, .local_set 19, .loop (.empty) (wf_105_s26)]

@[expose] def wf_105_s28 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨24, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_105_s29 : List WInstr := [.local_get 6, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 5, .local_get 13, .load .i64 .w64 false ⟨28, 2⟩,
  .store .i64 .w64 ⟨28, 2⟩, .local_get 5, .i32_const 44#32, .binop .i32 .add, .local_get 13,
  .i32_const 44#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 5, .i32_const 36#32, .binop .i32 .add, .local_get 13, .i32_const 36#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_105_s30 : List WInstr := [.local_get 9, .local_get 16, .relop .i32 .eq,
  .br_if 0, .local_get 4, .local_get 9, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 5, .local_get 13, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_get 13, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_get 13, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 13, .i32_const 24#32,
  .binop .i32 .add, .local_set 7, .block (.empty) (wf_105_s28), .local_get 5, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .store .i32 .w32 ⟨24, 2⟩,
  .block (.empty) (wf_105_s29), .local_get 5, .local_get 13, .load .i64 .w64 false ⟨28, 2⟩,
  .store .i64 .w64 ⟨28, 2⟩, .local_get 5, .local_get 13, .load .i32 .w32 false ⟨36, 2⟩,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 7, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 7, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 7, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_105_s31 : List WInstr := [.block (.empty) (wf_105_s27),
  .block (.empty) (wf_105_s30), .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .local_get 10, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 3]

@[expose] def wf_105_s32 : List WInstr := [.block (.empty) (wf_105_s31), .local_get 16,
  .i32_const 1#32, .binop .i32 .add, .local_tee 16, .local_get 3, .local_get 4,
  .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_105_s33 : List WInstr := [.block (.empty) (wf_105_s19),
  .block (.empty) (wf_105_s20), .local_get 5, .i32_const 4294967295#32, .binop .i32 .add,
  .local_set 15, .i32_const 0#32, .local_set 9, .i32_const 0#32, .local_set 16,
  .loop (.empty) (wf_105_s32)]

@[expose] def wf_105_s34 : List WInstr := [.block (.empty) (wf_105_s33), .local_get 9]

@[expose] def wf_105 : WFunc where
  name := "wasm_fn_104"
  typeIdx := 7
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32,
    .i32, .i64, .i32, .i32]
  body := wf_105_s34

@[expose] def wf_106_s0 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 23, .local_get 16, .binop .i64 .mul,
  .local_get 0, .load .i64 .w64 false ⟨16, 3⟩, .binop .i64 .and, .local_set 24, .i64_const 0#64,
  .local_set 25, .br 1]

@[expose] def wf_106_s1 : List WInstr := [.local_get 23, .i64_const 1#64, .binop .i64 .xor,
  .local_get 7, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 25, .binop .i64 .or, .i64_const 0#64,
  .relop .i64 .ne, .br_if 0, .local_get 24, .local_get 16, .binop .i64 .and, .local_set 24,
  .local_get 26, .local_get 21, .binop .i64 .and, .local_set 25, .br 1]

@[expose] def wf_106_s2 : List WInstr := [.local_get 23, .local_get 24, .binop .i64 .xor,
  .local_get 25, .local_get 26, .binop .i64 .xor, .binop .i64 .or, .i64_const 0#64,
  .relop .i64 .ne, .br_if 0, .local_get 23, .local_get 17, .binop .i64 .and, .local_set 24,
  .local_get 25, .local_get 22, .binop .i64 .and, .local_set 25, .br 1]

@[expose] def wf_106_s3 : List WInstr := [.block (.empty) (wf_106_s0), .local_get 0,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 26, .local_get 0, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 24, .block (.empty) (wf_106_s1), .block (.empty) (wf_106_s2), .local_get 26,
  .local_get 25, .local_get 16, .binop .i64 .mul, .local_get 23, .local_get 21,
  .binop .i64 .mul, .binop .i64 .add, .local_get 23, .i64_const 32#64, .binop .i64 .shr_u,
  .local_tee 25, .local_get 19, .binop .i64 .mul, .binop .i64 .add, .local_get 25,
  .local_get 20, .binop .i64 .mul, .local_tee 25, .i64_const 32#64, .binop .i64 .shr_u,
  .binop .i64 .add, .local_get 23, .i64_const 4294967295#64, .binop .i64 .and, .local_tee 23,
  .local_get 19, .binop .i64 .mul, .local_tee 27, .i64_const 32#64, .binop .i64 .shr_u,
  .binop .i64 .add, .local_get 23, .local_get 20, .binop .i64 .mul, .local_tee 23,
  .i64_const 32#64, .binop .i64 .shr_u, .local_get 25, .i64_const 4294967295#64,
  .binop .i64 .and, .binop .i64 .add, .local_get 27, .i64_const 4294967295#64, .binop .i64 .and,
  .binop .i64 .add, .local_tee 27, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add,
  .binop .i64 .and, .local_set 25, .local_get 24, .local_get 27, .i64_const 32#64,
  .binop .i64 .shl, .local_get 23, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or,
  .binop .i64 .and, .local_set 24]

@[expose] def wf_106_s4 : List WInstr := [.local_get 23, .i64_const 6#64, .binop .i64 .shl,
  .local_get 23, .i64_const 2#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 1,
  .load .i64 .w32 false ⟨0, 2⟩, .local_tee 26, .i64_const 16#64, .binop .i64 .shr_u,
  .local_get 26, .binop .i64 .xor, .i64_const 9650029189728553579#64, .binop .i64 .mul,
  .binop .i64 .add, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_get 23,
  .binop .i64 .xor, .local_set 23, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 6, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 6,
  .br_if 0]

@[expose] def wf_106_s5 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .local_set 6, .local_get 12, .local_get 29, .local_get 30,
  .select, .local_set 1, .loop (.empty) (wf_106_s4)]

@[expose] def wf_106_s6 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 11, .local_get 12, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 11, .i32_const 16#32, .binop .i32 .add, .local_get 12, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 11,
  .i32_const 8#32, .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_106_s7 : List WInstr := [.block (.empty) (wf_106_s6), .local_get 5,
  .local_get 28, .store .i32 .w32 ⟨32, 2⟩, .local_get 5, .local_get 29,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_106_s8 : List WInstr := [.local_get 24, .local_get 25, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 5, .i32_const 64#32, .binop .i32 .add, .local_get 18,
  .local_get 2, .local_get 7, .i32_const 16#32, .binop .i32 .add, .call 71, .local_get 5,
  .load .i32 .w8 false ⟨104, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 5,
  .load .i32 .w32 false ⟨64, 2⟩, .local_tee 8, .local_get 5, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 28, .local_get 5, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 29, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_get 8, .i32_const 7#32, .relop .i32 .lt_u,
  .local_tee 30, .select, .local_tee 1, .extend_i32_u, .i64_const 13787848793156543929#64,
  .binop .i64 .mul, .i64_const 11400714819323198485#64, .binop .i64 .xor, .local_set 23,
  .block (.empty) (wf_106_s5), .local_get 13, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 14, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 24,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 25, .store .i64 .w64 ⟨8, 3⟩, .local_get 5,
  .local_get 23, .i64_const 30#64, .binop .i64 .shr_u, .local_get 23, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 23, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 23, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 23, .i64_const 31#64, .binop .i64 .shr_u, .local_get 23,
  .binop .i64 .xor, .store .i64 .w64 ⟨16, 3⟩, .local_get 5, .local_get 8,
  .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_106_s9 : List WInstr := [.block (.empty) (wf_106_s7), .local_get 4,
  .local_get 5, .call 107, .local_get 5, .load .i32 .w32 false ⟨24, 2⟩, .i32_const 7#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 5, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 1,
  .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_106_s10 : List WInstr :=
  wf_106_s8 ++ wf_106_s9

@[expose] def wf_106_s11 : List WInstr := [.local_get 7, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 23, .block (.empty) (wf_106_s3), .block (.empty) (wf_106_s10), .local_get 7,
  .i32_const 64#32, .binop .i32 .add, .local_tee 7, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_106_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 1,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 1, .i32_const 2147483647#32,
  .binop .i32 .and, .local_get 9, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 15, .relop .i32 .eq, .br_if 0, .i64_const 0#64,
  .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 16, .binop .i64 .sub,
  .local_set 17, .local_get 8, .i32_const 12#32, .binop .i32 .add, .local_set 18, .local_get 16,
  .i64_const 32#64, .binop .i64 .shr_u, .local_set 19, .local_get 16, .i64_const 4294967295#64,
  .binop .i64 .and, .local_set 20, .i64_const 0#64, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩,
  .local_tee 21, .local_get 16, .i64_const 0#64, .relop .i64 .ne, .extend_i32_u,
  .binop .i64 .add, .binop .i64 .sub, .local_set 22, .loop (.empty) (wf_106_s11)]

@[expose] def wf_106_s13 : List WInstr := [.block (.empty) (wf_106_s12), .local_get 9,
  .i32_const 8#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_106_s14 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 6, .i32_const 3#32, .binop .i32 .shl, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 7, .binop .i32 .sub, .local_get 6,
  .i32_const 3#32, .relop .i32 .lt_u, .local_tee 6, .select, .local_tee 8, .eqz .i32, .br_if 0,
  .local_get 1, .i32_const 12#32, .binop .i32 .add, .local_get 7, .local_get 6, .select,
  .local_tee 9, .local_get 8, .binop .i32 .add, .local_set 10, .local_get 5, .i32_const 28#32,
  .binop .i32 .add, .local_set 11, .local_get 5, .i32_const 64#32, .binop .i32 .add,
  .i32_const 4#32, .binop .i32 .or, .local_set 12, .local_get 5, .i32_const 40#32,
  .binop .i32 .add, .local_tee 13, .i32_const 8#32, .binop .i32 .add, .local_set 14,
  .loop (.empty) (wf_106_s13)]

@[expose] def wf_106_s15 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 31, .local_get 31, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 112#32, .binop .i32 .sub, .local_tee 5,
  .local_set 31, .i32_const 1020#32, .local_get 31, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_106_s14), .local_get 5, .i32_const 112#32, .binop .i32 .add,
  .local_set 31, .i32_const 1020#32, .local_get 31, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_106 : WFunc where
  name := "wasm_fn_105"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64,
    .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i32, .i32, .i32]
  body := wf_106_s15

@[expose] def funcsS14 : List WFunc := [wf_99, wf_100, wf_101, wf_102, wf_103, wf_104, wf_105,
  wf_106]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS14
