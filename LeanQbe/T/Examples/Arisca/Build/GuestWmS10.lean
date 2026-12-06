/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S10 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS10

open LeanQbe.T.Wasm

@[expose] def wf_69_s0 : List WInstr := [.local_get 7, .local_get 4, .local_get 1,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 1, .binop .i32 .add,
  .local_tee 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .local_get 2, .relop .i32 .ge_s, .br_if 0,
  .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_set 1, .br 1]

@[expose] def wf_69_s1 : List WInstr := [.block (.empty) (wf_69_s0), .local_get 8, .local_get 2,
  .relop .i32 .le_s, .br_if 3, .local_get 5, .local_set 4]

@[expose] def wf_69_s2 : List WInstr := [.block (.empty) (wf_69_s1), .local_get 1, .local_get 4,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_69_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 4, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 4, .select,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_get 5, .local_get 4, .select, .local_set 7, .i32_const 0#32, .local_set 1,
  .local_get 6, .local_set 4, .loop (.empty) (wf_69_s2)]

@[expose] def wf_69_s4 : List WInstr := [.block (.empty) (wf_69_s3), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨28, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_69_s5 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_get 7, .local_get 4, .memory_copy]

@[expose] def wf_69_s6 : List WInstr := [.local_get 5, .local_get 1, .relop .i32 .ge_u,
  .br_if 0, .local_get 1, .local_get 5, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .binop .i32 .add, .local_get 7,
  .local_get 5, .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .local_get 4, .memory_copy]

@[expose] def wf_69_s7 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 3, .i32_const 24#32, .binop .i32 .add, .local_get 2, .memory_copy]

@[expose] def wf_69_s8 : List WInstr := [.local_get 6, .i32_const 7#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 40#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨24, 3⟩,
  .block (.empty) (wf_69_s5), .block (.empty) (wf_69_s6), .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_tee 4, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .local_tee 5, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_69_s7),
  .local_get 0, .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨28, 0⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add, .local_get 5,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32,
  .binop .i32 .add, .local_get 4, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_69_s9 : List WInstr := [.local_get 5, .br_if 0, .local_get 4, .local_set 5,
  .br 1]

@[expose] def wf_69_s10 : List WInstr := [.local_get 5, .local_get 1, .relop .i32 .le_u,
  .br_if 0, .local_get 4, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_get 1,
  .binop .i32 .add, .local_get 1, .i32_const 1#32, .binop .i32 .shl, .local_get 1,
  .i32_const 16383#32, .relop .i32 .gt_u, .select, .local_tee 1, .local_get 5, .local_get 1,
  .local_get 5, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 1,
  .call 303, .local_tee 4, .local_get 1, .binop .i32 .add, .local_set 2]

@[expose] def wf_69_s11 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 7, .local_get 8, .memory_copy]

@[expose] def wf_69_s12 : List WInstr := [.block (.empty) (wf_69_s9),
  .block (.empty) (wf_69_s10), .block (.empty) (wf_69_s11), .local_get 4, .local_get 8,
  .binop .i32 .add, .local_set 5]

@[expose] def wf_69_s13 : List WInstr := [.local_get 2, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_69_s14 : List WInstr := [.local_get 7, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_69_s15 : List WInstr := [.block (.empty) (wf_69_s13),
  .block (.empty) (wf_69_s14), .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_69_s16 : List WInstr := [.local_get 1, .i32_const 2#32, .binop .i32 .shr_s,
  .local_get 6, .local_get 8, .binop .i32 .sub, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 5, .i32_const 2#32, .binop .i32 .shr_s, .binop .i32 .add, .local_tee 8,
  .local_get 2, .local_get 4, .binop .i32 .sub, .local_tee 7, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 6, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_69_s15),
  .local_get 4, .local_get 2, .local_get 8, .local_get 2, .local_get 8, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .call 303, .local_tee 4,
  .local_get 2, .binop .i32 .add, .local_set 2]

@[expose] def wf_69_s17 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 1,
  .local_get 9, .local_get 5, .memory_copy]

@[expose] def wf_69_s18 : List WInstr := [.local_get 7, .local_get 6, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 6, .binop .i32 .add, .local_get 9, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_69_s16), .local_get 4, .local_get 1, .binop .i32 .add, .local_set 1,
  .block (.empty) (wf_69_s17), .local_get 1, .local_get 5, .binop .i32 .add, .local_tee 5,
  .local_get 4, .binop .i32 .sub, .local_set 1]

@[expose] def wf_69_s19 : List WInstr := [.local_get 1, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨16, 2⟩, .local_get 8,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_69_s20 : List WInstr := [.block (.empty) (wf_69_s4), .local_get 6,
  .i32_const 4294967295#32, .binop .i32 .add, .local_set 1, .block (.empty) (wf_69_s8),
  .i32_const 0#32, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .call 303,
  .local_tee 4, .local_get 2, .binop .i32 .add, .local_set 2, .local_get 7, .local_get 5,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 8, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .add, .local_set 9, .block (.empty) (wf_69_s12), .local_get 5, .local_get 4,
  .binop .i32 .sub, .local_set 1, .block (.empty) (wf_69_s18), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 2⟩, .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add,
  .local_tee 8, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_69_s19),
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨28, 0⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 4, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_69_s21 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 3, .local_set 10, .i32_const 1020#32,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_69_s20), .local_get 3,
  .i32_const 48#32, .binop .i32 .add, .local_set 10, .i32_const 1020#32, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_69 : WFunc where
  name := "wasm_fn_68"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_69_s21

@[expose] def wf_70_s0 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 5, .binop .i32 .add, .i32_const 0#32, .local_get 4, .select,
  .return_]

@[expose] def wf_70_s1 : List WInstr := [.local_get 9, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_70_s2 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_70_s3 : List WInstr := [.block (.empty) (wf_70_s1), .block (.empty) (wf_70_s2),
  .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_70_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 4, .binop .i32 .sub, .local_tee 7, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 1, .local_get 3, .local_get 2, .binop .i32 .sub, .local_tee 8, .i32_const 2#32,
  .binop .i32 .shr_s, .binop .i32 .add, .local_tee 3, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 9, .local_get 4, .binop .i32 .sub, .local_tee 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_70_s3), .local_get 0, .local_get 4, .local_get 9, .local_get 3,
  .local_get 9, .local_get 3, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 3, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4,
  .local_get 3, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4,
  .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_70_s5 : List WInstr := [.local_get 3, .local_get 8, .binop .i32 .add,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 3, .local_get 1,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1, .local_get 6, .relop .i32 .gt_u,
  .br_if 0]

@[expose] def wf_70_s6 : List WInstr := [.local_get 6, .local_get 1, .relop .i32 .ge_u,
  .br_if 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_get 4, .binop .i32 .add,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 3, .loop (.empty) (wf_70_s5)]

@[expose] def wf_70_s7 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 5, .binop .i32 .add, .local_get 2, .local_get 8, .memory_copy]

@[expose] def wf_70_s8 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub, .local_set 5,
  .block (.empty) (wf_70_s0), .local_get 5, .i32_const 2#32, .binop .i32 .shr_s, .local_set 6,
  .block (.empty) (wf_70_s4), .block (.empty) (wf_70_s6), .block (.empty) (wf_70_s7),
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .local_get 7,
  .binop .i32 .add, .local_get 8, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 3,
  .local_get 5, .binop .i32 .add]

@[expose] def wf_70 : WFunc where
  name := "wasm_fn_69"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_70_s8

@[expose] def wf_71_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 2, .relop .i32 .ne, .br_if 2, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .local_set 1, .local_get 3, .local_get 5, .i32_const 1#32, .binop .i32 .add,
  .local_tee 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_71_s1 : List WInstr := [.local_get 5, .local_get 3, .relop .i32 .ge_u,
  .br_if 0, .local_get 12, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_71_s0), .local_get 3, .local_set 5]

@[expose] def wf_71_s2 : List WInstr := [.block (.empty) (wf_71_s1), .local_get 7,
  .local_get 13, .relop .i32 .ge_u, .br_if 3, .local_get 8, .local_get 7, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 1, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_71_s3 : List WInstr := [.local_get 6, .local_get 16, .relop .i32 .le_s,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .add, .local_set 7, .local_get 15,
  .local_set 1, .br 2]

@[expose] def wf_71_s4 : List WInstr := [.local_get 7, .local_get 13, .relop .i32 .ge_u,
  .br_if 0, .local_get 6, .local_get 8, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 15, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 16,
  .relop .i32 .lt_s, .br_if 0, .block (.empty) (wf_71_s3), .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 7]

@[expose] def wf_71_s5 : List WInstr := [.block (.empty) (wf_71_s2), .block (.empty) (wf_71_s4),
  .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_set 5]

@[expose] def wf_71_s6 : List WInstr := [.local_get 10, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 1, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0,
  .local_get 1, .local_get 11, .binop .i32 .sub, .i32_const 1#32, .relop .i32 .eq, .br_if 1]

@[expose] def wf_71_s7 : List WInstr := [.block (.empty) (wf_71_s6), .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .local_get 9, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .i32_const 1#32, .local_set 10,
  .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9, .i64_const 1#64, .local_get 1,
  .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32, .binop .i32 .shr_u,
  .extend_i32_u, .binop .i64 .shl, .local_get 14, .binop .i64 .or, .local_set 14, .local_get 1,
  .local_set 11, .br 1]

@[expose] def wf_71_s8 : List WInstr := [.block (.empty) (wf_71_s5), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .block (.empty) (wf_71_s7)]

@[expose] def wf_71_s9 : List WInstr := [.loop (.empty) (wf_71_s8), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨40, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 2]

@[expose] def wf_71_s10 : List WInstr := [.local_get 9, .br_if 0, .i32_const 0#32, .local_set 1,
  .i32_const 0#32, .local_set 3, .i32_const 0#32, .local_set 5, .br 1]

@[expose] def wf_71_s11 : List WInstr := [.local_get 9, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_get 1, .memory_copy]

@[expose] def wf_71_s12 : List WInstr := [.block (.empty) (wf_71_s10),
  .block (.empty) (wf_71_s11), .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_set 1,
  .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_set 3, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5]

@[expose] def wf_71_s13 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .block (.empty) (wf_71_s12), .local_get 0, .local_get 1, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 3, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 4, .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨16, 2⟩, .local_get 0,
  .i32_const 24#32, .binop .i32 .add, .local_get 4, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_71_s14 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_get 1, .memory_copy]

@[expose] def wf_71_s15 : List WInstr := [.block (.empty) (wf_71_s13), .local_get 9,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 289, .local_set 3,
  .block (.empty) (wf_71_s14), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 0, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3,
  .local_get 1, .binop .i32 .add, .local_tee 1, .store .i32 .w32 ⟨12, 2⟩, .local_get 0,
  .local_get 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_71_s16 : List WInstr := [.local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 5, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 7, .select, .local_tee 13, .local_get 10, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 9, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 11, .select, .local_tee 3, .binop .i32 .add, .local_tee 1,
  .i32_const 8#32, .relop .i32 .gt_u, .br_if 0, .i64_const 0#64, .local_set 14, .local_get 4,
  .i32_const 56#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 48#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩,
  .i32_const 0#32, .local_set 9, .i32_const 0#32, .local_set 5, .i32_const 0#32, .local_set 7,
  .i32_const 0#32, .local_set 10, .i32_const 0#32, .local_set 11, .block (.empty) (wf_71_s9),
  .local_get 4, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨8, 3⟩, .block (.empty) (wf_71_s15),
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨40, 0⟩, .local_get 0, .local_get 14,
  .store .i64 .w64 ⟨32, 3⟩, .br 1]

@[expose] def wf_71_s17 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 2, .relop .i32 .ne, .br_if 2, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .local_set 1, .local_get 3, .local_get 5, .i32_const 1#32, .binop .i32 .add,
  .local_tee 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_71_s18 : List WInstr := [.local_get 5, .local_get 3, .relop .i32 .ge_u,
  .br_if 0, .local_get 12, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_71_s17), .local_get 3, .local_set 5]

@[expose] def wf_71_s19 : List WInstr := [.block (.empty) (wf_71_s18), .local_get 9,
  .local_get 13, .relop .i32 .ge_u, .br_if 3, .local_get 8, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 1, .local_get 9, .i32_const 1#32,
  .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_71_s20 : List WInstr := [.local_get 6, .local_get 18, .relop .i32 .le_s,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9, .local_get 17,
  .local_set 1, .br 2]

@[expose] def wf_71_s21 : List WInstr := [.local_get 9, .local_get 13, .relop .i32 .ge_u,
  .br_if 0, .local_get 6, .local_get 8, .local_get 9, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 17, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18,
  .relop .i32 .lt_s, .br_if 0, .block (.empty) (wf_71_s20), .local_get 9, .i32_const 1#32,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_71_s22 : List WInstr := [.block (.empty) (wf_71_s19),
  .block (.empty) (wf_71_s21), .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_set 5]

@[expose] def wf_71_s23 : List WInstr := [.local_get 10, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 1, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0,
  .local_get 1, .local_get 16, .binop .i32 .sub, .i32_const 1#32, .relop .i32 .eq, .br_if 1]

@[expose] def wf_71_s24 : List WInstr := [.local_get 7, .local_get 15, .binop .i32 .sub,
  .local_tee 6, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 7,
  .local_set 11, .br 1]

@[expose] def wf_71_s25 : List WInstr := [.local_get 7, .local_get 15, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_71_s26 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_71_s27 : List WInstr := [.block (.empty) (wf_71_s25),
  .block (.empty) (wf_71_s26), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_71_s28 : List WInstr := [.local_get 7, .local_get 11, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_71_s24), .local_get 6, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 11, .i32_const 1#32, .binop .i32 .add, .local_set 10, .block (.empty) (wf_71_s27),
  .local_get 15, .local_get 7, .local_get 10, .local_get 7, .local_get 10, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 15,
  .local_get 7, .binop .i32 .add, .local_set 11, .local_get 15, .local_get 6, .binop .i32 .add,
  .local_set 7]

@[expose] def wf_71_s29 : List WInstr := [.block (.empty) (wf_71_s23),
  .block (.empty) (wf_71_s28), .local_get 7, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .i64_const 1#64, .local_get 1,
  .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32, .binop .i32 .shr_u,
  .extend_i32_u, .binop .i64 .shl, .local_get 14, .binop .i64 .or, .local_set 14,
  .i32_const 1#32, .local_set 10, .local_get 1, .local_set 16, .br 1]

@[expose] def wf_71_s30 : List WInstr := [.block (.empty) (wf_71_s22), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .block (.empty) (wf_71_s29)]

@[expose] def wf_71_s31 : List WInstr := [.loop (.empty) (wf_71_s30), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨40, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_71_s32 : List WInstr := [.local_get 7, .local_get 15, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 1, .i32_const 0#32, .local_set 5, .i32_const 0#32,
  .local_set 2, .br 1]

@[expose] def wf_71_s33 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .local_get 15, .local_get 1, .memory_copy]

@[expose] def wf_71_s34 : List WInstr := [.block (.empty) (wf_71_s32),
  .block (.empty) (wf_71_s33), .local_get 4, .load .i32 .w32 false ⟨40, 2⟩, .local_set 1,
  .local_get 4, .load .i32 .w32 false ⟨36, 2⟩, .local_set 5, .local_get 4,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 2]

@[expose] def wf_71_s35 : List WInstr := [.local_get 7, .local_get 15, .binop .i32 .sub,
  .local_tee 1, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 3, .i32_const 6#32,
  .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_71_s34), .local_get 0, .local_get 1,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 2, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .load .i64 .w64 false ⟨44, 2⟩, .store .i64 .w64 ⟨16, 2⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 4, .i32_const 52#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_71_s36 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 15, .local_get 1, .memory_copy]

@[expose] def wf_71_s37 : List WInstr := [.block (.empty) (wf_71_s35), .local_get 1, .call 289,
  .local_set 5, .block (.empty) (wf_71_s36), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 5, .local_get 1, .binop .i32 .add, .local_tee 1, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_71_s38 : List WInstr := [.block (.empty) (wf_71_s31), .local_get 4,
  .i32_const 48#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 40#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩, .block (.empty) (wf_71_s37), .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨40, 0⟩, .local_get 0, .local_get 14,
  .store .i64 .w64 ⟨32, 3⟩]

@[expose] def wf_71_s39 : List WInstr := [.block (.empty) (wf_71_s16), .i32_const 0#32,
  .local_set 5, .i32_const 0#32, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 1,
  .call 303, .local_tee 7, .local_get 1, .binop .i32 .add, .local_set 11, .i64_const 0#64,
  .local_set 14, .local_get 7, .local_set 15, .i32_const 0#32, .local_set 9, .i32_const 0#32,
  .local_set 10, .i32_const 0#32, .local_set 16, .block (.empty) (wf_71_s38), .local_get 15,
  .eqz .i32, .br_if 0, .local_get 15, .call 292]

@[expose] def wf_71_s40 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 4, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 7,
  .select, .local_set 8, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 11, .select, .local_set 12,
  .block (.empty) (wf_71_s39), .local_get 4, .i32_const 64#32, .binop .i32 .add, .local_set 19,
  .i32_const 1020#32, .local_get 19, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_71 : WFunc where
  name := "wasm_fn_70"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_71_s40

@[expose] def wf_72_s0 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 9, .binop .i64 .and, .local_set 10, .i64_const 0#64, .local_set 11, .br 1]

@[expose] def wf_72_s1 : List WInstr := [.block (.empty) (wf_72_s0), .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 8, .binop .i64 .and, .local_set 11, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 9, .binop .i64 .and, .local_set 10]

@[expose] def wf_72_s2 : List WInstr := [.local_get 14, .i32_const 4#32, .binop .i32 .add,
  .local_tee 17, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 15, .i32_const 4294967295#32,
  .relop .i32 .gt_s, .br_if 1, .local_get 15, .local_get 14, .load .i32 .w32 false ⟨0, 2⟩,
  .binop .i32 .sub, .i32_const 1#32, .relop .i32 .eq, .br_if 2, .local_get 17, .local_set 14,
  .local_get 16, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 16, .br_if 0]

@[expose] def wf_72_s3 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 13, .local_get 7, .load .i32 .w32 false ⟨24, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 14, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 13, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 15, .select,
  .local_tee 16, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 12, .local_get 14,
  .local_get 15, .select, .local_set 14, .local_get 16, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 16, .loop (.empty) (wf_72_s2)]

@[expose] def wf_72_s4 : List WInstr := [.local_get 14, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 14, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 16, .eqz .i32, .br_if 0, .local_get 16, .call 292, .local_get 15,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 13]

@[expose] def wf_72_s5 : List WInstr := [.local_get 13, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 14, .i32_const 20#32, .binop .i32 .add, .local_tee 15, .local_get 12,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 15, .i32_const 16#32,
  .binop .i32 .add, .local_get 12, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 15, .i32_const 8#32,
  .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_72_s6 : List WInstr := [.block (.empty) (wf_72_s5), .local_get 14,
  .local_get 7, .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 14,
  .local_get 7, .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 15,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 15, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 15, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_72_s7 : List WInstr := [.local_get 3, .local_get 6, .relop .i32 .eq, .br_if 0,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_set 15, .local_get 5, .local_get 3,
  .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .local_get 8,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 14, .local_get 9, .store .i64 .w64 ⟨0, 3⟩,
  .block (.empty) (wf_72_s4), .local_get 14, .local_get 13, .store .i32 .w32 ⟨16, 2⟩,
  .block (.empty) (wf_72_s6), .local_get 14, .local_get 7, .load .i64 .w64 false ⟨48, 3⟩,
  .store .i64 .w64 ⟨48, 3⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 4]

@[expose] def wf_72_s8 : List WInstr := [.local_get 10, .local_get 11, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 7, .i32_const 20#32, .binop .i32 .add, .local_set 12,
  .block (.empty) (wf_72_s3), .block (.empty) (wf_72_s7), .local_get 3, .i32_const 1#32,
  .binop .i32 .add, .local_set 3]

@[expose] def wf_72_s9 : List WInstr := [.local_get 5, .local_get 6, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .load .i64 .w64 false ⟨8, 3⟩, .local_set 8,
  .local_get 7, .load .i64 .w64 false ⟨0, 3⟩, .local_set 9, .block (.empty) (wf_72_s1),
  .block (.empty) (wf_72_s8), .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_tee 6,
  .local_get 4, .local_get 5, .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_72_s10 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 3, .i32_const 0#32, .local_set 6,
  .loop (.empty) (wf_72_s9)]

@[expose] def wf_72_s11 : List WInstr := [.i32_const 0#32, .local_set 3,
  .block (.empty) (wf_72_s10), .local_get 1, .local_get 3, .call 73, .local_get 1, .local_get 2,
  .call 74, .local_get 1, .load .i64 .w64 false ⟨4, 2⟩, .local_set 9, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 9, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 32#32, .binop .i32 .add, .local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 40#32,
  .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_72 : WFunc where
  name := "wasm_fn_71"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i64, .i32, .i32, .i32, .i32, .i32,
    .i32]
  body := wf_72_s11

@[expose] def wf_73_s0 : List WInstr := [.local_get 4, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 4,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_73_s1 : List WInstr := [.block (.empty) (wf_73_s0), .local_get 4,
  .i32_const 64#32, .binop .i32 .add, .local_tee 4, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_73_s2 : List WInstr := [.local_get 3, .local_get 1, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .local_get 2, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_73_s1), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_73_s3 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s, .local_tee 4,
  .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_73_s2), .local_get 3, .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_set 4, .br 1]

@[expose] def wf_73_s4 : List WInstr := [.local_get 4, .local_get 3, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_73_s5 : List WInstr := [.local_get 5, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_73_s6 : List WInstr := [.block (.empty) (wf_73_s4), .block (.empty) (wf_73_s5),
  .local_get 5, .i32_const 5#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_73_s7 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .local_get 3, .binop .i32 .sub, .local_tee 5,
  .i32_const 6#32, .binop .i32 .shr_s, .local_tee 6, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_73_s6), .local_get 0, .local_get 2, .local_get 1, .local_get 2,
  .local_get 1, .relop .i32 .gt_u, .select, .call 79, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3]

@[expose] def wf_73_s8 : List WInstr := [.local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 56#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 48#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 40#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 4, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_73_s9 : List WInstr := [.block (.empty) (wf_73_s3), .local_get 1, .local_get 4,
  .relop .i32 .le_u, .br_if 1, .block (.empty) (wf_73_s7), .local_get 2, .local_get 3,
  .local_get 1, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 4,
  .relop .i32 .eq, .br_if 0, .loop (.empty) (wf_73_s8)]

@[expose] def wf_73_s10 : List WInstr := [.block (.empty) (wf_73_s9), .local_get 0,
  .local_get 4, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_73_s11 : List WInstr := [.block (.empty) (wf_73_s10)]

@[expose] def wf_73 : WFunc where
  name := "wasm_fn_72"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_73_s11

@[expose] def wf_74_s0 : List WInstr := [.local_get 3, .local_get 4, .local_get 5, .call 75,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_74_s1 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 16, .i32_const 6#32, .relop .i32 .gt_u, .local_tee 17, .br_if 0, .local_get 2,
  .local_get 8, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .br 1]

@[expose] def wf_74_s2 : List WInstr := [.block (.empty) (wf_74_s1), .local_get 10,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_74_s3 : List WInstr := [.local_get 21, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 7, .local_get 22, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_get 22, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .i32_const 8#32, .binop .i32 .add, .local_get 22, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_74_s4 : List WInstr := [.block (.empty) (wf_74_s3), .local_get 3,
  .local_get 22, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 3,
  .local_get 4, .i32_const 4294967256#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 4, .i32_const 4294967264#32, .binop .i32 .add,
  .local_tee 21, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 21, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_74_s5 : List WInstr := [.local_get 17, .br_if 0, .local_get 4,
  .i32_const 4294967264#32, .binop .i32 .add, .local_tee 4, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_74_s6 : List WInstr := [.local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 6,
  .binop .i32 .add, .local_tee 4, .i32_const 4294967232#32, .binop .i32 .add, .local_set 12,
  .local_get 3, .load .i32 .w32 false ⟨28, 2⟩, .local_set 13, .local_get 3,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 14, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 15, .block (.empty) (wf_74_s2), .local_get 3, .load .i64 .w64 false ⟨8, 3⟩,
  .local_set 18, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_set 19, .local_get 3,
  .local_get 12, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .local_get 12, .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .local_get 4, .i32_const 4294967248#32, .binop .i32 .add, .local_tee 20,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 21, .store .i32 .w32 ⟨16, 2⟩, .local_get 4,
  .i32_const 4294967252#32, .binop .i32 .add, .local_set 22, .local_get 3,
  .load .i64 .w64 false ⟨48, 3⟩, .local_set 23, .block (.empty) (wf_74_s4), .local_get 3,
  .local_get 4, .i32_const 4294967280#32, .binop .i32 .add, .local_tee 21,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨48, 3⟩, .local_get 12, .local_get 19,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 20, .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 12,
  .local_get 18, .store .i64 .w64 ⟨8, 3⟩, .local_get 22, .local_get 15, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 4294967260#32, .binop .i32 .add, .local_get 13,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 4294967256#32, .binop .i32 .add]

@[expose] def wf_74_s7 : List WInstr := [.local_get 14, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_74_s5), .local_get 21, .local_get 23, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 0#32, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 5, .call 75, .local_get 6, .i32_const 4294967232#32, .binop .i32 .add,
  .local_set 6, .local_get 5, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_74_s8 : List WInstr :=
  wf_74_s6 ++ wf_74_s7

@[expose] def wf_74_s9 : List WInstr := [.local_get 4, .local_get 3, .binop .i32 .sub,
  .i32_const 6#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 4, .loop (.empty) (wf_74_s0), .local_get 5, .i32_const 6#32,
  .binop .i32 .shl, .local_set 6, .local_get 3, .i32_const 20#32, .binop .i32 .add,
  .local_set 7, .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_tee 8, .i32_const 8#32,
  .binop .i32 .add, .local_set 9, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .local_tee 10, .i32_const 24#32, .binop .i32 .add, .local_set 11, .loop (.empty) (wf_74_s8),
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .local_set 5]

@[expose] def wf_74_s10 : List WInstr := [.local_get 4, .local_get 3, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 17, .br 1]

@[expose] def wf_74_s11 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 20, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .local_get 23, .binop .i64 .and, .local_set 18,
  .i64_const 0#64, .local_set 19, .br 1]

@[expose] def wf_74_s12 : List WInstr := [.block (.empty) (wf_74_s11), .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 24, .binop .i64 .and, .local_set 19, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 23, .binop .i64 .and, .local_set 18]

@[expose] def wf_74_s13 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 3, .local_get 12,
  .i32_const 4#32, .binop .i32 .add, .local_set 12, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .local_set 4, .local_get 22, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 22, .br_if 0]

@[expose] def wf_74_s14 : List WInstr := [.local_get 16, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 20#32, .binop .i32 .add, .local_get 12, .local_get 4, .select, .local_set 4,
  .local_get 7, .local_set 22, .local_get 21, .local_set 12, .loop (.empty) (wf_74_s13)]

@[expose] def wf_74_s15 : List WInstr := [.local_get 20, .eqz .i32, .br_if 0, .local_get 6,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 18, .binop .i64 .add, .local_get 27,
  .binop .i64 .and, .local_set 18, .i64_const 0#64, .local_set 19, .br 1]

@[expose] def wf_74_s16 : List WInstr := [.block (.empty) (wf_74_s15), .local_get 6,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 19, .binop .i64 .add, .local_get 6,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 19, .local_get 18, .binop .i64 .add, .local_tee 18,
  .local_get 19, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 25,
  .binop .i64 .and, .local_set 19, .local_get 18, .local_get 26, .binop .i64 .and,
  .local_set 18]

@[expose] def wf_74_s17 : List WInstr := [.local_get 3, .local_get 13, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 6, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 4,
  .local_get 6, .load .i32 .w32 false ⟨24, 2⟩, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 12, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 4,
  .i32_const 7#32, .relop .i32 .lt_u, .local_tee 4, .select, .local_get 16, .relop .i32 .ne,
  .br_if 1, .block (.empty) (wf_74_s14), .block (.empty) (wf_74_s16), .local_get 13,
  .i32_const 1#32, .binop .i32 .add, .local_tee 13, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_74_s18 : List WInstr := [.local_get 15, .i32_const 1#32, .binop .i32 .add,
  .local_tee 13, .local_get 5, .relop .i32 .ge_u, .br_if 0, .local_get 14, .i32_const 20#32,
  .binop .i32 .add, .local_get 14, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 4, .local_get 14,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 12, .i32_const 7#32, .relop .i32 .lt_u,
  .local_tee 22, .select, .local_set 21, .local_get 12, .local_get 14,
  .load .i32 .w32 false ⟨24, 2⟩, .local_get 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 22, .select, .local_tee 16, .i32_const 2#32, .binop .i32 .shl,
  .local_set 7, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .local_set 25, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 26, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 27, .loop (.empty) (wf_74_s17), .local_get 5, .local_set 13]

@[expose] def wf_74_s19 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 4, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 22, .eqz .i32, .br_if 0, .local_get 22, .call 292]

@[expose] def wf_74_s20 : List WInstr := [.local_get 22, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 4, .local_get 14, .load .i64 .w64 false ⟨20, 2⟩,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 4, .i32_const 36#32, .binop .i32 .add, .local_get 14,
  .i32_const 36#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 28#32, .binop .i32 .add, .local_get 14, .i32_const 28#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_74_s21 : List WInstr := [.block (.empty) (wf_74_s20), .local_get 4,
  .local_get 14, .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 4,
  .local_get 14, .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 12,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 12, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_74_s22 : List WInstr := [.local_get 17, .local_get 15, .relop .i32 .eq,
  .br_if 0, .local_get 3, .local_get 17, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 4, .local_get 24, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 23,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 14, .i32_const 16#32, .binop .i32 .add, .local_set 12,
  .block (.empty) (wf_74_s19), .local_get 4, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 22, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_74_s21), .local_get 4,
  .local_get 14, .load .i64 .w64 false ⟨48, 3⟩, .store .i64 .w64 ⟨48, 3⟩, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_74_s23 : List WInstr := [.local_get 18, .local_get 19, .binop .i64 .or,
  .eqz .i64, .br_if 0, .block (.empty) (wf_74_s22), .local_get 3, .local_get 17,
  .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .local_get 19,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 18, .store .i64 .w64 ⟨0, 3⟩, .local_get 17,
  .i32_const 1#32, .binop .i32 .add, .local_set 17]

@[expose] def wf_74_s24 : List WInstr := [.local_get 3, .local_get 15, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .load .i64 .w64 false ⟨8, 3⟩,
  .local_set 24, .local_get 14, .load .i64 .w64 false ⟨0, 3⟩, .local_set 23,
  .block (.empty) (wf_74_s12), .block (.empty) (wf_74_s18), .block (.empty) (wf_74_s23),
  .local_get 13, .local_set 15, .local_get 13, .local_get 5, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_74_s25 : List WInstr := [.block (.empty) (wf_74_s10), .i32_const 0#32,
  .local_set 17, .i32_const 0#32, .local_set 15, .loop (.empty) (wf_74_s24)]

@[expose] def wf_74_s26 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_74_s9), .block (.empty) (wf_74_s25), .local_get 0,
  .local_get 17, .call 73]

@[expose] def wf_74_s27 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 28, .i32_const 1020#32,
  .local_get 28, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_74_s26), .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 28, .i32_const 1020#32, .local_get 28,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_74 : WFunc where
  name := "wasm_fn_73"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i64, .i64, .i32, .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i32]
  body := wf_74_s27

@[expose] def funcsS10 : List WFunc := [wf_69, wf_70, wf_71, wf_72, wf_73, wf_74]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS10
