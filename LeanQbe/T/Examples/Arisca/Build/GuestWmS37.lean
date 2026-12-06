/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S37 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS37

open LeanQbe.T.Wasm

@[expose] def wf_254_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 5, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_254_s1 : List WInstr := [.block (.empty) (wf_254_s0), .local_get 4,
  .local_get 5, .binop .i32 .sub, .local_tee 4, .call 289, .local_set 6, .local_get 4,
  .eqz .i32, .br_if 0, .local_get 6, .local_get 5, .local_get 4, .memory_copy]

@[expose] def wf_254_s2 : List WInstr := [.local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .relop .i32 .lt_u, .br_if 0, .i32_const 2#32,
  .local_set 4, .br 3]

@[expose] def wf_254_s3 : List WInstr := [.local_get 5, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 4, .br_if 0, .block (.empty) (wf_254_s2), .local_get 5, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 10, .br 1]

@[expose] def wf_254_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 10, .relop .i32 .gt_u,
  .br_if 0, .i32_const 2#32, .local_set 4, .br 2]

@[expose] def wf_254_s5 : List WInstr := [.block (.empty) (wf_254_s3),
  .block (.empty) (wf_254_s4), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9]

@[expose] def wf_254_s6 : List WInstr := [.block (.empty) (wf_254_s5), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .local_get 10, .binop .i32 .add, .local_get 5,
  .local_get 4, .select, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 4]

@[expose] def wf_254_s7 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0,
  .block (.empty) (wf_254_s6), .local_get 4, .i32_const 2#32, .local_get 4, .i32_const 2#32,
  .relop .i32 .lt_u, .select, .local_set 4]

@[expose] def wf_254_s8 : List WInstr := [.local_get 9, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_254_s9 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_254_s10 : List WInstr := [.block (.empty) (wf_254_s8),
  .block (.empty) (wf_254_s9), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_254_s11 : List WInstr := [.local_get 3, .local_get 4, .i32_const 4#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9,
  .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 9,
  .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .binop .i32 .sub, .local_tee 10,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 12, .i32_const 1#32, .binop .i32 .add, .local_set 13,
  .block (.empty) (wf_254_s10), .local_get 4, .local_get 11, .local_get 9, .local_get 13,
  .local_get 9, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 13, .call 303, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 9,
  .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 10,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_254_s12 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .i32_const 0#32, .local_set 4, .block (.empty) (wf_254_s7),
  .block (.empty) (wf_254_s11), .local_get 9, .local_get 5, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 9, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_tee 7, .local_get 8, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_254_s13 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_254_s12)]

@[expose] def wf_254_s14 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .i32_const 0#32, .local_get 5, .local_get 4, .binop .i32 .sub,
  .local_tee 5, .call 303, .local_tee 14, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 14, .local_get 5, .binop .i32 .add,
  .local_tee 12, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_254_s15 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 5, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 7, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 15, .local_set 9, .local_get 7,
  .local_set 4, .br 1]

@[expose] def wf_254_s16 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 5, .local_get 3, .load .i32 .w32 false ⟨36, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .local_tee 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 16, .local_set 9, .local_get 8,
  .local_set 4, .br 1]

@[expose] def wf_254_s17 : List WInstr := [.local_get 14, .local_get 5, .relop .i32 .ge_u,
  .br_if 0, .local_get 14, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 14,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 14, .i32_const 4#32, .binop .i32 .add,
  .local_set 14]

@[expose] def wf_254_s18 : List WInstr := [.block (.empty) (wf_254_s17), .local_get 14,
  .local_get 5, .relop .i32 .lt_u, .local_set 9, .local_get 5, .i32_const 4294967292#32,
  .binop .i32 .add, .local_set 5, .local_get 9, .br_if 0]

@[expose] def wf_254_s19 : List WInstr := [.local_get 14, .local_get 11, .relop .i32 .ge_u,
  .br_if 0, .local_get 11, .i32_const 4294967292#32, .binop .i32 .add, .local_set 5,
  .loop (.empty) (wf_254_s18)]

@[expose] def wf_254_s20 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_254_s21 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_254_s22 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_254_s23 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_254_s24 : List WInstr := [.local_get 5, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .lt_u, .br_if 0,
  .block (.empty) (wf_254_s15), .block (.empty) (wf_254_s16), .local_get 0, .local_get 12,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 11, .store .i32 .w32 ⟨4, 2⟩, .local_get 0,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_254_s19),
  .block (.empty) (wf_254_s20), .block (.empty) (wf_254_s21), .block (.empty) (wf_254_s22),
  .block (.empty) (wf_254_s23), .local_get 3, .i32_const 48#32, .binop .i32 .add, .local_set 20,
  .i32_const 1020#32, .local_get 20, .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_254_s25 : List WInstr := [.local_get 12, .local_get 14, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_254_s26 : List WInstr := [.local_get 5, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_254_s27 : List WInstr := [.block (.empty) (wf_254_s25),
  .block (.empty) (wf_254_s26), .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_254_s28 : List WInstr := [.local_get 11, .local_get 12, .relop .i32 .ne,
  .br_if 0, .local_get 12, .local_get 14, .binop .i32 .sub, .local_tee 5,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 5, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 7, .i32_const 1#32, .binop .i32 .add, .local_set 4,
  .block (.empty) (wf_254_s27), .local_get 14, .local_get 7, .local_get 4, .local_get 7,
  .local_get 4, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 4,
  .call 303, .local_tee 14, .local_get 4, .binop .i32 .add, .local_set 12, .local_get 14,
  .local_get 5, .binop .i32 .add, .local_set 11]

@[expose] def wf_254_s29 : List WInstr := [.local_get 9, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 4, .br_if 0, .local_get 9, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .relop .i32 .ge_u, .br_if 4, .local_get 9, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 8, .br 1]

@[expose] def wf_254_s30 : List WInstr := [.block (.empty) (wf_254_s29), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 9, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 8, .relop .i32 .le_u, .br_if 3, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7]

@[expose] def wf_254_s31 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_254_s30), .local_get 5, .local_get 7, .local_get 8, .binop .i32 .add,
  .local_get 9, .local_get 4, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .br 1]

@[expose] def wf_254_s32 : List WInstr := [.local_get 10, .local_get 4, .local_get 5,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_tee 7, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .local_get 9, .relop .i32 .ge_s, .br_if 0,
  .local_get 7, .i32_const 1#32, .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_254_s33 : List WInstr := [.block (.empty) (wf_254_s32), .local_get 7,
  .local_set 4, .local_get 9, .local_get 8, .relop .i32 .ge_s, .br_if 2]

@[expose] def wf_254_s34 : List WInstr := [.block (.empty) (wf_254_s33), .local_get 5,
  .local_get 4, .relop .i32 .lt_u, .br_if 0, .br 2]

@[expose] def wf_254_s35 : List WInstr := [.block (.empty) (wf_254_s31), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 10, .relop .i32 .eq, .br_if 1, .local_get 5, .local_get 10, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 4, .i32_const 0#32, .local_set 5,
  .loop (.empty) (wf_254_s34)]

@[expose] def wf_254_s36 : List WInstr := [.local_get 2, .br_if 0, .i32_const 0#32,
  .local_set 7, .br 1]

@[expose] def wf_254_s37 : List WInstr := [.local_get 9, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .lt_u, .br_if 0, .i32_const 2#32,
  .local_set 7, .br 3]

@[expose] def wf_254_s38 : List WInstr := [.local_get 9, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 7, .br_if 0, .block (.empty) (wf_254_s37), .local_get 9, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 17, .br 1]

@[expose] def wf_254_s39 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 9, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 17, .relop .i32 .gt_u,
  .br_if 0, .i32_const 2#32, .local_set 7, .br 2]

@[expose] def wf_254_s40 : List WInstr := [.block (.empty) (wf_254_s38),
  .block (.empty) (wf_254_s39), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8]

@[expose] def wf_254_s41 : List WInstr := [.block (.empty) (wf_254_s40), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 8, .local_get 17, .binop .i32 .add, .local_get 9,
  .local_get 7, .select, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 7]

@[expose] def wf_254_s42 : List WInstr := [.block (.empty) (wf_254_s36),
  .block (.empty) (wf_254_s41), .local_get 7, .i32_const 2#32, .local_get 7, .i32_const 2#32,
  .relop .i32 .lt_u, .select, .local_set 7]

@[expose] def wf_254_s43 : List WInstr := [.local_get 8, .local_get 18, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_254_s44 : List WInstr := [.local_get 17, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 19, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 19, .binop .i32 .add, .local_set 8, .br 1]

@[expose] def wf_254_s45 : List WInstr := [.block (.empty) (wf_254_s43),
  .block (.empty) (wf_254_s44), .local_get 17, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 8]

@[expose] def wf_254_s46 : List WInstr := [.local_get 3, .local_get 7, .i32_const 4#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8,
  .local_get 7, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 8,
  .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .binop .i32 .sub, .local_tee 17,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 17, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 19, .i32_const 1#32, .binop .i32 .add, .local_set 10,
  .block (.empty) (wf_254_s45), .local_get 7, .local_get 18, .local_get 8, .local_get 10,
  .local_get 8, .local_get 10, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 10, .call 303, .local_tee 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 8,
  .local_get 10, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 8, .local_get 17,
  .binop .i32 .add, .local_set 8, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_set 10]

@[expose] def wf_254_s47 : List WInstr := [.local_get 9, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .block (.empty) (wf_254_s42), .block (.empty) (wf_254_s46), .local_get 8,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 8, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_254_s48 : List WInstr := [.local_get 6, .local_get 1,
  .load .i32 .w32 false ⟨44, 2⟩, .local_get 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .binop .i32 .add, .local_tee 9, .local_get 9,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_254_s47), .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .local_set 5, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_tee 4,
  .local_get 10, .local_get 13, .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_254_s49 : List WInstr := [.block (.empty) (wf_254_s35), .local_get 7,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨32, 2⟩, .local_tee 10, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 13, .binop .i32 .add, .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ge_u, .br_if 0, .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .local_set 5, .loop (.empty) (wf_254_s48)]

@[expose] def wf_254_s50 : List WInstr := [.local_get 3, .local_set 9,
  .block (.empty) (wf_254_s24), .local_get 9, .local_get 5, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .block (.empty) (wf_254_s28),
  .local_get 11, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_254_s49),
  .local_get 11, .i32_const 4#32, .binop .i32 .add, .local_set 11, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 5, .br 0]

@[expose] def wf_254_s51 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 3, .local_set 20, .i32_const 1020#32,
  .local_get 20, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_254_s1), .local_get 3,
  .i32_const 40#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_254_s13), .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 14,
  .block (.empty) (wf_254_s14), .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_set 15,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_set 16, .i32_const 0#32,
  .local_set 5, .local_get 14, .local_set 11, .loop (.empty) (wf_254_s50)]

@[expose] def wf_254 : WFunc where
  name := "wasm_fn_253"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32]
  body := wf_254_s51

@[expose] def wf_255_s0 : List WInstr := [.i32_const 80#32, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 164#32, .binop .i32 .add, .i32_const 0#32, .i32_const 80#32, .memory_fill]

@[expose] def wf_255_s1 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 11, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 11,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 11, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 448#32,
  .binop .i32 .sub, .local_tee 7, .local_set 11, .i32_const 1020#32, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 16#32, .binop .i32 .add, .i32_const 24#32,
  .binop .i32 .add, .local_tee 8, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 9, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 7, .local_get 3, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨24, 3⟩, .local_get 7, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 7, .local_get 1, .load .i64 .w64 false ⟨8, 2⟩,
  .local_tee 10, .store .i64 .w64 ⟨8, 3⟩, .local_get 7, .local_get 10,
  .store .i64 .w64 ⟨296, 3⟩, .local_get 7, .i32_const 304#32, .binop .i32 .add, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .local_get 7, .i32_const 8#32, .binop .i32 .add, .call 81,
  .local_get 7, .i32_const 304#32, .binop .i32 .add, .local_get 3, .call 88, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .i32_const 32#32]

@[expose] def wf_255_s2 : List WInstr := [.binop .i32 .add, .local_get 7, .i32_const 304#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .local_get 7, .i32_const 304#32, .binop .i32 .add,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 9, .local_get 7, .i32_const 304#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7,
  .local_get 7, .load .i64 .w64 false ⟨312, 3⟩, .store .i64 .w64 ⟨24, 3⟩, .local_get 7,
  .local_get 7, .load .i64 .w64 false ⟨304, 3⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 7,
  .load .i32 .w32 false ⟨344, 2⟩, .local_set 3, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨344, 2⟩, .local_get 7, .local_get 3, .store .i32 .w32 ⟨56, 2⟩, .local_get 7,
  .load .i64 .w64 false ⟨348, 2⟩, .local_set 10, .local_get 7, .i64_const 0#64,
  .store .i64 .w64 ⟨348, 2⟩, .local_get 7, .local_get 10, .store .i64 .w64 ⟨60, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨356, 2⟩, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨360, 2⟩, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨356, 2⟩, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨360, 2⟩, .local_get 7, .load .i32 .w32 false ⟨364, 2⟩, .local_set 3,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨364, 2⟩, .local_get 7, .local_get 3,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨368, 2⟩,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨372, 2⟩]

@[expose] def wf_255_s3 : List WInstr := [.store .i32 .w32 ⟨84, 2⟩, .local_get 7,
  .i32_const 0#32, .store .i32 .w32 ⟨368, 2⟩, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨372, 2⟩, .local_get 7, .load .i32 .w32 false ⟨376, 2⟩, .local_set 3,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨376, 2⟩, .local_get 7, .local_get 3,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨380, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨384, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨388, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨384, 2⟩,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨388, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨392, 2⟩, .local_set 3, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨392, 2⟩, .local_get 7, .local_get 3, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨396, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨400, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨404, 2⟩, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨400, 2⟩, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨404, 2⟩, .local_get 7, .load .i32 .w32 false ⟨408, 2⟩, .local_set 3,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨408, 2⟩, .local_get 7, .local_get 3,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨412, 2⟩,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨416, 2⟩,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 7, .local_get 7]

@[expose] def wf_255_s4 : List WInstr := [.load .i32 .w32 false ⟨420, 2⟩,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨416, 2⟩,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨420, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨424, 2⟩, .local_set 3, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨424, 2⟩, .local_get 7, .local_get 3, .store .i32 .w32 ⟨136, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨428, 2⟩, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 7, .local_get 7, .load .i32 .w32 false ⟨432, 2⟩, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨428, 2⟩, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨432, 2⟩, .local_get 7, .load .i32 .w32 false ⟨436, 2⟩, .local_set 3,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨436, 2⟩, .local_get 7, .local_get 3,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .local_set 9,
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 0#32,
  .store .i32 .w8 ⟨160, 0⟩, .block (.empty) (wf_255_s0), .local_get 7, .local_get 6,
  .store .i32 .w32 ⟨272, 2⟩, .local_get 7, .i32_const 10#32, .store .i32 .w32 ⟨268, 2⟩,
  .local_get 7, .local_get 5, .store .i32 .w8 ⟨264, 0⟩, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨260, 2⟩, .local_get 7, .local_get 3, .local_get 8, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s]

@[expose] def wf_255_s5 : List WInstr := [.store .i32 .w32 ⟨256, 2⟩, .local_get 7, .local_get 9,
  .store .i32 .w32 ⟨252, 2⟩, .local_get 7, .local_get 3, .store .i32 .w32 ⟨248, 2⟩,
  .local_get 7, .local_get 8, .store .i32 .w32 ⟨244, 2⟩, .local_get 0, .local_get 1,
  .local_get 2, .local_get 7, .i32_const 16#32, .binop .i32 .add, .call 223, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .call 224, .drop, .local_get 7, .i32_const 304#32,
  .binop .i32 .add, .call 194, .drop, .local_get 7, .i32_const 448#32, .binop .i32 .add,
  .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_255_s6 : List WInstr :=
  wf_255_s1 ++ wf_255_s2 ++ wf_255_s3 ++ wf_255_s4 ++ wf_255_s5

@[expose] def wf_255 : WFunc where
  name := "wasm_fn_254"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_255_s6

@[expose] def wf_256_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 6, .relop .i32 .ne,
  .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_256_s1 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_256_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 0, .i32_const 0#32, .local_get 5, .local_get 7, .binop .i32 .sub,
  .local_tee 7, .call 303, .local_tee 5, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 5, .local_get 7, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_256_s3 : List WInstr := [.block (.empty) (wf_256_s0), .local_get 3,
  .local_get 5, .local_get 6, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 5, .call 289, .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 6,
  .local_get 5, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨24, 2⟩,
  .block (.empty) (wf_256_s1), .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 7,
  .store .i32 .w32 ⟨20, 2⟩, .block (.empty) (wf_256_s2), .local_get 6, .local_set 4]

@[expose] def wf_256_s4 : List WInstr := [.local_get 10, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 6, .br_if 0, .i32_const 4294967295#32, .local_set 7, .local_get 10, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .ge_u, .br_if 3, .local_get 10,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 12, .br 1]

@[expose] def wf_256_s5 : List WInstr := [.block (.empty) (wf_256_s4), .i32_const 4294967295#32,
  .local_set 7, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 10,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 12, .relop .i32 .le_u, .br_if 2,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11]

@[expose] def wf_256_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_256_s5), .local_get 5, .local_get 11, .local_get 12, .binop .i32 .add,
  .local_get 10, .local_get 6, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .br 1]

@[expose] def wf_256_s7 : List WInstr := [.local_get 12, .local_get 6, .local_get 5,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_tee 7, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 10, .relop .i32 .ge_s, .br_if 0,
  .local_get 7, .i32_const 1#32, .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_256_s8 : List WInstr := [.block (.empty) (wf_256_s7), .local_get 7,
  .local_set 6, .local_get 10, .local_get 11, .relop .i32 .ge_s, .br_if 3]

@[expose] def wf_256_s9 : List WInstr := [.block (.empty) (wf_256_s8), .local_get 5,
  .local_get 6, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_256_s10 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 12, .relop .i32 .eq,
  .br_if 0, .local_get 5, .local_get 12, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 6, .i32_const 0#32, .local_set 5, .loop (.empty) (wf_256_s9)]

@[expose] def wf_256_s11 : List WInstr := [.block (.empty) (wf_256_s6),
  .block (.empty) (wf_256_s10), .i32_const 4294967295#32, .local_set 7]

@[expose] def wf_256_s12 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .block (.empty) (wf_256_s11), .local_get 1, .local_get 7, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 0, .call 259, .local_get 8, .i32_const 4#32,
  .binop .i32 .add, .local_tee 8, .local_get 9, .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_256_s13 : List WInstr := [.local_get 2, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨68, 2⟩, .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 9, .relop .i32 .eq, .br_if 1, .loop (.empty) (wf_256_s12)]

@[expose] def wf_256_s14 : List WInstr := [.local_get 6, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .lt_u, .br_if 0, .i32_const 2#32,
  .local_set 5, .br 3]

@[expose] def wf_256_s15 : List WInstr := [.local_get 12, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 7, .br_if 0,
  .block (.empty) (wf_256_s14), .local_get 6, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 10, .br 1]

@[expose] def wf_256_s16 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 10, .relop .i32 .gt_u,
  .br_if 0, .i32_const 2#32, .local_set 5, .br 2]

@[expose] def wf_256_s17 : List WInstr := [.block (.empty) (wf_256_s15),
  .block (.empty) (wf_256_s16), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_256_s18 : List WInstr := [.block (.empty) (wf_256_s17), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .local_get 10, .binop .i32 .add, .local_get 6,
  .local_get 7, .select, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 5]

@[expose] def wf_256_s19 : List WInstr := [.local_get 7, .br_if 0, .i32_const 4294967295#32,
  .local_set 10, .local_get 6, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11,
  .relop .i32 .ge_u, .br_if 3, .local_get 6, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 8, .br 1]

@[expose] def wf_256_s20 : List WInstr := [.block (.empty) (wf_256_s19),
  .i32_const 4294967295#32, .local_set 10, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 8, .relop .i32 .le_u,
  .br_if 2, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11]

@[expose] def wf_256_s21 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_256_s20), .local_get 5, .local_get 11, .local_get 8, .binop .i32 .add,
  .local_get 6, .local_get 7, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .br 1]

@[expose] def wf_256_s22 : List WInstr := [.local_get 8, .local_get 7, .local_get 5,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_tee 10, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 6, .relop .i32 .ge_s, .br_if 0,
  .local_get 10, .i32_const 1#32, .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_256_s23 : List WInstr := [.block (.empty) (wf_256_s22), .local_get 10,
  .local_set 7, .local_get 6, .local_get 11, .relop .i32 .ge_s, .br_if 3]

@[expose] def wf_256_s24 : List WInstr := [.block (.empty) (wf_256_s23), .local_get 5,
  .local_get 7, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_256_s25 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .local_get 5, .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 7, .i32_const 0#32, .local_set 5, .loop (.empty) (wf_256_s24)]

@[expose] def wf_256_s26 : List WInstr := [.block (.empty) (wf_256_s21),
  .block (.empty) (wf_256_s25), .i32_const 4294967295#32, .local_set 10]

@[expose] def wf_256_s27 : List WInstr := [.local_get 5, .local_get 14, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_256_s26), .local_get 1, .local_get 10, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 0, .call 259]

@[expose] def wf_256_s28 : List WInstr := [.block (.empty) (wf_256_s18),
  .block (.empty) (wf_256_s27), .local_get 12, .i32_const 4#32, .binop .i32 .add, .local_tee 12,
  .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_256_s29 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 12, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .local_get 3, .i32_const 13#32, .binop .i32 .add, .local_get 13, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 14, .loop (.empty) (wf_256_s28)]

@[expose] def wf_256_s30 : List WInstr := [.block (.empty) (wf_256_s29), .local_get 13,
  .i32_const 1#32, .binop .i32 .add, .local_tee 13, .i32_const 3#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_256_s31 : List WInstr := [.block (.empty) (wf_256_s13), .local_get 3,
  .i32_const 0#32, .store .i32 .w8 ⟨15, 0⟩, .local_get 3, .i32_const 258#32,
  .store .i32 .w16 ⟨13, 0⟩, .i32_const 0#32, .local_set 13, .loop (.empty) (wf_256_s30)]

@[expose] def wf_256_s32 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_256_s33 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 15, .i32_const 1020#32,
  .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩, .block (.empty) (wf_256_s3),
  .block (.empty) (wf_256_s31), .block (.empty) (wf_256_s32), .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_set 15, .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_256 : WFunc where
  name := "wasm_fn_255"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_256_s33

@[expose] def wf_257_s0 : List WInstr := [.local_get 8, .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .local_get 1, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .gt_u, .br_if 0, .local_get 8, .i32_const 2#32,
  .binop .i32 .shl, .local_set 6, .br 1]

@[expose] def wf_257_s1 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_257_s2 : List WInstr := [.block (.empty) (wf_257_s0),
  .block (.empty) (wf_257_s1), .local_get 0, .local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 6, .call 289, .local_tee 1, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 1,
  .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5]

@[expose] def wf_257_s3 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 255#32, .local_get 6, .memory_fill]

@[expose] def wf_257_s4 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_257_s5 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_257_s6 : List WInstr := [.block (.empty) (wf_257_s4),
  .block (.empty) (wf_257_s5), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_257_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 8, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 6, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_257_s6), .local_get 0, .local_get 9, .local_get 8,
  .local_get 11, .local_get 8, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 8, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 8, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 8, .local_get 6, .binop .i32 .add, .local_set 8]

@[expose] def wf_257_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 7, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 1, .local_get 1,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0, .local_get 8, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_257_s7), .local_get 8, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 8, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_257_s9 : List WInstr := [.block (.empty) (wf_257_s8), .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_tee 5, .local_get 4, .relop .i32 .ne, .br_if 0,
  .br 2]

@[expose] def wf_257_s10 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 65#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .binop .i32 .add, .local_tee 8, .eqz .i32,
  .br_if 0, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 1,
  .store .i32 .w32 ⟨24, 2⟩, .block (.empty) (wf_257_s2), .block (.empty) (wf_257_s3),
  .local_get 0, .local_get 1, .local_get 8, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 5, .local_get 4, .relop .i32 .eq, .br_if 1,
  .loop (.empty) (wf_257_s9)]

@[expose] def wf_257_s11 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 6, .binop .i32 .add, .local_tee 6, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .local_get 7, .local_get 6, .i32_const 2#32, .binop .i32 .shl, .local_tee 4,
  .call 303, .local_tee 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 5, .local_get 8,
  .local_get 7, .binop .i32 .sub, .binop .i32 .add, .local_tee 8, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 5, .local_get 4, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4]

@[expose] def wf_257_s12 : List WInstr := [.local_get 5, .local_get 8, .local_get 1,
  .local_get 3, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 8,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_257_s13 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7, .local_get 5, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .i32_const 0#32, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1,
  .local_get 3, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 8,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 8, .local_get 1, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_257_s14 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 7, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 8, .loop (.empty) (wf_257_s12), .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .local_get 5, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 8, .loop (.empty) (wf_257_s13), .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 7, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_set 5]

@[expose] def wf_257_s15 : List WInstr := [.local_get 1, .i32_const 4294967292#32,
  .binop .i32 .add, .local_get 8, .relop .i32 .eq, .br_if 0, .local_get 2, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_257_s16 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .relop .i32 .eq, .br_if 0,
  .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 2, .block (.empty) (wf_257_s15),
  .local_get 2, .local_set 8]

@[expose] def wf_257_s17 : List WInstr := [.block (.empty) (wf_257_s16), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_tee 1, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_257_s18 : List WInstr := [.local_get 5, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .local_get 7, .relop .i32 .eq, .br_if 0, .local_get 5, .local_set 8,
  .loop (.empty) (wf_257_s17)]

@[expose] def wf_257_s19 : List WInstr := [.local_get 8, .local_get 5, .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8,
  .local_get 9, .local_get 1, .binop .i32 .add, .local_set 4, .local_get 1, .i32_const 1#32,
  .binop .i32 .add, .local_set 1, .local_get 2, .i32_const 1#32, .binop .i32 .add, .local_tee 2,
  .local_get 6, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_257_s20 : List WInstr := [.local_get 8, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1, .local_get 7, .local_get 8,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11, .binop .i32 .add,
  .local_tee 4, .local_get 7, .local_get 5, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 6, .relop .i32 .ge_u, .br_if 0, .local_get 1, .local_get 11,
  .binop .i32 .add, .local_set 2, .local_get 11, .i32_const 1#32, .binop .i32 .add,
  .local_set 9, .local_get 5, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 8, .loop (.empty) (wf_257_s19)]

@[expose] def wf_257_s21 : List WInstr := [.block (.empty) (wf_257_s10), .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .local_set 1, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 8, .block (.empty) (wf_257_s11), .local_get 1, .local_get 8, .local_get 5,
  .local_get 4, .call 70, .drop, .local_get 1, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .call 70, .drop, .block (.empty) (wf_257_s14), .local_get 5, .local_get 7, .relop .i32 .eq,
  .br_if 1, .local_get 5, .local_set 8, .block (.empty) (wf_257_s18), .local_get 7,
  .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_tee 8, .relop .i32 .eq, .br_if 1,
  .block (.empty) (wf_257_s20), .local_get 0, .local_get 7, .local_get 11, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .sub, .store .i32 .w32 ⟨12, 2⟩, .br 1]

@[expose] def wf_257_s22 : List WInstr := [.local_get 8, .local_get 6, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_257_s23 : List WInstr := [.local_get 2, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_257_s24 : List WInstr := [.block (.empty) (wf_257_s22),
  .block (.empty) (wf_257_s23), .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_257_s25 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 8, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 6, .binop .i32 .sub,
  .local_tee 2, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 2,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11, .i32_const 1#32, .binop .i32 .add,
  .local_set 9, .block (.empty) (wf_257_s24), .local_get 0, .local_get 6, .local_get 8,
  .local_get 9, .local_get 8, .local_get 9, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 9, .call 303, .local_tee 8, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 8, .local_get 9, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 8, .local_get 2, .binop .i32 .add, .local_set 8]

@[expose] def wf_257_s26 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 7, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 5, .local_get 5,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0, .local_get 8, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_257_s25), .local_get 8, .local_get 5, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 8, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_257_s27 : List WInstr := [.block (.empty) (wf_257_s26), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_tee 1, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_257_s28 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 1, .local_get 2, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_257_s27)]

@[expose] def wf_257_s29 : List WInstr := [.local_get 5, .local_get 8, .local_get 1,
  .local_get 3, .i32_const 14#32, .binop .i32 .add, .call 68, .local_get 8,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_257_s30 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 4, .local_get 5, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .i32_const 0#32, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1,
  .local_get 3, .i32_const 14#32, .binop .i32 .add, .call 68, .local_get 8,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 8, .local_get 1, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_257_s31 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 8, .loop (.empty) (wf_257_s29), .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .local_get 5, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 8, .loop (.empty) (wf_257_s30), .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 1]

@[expose] def wf_257_s32 : List WInstr := [.local_get 0, .local_get 7, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4294967295#32, .binop .i32 .xor,
  .binop .i32 .add, .local_get 8, .local_get 8, .i32_const 0#32, .relop .i32 .lt_s, .select,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_set 5, .local_get 4, .local_get 1,
  .i32_const 1#32, .binop .i32 .add, .local_tee 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_257_s33 : List WInstr := [.block (.empty) (wf_257_s21),
  .block (.empty) (wf_257_s28), .block (.empty) (wf_257_s31), .local_get 8, .local_get 5,
  .relop .i32 .eq, .br_if 0, .local_get 1, .i32_const 1#32, .local_get 1, .i32_const 1#32,
  .relop .i32 .gt_u, .select, .local_set 4, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 0, .i32_const 0#32, .local_set 1, .loop (.empty) (wf_257_s32)]

@[expose] def wf_257_s34 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_257_s33), .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_set 12, .i32_const 1020#32, .local_get 12,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_257 : WFunc where
  name := "wasm_fn_256"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_257_s34

@[expose] def funcsS37 : List WFunc := [wf_254, wf_255, wf_256, wf_257]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS37
