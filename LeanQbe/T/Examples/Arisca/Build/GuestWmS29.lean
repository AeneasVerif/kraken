/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S29 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS29

open LeanQbe.T.Wasm

@[expose] def wf_199_s0 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .eq,
  .local_tee 7, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 8, .br 1]

@[expose] def wf_199_s1 : List WInstr := [.block (.empty) (wf_199_s0), .local_get 6, .call 289,
  .local_set 8, .local_get 6, .eqz .i32, .br_if 0, .local_get 8, .i32_const 0#32, .local_get 6,
  .memory_fill]

@[expose] def wf_199_s2 : List WInstr := [.local_get 8, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_tee 4, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_199_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_199_s2)]

@[expose] def wf_199_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 11, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .binop .i32 .sub, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 4, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .local_get 7, .i32_const 4294967295#32, .relop .i32 .eq, .select,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 8, .local_get 9, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 10, .local_get 11, .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32,
  .br_if 1]

@[expose] def wf_199_s5 : List WInstr := [.local_get 7, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_199_s6 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_199_s7 : List WInstr := [.block (.empty) (wf_199_s5),
  .block (.empty) (wf_199_s6), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_199_s8 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13, .i32_const 1#32, .binop .i32 .add,
  .local_set 12, .block (.empty) (wf_199_s7), .local_get 3, .local_get 11, .local_get 7,
  .local_get 12, .local_get 7, .local_get 12, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 7, .local_get 12, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 7, .local_get 10, .binop .i32 .add, .local_set 7]

@[expose] def wf_199_s9 : List WInstr := [.local_get 5, .local_get 4, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .local_get 7,
  .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .block (.empty) (wf_199_s4), .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 9,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .block (.empty) (wf_199_s8),
  .local_get 7, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_199_s10 : List WInstr := [.block (.empty) (wf_199_s9), .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 6, .local_get 9, .i32_const 1#32,
  .binop .i32 .add, .local_tee 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_199_s11 : List WInstr := [.local_get 7, .br_if 0, .i32_const 0#32,
  .local_set 4, .i32_const 0#32, .local_set 9, .loop (.empty) (wf_199_s10)]

@[expose] def wf_199_s12 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_199_s13 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 6, .block (.empty) (wf_199_s1),
  .block (.empty) (wf_199_s3), .block (.empty) (wf_199_s11), .block (.empty) (wf_199_s12)]

@[expose] def wf_199 : WFunc where
  name := "wasm_fn_198"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_199_s13

@[expose] def wf_200_s0 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_200_s1 : List WInstr := [.local_get 8, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 6, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_200_s0), .local_get 4, .local_get 8, .call 289, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_200_s2 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_200_s3 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .binop .i32 .sub,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub, .local_tee 8, .relop .i32 .ge_u, .br_if 0,
  .local_get 4, .local_get 6, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_200_s1),
  .block (.empty) (wf_200_s2), .i32_const 1#32, .local_set 9, .local_get 4, .i32_const 1#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 6, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_200_s4 : List WInstr := [.local_get 6, .local_get 5, .relop .i32 .eq, .br_if 0,
  .local_get 7, .i32_const 4294967292#32, .binop .i32 .add, .i32_const 4294967292#32,
  .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 8, .eqz .i32, .br_if 0,
  .local_get 6, .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_200_s5 : List WInstr := [.block (.empty) (wf_200_s3), .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨24, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 9,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 9, .br_if 0, .block (.empty) (wf_200_s4),
  .i32_const 1#32, .local_set 9, .local_get 4, .i32_const 1#32, .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_200_s6 : List WInstr := [.local_get 10, .local_get 4,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 4, .local_get 10,
  .i32_const 32#32, .call 303, .local_tee 10, .store .i32 .w32 ⟨12, 2⟩, .local_get 4,
  .local_get 10, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_200_s7 : List WInstr := [.local_get 14, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 15, .br 1]

@[expose] def wf_200_s8 : List WInstr := [.local_get 7, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 15, .br 1]

@[expose] def wf_200_s9 : List WInstr := [.block (.empty) (wf_200_s7),
  .block (.empty) (wf_200_s8), .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_set 15]

@[expose] def wf_200_s10 : List WInstr := [.local_get 15, .local_get 14, .relop .i32 .ne,
  .br_if 0, .local_get 14, .local_get 13, .binop .i32 .sub, .local_tee 7,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 15, .i32_const 1#32, .binop .i32 .add, .local_set 10,
  .block (.empty) (wf_200_s9), .local_get 13, .local_get 15, .local_get 10, .local_get 15,
  .local_get 10, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 10,
  .call 303, .local_tee 13, .local_get 10, .binop .i32 .add, .local_set 14, .local_get 13,
  .local_get 7, .binop .i32 .add, .local_set 15]

@[expose] def wf_200_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 8, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_200_s10), .local_get 15, .local_get 6, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 15, .i32_const 4#32, .binop .i32 .add, .local_set 15]

@[expose] def wf_200_s12 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_200_s13 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_200_s14 : List WInstr := [.block (.empty) (wf_200_s12),
  .block (.empty) (wf_200_s13), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_200_s15 : List WInstr := [.local_get 5, .local_get 12, .relop .i32 .ne,
  .br_if 0, .local_get 12, .local_get 11, .binop .i32 .sub, .local_tee 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 7, .i32_const 1#32, .binop .i32 .add, .local_set 5,
  .block (.empty) (wf_200_s14), .local_get 11, .local_get 7, .local_get 5, .local_get 7,
  .local_get 5, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 5,
  .call 303, .local_tee 11, .local_get 5, .binop .i32 .add, .local_set 12, .local_get 11,
  .local_get 6, .binop .i32 .add, .local_set 5]

@[expose] def wf_200_s16 : List WInstr := [.local_get 19, .i64_const 1095216660480#64,
  .binop .i64 .and, .i64_const 4294967296#64, .relop .i64 .ne, .br_if 0,
  .block (.empty) (wf_200_s11), .block (.empty) (wf_200_s15), .local_get 5, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_200_s17 : List WInstr := [.local_get 2, .local_get 8, .relop .i32 .eq,
  .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_get 8, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 1]

@[expose] def wf_200_s18 : List WInstr := [.block (.empty) (wf_200_s17), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 21, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 22, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 22, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 1]

@[expose] def wf_200_s19 : List WInstr := [.local_get 17, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 10, .br 1]

@[expose] def wf_200_s20 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 10, .br 1]

@[expose] def wf_200_s21 : List WInstr := [.block (.empty) (wf_200_s19),
  .block (.empty) (wf_200_s20), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 10]

@[expose] def wf_200_s22 : List WInstr := [.local_get 18, .local_get 17, .relop .i32 .ne,
  .br_if 0, .local_get 17, .local_get 16, .binop .i32 .sub, .local_tee 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add, .local_set 7,
  .block (.empty) (wf_200_s21), .local_get 16, .local_get 10, .local_get 7, .local_get 10,
  .local_get 7, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 7,
  .call 303, .local_tee 16, .local_get 7, .binop .i32 .add, .local_set 17, .local_get 16,
  .local_get 6, .binop .i32 .add, .local_set 18]

@[expose] def wf_200_s23 : List WInstr := [.block (.empty) (wf_200_s18),
  .block (.empty) (wf_200_s22), .local_get 18, .local_get 8, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 18, .i32_const 4#32, .binop .i32 .add, .local_set 18, .br 1]

@[expose] def wf_200_s24 : List WInstr := [.local_get 7, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_200_s25 : List WInstr := [.local_get 23, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 20, .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_200_s26 : List WInstr := [.block (.empty) (wf_200_s24),
  .block (.empty) (wf_200_s25), .local_get 23, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 7]

@[expose] def wf_200_s27 : List WInstr := [.local_get 7, .local_get 4,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 20, .relop .i32 .ne, .br_if 0, .local_get 7,
  .local_set 20, .local_get 7, .local_get 10, .binop .i32 .sub, .local_tee 23,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 23, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_200_s26), .local_get 4, .local_get 10, .local_get 7, .local_get 6,
  .local_get 7, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 6, .call 303, .local_tee 10, .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 10,
  .local_get 6, .binop .i32 .add, .local_tee 20, .store .i32 .w32 ⟨20, 2⟩, .local_get 10,
  .local_get 23, .binop .i32 .add, .local_tee 6, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 6, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 21, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 22, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 1, .br 2]

@[expose] def wf_200_s28 : List WInstr := [.block (.empty) (wf_200_s27), .local_get 7,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 6, .i32_const 4294967292#32, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_200_s29 : List WInstr := [.local_get 20, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 20, .br 1]

@[expose] def wf_200_s30 : List WInstr := [.local_get 22, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 23, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 23, .binop .i32 .add, .local_set 20, .br 1]

@[expose] def wf_200_s31 : List WInstr := [.block (.empty) (wf_200_s29),
  .block (.empty) (wf_200_s30), .local_get 22, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 20]

@[expose] def wf_200_s32 : List WInstr := [.local_get 6, .local_get 20, .relop .i32 .ne,
  .br_if 0, .local_get 20, .local_get 10, .binop .i32 .sub, .local_tee 22,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 22, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 23, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_200_s31), .local_get 4, .local_get 10, .local_get 20, .local_get 6,
  .local_get 20, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 6, .call 303, .local_tee 10, .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 10,
  .local_get 6, .binop .i32 .add, .local_tee 20, .store .i32 .w32 ⟨20, 2⟩, .local_get 10,
  .local_get 22, .binop .i32 .add, .local_set 6]

@[expose] def wf_200_s33 : List WInstr := [.local_get 21, .local_get 8, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7,
  .block (.empty) (wf_200_s32), .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 6, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .local_get 8,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_200_s34 : List WInstr := [.block (.empty) (wf_200_s16), .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 8, .relop .i32 .le_u,
  .br_if 0, .local_get 20, .local_get 8, .i32_const 2#32, .binop .i32 .shl, .local_tee 21,
  .binop .i32 .add, .local_tee 20, .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .relop .i32 .eq,
  .br_if 0, .local_get 20, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_200_s23),
  .block (.empty) (wf_200_s28), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 22,
  .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 21,
  .load .i32 .w8 false ⟨1, 0⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .i32_const 2#32,
  .binop .i32 .shl, .local_set 8, .loop (.empty) (wf_200_s33)]

@[expose] def wf_200_s35 : List WInstr := [.local_get 6, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 7, .load .i64 .w64 false ⟨0, 2⟩, .local_set 19, .local_get 4,
  .local_get 7, .store .i32 .w32 ⟨16, 2⟩, .local_get 19, .wrap_i64, .local_set 8,
  .block (.empty) (wf_200_s34), .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 10,
  .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_200_s36 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 24, .local_get 24, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 36#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 28#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .block (.empty) (wf_200_s5), .local_get 4, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 10, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_200_s6), .local_get 10,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 10, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 10, .i32_const 8#32, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨16, 2⟩, .i32_const 0#32, .local_set 11, .i32_const 0#32, .local_set 12,
  .i32_const 0#32, .local_set 5, .i32_const 0#32, .local_set 13, .i32_const 0#32, .local_set 14,
  .i32_const 0#32, .local_set 15, .i32_const 0#32, .local_set 16, .i32_const 0#32,
  .local_set 17, .i32_const 0#32, .local_set 18, .loop (.empty) (wf_200_s35), .local_get 0,
  .local_get 17, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 18, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 14, .store .i32 .w32 ⟨36, 2⟩, .local_get 0]

@[expose] def wf_200_s37 : List WInstr := [.local_get 15, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 0, .local_get 16, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 13,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 12, .store .i32 .w32 ⟨24, 2⟩, .local_get 0,
  .local_get 5, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 11, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_200_s38 : List WInstr :=
  wf_200_s36 ++ wf_200_s37

@[expose] def wf_200 : WFunc where
  name := "wasm_fn_199"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i64, .i32, .i32, .i32, .i32, .i32]
  body := wf_200_s38

@[expose] def wf_201_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨232, 0⟩,
  .local_tee 16, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 14, .local_get 13,
  .binop .i32 .sub, .i32_const 17#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨108, 2⟩, .local_get 2, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_201_s1 : List WInstr := [.local_get 8, .local_get 7, .binop .i32 .sub,
  .local_tee 21, .local_get 18, .load .i32 .w32 false ⟨140, 2⟩, .local_get 19, .binop .i32 .sub,
  .relop .i32 .le_u, .br_if 0, .local_get 18, .local_get 19, .local_get 21, .call 303,
  .local_tee 19, .store .i32 .w32 ⟨136, 2⟩, .local_get 18, .local_get 19,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 18, .local_get 19, .local_get 21, .binop .i32 .add,
  .store .i32 .w32 ⟨140, 2⟩]

@[expose] def wf_201_s2 : List WInstr := [.local_get 19, .local_get 23, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 19, .br 1]

@[expose] def wf_201_s3 : List WInstr := [.local_get 24, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 25, .i32_const 1#32, .binop .i32 .shr_u, .local_get 25, .binop .i32 .add,
  .local_set 19, .br 1]

@[expose] def wf_201_s4 : List WInstr := [.block (.empty) (wf_201_s2),
  .block (.empty) (wf_201_s3), .local_get 24, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 19]

@[expose] def wf_201_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 18, .load .i32 .w32 false ⟨136, 2⟩, .local_tee 19, .local_get 18,
  .load .i32 .w32 false ⟨140, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 19, .local_get 18,
  .load .i32 .w32 false ⟨132, 2⟩, .local_tee 23, .binop .i32 .sub, .local_tee 24,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 24, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 25, .i32_const 1#32, .binop .i32 .add, .local_set 26,
  .block (.empty) (wf_201_s4), .local_get 18, .local_get 23, .local_get 19, .local_get 26,
  .local_get 19, .local_get 26, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 26, .call 303, .local_tee 19, .store .i32 .w32 ⟨132, 2⟩, .local_get 18,
  .local_get 19, .local_get 26, .binop .i32 .add, .store .i32 .w32 ⟨140, 2⟩, .local_get 19,
  .local_get 24, .binop .i32 .add, .local_set 19]

@[expose] def wf_201_s6 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨80, 2⟩,
  .local_get 21, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 22, .block (.empty) (wf_201_s5),
  .local_get 19, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 19,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨136, 2⟩, .local_get 21, .i32_const 4#32,
  .binop .i32 .add, .local_tee 21, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_201_s7 : List WInstr := [.local_get 7, .local_get 8, .relop .i32 .eq, .br_if 0,
  .local_get 7, .local_set 21, .loop (.empty) (wf_201_s6)]

@[expose] def wf_201_s8 : List WInstr := [.local_get 18, .load .i32 .w8 false ⟨0, 0⟩,
  .br_table [1, 0, 1] 0]

@[expose] def wf_201_s9 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s10 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s11 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨100, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s12 : List WInstr := [.local_get 18, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 18,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 21, .eqz .i32,
  .br_if 0, .local_get 21, .call 292]

@[expose] def wf_201_s13 : List WInstr := [.block (.empty) (wf_201_s12), .local_get 18,
  .i32_const 64#32, .binop .i32 .add, .local_tee 18, .local_get 19, .relop .i32 .ne, .br_if 0]

@[expose] def wf_201_s14 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 22, .local_get 3, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 19, .relop .i32 .eq,
  .br_if 0, .local_get 22, .local_set 18, .loop (.empty) (wf_201_s13)]

@[expose] def wf_201_s15 : List WInstr := [.local_get 22, .eqz .i32, .br_if 0, .local_get 22,
  .call 292]

@[expose] def wf_201_s16 : List WInstr := [.block (.empty) (wf_201_s8), .local_get 3,
  .i32_const 156#32, .binop .i32 .add, .local_tee 19, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 19, .i32_const 32#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 19, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 19, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 19, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 18, .load .i32 .w32 false ⟨24, 2⟩, .local_set 19, .local_get 18, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 18, .load .i64 .w64 false ⟨16, 2⟩, .local_set 27,
  .local_get 18, .i64_const 0#64, .store .i64 .w64 ⟨16, 2⟩, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .i32_const 40#32, .binop .i32 .add, .local_get 18, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .i32_const 48#32, .binop .i32 .add, .local_get 18,
  .i32_const 48#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .i32_const 56#32, .binop .i32 .add,
  .local_get 18, .i32_const 56#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 15, .store .i32 .w32 ⟨132, 2⟩, .local_get 3,
  .local_get 14, .store .i32 .w32 ⟨128, 2⟩, .local_get 3, .local_get 13,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 3, .local_get 12]

@[expose] def wf_201_s17 : List WInstr := [.store .i32 .w32 ⟨120, 2⟩, .local_get 3,
  .local_get 11, .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .local_get 10,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .local_get 9, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 3, .local_get 8, .store .i32 .w32 ⟨104, 2⟩, .local_get 3, .local_get 7,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .local_get 6, .store .i32 .w32 ⟨96, 2⟩, .local_get 3,
  .local_get 16, .store .i32 .w8 ⟨33, 0⟩, .local_get 3, .i32_const 2#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 3, .local_get 18, .load .i64 .w64 false ⟨32, 3⟩,
  .store .i64 .w64 ⟨64, 3⟩, .local_get 3, .local_get 27, .store .i64 .w64 ⟨48, 3⟩, .local_get 3,
  .local_get 19, .store .i32 .w32 ⟨56, 2⟩, .local_get 18, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .call 182, .drop, .block (.empty) (wf_201_s9), .block (.empty) (wf_201_s10),
  .block (.empty) (wf_201_s11), .block (.empty) (wf_201_s14), .block (.empty) (wf_201_s15),
  .i32_const 0#32, .local_set 13]

@[expose] def wf_201_s18 : List WInstr :=
  wf_201_s16 ++ wf_201_s17

@[expose] def wf_201_s19 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨1, 0⟩, .eqz .i32,
  .br_if 0, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 22,
  .load .i32 .w32 false ⟨132, 2⟩, .local_tee 24, .store .i32 .w32 ⟨144, 2⟩, .local_get 3,
  .local_get 22, .load .i32 .w32 false ⟨136, 2⟩, .local_get 24, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨148, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 22, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨144, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 22, .local_get 20,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .call 203, .local_get 1,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨120, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨92, 2⟩, .local_get 19, .binop .i32 .add, .local_get 20, .local_get 21,
  .select, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩,
  .block (.empty) (wf_201_s18), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_201_s20 : List WInstr := [.local_get 18, .load .i32 .w8 false ⟨0, 0⟩,
  .br_table [0, 1, 0] 1]

@[expose] def wf_201_s21 : List WInstr := [.block (.empty) (wf_201_s20), .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 18, .load .i32 .w32 false ⟨132, 2⟩,
  .local_tee 21, .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 18,
  .load .i32 .w32 false ⟨136, 2⟩, .local_get 21, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨28, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 18, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨24, 2⟩,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 18, .local_get 20, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .call 203, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .load .i32 .w32 false ⟨120, 2⟩, .local_get 5, .load .i32 .w32 false ⟨92, 2⟩, .local_get 19,
  .binop .i32 .add, .local_get 20, .local_get 20, .i32_const 0#32, .relop .i32 .lt_s, .select,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_201_s22 : List WInstr := [.block (.empty) (wf_201_s19),
  .block (.empty) (wf_201_s21), .local_get 0, .local_get 1, .local_get 2, .local_get 3,
  .i32_const 152#32, .binop .i32 .add, .local_get 16, .local_get 17, .local_get 20,
  .local_get 18, .local_set 32, .local_set 31, .local_set 30, .local_set 29, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub,
  .local_tee 28, .store .i32 .w32 ⟨0, 2⟩, .local_get 28, .local_get 29, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 28, .local_get 30, .store .i32 .w32 ⟨8, 2⟩, .local_get 28, .local_get 31,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 28, .local_get 32, .store .i32 .w32 ⟨24, 2⟩, .call 204,
  .i32_const 1020#32, .local_get 28, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .load .i32 .w32 false ⟨180, 2⟩, .local_set 13]

@[expose] def wf_201_s23 : List WInstr := [.local_get 13, .eqz .i32, .br_if 0, .local_get 13,
  .call 292]

@[expose] def wf_201_s24 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨168, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s25 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨156, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s26 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨220, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s27 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨208, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s28 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨196, 2⟩,
  .local_tee 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_201_s29 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 240#32, .binop .i32 .sub, .local_tee 3, .local_set 28, .i32_const 1020#32,
  .local_get 28, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 3,
  .i32_const 192#32, .binop .i32 .add, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩,
  .local_get 2, .call 202, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨192, 2⟩,
  .local_tee 6, .store .i32 .w32 ⟨152, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨196, 2⟩, .local_tee 7, .store .i32 .w32 ⟨156, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨200, 2⟩, .local_set 8, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨196, 2⟩, .local_get 3, .local_get 8, .store .i32 .w32 ⟨160, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨204, 2⟩, .local_tee 9,
  .store .i32 .w32 ⟨164, 2⟩, .local_get 3, .load .i32 .w32 false ⟨208, 2⟩, .local_set 10,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨204, 2⟩, .local_get 3, .local_get 10,
  .store .i32 .w32 ⟨168, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨212, 2⟩,
  .local_tee 11, .store .i32 .w32 ⟨172, 2⟩, .local_get 3, .load .i32 .w32 false ⟨216, 2⟩,
  .local_set 12, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨212, 2⟩, .local_get 3,
  .local_get 12, .store .i32 .w32 ⟨176, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨220, 2⟩, .local_tee 13, .store .i32 .w32 ⟨180, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨224, 2⟩, .local_tee 14, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 3]

@[expose] def wf_201_s30 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨224, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨228, 2⟩, .local_set 15, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 3, .local_get 15, .store .i32 .w32 ⟨188, 2⟩,
  .block (.empty) (wf_201_s0), .local_get 3, .load .i32 .w32 false ⟨236, 2⟩, .local_set 17,
  .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 18, .local_get 18,
  .load .i32 .w32 false ⟨132, 2⟩, .local_tee 19, .store .i32 .w32 ⟨136, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨80, 2⟩, .local_get 6, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 20, .block (.empty) (wf_201_s1),
  .block (.empty) (wf_201_s7), .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .load .i32 .w32 false ⟨92, 2⟩, .local_get 20,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 19, .binop .i32 .add, .local_get 20,
  .local_get 20, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 21, .select, .i32_const 112#32,
  .binop .i32 .mul, .binop .i32 .add, .local_set 18, .block (.empty) (wf_201_s22),
  .block (.empty) (wf_201_s23), .block (.empty) (wf_201_s24), .block (.empty) (wf_201_s25),
  .block (.empty) (wf_201_s26), .block (.empty) (wf_201_s27), .block (.empty) (wf_201_s28),
  .local_get 3, .i32_const 240#32, .binop .i32 .add, .local_set 28, .i32_const 1020#32,
  .local_get 28, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_201_s31 : List WInstr :=
  wf_201_s29 ++ wf_201_s30

@[expose] def wf_201 : WFunc where
  name := "wasm_fn_200"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32,
    .i32]
  body := wf_201_s31

@[expose] def wf_202_s0 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 6,
  .local_get 5, .local_get 1, .memory_copy]

@[expose] def wf_202_s1 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 1, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .sub, .local_tee 1, .call 289,
  .local_tee 6, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_202_s0),
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_202_s2 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 6,
  .local_get 5, .local_get 1, .memory_copy]

@[expose] def wf_202_s3 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .sub, .local_tee 1, .call 289,
  .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨24, 2⟩, .block (.empty) (wf_202_s2),
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_202_s4 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 1, .local_get 4, .memory_copy]

@[expose] def wf_202_s5 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 5, .local_get 4, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 5, .local_get 1, .binop .i32 .sub, .local_tee 4, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 5, .local_get 4,
  .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨36, 2⟩, .block (.empty) (wf_202_s4),
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨32, 2⟩]

@[expose] def wf_202_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨32, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨28, 2⟩, .binop .i32 .sub, .i32_const 8#32, .relop .i32 .gt_u, .br_if 0,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 2, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨76, 2⟩, .local_set 2, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .local_get 3,
  .local_get 2, .call 205, .local_set 2, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 0, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_202_s1), .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨16, 2⟩, .block (.empty) (wf_202_s3),
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨36, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨28, 2⟩, .block (.empty) (wf_202_s5), .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨40, 0⟩, .br 1]

@[expose] def wf_202_s7 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 6,
  .local_get 5, .local_get 1, .memory_copy]

@[expose] def wf_202_s8 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 1, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .sub, .local_tee 1, .call 289,
  .local_tee 6, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_202_s7),
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_202_s9 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 6,
  .local_get 5, .local_get 1, .memory_copy]

@[expose] def wf_202_s10 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .sub, .local_tee 1, .call 289,
  .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨24, 2⟩, .block (.empty) (wf_202_s9),
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_202_s11 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 1, .local_get 4, .memory_copy]

@[expose] def wf_202_s12 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 5, .local_get 4, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 5, .local_get 1, .binop .i32 .sub, .local_tee 4, .call 289,
  .local_tee 5, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 5, .local_get 4,
  .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨36, 2⟩, .block (.empty) (wf_202_s11),
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨32, 2⟩]

@[expose] def wf_202_s13 : List WInstr := [.local_get 5, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 2, .call 205, .local_tee 2, .i32_const 20#32, .binop .i32 .mul,
  .local_get 1, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 1, .load .i32 .w8 false ⟨9, 0⟩, .binop .i32 .mul,
  .relop .i32 .gt_u, .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_202_s8),
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 2⟩, .block (.empty) (wf_202_s10), .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨28, 2⟩,
  .block (.empty) (wf_202_s12), .local_get 0, .local_get 2, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨40, 0⟩, .br 1]

@[expose] def wf_202_s14 : List WInstr := [.block (.empty) (wf_202_s6), .local_get 1,
  .local_get 2, .call 206, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 3, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨20, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨76, 2⟩, .local_set 2, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨16, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .block (.empty) (wf_202_s13), .local_get 0, .local_get 1,
  .local_get 4, .local_get 2, .call 207]

@[expose] def wf_202_s15 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_202_s14), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_202 : WFunc where
  name := "wasm_fn_201"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_202_s15

@[expose] def wf_203_s0 : List WInstr := [.local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 0, .local_get 3,
  .i32_const 16#32, .call 303, .local_tee 4, .store .i32 .w32 ⟨12, 2⟩, .local_get 0,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_203_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_203_s0), .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_203_s2 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_203_s3 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_203_s4 : List WInstr := [.block (.empty) (wf_203_s2),
  .block (.empty) (wf_203_s3), .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_203_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub,
  .local_tee 3, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 7, .block (.empty) (wf_203_s4), .local_get 0, .local_get 5, .local_get 4,
  .local_get 7, .local_get 4, .local_get 7, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 4, .local_get 3, .binop .i32 .add, .local_set 4]

@[expose] def wf_203_s6 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_203_s7 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_203_s8 : List WInstr := [.block (.empty) (wf_203_s6),
  .block (.empty) (wf_203_s7), .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_203_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .binop .i32 .sub,
  .local_tee 3, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 7, .block (.empty) (wf_203_s8), .local_get 0, .local_get 5, .local_get 4,
  .local_get 7, .local_get 4, .local_get 7, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 4, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 4, .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 4, .local_get 3, .binop .i32 .add, .local_set 4]

@[expose] def wf_203_s10 : List WInstr := [.block (.empty) (wf_203_s1),
  .block (.empty) (wf_203_s5), .local_get 4, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 4, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .call 70,
  .drop, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_set 2, .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .local_set 1, .block (.empty) (wf_203_s9), .local_get 0,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 4,
  .local_get 1, .local_get 2, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_203 : WFunc where
  name := "wasm_fn_202"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_203_s10

@[expose] def wf_204_s0 : List WInstr := [.local_get 14, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 14,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 16, .eqz .i32,
  .br_if 0, .local_get 16, .call 292]

@[expose] def wf_204_s1 : List WInstr := [.block (.empty) (wf_204_s0), .local_get 14,
  .i32_const 64#32, .binop .i32 .add, .local_tee 14, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_204_s2 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 14, .local_get 8, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 15, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_204_s1), .local_get 8, .load .i32 .w32 false ⟨80, 2⟩,
  .local_set 14]

@[expose] def wf_204_s3 : List WInstr := [.local_get 14, .eqz .i32, .br_if 0, .local_get 14,
  .call 292]

@[expose] def wf_204_s4 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 15, .br_if 0, .local_get 9, .load .i32 .w32 false ⟨4, 2⟩, .local_set 15]

@[expose] def wf_204_s5 : List WInstr := [.local_get 14, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 14,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 16, .eqz .i32,
  .br_if 0, .local_get 16, .call 292]

@[expose] def wf_204_s6 : List WInstr := [.block (.empty) (wf_204_s5), .local_get 14,
  .i32_const 64#32, .binop .i32 .add, .local_tee 14, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_204_s7 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .local_get 8, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 15, .relop .i32 .eq,
  .br_if 0, .local_get 7, .local_set 14, .loop (.empty) (wf_204_s6)]

@[expose] def wf_204_s8 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_204_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 18, .local_get 18, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 18,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 18, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 18, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 176#32, .binop .i32 .sub, .local_tee 8,
  .local_set 18, .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 9, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .local_get 7, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 7,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 11, .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 7, .load .i32 .w32 false ⟨20, 2⟩, .local_set 12,
  .local_get 7, .load .i32 .w32 false ⟨16, 2⟩, .local_set 13, .local_get 7, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 8, .i32_const 152#32, .binop .i32 .add, .local_tee 14,
  .local_get 7, .i32_const 40#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 140#32, .binop .i32 .add, .i32_const 20#32,
  .binop .i32 .add, .local_tee 15, .local_get 7, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 168#32,
  .binop .i32 .add, .local_tee 16, .local_get 7, .i32_const 56#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .local_get 7,
  .load .i64 .w64 false ⟨32, 2⟩]

@[expose] def wf_204_s10 : List WInstr := [.store .i64 .w64 ⟨144, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨36, 2⟩, .local_set 17, .local_get 8, .i32_const 0#32,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨80, 3⟩,
  .local_get 8, .i32_const 80#32, .binop .i32 .add, .local_get 13, .local_get 12, .call 186,
  .local_get 8, .i32_const 80#32, .binop .i32 .add, .i32_const 40#32, .binop .i32 .add,
  .local_get 16, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8,
  .i32_const 112#32, .binop .i32 .add, .local_get 15, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 104#32, .binop .i32 .add, .local_get 14,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .local_get 8,
  .load .i64 .w64 false ⟨144, 2⟩, .store .i64 .w64 ⟨96, 3⟩, .local_get 17, .local_get 8,
  .i32_const 80#32, .binop .i32 .add, .call 87, .block (.empty) (wf_204_s2),
  .block (.empty) (wf_204_s3), .local_get 8, .i32_const 144#32, .binop .i32 .add, .local_set 14,
  .block (.empty) (wf_204_s4), .local_get 10, .load .i32 .w32 false ⟨44, 2⟩, .local_set 16,
  .local_get 8, .i32_const 24#32, .binop .i32 .add, .local_get 14, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8,
  .i32_const 32#32, .binop .i32 .add, .local_get 14, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 40#32,
  .binop .i32 .add, .local_get 14, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8]

@[expose] def wf_204_s11 : List WInstr := [.local_get 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 8,
  .local_get 12, .store .i32 .w32 ⟨4, 2⟩, .local_get 8, .local_get 13, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩, .local_get 8, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 8, .local_get 9,
  .load .i32 .w32 false ⟨16, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 8, .local_get 14,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 8, .local_get 15,
  .i32_const 128#32, .local_get 15, .local_get 16, .i32_const 2#32, .relop .i32 .eq, .select,
  .local_get 5, .select, .local_tee 14, .store .i32 .w32 ⟨60, 2⟩, .local_get 8, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 0, .local_get 1, .local_get 2, .local_get 3, .local_get 4, .local_get 6,
  .local_get 7, .local_get 8, .local_get 14, .local_get 8, .i32_const 60#32, .binop .i32 .add,
  .local_set 24, .local_set 23, .local_set 22, .local_set 21, .local_set 20, .local_set 19,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 48#32,
  .binop .i32 .sub, .local_tee 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 19,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 20, .store .i32 .w32 ⟨8, 2⟩, .local_get 18,
  .local_get 21, .store .i32 .w32 ⟨16, 2⟩, .local_get 18, .local_get 22,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 18, .local_get 23, .store .i32 .w32 ⟨32, 2⟩]

@[expose] def wf_204_s12 : List WInstr := [.local_get 18, .local_get 24,
  .store .i32 .w32 ⟨40, 2⟩, .call 208, .i32_const 1020#32, .local_get 18, .i32_const 48#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_204_s7),
  .block (.empty) (wf_204_s8), .local_get 8, .i32_const 176#32, .binop .i32 .add, .local_set 18,
  .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_204_s13 : List WInstr :=
  wf_204_s9 ++ wf_204_s10 ++ wf_204_s11 ++ wf_204_s12

@[expose] def wf_204 : WFunc where
  name := "wasm_fn_203"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_204_s13

@[expose] def funcsS29 : List WFunc := [wf_199, wf_200, wf_201, wf_202, wf_203, wf_204]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS29
