/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S31 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS31

open LeanQbe.T.Wasm

@[expose] def wf_210_s0 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 3, .relop .i32 .eq, .br_if 1]

@[expose] def wf_210_s1 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .binop .i32 .add, .local_get 3,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_210_s2 : List WInstr := [.local_get 16, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 1, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .binop .i32 .sub, .local_tee 6, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 10, .relop .i32 .ge_u, .br_if 0, .local_get 0, .local_get 15, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_210_s3 : List WInstr := [.local_get 9, .local_get 0, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_210_s4 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_210_s5 : List WInstr := [.block (.empty) (wf_210_s3),
  .block (.empty) (wf_210_s4), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_210_s6 : List WInstr := [.local_get 16, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 9, .local_get 0, .binop .i32 .sub, .local_tee 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_210_s5), .local_get 4, .local_get 0, .local_get 1, .local_get 16,
  .local_get 1, .local_get 16, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 1, .call 303, .local_tee 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 0,
  .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 6,
  .binop .i32 .add, .local_set 1]

@[expose] def wf_210_s7 : List WInstr := [.block (.empty) (wf_210_s2), .local_get 16,
  .local_get 10, .relop .i32 .le_u, .br_if 1, .block (.empty) (wf_210_s6), .local_get 1,
  .local_get 0, .local_get 15, .binop .i32 .add, .local_tee 9, .relop .i32 .eq, .br_if 0,
  .local_get 15, .local_get 1, .binop .i32 .sub, .local_get 0, .binop .i32 .add,
  .i32_const 4294967292#32, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .and,
  .i32_const 4#32, .binop .i32 .add, .local_tee 0, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 0#32, .local_get 0, .memory_fill]

@[expose] def wf_210_s8 : List WInstr := [.block (.empty) (wf_210_s7), .local_get 4,
  .local_get 9, .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 9, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .binop .i32 .sub,
  .local_tee 19, .i32_const 2#32, .binop .i32 .shr_s, .local_set 20]

@[expose] def wf_210_s9 : List WInstr := [.local_get 12, .local_get 20, .relop .i32 .ge_u,
  .br_if 0, .local_get 18, .local_get 14, .binop .i32 .add, .local_set 0, .br 1]

@[expose] def wf_210_s10 : List WInstr := [.local_get 12, .local_get 20, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .local_set 0, .br 6]

@[expose] def wf_210_s11 : List WInstr := [.local_get 0, .local_get 18, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_210_s12 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_210_s13 : List WInstr := [.block (.empty) (wf_210_s11),
  .block (.empty) (wf_210_s12), .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_set 0]

@[expose] def wf_210_s14 : List WInstr := [.local_get 12, .local_get 5,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 0, .local_get 18, .binop .i32 .sub, .local_tee 1,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_210_s13), .local_get 5, .local_get 18, .local_get 0, .local_get 12,
  .local_get 0, .local_get 12, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 0, .call 303, .local_tee 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 18,
  .local_get 0, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 18, .local_get 19,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_210_s15 : List WInstr := [.block (.empty) (wf_210_s9),
  .block (.empty) (wf_210_s10), .block (.empty) (wf_210_s14), .local_get 9, .local_get 18,
  .local_get 14, .binop .i32 .add, .local_tee 0, .relop .i32 .eq, .br_if 0, .local_get 14,
  .local_get 9, .binop .i32 .sub, .local_get 18, .binop .i32 .add, .i32_const 4294967292#32,
  .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .and, .i32_const 4#32,
  .binop .i32 .add, .local_tee 1, .eqz .i32, .br_if 0, .local_get 9, .i32_const 0#32,
  .local_get 1, .memory_fill]

@[expose] def wf_210_s16 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 9,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .binop .i32 .sub, .local_tee 19,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 20, .local_get 12, .binop .i32 .sub,
  .local_get 7, .relop .i32 .lt_u, .br_if 0, .block (.empty) (wf_210_s8),
  .block (.empty) (wf_210_s15), .local_get 5, .local_get 0, .store .i32 .w32 ⟨4, 2⟩,
  .i32_const 0#32, .local_set 0, .br 4]

@[expose] def wf_210_s17 : List WInstr := [.local_get 9, .local_get 20, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_210_s18 : List WInstr := [.local_get 18, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 21, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 21, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_210_s19 : List WInstr := [.block (.empty) (wf_210_s17),
  .block (.empty) (wf_210_s18), .local_get 18, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 9]

@[expose] def wf_210_s20 : List WInstr := [.local_get 9, .local_get 5,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 9, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20, .binop .i32 .sub, .local_tee 18,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 18, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 21, .i32_const 1#32, .binop .i32 .add, .local_set 19,
  .block (.empty) (wf_210_s19), .local_get 5, .local_get 20, .local_get 9, .local_get 19,
  .local_get 9, .local_get 19, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 19, .call 303, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 9,
  .local_get 19, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 18,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_210_s21 : List WInstr := [.local_get 9, .local_get 18, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_210_s22 : List WInstr := [.local_get 11, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 19, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 19, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_210_s23 : List WInstr := [.block (.empty) (wf_210_s21),
  .block (.empty) (wf_210_s22), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 9]

@[expose] def wf_210_s24 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 9, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 9, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .binop .i32 .sub,
  .local_tee 11, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 11,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 19, .i32_const 1#32, .binop .i32 .add,
  .local_set 20, .block (.empty) (wf_210_s23), .local_get 4, .local_get 18, .local_get 9,
  .local_get 20, .local_get 9, .local_get 20, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 20, .call 303, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 9, .local_get 20, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 9, .local_get 11, .binop .i32 .add, .local_set 9]

@[expose] def wf_210_s25 : List WInstr := [.local_get 17, .i64_const 1095216660480#64,
  .binop .i64 .and, .i64_const 4294967296#64, .relop .i64 .ne, .br_if 0,
  .block (.empty) (wf_210_s1), .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_set 9,
  .block (.empty) (wf_210_s16), .block (.empty) (wf_210_s20), .local_get 5, .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 9, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_210_s24), .local_get 9, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 9, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_210_s26 : List WInstr := [.local_get 0, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_210_s27 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_210_s28 : List WInstr := [.block (.empty) (wf_210_s26),
  .block (.empty) (wf_210_s27), .local_get 9, .i32_const 2#32, .binop .i32 .shr_u, .local_set 0]

@[expose] def wf_210_s29 : List WInstr := [.local_get 0, .local_get 8,
  .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 0, .local_get 13,
  .binop .i32 .sub, .local_tee 9, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0,
  .local_get 9, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32,
  .binop .i32 .add, .local_set 18, .block (.empty) (wf_210_s28), .local_get 8, .local_get 13,
  .local_get 0, .local_get 18, .local_get 0, .local_get 18, .relop .i32 .gt_u, .select,
  .i32_const 3#32, .binop .i32 .shl, .local_tee 18, .call 303, .local_tee 0,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 8, .local_get 0, .local_get 18, .binop .i32 .add,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 9, .binop .i32 .add, .local_set 0]

@[expose] def wf_210_s30 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 17, .wrap_i64, .local_tee 10, .i32_const 2#32, .binop .i32 .shl, .local_tee 9,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .relop .i32 .eq, .br_if 0, .block (.empty) (wf_210_s0), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨12, 2⟩, .local_get 9, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_210_s25), .block (.empty) (wf_210_s29), .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 8, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 9, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 8, .local_get 0, .i32_const 8#32, .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 8, .local_get 8, .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 1, .local_get 11, .local_get 8, .i32_const 8#32, .binop .i32 .add, .local_get 3,
  .local_get 6, .local_get 8, .i32_const 24#32, .binop .i32 .add, .local_get 8,
  .i32_const 36#32, .binop .i32 .add, .local_set 25, .local_set 24, .local_set 23,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32,
  .binop .i32 .sub, .local_tee 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 22, .local_get 23]

@[expose] def wf_210_s31 : List WInstr := [.store .i32 .w32 ⟨0, 2⟩, .local_get 22,
  .local_get 24, .store .i32 .w32 ⟨8, 2⟩, .local_get 22, .local_get 25,
  .store .i32 .w32 ⟨16, 2⟩, .call 211, .i32_const 1020#32, .local_get 22, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .load .i32 .w32 false ⟨40, 2⟩,
  .local_set 0, .local_get 8, .load .i32 .w32 false ⟨36, 2⟩, .local_set 13]

@[expose] def wf_210_s32 : List WInstr :=
  wf_210_s30 ++ wf_210_s31

@[expose] def wf_210_s33 : List WInstr := [.local_get 0, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 0, .load .i64 .w64 false ⟨0, 2⟩, .local_set 17, .local_get 8,
  .local_get 0, .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_210_s32), .local_get 13,
  .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_210_s34 : List WInstr := [.loop (.empty) (wf_210_s33), .i32_const 1#32,
  .local_set 0]

@[expose] def wf_210_s35 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_210_s36 : List WInstr := [.local_get 13, .eqz .i32, .br_if 0, .local_get 13,
  .call 292]

@[expose] def wf_210_s37 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 22, .local_get 22, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 22,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 22, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 22, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 48#32, .binop .i32 .sub, .local_tee 8, .local_set 22,
  .i32_const 1020#32, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 10, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11, .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 12, .i32_const 0#32, .i32_const 32#32, .call 303,
  .local_tee 13, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 13, .local_get 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 13, .store .i32 .w32 ⟨36, 2⟩, .local_get 8,
  .local_get 13, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩, .local_get 8,
  .local_get 13, .i32_const 8#32, .binop .i32 .add, .local_tee 0, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 8, .i32_const 0#32, .store .i32 .w32 ⟨32, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 12, .local_get 11, .binop .i32 .sub, .local_tee 14,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 12, .local_get 10, .local_get 9,
  .binop .i32 .sub, .local_tee 15, .i32_const 2#32, .binop .i32 .shr_s, .local_set 16,
  .block (.empty) (wf_210_s34)]

@[expose] def wf_210_s38 : List WInstr := [.block (.empty) (wf_210_s35),
  .block (.empty) (wf_210_s36), .local_get 8, .i32_const 48#32, .binop .i32 .add, .local_set 22,
  .i32_const 1020#32, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 0]

@[expose] def wf_210_s39 : List WInstr :=
  wf_210_s37 ++ wf_210_s38

@[expose] def wf_210 : WFunc where
  name := "wasm_fn_209"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_210_s39

@[expose] def wf_211_s0 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 9, .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .local_get 1, .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 11,
  .load .i32 .w8 false ⟨1, 0⟩, .local_tee 12, .relop .i32 .ge_u, .br_if 0, .local_get 5,
  .local_get 8, .local_get 12, .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 303,
  .local_tee 8, .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .local_get 8, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .local_get 8, .local_get 12, .binop .i32 .add, .local_tee 9,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 11, .load .i32 .w8 false ⟨1, 0⟩, .local_set 12]

@[expose] def wf_211_s1 : List WInstr := [.local_get 12, .br_if 0, .local_get 8, .local_set 1,
  .br 1]

@[expose] def wf_211_s2 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 13,
  .local_get 10, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .relop .i32 .eq,
  .br_if 1]

@[expose] def wf_211_s3 : List WInstr := [.local_get 9, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_211_s4 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_211_s5 : List WInstr := [.block (.empty) (wf_211_s3),
  .block (.empty) (wf_211_s4), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_211_s6 : List WInstr := [.local_get 1, .local_get 9, .relop .i32 .ne, .br_if 0,
  .local_get 9, .local_get 8, .binop .i32 .sub, .local_tee 10, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 14,
  .i32_const 1#32, .binop .i32 .add, .local_set 1, .block (.empty) (wf_211_s5), .local_get 5,
  .local_get 8, .local_get 9, .local_get 1, .local_get 9, .local_get 1, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 8, .local_get 1, .binop .i32 .add,
  .local_tee 9, .store .i32 .w32 ⟨8, 2⟩, .local_get 8, .local_get 10, .binop .i32 .add,
  .local_set 1]

@[expose] def wf_211_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 2, .i32_const 2#32, .binop .i32 .shl, .local_tee 10, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_211_s2), .block (.empty) (wf_211_s6), .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .local_tee 1, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_211_s8 : List WInstr := [.block (.empty) (wf_211_s7), .local_get 12,
  .i32_const 4#32, .binop .i32 .add, .local_set 12, .local_get 11, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 11, .br_if 0]

@[expose] def wf_211_s9 : List WInstr := [.block (.empty) (wf_211_s1), .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .local_set 11, .local_get 1, .i32_const 24#32,
  .binop .i32 .mul, .local_get 10, .binop .i32 .add, .i32_const 4#32, .binop .i32 .add,
  .local_set 12, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 13, .local_get 8,
  .local_set 1, .loop (.empty) (wf_211_s8)]

@[expose] def wf_211_s10 : List WInstr := [.local_get 8, .local_get 1, .local_get 12,
  .local_get 7, .i32_const 12#32, .binop .i32 .add, .call 212, .local_get 1,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_211_s11 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 0, .local_get 8, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .i32_const 0#32, .local_get 12, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 12,
  .local_get 7, .i32_const 12#32, .binop .i32 .add, .call 212, .local_get 1,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 1, .local_get 12, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_211_s12 : List WInstr := [.local_get 1, .local_get 8, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 1, .loop (.empty) (wf_211_s10), .local_get 12, .i32_const 2#32,
  .binop .i32 .shl, .local_get 8, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_211_s11), .local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 1, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8]

@[expose] def wf_211_s13 : List WInstr := [.local_get 12, .i32_const 4294967292#32,
  .binop .i32 .add, .local_get 0, .relop .i32 .eq, .br_if 0, .local_get 2, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_211_s14 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .eq, .br_if 0,
  .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_set 2, .block (.empty) (wf_211_s13),
  .local_get 2, .local_set 0]

@[expose] def wf_211_s15 : List WInstr := [.block (.empty) (wf_211_s14), .local_get 12,
  .i32_const 4#32, .binop .i32 .add, .local_tee 12, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_211_s16 : List WInstr := [.local_get 8, .i32_const 4#32, .binop .i32 .add,
  .local_tee 12, .local_get 1, .relop .i32 .eq, .br_if 0, .local_get 8, .local_set 0,
  .loop (.empty) (wf_211_s15)]

@[expose] def wf_211_s17 : List WInstr := [.local_get 0, .local_get 8, .local_get 11,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_set 0,
  .local_get 9, .local_get 12, .binop .i32 .add, .local_set 11, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_set 12, .local_get 2, .i32_const 1#32, .binop .i32 .add,
  .local_tee 2, .local_get 10, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_211_s18 : List WInstr := [.local_get 0, .local_get 8, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12, .local_get 1, .local_get 0,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 4, .binop .i32 .add,
  .local_tee 11, .local_get 1, .local_get 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 10, .relop .i32 .ge_u, .br_if 0, .local_get 12, .local_get 4,
  .binop .i32 .add, .local_set 2, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_set 9,
  .local_get 8, .local_get 12, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 0, .loop (.empty) (wf_211_s17)]

@[expose] def wf_211_s19 : List WInstr := [.local_get 8, .local_get 1, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_set 0, .block (.empty) (wf_211_s16), .local_get 1,
  .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 0, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_211_s18), .local_get 5, .local_get 1, .local_get 4, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .sub, .local_tee 1, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_211_s20 : List WInstr := [.local_get 11, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 11, .br 1]

@[expose] def wf_211_s21 : List WInstr := [.local_get 2, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 11, .br 1]

@[expose] def wf_211_s22 : List WInstr := [.block (.empty) (wf_211_s20),
  .block (.empty) (wf_211_s21), .local_get 2, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 11]

@[expose] def wf_211_s23 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ne,
  .br_if 0, .local_get 11, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .binop .i32 .sub, .local_tee 2, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0,
  .local_get 2, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 1#32,
  .binop .i32 .add, .local_set 12, .block (.empty) (wf_211_s22), .local_get 6, .local_get 10,
  .local_get 11, .local_get 12, .local_get 11, .local_get 12, .relop .i32 .gt_u, .select,
  .i32_const 3#32, .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 12,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 12, .local_get 11, .binop .i32 .add,
  .local_tee 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 12, .local_get 2, .binop .i32 .add,
  .local_set 12]

@[expose] def wf_211_s24 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 0, .block (.empty) (wf_211_s23), .local_get 12, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 12, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .local_get 12, .i32_const 8#32, .binop .i32 .add, .local_tee 12, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_tee 8, .local_get 1, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_211_s25 : List WInstr := [.local_get 8, .local_get 1, .relop .i32 .eq,
  .br_if 0, .local_get 6, .load .i32 .w32 false ⟨8, 2⟩, .local_set 11, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 12, .loop (.empty) (wf_211_s24)]

@[expose] def wf_211_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 15, .local_get 15, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 15,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 15, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 7, .local_set 15, .i32_const 1020#32, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_211_s0),
  .block (.empty) (wf_211_s9), .local_get 7, .local_get 0, .store .i32 .w32 ⟨12, 2⟩,
  .block (.empty) (wf_211_s12), .block (.empty) (wf_211_s19), .block (.empty) (wf_211_s25),
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_set 15, .i32_const 1020#32,
  .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_211 : WFunc where
  name := "wasm_fn_210"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_211_s26

@[expose] def wf_212_s0 : List WInstr := [.local_get 11, .br_if 0, .local_get 6,
  .load .i32 .w32 false ⟨20, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 14]

@[expose] def wf_212_s1 : List WInstr := [.local_get 7, .local_get 12, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 3, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 10,
  .relop .i32 .ne, .br_if 0, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 13]

@[expose] def wf_212_s2 : List WInstr := [.local_get 14, .local_get 13, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .local_set 3, .local_get 8, .local_get 12, .relop .i32 .ge_u,
  .local_get 13, .local_get 14, .relop .i32 .lt_u, .binop .i32 .or, .br_if 1]

@[expose] def wf_212_s3 : List WInstr := [.block (.empty) (wf_212_s2), .local_get 5,
  .local_set 3]

@[expose] def wf_212_s4 : List WInstr := [.local_get 7, .local_get 0, .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 15, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 10, .relop .i32 .ne, .br_if 0, .local_get 6,
  .load .i32 .w32 false ⟨20, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_get 15, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_212_s5 : List WInstr := [.local_get 7, .local_get 12, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 15, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .relop .i32 .ne, .br_if 0, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 15, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14]

@[expose] def wf_212_s6 : List WInstr := [.local_get 5, .local_get 14, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .local_get 12, .relop .i32 .ge_u, .local_get 14, .local_get 5,
  .relop .i32 .lt_u, .binop .i32 .or, .br_if 1]

@[expose] def wf_212_s7 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 13, .local_get 2, .relop .i32 .ge_u, .br_if 0, .local_get 0, .local_get 13,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 12, .i32_const 0#32, .local_set 14, .i32_const 0#32, .local_set 5,
  .block (.empty) (wf_212_s4), .block (.empty) (wf_212_s5), .block (.empty) (wf_212_s6),
  .local_get 13, .local_set 3]

@[expose] def wf_212_s8 : List WInstr := [.local_get 0, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12,
  .i32_const 0#32, .local_set 13, .i32_const 0#32, .local_set 14, .block (.empty) (wf_212_s0),
  .block (.empty) (wf_212_s1), .block (.empty) (wf_212_s3), .block (.empty) (wf_212_s7),
  .local_get 3, .local_get 1, .relop .i32 .eq, .br_if 1, .local_get 0, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 0, .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_set 1, .local_get 3, .i32_const 1#32,
  .binop .i32 .shl, .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_212_s9 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .load .i32 .w32 false ⟨16, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 0,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 2#32, .binop .i32 .shl, .local_tee 9,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 10, .relop .i32 .ne, .local_set 11, .loop (.empty) (wf_212_s8)]

@[expose] def wf_212_s10 : List WInstr := [.block (.empty) (wf_212_s9)]

@[expose] def wf_212 : WFunc where
  name := "wasm_fn_211"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_212_s10

@[expose] def wf_213_s0 : List WInstr := [.local_get 26, .load .i32 .w8 false ⟨4, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 24, .local_get 25, .local_get 26,
  .local_get 27, .call 221, .br 1]

@[expose] def wf_213_s1 : List WInstr := [.block (.empty) (wf_213_s0), .local_get 24,
  .local_get 25, .local_get 26, .local_get 27, .call 222]

@[expose] def wf_213_s2 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨448, 0⟩, .br_if 0,
  .local_get 0, .local_get 4, .load .i32 .w8 false ⟨464, 0⟩, .store .i32 .w8 ⟨176, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨160, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_213_s3 : List WInstr := [.block (.empty) (wf_213_s2), .local_get 2,
  .local_get 4, .i32_const 160#32, .binop .i32 .add, .call 217, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .local_get 4, .i32_const 160#32, .binop .i32 .add, .i32_const 32#32,
  .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 24#32, .binop .i32 .add, .local_get 4, .i32_const 160#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_tee 2,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .local_get 4, .i32_const 160#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .local_get 4, .load .i64 .w64 false ⟨168, 3⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 4, .local_get 4, .load .i64 .w64 false ⟨160, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .load .i64 .w64 false ⟨200, 3⟩, .local_set 5, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨200, 3⟩, .local_get 4, .load .i64 .w64 false ⟨212, 2⟩, .local_set 6,
  .local_get 4, .load .i32 .w32 false ⟨220, 2⟩, .local_set 7, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨216, 3⟩, .local_get 4, .load .i32 .w32 false ⟨208, 2⟩, .local_set 8,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨208, 3⟩, .local_get 4,
  .load .i64 .w64 false ⟨224, 3⟩, .local_set 9, .local_get 4, .load .i32 .w32 false ⟨232, 2⟩,
  .local_set 10, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨228, 2⟩]

@[expose] def wf_213_s4 : List WInstr := [.local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨236, 2⟩,
  .local_tee 11, .store .i32 .w32 ⟨76, 2⟩, .local_get 4, .load .i64 .w64 false ⟨240, 3⟩,
  .local_set 12, .local_get 4, .load .i32 .w32 false ⟨248, 2⟩, .local_set 13, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨248, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨244, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨240, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨252, 2⟩, .local_tee 14,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 4, .load .i64 .w64 false ⟨256, 3⟩, .local_set 15,
  .local_get 4, .load .i32 .w32 false ⟨264, 2⟩, .local_set 16, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨264, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨260, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨256, 2⟩, .local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨268, 2⟩, .local_tee 17, .store .i32 .w32 ⟨108, 2⟩, .local_get 4,
  .load .i64 .w64 false ⟨272, 3⟩, .local_set 18, .local_get 4, .load .i32 .w32 false ⟨280, 2⟩,
  .local_set 19, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨280, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨276, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨272, 2⟩, .local_get 4, .load .i64 .w64 false ⟨284, 2⟩, .local_set 20,
  .local_get 4, .load .i32 .w32 false ⟨292, 2⟩, .local_set 21, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨292, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨288, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩, .local_get 4,
  .load .i64 .w64 false ⟨436, 2⟩]

@[expose] def wf_213_s5 : List WInstr := [.local_set 22, .local_get 4,
  .load .i32 .w32 false ⟨444, 2⟩, .local_set 23, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨444, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨440, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨436, 2⟩, .local_get 0, .i32_const 32#32,
  .binop .i32 .add, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 4, .load .i64 .w64 false ⟨168, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .local_get 4, .load .i64 .w64 false ⟨160, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .local_get 8, .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 5,
  .store .i64 .w64 ⟨40, 3⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨44, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 7, .store .i32 .w32 ⟨60, 2⟩, .local_get 0,
  .local_get 6, .store .i64 .w64 ⟨52, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .local_get 10,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 9, .store .i64 .w64 ⟨64, 3⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩]

@[expose] def wf_213_s6 : List WInstr := [.local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 0, .local_get 13, .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 12,
  .store .i64 .w64 ⟨80, 3⟩, .local_get 0, .local_get 11, .store .i32 .w32 ⟨76, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩,
  .local_get 0, .local_get 16, .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 15,
  .store .i64 .w64 ⟨96, 3⟩, .local_get 0, .local_get 14, .store .i32 .w32 ⟨92, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 0, .local_get 19, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 18,
  .store .i64 .w64 ⟨112, 3⟩, .local_get 0, .local_get 17, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 0, .local_get 21, .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 20,
  .store .i64 .w64 ⟨124, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 0, .local_get 23, .store .i32 .w32 ⟨152, 2⟩,
  .local_get 0, .local_get 22]

@[expose] def wf_213_s7 : List WInstr := [.store .i64 .w64 ⟨144, 3⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨152, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 4, .call 194, .drop, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨176, 0⟩,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨160, 0⟩, .local_get 4,
  .load .i32 .w8 false ⟨448, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4,
  .i32_const 160#32, .binop .i32 .add, .call 218, .drop]

@[expose] def wf_213_s8 : List WInstr :=
  wf_213_s3 ++ wf_213_s4 ++ wf_213_s5 ++ wf_213_s6 ++ wf_213_s7

@[expose] def wf_213_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 512#32, .binop .i32 .sub, .local_tee 4, .local_set 28, .i32_const 1020#32,
  .local_get 28, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨508, 2⟩, .local_get 4, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨480, 3⟩, .local_get 4, .local_get 1, .load .i64 .w64 false ⟨8, 2⟩,
  .store .i64 .w64 ⟨488, 3⟩, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨496, 2⟩, .local_get 4, .local_get 1, .load .i64 .w64 false ⟨20, 2⟩,
  .store .i64 .w64 ⟨500, 2⟩, .local_get 4, .i32_const 160#32, .binop .i32 .add, .local_get 4,
  .i32_const 480#32, .binop .i32 .add, .local_get 2, .local_get 3, .local_set 27, .local_set 26,
  .local_set 25, .local_set 24, .block (.empty) (wf_213_s1), .block (.empty) (wf_213_s8),
  .local_get 4, .i32_const 512#32, .binop .i32 .add, .local_set 28, .i32_const 1020#32,
  .local_get 28, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_213 : WFunc where
  name := "wasm_fn_212"
  typeIdx := 2
  locals := [.i32, .i64, .i64, .i32, .i32, .i64, .i32, .i32, .i64, .i32, .i32, .i64, .i32, .i32,
    .i64, .i32, .i64, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_213_s9

@[expose] def wf_214_s0 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_214_s1 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_214_s2 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨100, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_214_s3 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .eqz .i32,
  .br_if 0, .local_get 6, .call 292]

@[expose] def wf_214_s4 : List WInstr := [.block (.empty) (wf_214_s3), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_214_s5 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 9, .local_get 7, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_set 3, .loop (.empty) (wf_214_s4)]

@[expose] def wf_214_s6 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_214_s7 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 5,
  .eqz .i32, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_get 5, .call 219,
  .drop, .br 1]

@[expose] def wf_214_s8 : List WInstr := [.block (.empty) (wf_214_s7), .local_get 7,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .load .i64 .w64 false ⟨92, 2⟩,
  .local_tee 8, .store .i64 .w64 ⟨24, 3⟩, .local_get 7, .local_get 8, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 7, .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 48#32,
  .binop .i32 .add, .local_get 7, .i32_const 16#32, .binop .i32 .add, .call 81, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .local_get 7, .i32_const 32#32, .binop .i32 .add, .call 219,
  .drop, .local_get 7, .i32_const 32#32, .binop .i32 .add, .call 194, .drop]

@[expose] def wf_214_s9 : List WInstr := [.local_get 1, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .local_set 3, .local_get 6, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_214_s10 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 6, .i32_const 4294967292#32, .binop .i32 .add, .i32_const 2#32, .binop .i32 .shr_u,
  .i32_const 1#32, .binop .i32 .add, .local_set 14, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .local_set 3, .local_get 7, .i32_const 32#32, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_214_s9)]

@[expose] def wf_214_s11 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨120, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨92, 2⟩, .local_get 2, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 0, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 9, .local_get 9,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .local_tee 13, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .i32_const 0#32, .local_set 14, .local_get 12,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i64_const 0#64,
  .store .i64 .w64 ⟨32, 3⟩, .block (.empty) (wf_214_s10), .local_get 7, .local_get 14,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 7, .local_get 7, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 7, .local_get 7, .load .i64 .w64 false ⟨184, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 11, .local_get 9, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .call 203, .local_get 4, .load .i32 .w32 false ⟨120, 2⟩, .local_get 13,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_214_s12 : List WInstr := [.block (.empty) (wf_214_s11), .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_tee 5, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_214_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 5, .local_get 2, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩, .local_set 4, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 11, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 7, .i32_const 40#32, .binop .i32 .add, .local_set 12,
  .loop (.empty) (wf_214_s12)]

@[expose] def wf_214_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 15, .local_get 15, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 15,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 15, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 192#32,
  .binop .i32 .sub, .local_tee 7, .local_set 15, .i32_const 1020#32, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .load .i32 .w32 false ⟨96, 2⟩, .local_get 1, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 7, .i32_const 104#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 112#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 120#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 128#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .local_set 1,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 3,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 8, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 32#32, .binop .i32 .add, .i32_const 40#32,
  .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 80#32,
  .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 88#32]

@[expose] def wf_214_s15 : List WInstr := [.binop .i32 .add, .local_get 3, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7,
  .i32_const 1#32, .store .i32 .w16 ⟨32, 1⟩, .local_get 7, .i64_const 0#64,
  .store .i64 .w64 ⟨96, 3⟩, .local_get 7, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩,
  .store .i64 .w64 ⟨64, 3⟩, .local_get 7, .local_get 1, .store .i32 .w32 ⟨56, 2⟩, .local_get 7,
  .local_get 8, .store .i64 .w64 ⟨48, 3⟩, .local_get 6, .local_get 7, .i32_const 32#32,
  .binop .i32 .add, .call 182, .drop, .block (.empty) (wf_214_s0), .block (.empty) (wf_214_s1),
  .block (.empty) (wf_214_s2), .block (.empty) (wf_214_s5), .block (.empty) (wf_214_s6),
  .block (.empty) (wf_214_s8), .block (.empty) (wf_214_s13), .local_get 7, .i32_const 192#32,
  .binop .i32 .add, .local_set 15, .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_214_s16 : List WInstr :=
  wf_214_s14 ++ wf_214_s15

@[expose] def wf_214 : WFunc where
  name := "wasm_fn_213"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_214_s16

@[expose] def funcsS31 : List WFunc := [wf_210, wf_211, wf_212, wf_213, wf_214]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS31
