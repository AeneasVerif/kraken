/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S38 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS38

open LeanQbe.T.Wasm

@[expose] def wf_258_s0 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .eq,
  .local_tee 5, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_258_s1 : List WInstr := [.block (.empty) (wf_258_s0), .local_get 4, .call 289,
  .local_set 6, .local_get 4, .eqz .i32, .br_if 0, .local_get 6, .i32_const 255#32,
  .local_get 4, .memory_fill]

@[expose] def wf_258_s2 : List WInstr := [.local_get 18, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 2, .br_if 0, .local_get 18, .local_get 13, .relop .i32 .ge_u, .br_if 4,
  .local_get 18, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 3, .br 1]

@[expose] def wf_258_s3 : List WInstr := [.block (.empty) (wf_258_s2), .local_get 14,
  .local_get 18, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 3, .relop .i32 .le_u,
  .br_if 3]

@[expose] def wf_258_s4 : List WInstr := [.local_get 16, .br_if 0, .block (.empty) (wf_258_s3),
  .local_get 15, .local_get 13, .local_get 3, .binop .i32 .add, .local_get 18, .local_get 2,
  .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 19, .br 1]

@[expose] def wf_258_s5 : List WInstr := [.local_get 11, .local_get 3, .local_get 2,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_tee 19, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20, .local_get 18, .relop .i32 .ge_s, .br_if 0,
  .local_get 19, .i32_const 1#32, .binop .i32 .add, .local_set 2, .br 1]

@[expose] def wf_258_s6 : List WInstr := [.block (.empty) (wf_258_s5), .local_get 19,
  .local_set 3, .local_get 18, .local_get 20, .relop .i32 .ge_s, .br_if 2]

@[expose] def wf_258_s7 : List WInstr := [.block (.empty) (wf_258_s6), .local_get 2,
  .local_get 3, .relop .i32 .lt_u, .br_if 0, .br 2]

@[expose] def wf_258_s8 : List WInstr := [.block (.empty) (wf_258_s4), .local_get 10,
  .local_get 11, .relop .i32 .eq, .br_if 1, .i32_const 0#32, .local_set 2, .local_get 12,
  .local_set 3, .loop (.empty) (wf_258_s7)]

@[expose] def wf_258_s9 : List WInstr := [.block (.empty) (wf_258_s8), .local_get 19,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 6, .local_get 19,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 17, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_258_s10 : List WInstr := [.local_get 8, .local_get 17, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 18,
  .block (.empty) (wf_258_s9), .local_get 17, .i32_const 1#32, .binop .i32 .add, .local_tee 17,
  .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_258_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 9, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 10, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 11, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 12, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 13,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 14, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 15, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .relop .i32 .eq, .local_set 16, .i32_const 0#32, .local_set 17, .loop (.empty) (wf_258_s10)]

@[expose] def wf_258_s12 : List WInstr := [.local_get 20, .eqz .i32, .br_if 0, .local_get 20,
  .call 292]

@[expose] def wf_258_s13 : List WInstr := [.local_get 7, .i32_const 1#32, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_get 20, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_258_s12), .local_get 0, .local_get 2, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 3, .call 289, .local_tee 20, .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 20,
  .local_get 3, .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩, .br 1]

@[expose] def wf_258_s14 : List WInstr := [.block (.empty) (wf_258_s13), .local_get 2,
  .eqz .i32, .br_if 1]

@[expose] def wf_258_s15 : List WInstr := [.local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 20, .i32_const 0#32, .local_get 3, .memory_fill]

@[expose] def wf_258_s16 : List WInstr := [.block (.empty) (wf_258_s14),
  .block (.empty) (wf_258_s15), .local_get 0, .local_get 20, .local_get 2, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_258_s17 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_258_s18 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_258_s19 : List WInstr := [.local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨64, 2⟩, .local_get 2, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_258_s17), .local_get 0, .local_get 4, .call 289, .local_tee 2,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 2, .local_get 4, .binop .i32 .add,
  .local_tee 19, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_set 20, .i32_const 0#32, .local_set 3, .block (.empty) (wf_258_s18), .local_get 0,
  .local_get 19, .store .i32 .w32 ⟨60, 2⟩, .local_get 5, .eqz .i32, .br_if 1, .br 2]

@[expose] def wf_258_s20 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 3, .br 2]

@[expose] def wf_258_s21 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_258_s22 : List WInstr := [.block (.empty) (wf_258_s19),
  .block (.empty) (wf_258_s20), .block (.empty) (wf_258_s21), .local_get 0, .local_get 2,
  .local_get 4, .binop .i32 .add, .store .i32 .w32 ⟨60, 2⟩]

@[expose] def wf_258_s23 : List WInstr := [.local_get 6, .local_get 2, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 17, .local_get 18, .i32_const 2#32, .binop .i32 .shl, .local_tee 18,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .binop .i32 .add, .local_get 11,
  .local_get 18, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .local_set 3]

@[expose] def wf_258_s24 : List WInstr := [.local_get 20, .local_get 2, .binop .i32 .add,
  .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_258_s23), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 2, .local_get 19, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 19, .br_if 0]

@[expose] def wf_258_s25 : List WInstr := [.block (.empty) (wf_258_s22), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 11, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .i32_const 0#32, .local_set 2, .local_get 7, .local_set 19, .i32_const 0#32,
  .local_set 3, .loop (.empty) (wf_258_s24)]

@[expose] def wf_258_s26 : List WInstr := [.local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 2, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .gt_u,
  .br_if 0, .local_get 2, .local_set 9, .br 1]

@[expose] def wf_258_s27 : List WInstr := [.block (.empty) (wf_258_s26), .local_get 0,
  .load .i32 .w32 false ⟨48, 2⟩, .local_set 19, .local_get 0, .local_get 2, .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 3, .call 303, .local_tee 9,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 9, .local_get 3, .binop .i32 .add,
  .local_tee 8, .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .local_get 9, .local_get 19,
  .local_get 2, .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩]

@[expose] def wf_258_s28 : List WInstr := [.local_get 18, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 19, .br_if 0, .i32_const 4294967295#32, .local_set 3, .local_get 18, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20, .relop .i32 .ge_u, .br_if 3, .local_get 18,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 11, .br 1]

@[expose] def wf_258_s29 : List WInstr := [.block (.empty) (wf_258_s28),
  .i32_const 4294967295#32, .local_set 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 18, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 11, .relop .i32 .le_u,
  .br_if 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 20]

@[expose] def wf_258_s30 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_258_s29), .local_get 2, .local_get 20, .local_get 11, .binop .i32 .add,
  .local_get 18, .local_get 19, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .br 1]

@[expose] def wf_258_s31 : List WInstr := [.local_get 11, .local_get 19, .local_get 2,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_tee 3, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20, .local_get 18, .relop .i32 .ge_s, .br_if 0,
  .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_set 2, .br 1]

@[expose] def wf_258_s32 : List WInstr := [.block (.empty) (wf_258_s31), .local_get 3,
  .local_set 19, .local_get 18, .local_get 20, .relop .i32 .ge_s, .br_if 3]

@[expose] def wf_258_s33 : List WInstr := [.block (.empty) (wf_258_s32), .local_get 2,
  .local_get 19, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_258_s34 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 11, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 11, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 19, .i32_const 0#32, .local_set 2, .loop (.empty) (wf_258_s33)]

@[expose] def wf_258_s35 : List WInstr := [.block (.empty) (wf_258_s30),
  .block (.empty) (wf_258_s34), .i32_const 4294967295#32, .local_set 3]

@[expose] def wf_258_s36 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 18, .br 1]

@[expose] def wf_258_s37 : List WInstr := [.local_get 19, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 18, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 18, .binop .i32 .add, .local_set 18, .br 1]

@[expose] def wf_258_s38 : List WInstr := [.block (.empty) (wf_258_s36),
  .block (.empty) (wf_258_s37), .local_get 19, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 18]

@[expose] def wf_258_s39 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 2, .local_get 8, .relop .i32 .ne, .br_if 0, .local_get 8, .local_get 9,
  .binop .i32 .sub, .local_tee 19, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0,
  .local_get 19, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 18, .i32_const 1#32,
  .binop .i32 .add, .local_set 2, .block (.empty) (wf_258_s38), .local_get 0, .local_get 9,
  .local_get 18, .local_get 2, .local_get 18, .local_get 2, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .call 303, .local_tee 9,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 9, .local_get 2, .binop .i32 .add,
  .local_tee 8, .store .i32 .w32 ⟨52, 2⟩, .local_get 9, .local_get 19, .binop .i32 .add,
  .local_set 2, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 16]

@[expose] def wf_258_s40 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 17, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 18, .block (.empty) (wf_258_s35),
  .block (.empty) (wf_258_s39), .local_get 2, .local_get 3, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .local_get 3, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 3, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩, .local_get 17, .i32_const 1#32, .binop .i32 .add,
  .local_tee 17, .local_get 16, .local_get 13, .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_258_s41 : List WInstr := [.local_get 6, .local_get 4, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 16, .local_get 2, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 13, .binop .i32 .add, .local_tee 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 17,
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ge_u, .br_if 0,
  .loop (.empty) (wf_258_s40)]

@[expose] def wf_258_s42 : List WInstr := [.block (.empty) (wf_258_s41), .local_get 4,
  .i32_const 1#32, .binop .i32 .add, .local_tee 4, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_258_s43 : List WInstr := [.local_get 3, .local_get 20, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_258_s44 : List WInstr := [.local_get 18, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 17, .binop .i32 .add, .local_set 3, .br 1]

@[expose] def wf_258_s45 : List WInstr := [.block (.empty) (wf_258_s43),
  .block (.empty) (wf_258_s44), .local_get 18, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 3]

@[expose] def wf_258_s46 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨76, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 3, .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 20, .binop .i32 .sub,
  .local_tee 18, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 18,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 17, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_258_s45), .local_get 0, .local_get 20, .local_get 3,
  .local_get 11, .local_get 3, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 3, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 0, .local_get 3, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 3, .local_get 18, .binop .i32 .add, .local_set 3]

@[expose] def wf_258_s47 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_get 2, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 2, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 19, .block (.empty) (wf_258_s46), .local_get 3, .local_get 19,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨72, 2⟩]

@[expose] def wf_258_s48 : List WInstr := [.block (.empty) (wf_258_s47), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 2, .local_get 7, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_258_s49 : List WInstr := [.local_get 5, .br_if 0, .i32_const 0#32,
  .local_set 4, .loop (.empty) (wf_258_s42), .i32_const 0#32, .local_set 2,
  .loop (.empty) (wf_258_s48)]

@[expose] def wf_258_s50 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_258_s51 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_set 4, .block (.empty) (wf_258_s1), .local_get 4, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 7, .block (.empty) (wf_258_s11), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_tee 20, .store .i32 .w32 ⟨36, 2⟩,
  .block (.empty) (wf_258_s16), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 2, .store .i32 .w32 ⟨60, 2⟩, .block (.empty) (wf_258_s25), .local_get 20,
  .local_get 4, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_258_s27), .block (.empty) (wf_258_s49), .block (.empty) (wf_258_s50)]

@[expose] def wf_258 : WFunc where
  name := "wasm_fn_257"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32]
  body := wf_258_s51

@[expose] def wf_259_s0 : List WInstr := [.local_get 7, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_259_s1 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_259_s2 : List WInstr := [.block (.empty) (wf_259_s0),
  .block (.empty) (wf_259_s1), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_259_s3 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .binop .i32 .sub,
  .local_tee 9, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_259_s2), .local_get 3, .local_get 8, .local_get 7,
  .local_get 11, .local_get 7, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 7, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 7, .local_get 9, .binop .i32 .add, .local_set 7]

@[expose] def wf_259_s4 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .block (.empty) (wf_259_s3),
  .local_get 7, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_259_s5 : List WInstr := [.local_get 5, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_259_s6 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_259_s7 : List WInstr := [.block (.empty) (wf_259_s5),
  .block (.empty) (wf_259_s6), .local_get 6, .i32_const 2#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_259_s8 : List WInstr := [.local_get 1, .local_get 5, .relop .i32 .ne, .br_if 0,
  .local_get 5, .local_get 4, .binop .i32 .sub, .local_tee 6, .i32_const 4294967288#32,
  .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 9,
  .i32_const 1#32, .binop .i32 .add, .local_set 1, .block (.empty) (wf_259_s7), .local_get 4,
  .local_get 9, .local_get 1, .local_get 9, .local_get 1, .relop .i32 .gt_u, .select,
  .i32_const 3#32, .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 4, .local_get 1,
  .binop .i32 .add, .local_set 5, .local_get 4, .local_get 6, .binop .i32 .add, .local_set 1]

@[expose] def wf_259_s9 : List WInstr := [.local_get 5, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 5, .br 1]

@[expose] def wf_259_s10 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 5, .br 1]

@[expose] def wf_259_s11 : List WInstr := [.block (.empty) (wf_259_s9),
  .block (.empty) (wf_259_s10), .local_get 9, .i32_const 2#32, .binop .i32 .shr_u, .local_set 5]

@[expose] def wf_259_s12 : List WInstr := [.local_get 1, .local_get 5, .relop .i32 .ne,
  .br_if 0, .local_get 5, .local_get 4, .binop .i32 .sub, .local_tee 9,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 11, .i32_const 1#32, .binop .i32 .add, .local_set 1,
  .block (.empty) (wf_259_s11), .local_get 4, .local_get 5, .local_get 1, .local_get 5,
  .local_get 1, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 1,
  .call 303, .local_tee 4, .local_get 1, .binop .i32 .add, .local_set 5, .local_get 4,
  .local_get 9, .binop .i32 .add, .local_set 1]

@[expose] def wf_259_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .br_if 0, .local_get 9, .extend_i32_u, .local_set 12, .block (.empty) (wf_259_s12),
  .local_get 1, .local_get 12, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 8#32,
  .binop .i32 .add, .local_set 1]

@[expose] def wf_259_s14 : List WInstr := [.block (.empty) (wf_259_s13), .local_get 7,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 7, .local_get 6,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6, .local_get 8, .relop .i32 .gt_u,
  .br_if 0]

@[expose] def wf_259_s15 : List WInstr := [.block (.empty) (wf_259_s4), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add, .local_tee 6,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 6, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 7, .extend_i32_u, .i64_const 4294967296#64, .binop .i64 .or, .local_set 12,
  .block (.empty) (wf_259_s8), .local_get 1, .local_get 12, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_set 1, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 7, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .relop .i32 .le_u, .br_if 0, .local_get 6, .i32_const 2#32, .binop .i32 .shl,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 7, .loop (.empty) (wf_259_s14)]

@[expose] def wf_259_s16 : List WInstr := [.local_get 1, .i32_const 4294967292#32,
  .binop .i32 .add, .local_set 6, .local_get 1, .i32_const 4294967288#32, .binop .i32 .add,
  .local_tee 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .block (.empty) (wf_259_s15),
  .local_get 4, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_259_s17 : List WInstr := [.local_get 1, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .i32_const 0#32, .i32_const 32#32,
  .call 303, .local_tee 4, .local_get 1, .extend_i32_u, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .local_set 1, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .local_set 5, .loop (.empty) (wf_259_s16), .local_get 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_259_s18 : List WInstr := [.block (.empty) (wf_259_s17)]

@[expose] def wf_259 : WFunc where
  name := "wasm_fn_258"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_259_s18

@[expose] def wf_260_s0 : List WInstr := [.local_get 6, .br_if 0, .local_get 5,
  .i32_const 255#32, .binop .i32 .and, .i32_const 2#32, .relop .i32 .ne, .br_if 0, .local_get 0,
  .local_get 1, .local_get 4, .i32_const 348#32, .binop .i32 .add, .call 264, .br 1]

@[expose] def wf_260_s1 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨332, 0⟩, .br_if 0,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 4, .load .i64 .w64 false ⟨336, 2⟩,
  .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_get 4,
  .i32_const 344#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_260_s2 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨164, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4, .call 167, .drop]

@[expose] def wf_260_s3 : List WInstr := [.block (.empty) (wf_260_s0), .local_get 4,
  .i32_const 168#32, .binop .i32 .add, .local_get 1, .local_get 4, .i32_const 348#32,
  .binop .i32 .add, .call 174, .block (.empty) (wf_260_s1), .local_get 4,
  .load .i32 .w32 false ⟨168, 2⟩, .local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨168, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .load .i64 .w64 false ⟨172, 2⟩, .local_set 7, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨172, 2⟩, .local_get 4, .local_get 7, .store .i64 .w64 ⟨4, 2⟩, .local_get 4,
  .local_get 4, .load .i64 .w64 false ⟨180, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨188, 2⟩, .local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨20, 2⟩, .local_get 4,
  .load .i64 .w64 false ⟨192, 2⟩, .local_set 7, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨192, 2⟩, .local_get 4, .local_get 7, .store .i64 .w64 ⟨24, 2⟩, .local_get 4,
  .local_get 4, .load .i64 .w64 false ⟨200, 2⟩, .store .i64 .w64 ⟨32, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨208, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨208, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨200, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨212, 2⟩,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨216, 2⟩,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨212, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨216, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨220, 2⟩]

@[expose] def wf_260_s4 : List WInstr := [.local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨52, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨224, 2⟩, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨228, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨224, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 4, .load .i32 .w32 false ⟨232, 2⟩, .local_set 2,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩, .local_get 4, .local_get 2,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨236, 2⟩,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨240, 2⟩,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨240, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨244, 2⟩, .local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨244, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨76, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨248, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨252, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨248, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨252, 2⟩, .local_get 4, .load .i32 .w32 false ⟨256, 2⟩, .local_set 2,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨256, 2⟩, .local_get 4, .local_get 2,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨260, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩]

@[expose] def wf_260_s5 : List WInstr := [.local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨264, 2⟩, .store .i32 .w32 ⟨96, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨260, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨264, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨268, 2⟩, .local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨268, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨272, 2⟩, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨276, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨272, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨276, 2⟩, .local_get 4, .load .i32 .w32 false ⟨280, 2⟩, .local_set 2,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨280, 2⟩, .local_get 4, .local_get 2,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨284, 2⟩,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨288, 2⟩,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨288, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨292, 2⟩, .local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨292, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨296, 2⟩, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨300, 2⟩, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨296, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨300, 2⟩, .local_get 4]

@[expose] def wf_260_s6 : List WInstr := [.load .i32 .w32 false ⟨304, 2⟩, .local_set 2,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨304, 2⟩, .local_get 4, .local_get 2,
  .store .i32 .w32 ⟨136, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨308, 2⟩,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨312, 2⟩,
  .store .i32 .w32 ⟨144, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨308, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨312, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨316, 2⟩, .local_set 2, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨316, 2⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨320, 2⟩, .store .i32 .w32 ⟨152, 2⟩,
  .local_get 4, .local_get 4, .load .i64 .w64 false ⟨324, 2⟩, .store .i64 .w64 ⟨156, 2⟩,
  .local_get 4, .i32_const 1#32, .store .i32 .w8 ⟨164, 0⟩, .local_get 3, .local_get 4,
  .call 175, .local_set 2, .block (.empty) (wf_260_s2), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨12, 2⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨8, 0⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .load .i32 .w8 false ⟨332, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .local_get 4, .i32_const 168#32, .binop .i32 .add, .call 167, .drop]

@[expose] def wf_260_s7 : List WInstr :=
  wf_260_s3 ++ wf_260_s4 ++ wf_260_s5 ++ wf_260_s6

@[expose] def wf_260_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 368#32, .binop .i32 .sub, .local_tee 4, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w8 false ⟨1, 0⟩,
  .local_set 5, .local_get 4, .local_get 2, .load .i32 .w8 false ⟨3, 0⟩, .i32_const 1#32,
  .binop .i32 .and, .local_tee 6, .store .i32 .w8 ⟨349, 0⟩, .local_get 4, .local_get 5,
  .store .i32 .w8 ⟨348, 0⟩, .local_get 4, .local_get 2, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨352, 2⟩, .local_get 4, .local_get 2, .load .i64 .w64 false ⟨16, 2⟩,
  .store .i64 .w64 ⟨360, 2⟩, .local_get 4, .local_get 2, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 2, .i32_const 2000000#32, .local_get 2, .i32_const 2000000#32, .relop .i32 .gt_u,
  .select, .store .i32 .w32 ⟨356, 2⟩, .block (.empty) (wf_260_s7), .local_get 4,
  .i32_const 368#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_260 : WFunc where
  name := "wasm_fn_259"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i64, .i32]
  body := wf_260_s8

@[expose] def wf_261_s0 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨92, 2⟩,
  .local_tee 10, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .local_get 10, .wrap_i64,
  .binop .i32 .add, .local_tee 1, .br_if 0, .i32_const 0#32, .local_set 1, .i32_const 0#32,
  .local_set 2, .br 1]

@[expose] def wf_261_s1 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .local_get 1, .memory_fill]

@[expose] def wf_261_s2 : List WInstr := [.block (.empty) (wf_261_s0), .local_get 1, .call 289,
  .local_set 2, .block (.empty) (wf_261_s1), .local_get 2, .local_get 1, .binop .i32 .add,
  .local_set 1]

@[expose] def wf_261_s3 : List WInstr := [.local_get 8, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 2, .i32_const 104#32, .binop .i32 .add, .local_set 4,
  .block (.empty) (wf_261_s2), .local_get 0, .local_get 4, .store .i32 .w32 ⟨268, 2⟩,
  .local_get 0, .local_get 1, .store .i32 .w32 ⟨264, 2⟩, .local_get 0, .local_get 1,
  .store .i32 .w32 ⟨260, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨256, 2⟩,
  .local_get 0, .local_get 10, .store .i64 .w64 ⟨248, 3⟩, .i32_const 1#32, .local_set 4, .br 1]

@[expose] def wf_261_s4 : List WInstr := [.block (.empty) (wf_261_s3), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨248, 0⟩]

@[expose] def wf_261_s5 : List WInstr := [.local_get 0, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 0,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_261_s6 : List WInstr := [.block (.empty) (wf_261_s5), .local_get 0,
  .i32_const 64#32, .binop .i32 .add, .local_tee 0, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_261_s7 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 0, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_261_s6), .local_get 6, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 0]

@[expose] def wf_261_s8 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_261_s9 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨156, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s10 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨144, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s11 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨132, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s12 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨120, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s13 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨108, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s14 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s15 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_261_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 11, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 11,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 176#32, .binop .i32 .sub, .local_tee 6, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 7, .local_get 3, .load .i32 .w8 false ⟨2, 0⟩, .local_set 8, .local_get 6,
  .i32_const 72#32, .binop .i32 .add, .local_get 1, .local_get 2, .local_get 3,
  .load .i32 .w8 false ⟨0, 0⟩, .local_tee 9, .local_get 4, .local_set 12, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .local_get 12, .store .i32 .w32 ⟨0, 2⟩,
  .call 265, .i32_const 1020#32, .local_get 11, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .call 186,
  .local_get 6, .i32_const 56#32, .binop .i32 .add, .local_get 1, .i32_const 152#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6,
  .i32_const 48#32, .binop .i32 .add, .local_get 1, .i32_const 144#32, .binop .i32 .add]

@[expose] def wf_261_s17 : List WInstr := [.load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 40#32, .binop .i32 .add, .local_get 1,
  .i32_const 136#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .local_get 1, .load .i64 .w64 false ⟨128, 3⟩, .store .i64 .w64 ⟨32, 3⟩,
  .local_get 6, .local_get 1, .load .i64 .w64 false ⟨92, 2⟩, .local_tee 10,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .local_get 10, .store .i64 .w64 ⟨8, 3⟩, .local_get 0,
  .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_get 6, .call 82, .local_get 0,
  .local_get 6, .load .i32 .w8 false ⟨72, 0⟩, .store .i32 .w8 ⟨144, 0⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨76, 2⟩, .store .i64 .w64 ⟨148, 2⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨84, 2⟩, .store .i64 .w64 ⟨156, 2⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨92, 2⟩, .store .i64 .w64 ⟨164, 2⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨100, 2⟩, .store .i64 .w64 ⟨172, 2⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨108, 2⟩, .store .i64 .w64 ⟨180, 2⟩, .local_get 0,
  .local_get 6, .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨188, 2⟩, .local_get 6,
  .i64_const 0#64, .store .i64 .w64 ⟨84, 2⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨92, 2⟩, .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨100, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨108, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨120, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨124, 2⟩,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 0]

@[expose] def wf_261_s18 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨128, 2⟩,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨132, 2⟩,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨136, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨140, 2⟩,
  .store .i32 .w32 ⟨212, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨136, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨144, 2⟩,
  .store .i32 .w32 ⟨216, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨148, 2⟩,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨152, 2⟩,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨148, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨152, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨156, 2⟩,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨160, 2⟩,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨164, 2⟩,
  .store .i32 .w32 ⟨236, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨160, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨164, 2⟩, .local_get 0, .local_get 6, .load .i64 .w64 false ⟨168, 2⟩,
  .store .i64 .w64 ⟨240, 3⟩, .block (.empty) (wf_261_s4)]

@[expose] def wf_261_s19 : List WInstr := [.local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨276, 2⟩, .local_get 0, .local_get 4, .store .i32 .w8 ⟨272, 0⟩, .local_get 0,
  .local_get 5, .store .i32 .w32 ⟨296, 2⟩, .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨292, 2⟩, .local_get 0, .local_get 9, .store .i32 .w8 ⟨288, 0⟩, .local_get 0,
  .i32_const 284#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 3, .load .i32 .w8 false ⟨28, 0⟩, .store .i32 .w8 ⟨300, 0⟩,
  .block (.empty) (wf_261_s7), .block (.empty) (wf_261_s8), .block (.empty) (wf_261_s9),
  .block (.empty) (wf_261_s10), .block (.empty) (wf_261_s11), .block (.empty) (wf_261_s12),
  .block (.empty) (wf_261_s13), .block (.empty) (wf_261_s14), .block (.empty) (wf_261_s15),
  .local_get 6, .i32_const 176#32, .binop .i32 .add, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_261_s20 : List WInstr :=
  wf_261_s16 ++ wf_261_s17 ++ wf_261_s18 ++ wf_261_s19

@[expose] def wf_261 : WFunc where
  name := "wasm_fn_260"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32]
  body := wf_261_s20

@[expose] def wf_262_s0 : List WInstr := [.local_get 6, .i32_const 1#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_262_s1 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨288, 0⟩, .br_if 0,
  .i32_const 0#32, .local_set 4, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .binop .i32 .add, .local_tee 5, .eqz .i32, .br_if 0,
  .local_get 3, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨212, 2⟩, .local_get 3, .local_get 4, .local_get 6,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨220, 2⟩, .local_get 4, .local_set 6,
  .loop (.empty) (wf_262_s0), .local_get 3, .local_get 7, .store .i32 .w32 ⟨216, 2⟩]

@[expose] def wf_262_s2 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨200, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_262_s3 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_262_s4 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 224#32, .binop .i32 .sub, .local_tee 3, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨212, 2⟩,
  .i32_const 0#32, .local_set 4, .block (.empty) (wf_262_s1), .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨200, 2⟩,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .local_get 2, .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 16#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 3, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 3, .local_get 1, .load .i64 .w64 false ⟨8, 2⟩, .local_tee 8,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 8, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .i32_const 48#32, .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .local_get 3, .call 81, .local_get 0, .local_get 1, .local_get 2, .local_get 3,
  .i32_const 212#32, .binop .i32 .add, .local_get 3, .i32_const 200#32, .binop .i32 .add,
  .local_get 3]

@[expose] def wf_262_s5 : List WInstr := [.i32_const 48#32, .binop .i32 .add, .local_set 11,
  .local_set 10, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 11, .store .i32 .w32 ⟨8, 2⟩,
  .call 266, .i32_const 1020#32, .local_get 9, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 48#32, .binop .i32 .add, .call 194, .drop,
  .block (.empty) (wf_262_s2), .block (.empty) (wf_262_s3), .local_get 3, .i32_const 224#32,
  .binop .i32 .add, .local_set 9, .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_262_s6 : List WInstr :=
  wf_262_s4 ++ wf_262_s5

@[expose] def wf_262 : WFunc where
  name := "wasm_fn_261"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32]
  body := wf_262_s6

@[expose] def wf_263_s0 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨76, 2⟩,
  .eqz .i32, .br_if 0, .local_get 0, .i32_const 3#32, .store .i32 .w8 ⟨24, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨20, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨156, 2⟩, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .br 1]

@[expose] def wf_263_s1 : List WInstr := [.i32_const 145#32, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .i32_const 0#32, .i32_const 145#32, .memory_fill]

@[expose] def wf_263_s2 : List WInstr := [.i32_const 101#32, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 164#32, .binop .i32 .add, .i32_const 0#32, .i32_const 101#32, .memory_fill]

@[expose] def wf_263_s3 : List WInstr := [.local_get 5, .load .i32 .w8 false ⟨12, 0⟩, .br_if 0,
  .local_get 0, .i32_const 2#32, .store .i32 .w8 ⟨24, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨20, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 0,
  .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .local_get 2, .load .i32 .w32 false ⟨156, 2⟩,
  .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩, .br 1]

@[expose] def wf_263_s4 : List WInstr := [.block (.empty) (wf_263_s3), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨28, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨24, 0⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨20, 0⟩, .local_get 0,
  .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 5, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .local_get 2, .load .i32 .w32 false ⟨156, 2⟩,
  .binop .i32 .add, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl, .local_get 3,
  .load .i64 .w32 false ⟨12, 2⟩, .binop .i64 .or, .store .i64 .w64 ⟨12, 2⟩, .local_get 5,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 1#32, .br_if 0, .i32_const 0#32, .call 292]

@[expose] def wf_263_s5 : List WInstr := [.block (.empty) (wf_263_s0), .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩, .local_get 4, .load .i32 .w32 false ⟨280, 2⟩,
  .local_set 6, .local_get 4, .load .i32 .w32 false ⟨276, 2⟩, .local_set 7, .local_get 4,
  .i64_const 0#64, .store .i64 .w64 ⟨276, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w8 ⟨288, 0⟩, .block (.empty) (wf_263_s1), .block (.empty) (wf_263_s2),
  .local_get 5, .i32_const 300#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨292, 2⟩, .local_get 4, .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .call 228, .drop, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .call 218, .drop, .local_get 5, .local_get 6, .local_get 7,
  .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨40, 2⟩, .local_get 5,
  .local_get 7, .store .i32 .w32 ⟨36, 2⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨16, 2⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨44, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨24, 2⟩, .local_get 5, .local_get 2,
  .load .i32 .w32 false ⟨92, 2⟩, .local_tee 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 5,
  .local_get 2, .load .i32 .w32 false ⟨96, 2⟩, .local_get 4, .binop .i32 .sub, .i32_const 4#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨32, 2⟩, .local_get 5, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .call 147, .block (.empty) (wf_263_s4), .local_get 7, .eqz .i32]

@[expose] def wf_263_s6 : List WInstr := [.br_if 0, .local_get 7, .call 292]

@[expose] def wf_263_s7 : List WInstr :=
  wf_263_s5 ++ wf_263_s6

@[expose] def wf_263_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 8, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 304#32, .binop .i32 .sub, .local_tee 5, .local_set 8,
  .i32_const 1020#32, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_263_s7),
  .local_get 5, .i32_const 304#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_263 : WFunc where
  name := "wasm_fn_262"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_263_s8

@[expose] def funcsS38 : List WFunc := [wf_258, wf_259, wf_260, wf_261, wf_262, wf_263]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS38
