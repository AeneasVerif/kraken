/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S25 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS25

open LeanQbe.T.Wasm

@[expose] def wf_171_s0 : List WInstr := [.local_get 15, .local_get 8, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 15, .br 1]

@[expose] def wf_171_s1 : List WInstr := [.local_get 19, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 15, .br 1]

@[expose] def wf_171_s2 : List WInstr := [.block (.empty) (wf_171_s0),
  .block (.empty) (wf_171_s1), .local_get 19, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 15]

@[expose] def wf_171_s3 : List WInstr := [.local_get 11, .local_get 15, .relop .i32 .ne,
  .br_if 0, .local_get 15, .local_get 8, .binop .i32 .sub, .local_tee 19,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 19, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32, .binop .i32 .add, .local_set 11,
  .block (.empty) (wf_171_s2), .local_get 8, .local_get 15, .local_get 11, .local_get 15,
  .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 11,
  .call 303, .local_tee 8, .local_get 11, .binop .i32 .add, .local_set 15, .local_get 8,
  .local_get 19, .binop .i32 .add, .local_set 11]

@[expose] def wf_171_s4 : List WInstr := [.local_get 9, .local_get 10, .binop .i32 .sub,
  .local_tee 18, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 9,
  .local_set 16, .br 1]

@[expose] def wf_171_s5 : List WInstr := [.local_get 9, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_171_s6 : List WInstr := [.local_get 18, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 19, .i32_const 1#32, .binop .i32 .shr_u, .local_get 19, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_171_s7 : List WInstr := [.block (.empty) (wf_171_s5),
  .block (.empty) (wf_171_s6), .local_get 18, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_171_s8 : List WInstr := [.local_get 9, .local_get 16, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_171_s4), .local_get 18, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 19, .i32_const 1#32, .binop .i32 .add, .local_set 16, .block (.empty) (wf_171_s7),
  .local_get 10, .local_get 9, .local_get 16, .local_get 9, .local_get 16, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 9, .call 303, .local_tee 10,
  .local_get 9, .binop .i32 .add, .local_set 16, .local_get 10, .local_get 18, .binop .i32 .add,
  .local_set 9]

@[expose] def wf_171_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 17, .local_get 1, .local_get 14, .binop .i32 .add, .local_tee 18,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_171_s3),
  .local_get 11, .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 18,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 17, .block (.empty) (wf_171_s8), .local_get 11,
  .i32_const 4#32, .binop .i32 .add, .local_set 11, .local_get 9, .local_get 17,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_set 9]

@[expose] def wf_171_s10 : List WInstr := [.block (.empty) (wf_171_s9), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 13, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 13, .br_if 0]

@[expose] def wf_171_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 12, .load .i32 .w32 false ⟨40, 2⟩, .local_get 12, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 1, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 13, .i32_const 1#32,
  .binop .i32 .shr_u, .local_tee 13, .i32_const 2#32, .binop .i32 .shl, .local_set 14,
  .i32_const 0#32, .local_set 15, .i32_const 0#32, .local_set 11, .i32_const 0#32,
  .local_set 10, .i32_const 0#32, .local_set 9, .i32_const 0#32, .local_set 16, .i32_const 0#32,
  .local_set 8, .loop (.empty) (wf_171_s10)]

@[expose] def wf_171_s12 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 2#32, .local_get 1, .memory_fill]

@[expose] def wf_171_s13 : List WInstr := [.local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 0, .local_get 1, .call 289, .local_tee 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 7, .local_get 1, .binop .i32 .add,
  .local_tee 13, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_171_s12), .local_get 0,
  .local_get 13, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_171_s14 : List WInstr := [.local_get 12, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 17, .local_get 13, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0, .i32_const 2#32, .local_set 18, .br 1]

@[expose] def wf_171_s15 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 17, .local_get 11,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .i32_const 2#32, .local_set 18, .br 2]

@[expose] def wf_171_s16 : List WInstr := [.block (.empty) (wf_171_s15), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 9, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_171_s17 : List WInstr := [.local_get 16, .local_get 13, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .block (.empty) (wf_171_s14), .local_get 12,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 1, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 9, .eqz .i32,
  .br_if 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .local_set 9, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .loop (.empty) (wf_171_s16)]

@[expose] def wf_171_s18 : List WInstr := [.local_get 14, .local_get 13, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 18,
  .block (.empty) (wf_171_s17), .local_get 7, .local_get 5, .local_get 13, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_get 6, .binop .i32 .add, .local_get 1,
  .local_get 1, .i32_const 0#32, .relop .i32 .lt_s, .select, .binop .i32 .add, .local_get 18,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_171_s19 : List WInstr := [.block (.empty) (wf_171_s18), .local_get 13,
  .i32_const 1#32, .binop .i32 .add, .local_tee 13, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_171_s20 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 4, .local_get 2, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 21, .local_get 19,
  .select, .local_get 20, .local_get 0, .local_get 19, .select, .local_tee 14, .binop .i32 .sub,
  .local_tee 15, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .i32_const 1#32, .local_set 13,
  .loop (.empty) (wf_171_s19)]

@[expose] def wf_171_s21 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32,
  .br_if 0, .local_get 9, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 7, .local_get 11,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 17, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_get 6, .binop .i32 .add, .local_get 17, .local_get 17, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_171_s22 : List WInstr := [.block (.empty) (wf_171_s21), .local_get 1,
  .i32_const 1#32, .binop .i32 .add, .local_set 1, .local_get 9, .i32_const 1#32,
  .binop .i32 .add, .local_set 9, .local_get 11, .i32_const 4#32, .binop .i32 .add,
  .local_set 11, .local_get 13, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 13,
  .br_if 0]

@[expose] def wf_171_s23 : List WInstr := [.local_get 21, .local_get 4, .local_get 19, .select,
  .local_tee 13, .local_get 16, .binop .i32 .sub, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 16, .i32_const 1#32, .binop .i32 .add, .local_set 1, .local_get 14,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .local_set 11, .local_get 16, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_get 13, .binop .i32 .add, .local_set 13, .loop (.empty) (wf_171_s22)]

@[expose] def wf_171_s24 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_171_s25 : List WInstr := [.local_get 20, .eqz .i32, .br_if 0, .local_get 20,
  .call 292]

@[expose] def wf_171_s26 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 10,
  .call 292]

@[expose] def wf_171_s27 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_171_s28 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 2, .local_set 22, .i32_const 1020#32,
  .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i64 .w64 false ⟨12, 2⟩,
  .local_tee 3, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 5, .local_get 3, .wrap_i64, .local_set 6,
  .i32_const 0#32, .local_set 7, .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 9,
  .i32_const 0#32, .local_set 10, .i32_const 0#32, .local_set 11, .block (.empty) (wf_171_s11),
  .local_get 2, .local_get 8, .store .i32 .w32 ⟨40, 2⟩, .local_get 2, .local_get 11,
  .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 2, .local_get 2, .load .i64 .w64 false ⟨40, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 2, .i32_const 48#32, .binop .i32 .add, .local_get 12, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .call 178, .local_get 2, .local_get 10,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 2, .local_get 9, .local_get 10, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 24#32,
  .binop .i32 .add, .local_get 12, .local_get 2, .call 178, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32]

@[expose] def wf_171_s29 : List WInstr := [.binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨36, 2⟩, .local_set 9,
  .local_get 2, .load .i32 .w32 false ⟨60, 2⟩, .local_set 11, .block (.empty) (wf_171_s13),
  .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 0, .local_get 2,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 20, .local_get 11, .local_get 9, .relop .i32 .lt_u,
  .local_tee 19, .select, .local_set 16, .block (.empty) (wf_171_s20),
  .block (.empty) (wf_171_s23), .block (.empty) (wf_171_s24), .block (.empty) (wf_171_s25),
  .block (.empty) (wf_171_s26), .block (.empty) (wf_171_s27), .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .local_set 22, .i32_const 1020#32, .local_get 22, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_171_s30 : List WInstr :=
  wf_171_s28 ++ wf_171_s29

@[expose] def wf_171 : WFunc where
  name := "wasm_fn_170"
  typeIdx := 4
  locals := [.i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_171_s30

@[expose] def wf_172_s0 : List WInstr := [.local_get 1, .i32_const 112#32, .binop .i32 .mul,
  .local_tee 1, .local_get 1, .i32_const 4294967184#32, .binop .i32 .add, .i32_const 112#32,
  .binop .i32 .rem_u, .binop .i32 .sub, .local_tee 7, .eqz .i32, .br_if 0, .local_get 8,
  .i32_const 0#32, .local_get 7, .memory_fill]

@[expose] def wf_172_s1 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨12, 2⟩,
  .local_tee 6, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .local_get 6, .wrap_i64,
  .binop .i32 .add, .local_tee 1, .eqz .i32, .br_if 0, .local_get 0, .local_get 1,
  .i32_const 4#32, .local_get 1, .i32_const 4#32, .relop .i32 .gt_u, .select, .i32_const 112#32,
  .binop .i32 .mul, .local_tee 7, .call 289, .local_tee 8, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 8, .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .block (.empty) (wf_172_s0), .local_get 0, .local_get 8, .local_get 1, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_172_s2 : List WInstr := [.local_get 2, .local_get 6, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 2, .local_get 4, .store .i64 .w64 ⟨24, 3⟩, .local_get 2, .local_get 4,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .local_get 6, .store .i64 .w64 ⟨0, 3⟩, .local_get 1,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_get 2, .local_get 3, .local_get 0,
  .local_set 10, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .call 179, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .local_tee 1, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_172_s3 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_172_s2)]

@[expose] def wf_172_s4 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 3, .local_get 1, .load .i64 .w64 false ⟨4, 2⟩,
  .local_set 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .block (.empty) (wf_172_s1), .block (.empty) (wf_172_s3), .local_get 2, .i32_const 32#32,
  .binop .i32 .add, .local_set 9, .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_172 : WFunc where
  name := "wasm_fn_171"
  typeIdx := 4
  locals := [.i32, .i32, .i64, .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_172_s4

@[expose] def wf_173_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨92, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_173_s1 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_173_s2 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_173_s3 : List WInstr := [.local_get 4, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 4,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .eqz .i32,
  .br_if 0, .local_get 6, .call 292]

@[expose] def wf_173_s4 : List WInstr := [.block (.empty) (wf_173_s3), .local_get 4,
  .i32_const 64#32, .binop .i32 .add, .local_tee 4, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_173_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .local_get 2, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_173_s4), .local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 4]

@[expose] def wf_173_s6 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_173_s7 : List WInstr := [.block (.empty) (wf_173_s0),
  .block (.empty) (wf_173_s1), .block (.empty) (wf_173_s2), .block (.empty) (wf_173_s5),
  .block (.empty) (wf_173_s6), .local_get 2, .i32_const 112#32, .binop .i32 .add, .local_tee 2,
  .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_173_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_173_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_173_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_173_s10 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_173_s8), .block (.empty) (wf_173_s9), .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_173_s11 : List WInstr := [.block (.empty) (wf_173_s10), .local_get 0]

@[expose] def wf_173 : WFunc where
  name := "wasm_fn_172"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_173_s11

@[expose] def wf_174_s0 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 9, .br 1]

@[expose] def wf_174_s1 : List WInstr := [.local_get 13, .eqz .i32, .br_if 0, .local_get 15,
  .local_get 14, .local_get 13, .memory_copy]

@[expose] def wf_174_s2 : List WInstr := [.local_get 4, .i32_const 72#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .local_get 4, .i32_const 68#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .relop .i32 .eq, .br_if 0, .local_get 11,
  .local_get 13, .local_get 14, .binop .i32 .sub, .local_tee 13, .call 289, .local_tee 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i32_const 76#32, .binop .i32 .add, .local_get 15, .local_get 13, .binop .i32 .add,
  .local_tee 12, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_174_s1), .local_get 11,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_174_s3 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 13,
  .local_get 15, .local_get 11, .memory_copy]

@[expose] def wf_174_s4 : List WInstr := [.local_get 4, .i32_const 84#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 4, .i32_const 80#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 15, .relop .i32 .eq, .br_if 0, .local_get 6,
  .i32_const 84#32, .binop .i32 .add, .local_tee 16, .local_get 11, .local_get 15,
  .binop .i32 .sub, .local_tee 11, .call 289, .local_tee 13, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 14, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 13,
  .local_get 11, .binop .i32 .add, .local_tee 14, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_174_s3), .local_get 16, .local_get 14, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_174_s5 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 11, .local_get 6, .memory_copy]

@[expose] def wf_174_s6 : List WInstr := [.local_get 4, .i32_const 96#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .local_get 4, .i32_const 92#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .eq, .br_if 0, .local_get 6,
  .i32_const 96#32, .binop .i32 .add, .local_tee 12, .local_get 14, .local_get 11,
  .binop .i32 .sub, .local_tee 6, .call 289, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 13, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .local_get 4,
  .local_get 6, .binop .i32 .add, .local_tee 13, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_174_s5), .local_get 12, .local_get 13, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_174_s7 : List WInstr := [.local_get 5, .local_get 10, .binop .i32 .add,
  .local_tee 4, .load .i32 .w16 false ⟨0, 1⟩, .local_set 11, .local_get 9, .local_get 10,
  .binop .i32 .add, .local_tee 6, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .local_get 11, .store .i32 .w16 ⟨0, 1⟩, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .local_tee 11, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 11, .local_get 4, .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .call 186,
  .local_get 6, .i32_const 56#32, .binop .i32 .add, .local_get 4, .i32_const 56#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6,
  .i32_const 48#32, .binop .i32 .add, .local_get 4, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 40#32,
  .binop .i32 .add, .local_get 4, .i32_const 40#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 32#32,
  .binop .i32 .add, .local_get 4, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 68#32,
  .binop .i32 .add, .local_tee 12, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i32_const 72#32, .binop .i32 .add, .local_tee 11, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 64#32, .binop .i32 .add]

@[expose] def wf_174_s8 : List WInstr := [.local_get 4, .i32_const 64#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_174_s2),
  .local_get 6, .i32_const 80#32, .binop .i32 .add, .local_tee 14, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 88#32, .binop .i32 .add, .local_tee 12,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_174_s4), .local_get 6,
  .i32_const 92#32, .binop .i32 .add, .local_tee 13, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 100#32, .binop .i32 .add, .local_tee 15, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_174_s6), .local_get 10, .i32_const 112#32,
  .binop .i32 .add, .local_set 10, .local_get 7, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 7, .br_if 0]

@[expose] def wf_174_s9 : List WInstr :=
  wf_174_s7 ++ wf_174_s8

@[expose] def wf_174_s10 : List WInstr := [.block (.empty) (wf_174_s0), .local_get 3,
  .local_get 6, .call 289, .local_tee 9, .store .i32 .w32 ⟨296, 2⟩, .local_get 3, .local_get 9,
  .store .i32 .w32 ⟨292, 2⟩, .local_get 3, .local_get 9, .local_get 6, .binop .i32 .add,
  .local_tee 8, .store .i32 .w32 ⟨300, 2⟩, .i32_const 0#32, .local_set 10,
  .loop (.empty) (wf_174_s9), .local_get 3, .local_get 8, .store .i32 .w32 ⟨296, 2⟩]

@[expose] def wf_174_s11 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨176, 0⟩,
  .br_if 0, .i32_const 0#32, .local_set 6, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 3, .load .i64 .w64 false ⟨180, 2⟩,
  .store .i64 .w64 ⟨168, 2⟩, .local_get 0, .i32_const 176#32, .binop .i32 .add, .local_get 3,
  .i32_const 188#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_174_s12 : List WInstr := [.block (.empty) (wf_174_s11), .local_get 3,
  .i32_const 12#32, .binop .i32 .add, .local_get 1, .local_get 3, .i32_const 292#32,
  .binop .i32 .add, .local_get 3, .i32_const 256#32, .binop .i32 .add, .local_get 3,
  .i32_const 244#32, .binop .i32 .add, .local_get 3, .i32_const 224#32, .binop .i32 .add,
  .local_set 20, .local_set 19, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 18,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 18,
  .local_get 20, .store .i32 .w32 ⟨8, 2⟩, .call 188, .i32_const 1020#32, .local_get 18,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨36, 2⟩, .store .i64 .w64 ⟨24, 2⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨44, 2⟩, .store .i64 .w64 ⟨32, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨12, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨36, 2⟩, .local_get 3, .i32_const 0#32]

@[expose] def wf_174_s13 : List WInstr := [.store .i32 .w32 ⟨52, 2⟩, .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨72, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 3]

@[expose] def wf_174_s14 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨104, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨108, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨112, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨108, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨116, 2⟩,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨120, 2⟩,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨124, 2⟩,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨128, 2⟩,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨132, 2⟩,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨136, 2⟩,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨136, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨140, 2⟩,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨144, 2⟩,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 0]

@[expose] def wf_174_s15 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨148, 2⟩,
  .store .i32 .w32 ⟨136, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨144, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨152, 2⟩,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨156, 2⟩,
  .store .i32 .w32 ⟨144, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨160, 2⟩,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨152, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨156, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨164, 2⟩,
  .store .i32 .w32 ⟨152, 2⟩, .local_get 3, .load .i64 .w64 false ⟨168, 2⟩, .local_set 17,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨172, 2⟩, .i32_const 1#32, .local_set 6,
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨168, 0⟩, .local_get 0, .local_get 17,
  .store .i64 .w64 ⟨156, 2⟩, .local_get 3, .i32_const 12#32, .binop .i32 .add, .call 167, .drop]

@[expose] def wf_174_s16 : List WInstr :=
  wf_174_s12 ++ wf_174_s13 ++ wf_174_s14 ++ wf_174_s15

@[expose] def wf_174_s17 : List WInstr := [.local_get 6, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_174_s18 : List WInstr := [.block (.empty) (wf_174_s17), .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .local_tee 6, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_174_s19 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨244, 2⟩,
  .local_tee 6, .local_get 3, .load .i32 .w32 false ⟨248, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_174_s18), .local_get 3, .load .i32 .w32 false ⟨244, 2⟩,
  .local_set 6]

@[expose] def wf_174_s20 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_174_s21 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨280, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_174_s22 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨268, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_174_s23 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨256, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_174_s24 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 304#32, .binop .i32 .sub, .local_tee 3, .local_set 18, .i32_const 1020#32,
  .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨300, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨292, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨164, 2⟩, .local_tee 4, .local_get 1,
  .load .i32 .w32 false ⟨160, 2⟩, .local_tee 5, .binop .i32 .sub, .local_tee 6,
  .i32_const 112#32, .binop .i32 .div_s, .local_set 7, .block (.empty) (wf_174_s10),
  .local_get 3, .i32_const 288#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 280#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 272#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 264#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨256, 3⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨252, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨244, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨240, 2⟩, .local_get 3, .local_get 2, .load .i64 .w64 false ⟨4, 2⟩,
  .store .i64 .w64 ⟨224, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨112, 2⟩, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨236, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 3, .local_get 1]

@[expose] def wf_174_s25 : List WInstr := [.load .i64 .w64 false ⟨92, 2⟩,
  .store .i64 .w64 ⟨200, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 6, .store .i32 .w32 ⟨212, 2⟩, .local_get 3, .local_get 9,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 3, .local_get 8, .local_get 9, .binop .i32 .sub,
  .i32_const 112#32, .binop .i32 .div_s, .store .i32 .w32 ⟨196, 2⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨84, 2⟩, .local_get 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨216, 2⟩, .local_get 3, .i32_const 176#32,
  .binop .i32 .add, .local_get 1, .local_get 2, .local_get 3, .i32_const 192#32,
  .binop .i32 .add, .local_get 3, .i32_const 292#32, .binop .i32 .add, .local_get 3,
  .i32_const 256#32, .binop .i32 .add, .local_get 3, .i32_const 244#32, .binop .i32 .add,
  .local_get 3, .i32_const 224#32, .binop .i32 .add, .local_set 22, .local_set 21,
  .local_set 20, .local_set 19, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 18,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 18,
  .local_get 20, .store .i32 .w32 ⟨8, 2⟩, .local_get 18, .local_get 21,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 18, .local_get 22, .store .i32 .w32 ⟨24, 2⟩, .call 187,
  .i32_const 1020#32, .local_get 18, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_174_s16), .local_get 0]

@[expose] def wf_174_s26 : List WInstr := [.local_get 6, .store .i32 .w8 ⟨164, 0⟩,
  .block (.empty) (wf_174_s19), .block (.empty) (wf_174_s20), .block (.empty) (wf_174_s21),
  .block (.empty) (wf_174_s22), .block (.empty) (wf_174_s23), .local_get 3, .i32_const 292#32,
  .binop .i32 .add, .call 168, .drop, .local_get 3, .i32_const 304#32, .binop .i32 .add,
  .local_set 18, .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_174_s27 : List WInstr :=
  wf_174_s24 ++ wf_174_s25 ++ wf_174_s26

@[expose] def wf_174 : WFunc where
  name := "wasm_fn_173"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i64, .i32, .i32, .i32, .i32, .i32]
  body := wf_174_s27

@[expose] def wf_175_s0 : List WInstr := [.local_get 2, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_175_s1 : List WInstr := [.block (.empty) (wf_175_s0), .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_tee 2, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_175_s2 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨92, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨96, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_175_s1), .local_get 3, .load .i32 .w32 false ⟨92, 2⟩,
  .local_set 2]

@[expose] def wf_175_s3 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_175_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨104, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_175_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_175_s6 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨128, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_175_s7 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨140, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_175_s8 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .local_get 1, .call 173, .local_tee 3, .i32_const 12#32,
  .binop .i32 .add, .local_get 1, .i32_const 12#32, .binop .i32 .add, .call 189, .drop,
  .block (.empty) (wf_175_s2), .block (.empty) (wf_175_s3), .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨92, 2⟩, .store .i64 .w64 ⟨92, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨92, 2⟩,
  .block (.empty) (wf_175_s4), .local_get 3, .local_get 1, .load .i64 .w64 false ⟨104, 2⟩,
  .store .i64 .w64 ⟨104, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨104, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩, .block (.empty) (wf_175_s5),
  .local_get 3, .local_get 1, .load .i64 .w64 false ⟨116, 2⟩, .store .i64 .w64 ⟨116, 2⟩,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨116, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨124, 2⟩, .block (.empty) (wf_175_s6), .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨136, 2⟩, .store .i32 .w32 ⟨136, 2⟩, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨128, 2⟩, .store .i64 .w64 ⟨128, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨136, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨128, 2⟩,
  .block (.empty) (wf_175_s7), .local_get 3, .local_get 1]

@[expose] def wf_175_s9 : List WInstr := [.load .i64 .w64 false ⟨148, 2⟩,
  .store .i64 .w64 ⟨148, 2⟩, .local_get 3, .local_get 1, .load .i64 .w64 false ⟨140, 2⟩,
  .store .i64 .w64 ⟨140, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨140, 2⟩, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨156, 2⟩, .store .i64 .w64 ⟨156, 2⟩, .local_get 0, .return_]

@[expose] def wf_175_s10 : List WInstr :=
  wf_175_s8 ++ wf_175_s9

@[expose] def wf_175_s11 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨164, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_175_s10), .local_get 0,
  .local_get 1, .call 190, .drop, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨164, 0⟩,
  .local_get 0, .return_]

@[expose] def wf_175_s12 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w8 false ⟨164, 0⟩, .local_set 2,
  .block (.empty) (wf_175_s11), .local_get 2, .i32_const 1#32, .binop .i32 .and, .eqz .i32,
  .br_if 0, .local_get 0, .call 167, .drop, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨164, 0⟩]

@[expose] def wf_175_s13 : List WInstr := [.block (.empty) (wf_175_s12), .local_get 0]

@[expose] def wf_175 : WFunc where
  name := "wasm_fn_174"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32]
  body := wf_175_s13

@[expose] def wf_176_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨664, 0⟩, .br_if 0,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨20, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 3, .load .i64 .w64 false ⟨668, 2⟩,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 3,
  .i32_const 676#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_176_s1 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨302, 0⟩, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨652, 2⟩, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨20, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨648, 2⟩,
  .local_get 7, .load .i32 .w32 false ⟨156, 2⟩, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 0, .i32_const 2#32, .i32_const 1#32, .local_get 3, .load .i32 .w8 false ⟨303, 0⟩,
  .i32_const 4294967295#32, .binop .i32 .add, .i32_const 255#32, .binop .i32 .and,
  .i32_const 2#32, .relop .i32 .lt_u, .select, .store .i32 .w8 ⟨24, 0⟩, .br 1]

@[expose] def wf_176_s2 : List WInstr := [.local_get 2, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨552, 3⟩,
  .store .i64 .w64 ⟨248, 3⟩, .local_get 3, .load .i64 .w64 false ⟨560, 3⟩, .local_set 10,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨560, 2⟩, .local_get 3, .local_get 10,
  .store .i64 .w64 ⟨256, 3⟩, .local_get 3, .load .i64 .w64 false ⟨568, 3⟩, .local_set 10,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨564, 2⟩, .local_get 3, .local_get 10,
  .store .i64 .w64 ⟨264, 3⟩]

@[expose] def wf_176_s3 : List WInstr := [.block (.empty) (wf_176_s1), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 304#32, .binop .i32 .add,
  .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 24#32, .binop .i32 .add, .local_get 3, .i32_const 304#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 3,
  .i32_const 304#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨312, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨304, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .load .i32 .w32 false ⟨344, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨344, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨40, 2⟩, .local_get 3,
  .load .i64 .w64 false ⟨348, 2⟩, .local_set 10, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨348, 2⟩, .local_get 3, .local_get 10, .store .i64 .w64 ⟨44, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨356, 2⟩, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨360, 2⟩, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨356, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨360, 2⟩, .local_get 3, .load .i32 .w32 false ⟨364, 2⟩, .local_set 2,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨364, 2⟩, .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨60, 2⟩]

@[expose] def wf_176_s4 : List WInstr := [.local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨368, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨372, 2⟩, .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨368, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨372, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨376, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨376, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨72, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨380, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨384, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨388, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨384, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨388, 2⟩, .local_get 3, .load .i32 .w32 false ⟨392, 2⟩, .local_set 2,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨392, 2⟩, .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨396, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨400, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨404, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨400, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨404, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨408, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨408, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨412, 2⟩]

@[expose] def wf_176_s5 : List WInstr := [.store .i32 .w32 ⟨108, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨416, 2⟩, .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨420, 2⟩, .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨416, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨420, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨424, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨424, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨428, 2⟩, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨432, 2⟩, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨428, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨432, 2⟩, .local_get 3, .load .i32 .w32 false ⟨436, 2⟩, .local_set 2,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨436, 2⟩, .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 3, .local_get 3, .load .i32 .w8 false ⟨448, 0⟩,
  .store .i32 .w8 ⟨144, 0⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨452, 2⟩,
  .store .i64 .w64 ⟨148, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨460, 2⟩,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨464, 2⟩,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨460, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨464, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨468, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨468, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨164, 2⟩,
  .local_get 3, .local_get 3]

@[expose] def wf_176_s6 : List WInstr := [.load .i32 .w32 false ⟨472, 2⟩,
  .store .i32 .w32 ⟨168, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨476, 2⟩,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨472, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨476, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨480, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨480, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨176, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨484, 2⟩, .store .i32 .w32 ⟨180, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨488, 2⟩, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨484, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨488, 2⟩, .local_get 3, .load .i32 .w32 false ⟨492, 2⟩, .local_set 2,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨492, 2⟩, .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨496, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨500, 2⟩,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨496, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨500, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨504, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨504, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨200, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨508, 2⟩, .store .i32 .w32 ⟨204, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨512, 2⟩, .store .i32 .w32 ⟨208, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨508, 2⟩, .local_get 3, .i32_const 0#32]

@[expose] def wf_176_s7 : List WInstr := [.store .i32 .w32 ⟨512, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨516, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨516, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨212, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨520, 2⟩, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨524, 2⟩, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨520, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨524, 2⟩, .local_get 3, .load .i32 .w32 false ⟨528, 2⟩, .local_set 2,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨528, 2⟩, .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨532, 2⟩,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨536, 2⟩,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨532, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨536, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨540, 2⟩, .local_set 2, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨540, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨236, 2⟩,
  .local_get 3, .load .i64 .w64 false ⟨544, 3⟩, .local_set 10, .local_get 3, .i32_const 0#32,
  .store .i32 .w8 ⟨248, 0⟩, .local_get 3, .local_get 10, .store .i64 .w64 ⟨240, 3⟩,
  .local_get 3, .local_get 3, .load .i32 .w8 false ⟨576, 0⟩, .local_tee 2,
  .store .i32 .w8 ⟨272, 0⟩, .block (.empty) (wf_176_s2), .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨580, 2⟩, .store .i32 .w32 ⟨276, 2⟩, .local_get 3,
  .load .i64 .w64 false ⟨584, 3⟩, .local_set 10, .local_get 3, .i32_const 0#32]

@[expose] def wf_176_s8 : List WInstr := [.store .i32 .w32 ⟨588, 2⟩, .local_get 3,
  .local_get 10, .store .i64 .w64 ⟨280, 3⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨580, 2⟩, .local_get 0, .local_get 1, .local_get 7, .local_get 3,
  .i32_const 640#32, .binop .i32 .add, .local_get 3, .local_set 12, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .local_get 12, .store .i32 .w32 ⟨0, 2⟩,
  .call 263, .i32_const 1020#32, .local_get 11, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .call 218, .drop]

@[expose] def wf_176_s9 : List WInstr :=
  wf_176_s3 ++ wf_176_s4 ++ wf_176_s5 ++ wf_176_s6 ++ wf_176_s7 ++ wf_176_s8

@[expose] def wf_176_s10 : List WInstr := [.block (.empty) (wf_176_s0), .local_get 2,
  .load .i32 .w8 false ⟨29, 0⟩, .local_set 5, .local_get 1, .load .i32 .w8 false ⟨184, 0⟩,
  .local_set 6, .local_get 3, .load .i32 .w32 false ⟨660, 2⟩, .local_set 7, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨648, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨656, 2⟩, .local_get 3, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .store .i32 .w32 ⟨640, 2⟩, .local_get 3, .local_get 2, .load .i32 .w32 false ⟨24, 2⟩,
  .store .i32 .w32 ⟨644, 2⟩, .local_get 3, .local_get 7, .load .i32 .w32 false ⟨160, 2⟩,
  .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s,
  .local_tee 9, .local_get 8, .local_get 9, .relop .i32 .gt_u, .select,
  .store .i32 .w32 ⟨652, 2⟩, .local_get 3, .i32_const 0#32, .local_get 1, .i32_const 172#32,
  .binop .i32 .add, .i32_const 0#32, .local_get 6, .i32_const 1#32, .binop .i32 .and, .select,
  .i32_const 0#32, .local_get 5, .select, .local_tee 5, .local_get 4, .i32_const 255#32,
  .binop .i32 .and, .select, .store .i32 .w32 ⟨636, 2⟩, .local_get 3, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .store .i32 .w32 ⟨608, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 6, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨92, 2⟩, .store .i64 .w64 ⟨616, 2⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨624, 2⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨80, 2⟩, .local_tee 8]

@[expose] def wf_176_s11 : List WInstr := [.store .i32 .w32 ⟨628, 2⟩, .local_get 3,
  .local_get 6, .local_get 4, .binop .i32 .sub, .i32_const 112#32, .binop .i32 .div_s,
  .store .i32 .w32 ⟨612, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨84, 2⟩,
  .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨632, 2⟩, .local_get 3, .i32_const 304#32, .binop .i32 .add, .local_get 1,
  .local_get 7, .local_get 2, .local_get 5, .local_get 3, .i32_const 640#32, .binop .i32 .add,
  .local_set 13, .local_set 12, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 11,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 11,
  .local_get 13, .store .i32 .w32 ⟨8, 2⟩, .call 261, .i32_const 1020#32, .local_get 11,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 302#32,
  .binop .i32 .add, .local_get 3, .i32_const 608#32, .binop .i32 .add, .local_get 3,
  .i32_const 304#32, .binop .i32 .add, .call 262, .block (.empty) (wf_176_s9), .local_get 3,
  .i32_const 304#32, .binop .i32 .add, .call 218, .drop]

@[expose] def wf_176_s12 : List WInstr :=
  wf_176_s10 ++ wf_176_s11

@[expose] def wf_176_s13 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨844, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .i32_const 680#32, .binop .i32 .add,
  .call 167, .drop]

@[expose] def wf_176_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 848#32, .binop .i32 .sub, .local_tee 3, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w8 false ⟨0, 0⟩,
  .local_set 4, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨844, 0⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w8 ⟨680, 0⟩, .local_get 3, .i32_const 660#32, .binop .i32 .add,
  .local_get 1, .local_get 2, .local_get 3, .i32_const 680#32, .binop .i32 .add, .call 260,
  .block (.empty) (wf_176_s12), .block (.empty) (wf_176_s13), .local_get 3, .i32_const 848#32,
  .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_176 : WFunc where
  name := "wasm_fn_175"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32]
  body := wf_176_s14

@[expose] def funcsS25 : List WFunc := [wf_171, wf_172, wf_173, wf_174, wf_175, wf_176]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS25
