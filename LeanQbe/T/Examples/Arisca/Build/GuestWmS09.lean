/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S09 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS09

open LeanQbe.T.Wasm

@[expose] def wf_61_s0 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 255#32, .local_get 6, .memory_fill]

@[expose] def wf_61_s1 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .eq, .br_if 0,
  .local_get 0, .local_get 6, .call 289, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 4, .local_get 6, .binop .i32 .add, .local_tee 5, .store .i32 .w32 ⟨8, 2⟩,
  .block (.empty) (wf_61_s0), .local_get 0, .local_get 5, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_61_s2 : List WInstr := [.local_get 9, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_61_s3 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_61_s4 : List WInstr := [.block (.empty) (wf_61_s2), .block (.empty) (wf_61_s3),
  .local_get 13, .i32_const 1#32, .binop .i32 .shl, .local_set 9]

@[expose] def wf_61_s5 : List WInstr := [.local_get 10, .local_get 9, .relop .i32 .ne, .br_if 0,
  .local_get 9, .local_get 5, .binop .i32 .sub, .local_tee 11, .i32_const 12#32,
  .binop .i32 .div_s, .local_set 13, .local_get 11, .i32_const 4294967284#32, .relop .i32 .eq,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .add, .local_set 10,
  .block (.empty) (wf_61_s4), .local_get 5, .local_get 9, .local_get 10, .local_get 9,
  .local_get 10, .relop .i32 .gt_u, .select, .i32_const 12#32, .binop .i32 .mul, .local_tee 10,
  .call 303, .local_tee 5, .local_get 10, .binop .i32 .add, .local_set 9, .local_get 5,
  .local_get 11, .binop .i32 .add, .local_set 10]

@[expose] def wf_61_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 6, .binop .i32 .add, .local_tee 4, .i32_const 4294967279#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 5#32, .relop .i32 .ne, .br_if 0, .local_get 4,
  .i32_const 4294967280#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 2#32,
  .relop .i32 .ne, .br_if 0, .local_get 4, .i32_const 4294967287#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .local_get 4,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .binop .i32 .xor, .binop .i32 .or,
  .local_tee 11, .local_get 4, .i32_const 4294967283#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32,
  .binop .i32 .xor, .binop .i32 .or, .local_tee 4, .local_get 11, .local_get 4,
  .relop .i32 .lt_u, .select, .local_set 12, .local_get 11, .local_get 4, .local_get 11,
  .local_get 4, .relop .i32 .gt_u, .select, .local_set 4, .block (.empty) (wf_61_s5),
  .local_get 10, .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 10, .local_get 4,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 10, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 10,
  .i32_const 12#32, .binop .i32 .add, .local_set 10]

@[expose] def wf_61_s7 : List WInstr := [.block (.empty) (wf_61_s6), .local_get 6,
  .i32_const 44#32, .binop .i32 .add, .local_set 6, .local_get 8, .i32_const 1#32,
  .binop .i32 .add, .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .lt_u,
  .br_if 0]

@[expose] def wf_61_s8 : List WInstr := [.local_get 5, .local_get 6, .local_get 9, .call 64,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_61_s9 : List WInstr := [.local_get 2, .i32_const 8#32, .binop .i32 .add,
  .local_tee 8, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_tee 10,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 5,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_tee 11, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 0#32, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4, .call 64, .local_get 6,
  .i32_const 4294967284#32, .binop .i32 .add, .local_set 6, .local_get 4, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_61_s10 : List WInstr := [.local_get 10, .local_get 5, .binop .i32 .sub,
  .i32_const 12#32, .binop .i32 .div_s, .local_tee 9, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 6, .loop (.empty) (wf_61_s8), .local_get 9, .i32_const 12#32,
  .binop .i32 .mul, .local_get 5, .binop .i32 .add, .i32_const 4294967284#32, .binop .i32 .add,
  .local_set 6, .local_get 9, .local_set 4, .loop (.empty) (wf_61_s9)]

@[expose] def wf_61_s11 : List WInstr := [.local_get 11, .local_get 10, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_set 4, .br 2]

@[expose] def wf_61_s12 : List WInstr := [.local_get 5, .local_get 4, .local_get 6,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_tee 8, .i32_const 12#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 12,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 10, .relop .i32 .lt_u, .br_if 0,
  .block (.empty) (wf_61_s11), .local_get 12, .load .i32 .w32 false ⟨4, 2⟩, .local_get 16,
  .relop .i32 .lt_u, .br_if 0, .local_get 8, .local_set 4, .br 1]

@[expose] def wf_61_s13 : List WInstr := [.block (.empty) (wf_61_s12), .local_get 8,
  .i32_const 1#32, .binop .i32 .add, .local_set 6]

@[expose] def wf_61_s14 : List WInstr := [.block (.empty) (wf_61_s13), .local_get 6,
  .local_get 4, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_61_s15 : List WInstr := [.local_get 13, .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 0, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 0, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 6, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 6,
  .load .i32 .w8 false ⟨1, 0⟩, .i32_const 2#32, .relop .i32 .ne, .br_if 0, .local_get 6,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .local_get 6, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .local_get 4, .local_get 6, .relop .i32 .gt_u, .select, .local_set 16,
  .local_get 4, .local_get 6, .local_get 4, .local_get 6, .relop .i32 .lt_u, .select,
  .local_set 10, .i32_const 0#32, .local_set 6, .local_get 9, .local_set 4,
  .loop (.empty) (wf_61_s14), .local_get 6, .local_get 9, .relop .i32 .ge_u, .br_if 0,
  .local_get 5, .local_get 6, .i32_const 12#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_get 10, .relop .i32 .ne, .br_if 0,
  .local_get 6, .load .i32 .w32 false ⟨4, 2⟩, .local_get 16, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 14, .local_get 6, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4]

@[expose] def wf_61_s16 : List WInstr := [.i32_const 44#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 6, .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 1,
  .local_get 6, .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩,
  .relop .i32 .eq, .br_if 0, .local_get 15, .local_get 0, .binop .i32 .add, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_61_s17 : List WInstr :=
  wf_61_s15 ++ wf_61_s16

@[expose] def wf_61_s18 : List WInstr := [.block (.empty) (wf_61_s17), .local_get 1,
  .i32_const 1#32, .binop .i32 .add, .local_tee 1, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_61_s19 : List WInstr := [.local_get 5, .local_get 10, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_61_s10), .local_get 7, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 14, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 15, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 13, .i32_const 1#32, .local_set 1, .loop (.empty) (wf_61_s18)]

@[expose] def wf_61_s20 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨36, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .eqz .i32, .br_if 0, .local_get 6, .i32_const 2#32, .binop .i32 .shr_s, .local_set 7,
  .i32_const 0#32, .local_set 8, .i32_const 17#32, .local_set 6, .i32_const 0#32, .local_set 9,
  .i32_const 0#32, .local_set 10, .i32_const 0#32, .local_set 5, .loop (.empty) (wf_61_s7),
  .block (.empty) (wf_61_s19), .local_get 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_61_s21 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 4, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .binop .i32 .sub, .local_set 6, .block (.empty) (wf_61_s1),
  .block (.empty) (wf_61_s20), .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_set 17,
  .i32_const 1020#32, .local_get 17, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_61 : WFunc where
  name := "wasm_fn_60"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_61_s21

@[expose] def wf_62_s0 : List WInstr := [.local_get 6, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .binop .i32 .sub, .local_tee 8,
  .i32_const 4294967288#32, .relop .i32 .ne, .br_if 0, .local_get 6, .local_set 7, .br 1]

@[expose] def wf_62_s1 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_62_s2 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_62_s3 : List WInstr := [.block (.empty) (wf_62_s1), .block (.empty) (wf_62_s2),
  .local_get 8, .i32_const 2#32, .binop .i32 .shr_u, .local_set 6]

@[expose] def wf_62_s4 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_62_s0), .local_get 8, .i32_const 3#32, .binop .i32 .shr_s,
  .local_tee 9, .i32_const 1#32, .binop .i32 .add, .local_set 10, .block (.empty) (wf_62_s3),
  .local_get 4, .local_get 7, .local_get 6, .local_get 10, .local_get 6, .local_get 10,
  .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 10, .call 303,
  .local_tee 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6, .local_get 10,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨8, 2⟩, .local_get 6, .local_get 8,
  .binop .i32 .add, .local_set 6]

@[expose] def wf_62_s5 : List WInstr := [.local_get 7, .local_get 10, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_62_s6 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_62_s7 : List WInstr := [.block (.empty) (wf_62_s5), .block (.empty) (wf_62_s6),
  .local_get 1, .i32_const 2#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_62_s8 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .binop .i32 .sub,
  .local_tee 1, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_62_s7), .local_get 4, .local_get 10, .local_get 7,
  .local_get 6, .local_get 7, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 6, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 6, .local_get 7, .binop .i32 .add, .local_tee 7,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 6, .local_get 1, .binop .i32 .add, .local_set 6]

@[expose] def wf_62_s9 : List WInstr := [.local_get 3, .local_get 8, .local_get 0,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0, .block (.empty) (wf_62_s8), .local_get 6, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 6, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_62_s10 : List WInstr := [.block (.empty) (wf_62_s9), .local_get 0,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 0, .br_if 0, .br 2]

@[expose] def wf_62_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 2, .i32_const 2#32, .binop .i32 .shl, .local_tee 10, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_get 8, .i32_const 44#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 8, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 0,
  .eqz .i32, .br_if 1, .local_get 0, .i32_const 2#32, .binop .i32 .shl, .local_set 0,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .loop (.empty) (wf_62_s10)]

@[expose] def wf_62_s12 : List WInstr := [.local_get 7, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_62_s13 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_62_s14 : List WInstr := [.block (.empty) (wf_62_s12),
  .block (.empty) (wf_62_s13), .local_get 1, .i32_const 2#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_62_s15 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .binop .i32 .sub,
  .local_tee 1, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_62_s14), .local_get 4, .local_get 10, .local_get 7,
  .local_get 6, .local_get 7, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 6, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 6, .local_get 7, .binop .i32 .add, .local_tee 7,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 6, .local_get 1, .binop .i32 .add, .local_set 6]

@[expose] def wf_62_s16 : List WInstr := [.local_get 3, .local_get 8, .local_get 0,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0, .block (.empty) (wf_62_s15), .local_get 6, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 6, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_62_s17 : List WInstr := [.block (.empty) (wf_62_s16), .local_get 0,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 0, .br_if 0, .br 2]

@[expose] def wf_62_s18 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 8, .i32_const 44#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 2, .load .i32 .w8 false ⟨2, 0⟩, .local_tee 0, .eqz .i32,
  .br_if 1, .local_get 0, .i32_const 2#32, .binop .i32 .shl, .local_set 0, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 8, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3, .loop (.empty) (wf_62_s17)]

@[expose] def wf_62_s19 : List WInstr := [.local_get 7, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_62_s20 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_62_s21 : List WInstr := [.block (.empty) (wf_62_s19),
  .block (.empty) (wf_62_s20), .local_get 1, .i32_const 2#32, .binop .i32 .shr_u, .local_set 6]

@[expose] def wf_62_s22 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .binop .i32 .sub,
  .local_tee 1, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 5, .block (.empty) (wf_62_s21), .local_get 4, .local_get 10, .local_get 6,
  .local_get 5, .local_get 6, .local_get 5, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 6, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 6, .local_get 7, .binop .i32 .add, .local_tee 7,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 6, .local_get 1, .binop .i32 .add, .local_set 6]

@[expose] def wf_62_s23 : List WInstr := [.local_get 3, .local_get 8, .local_get 0,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 2, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_62_s22), .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 6, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_62_s24 : List WInstr := [.block (.empty) (wf_62_s23), .local_get 0,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 0, .br_if 0]

@[expose] def wf_62_s25 : List WInstr := [.block (.empty) (wf_62_s11),
  .block (.empty) (wf_62_s18), .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .local_get 2,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 8, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 0, .eqz .i32,
  .br_if 0, .local_get 0, .i32_const 2#32, .binop .i32 .shl, .local_set 0, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .loop (.empty) (wf_62_s24)]

@[expose] def wf_62_s26 : List WInstr := [.block (.empty) (wf_62_s25), .return_]

@[expose] def wf_62_s27 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 11, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .block (.empty) (wf_62_s4), .local_get 6,
  .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 4, .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_62_s26), .unreachable]

@[expose] def wf_62 : WFunc where
  name := "wasm_fn_61"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_62_s27

@[expose] def wf_63_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0,
  .local_get 6, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 6, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 1, .binop .i32 .sub, .store .i32 .w32 ⟨92, 2⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨88, 2⟩, .store .i64 .w64 ⟨32, 3⟩, .local_get 0, .local_get 6,
  .i32_const 32#32, .binop .i32 .add, .local_get 3, .local_get 4, .local_get 5, .local_set 17,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 16, .local_get 17,
  .store .i32 .w32 ⟨0, 2⟩, .call 65, .i32_const 1020#32, .local_get 16, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_63_s1 : List WInstr := [.local_get 11, .local_get 3, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .i32_const 0#32, .local_set 7,
  .i32_const 0#32, .local_set 9, .i32_const 0#32, .local_set 10, .br 1]

@[expose] def wf_63_s2 : List WInstr := [.local_get 3, .local_get 8,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 8, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 11,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0,
  .block (.empty) (wf_63_s1), .local_get 7, .i32_const 4294967040#32, .binop .i32 .and,
  .local_set 9, .i32_const 1#32, .local_set 10, .local_get 7, .i32_const 255#32,
  .binop .i32 .and, .i32_const 1#32, .binop .i32 .xor, .local_set 7]

@[expose] def wf_63_s3 : List WInstr := [.local_get 1, .local_get 4,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 4, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 11,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0,
  .local_get 11, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 9, .local_get 7, .binop .i32 .or, .i32_const 4294967295#32, .local_get 10, .select,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_63_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 7, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 1, .i32_const 44#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 1, .load .i32 .w32 false ⟨20, 2⟩, .local_set 7, .local_get 6,
  .i32_const 2#32, .store .i32 .w32 ⟨76, 2⟩, .local_get 6, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 6, .local_get 9, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 6, .local_get 6, .i32_const 56#32, .binop .i32 .add, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 6, .local_get 6, .load .i64 .w64 false ⟨72, 2⟩, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 6, .i32_const 80#32, .binop .i32 .add, .local_get 4, .i32_const 1#32, .local_get 6,
  .i32_const 24#32, .binop .i32 .add, .call 2, .local_get 6, .load .i32 .w32 false ⟨80, 2⟩,
  .local_set 1, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .i32_const 0#32, .local_set 7, .i32_const 0#32,
  .local_set 9, .i32_const 0#32, .local_set 10, .block (.empty) (wf_63_s2),
  .block (.empty) (wf_63_s3), .local_get 5]

@[expose] def wf_63_s5 : List WInstr := [.load .i32 .w32 false ⟨0, 2⟩, .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_63_s6 : List WInstr :=
  wf_63_s4 ++ wf_63_s5

@[expose] def wf_63_s7 : List WInstr := [.local_get 7, .local_get 15, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 11, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .local_get 10, .local_get 14,
  .local_get 11, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 0#32,
  .relop .i32 .ne, .binop .i32 .xor, .i32_const 1#32, .binop .i32 .and, .binop .i32 .or,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7,
  .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 9,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_63_s8 : List WInstr := [.local_get 13, .eqz .i32, .br_if 0, .local_get 12,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_set 15, .local_get 6,
  .i32_const 56#32, .binop .i32 .add, .local_set 7, .local_get 13, .local_set 9,
  .loop (.empty) (wf_63_s7)]

@[expose] def wf_63_s9 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨36, 0⟩, .eqz .i32,
  .br_if 0, .local_get 13, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 255#32, .binop .i32 .and, .br_if 0, .i32_const 0#32, .local_set 1, .local_get 6,
  .load .i32 .w32 false ⟨60, 2⟩, .local_get 6, .load .i32 .w32 false ⟨56, 2⟩, .binop .i32 .xor,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 3, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 6,
  .local_get 13, .store .i32 .w32 ⟨52, 2⟩, .local_get 6, .local_get 6, .i32_const 56#32,
  .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨48, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 8, .local_get 2,
  .local_get 3, .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_get 4, .local_get 5,
  .local_set 18, .local_set 17, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 16,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 16, .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 16,
  .local_get 18, .store .i32 .w32 ⟨8, 2⟩, .call 66, .i32_const 1020#32, .local_get 16,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .br_if 1, .local_get 12,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 1]

@[expose] def wf_63_s10 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 9, .local_get 15, .relop .i32 .lt_u, .br_if 0, .i32_const 0#32, .local_set 11,
  .br 1]

@[expose] def wf_63_s11 : List WInstr := [.local_get 8, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .i32_const 0#32, .local_set 0,
  .i32_const 0#32, .local_set 11, .br 1]

@[expose] def wf_63_s12 : List WInstr := [.local_get 5, .local_get 9, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 11, .i32_const 8#32,
  .binop .i32 .shr_u, .local_set 2, .i32_const 1#32, .local_set 0, .local_get 11,
  .i32_const 1#32, .binop .i32 .xor, .local_set 11, .br 1]

@[expose] def wf_63_s13 : List WInstr := [.block (.empty) (wf_63_s10),
  .block (.empty) (wf_63_s11), .block (.empty) (wf_63_s12), .local_get 11, .i32_const 8#32,
  .binop .i32 .shr_u, .local_set 2, .i32_const 1#32, .local_set 0]

@[expose] def wf_63_s14 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .local_get 14, .relop .i32 .ge_u, .br_if 0, .local_get 12, .local_get 10,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 2, .i32_const 8#32,
  .binop .i32 .shl, .local_get 11, .i32_const 255#32, .binop .i32 .and, .binop .i32 .or,
  .i32_const 4294967295#32, .local_get 0, .select, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_63_s15 : List WInstr := [.i32_const 0#32, .local_set 0,
  .block (.empty) (wf_63_s13), .block (.empty) (wf_63_s14), .local_get 4, .local_get 9,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .local_set 1, .local_get 3, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 3, .br_if 0]

@[expose] def wf_63_s16 : List WInstr := [.block (.empty) (wf_63_s0), .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .block (.empty) (wf_63_s6), .local_get 8,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 3, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 1, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 12,
  .load .i32 .w8 false ⟨1, 0⟩, .local_set 13, .local_get 6, .i32_const 64#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 3⟩, .block (.empty) (wf_63_s8), .local_get 12,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 1, .block (.empty) (wf_63_s9), .local_get 6,
  .local_get 13, .store .i32 .w32 ⟨44, 2⟩, .local_get 6, .local_get 6, .i32_const 56#32,
  .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨40, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .i32_const 80#32,
  .binop .i32 .add, .local_get 4, .local_get 1, .i32_const 255#32, .binop .i32 .and,
  .local_get 6, .i32_const 8#32, .binop .i32 .add, .call 2, .local_get 12,
  .load .i32 .w8 false ⟨2, 0⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 12,
  .i32_const 16#32, .binop .i32 .add, .local_set 1, .local_get 4, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 12, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 14, .local_get 8]

@[expose] def wf_63_s17 : List WInstr := [.load .i32 .w32 false ⟨52, 2⟩, .local_get 8,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 15, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 6, .i32_const 80#32,
  .binop .i32 .add, .local_set 7, .loop (.empty) (wf_63_s15)]

@[expose] def wf_63_s18 : List WInstr :=
  wf_63_s16 ++ wf_63_s17

@[expose] def wf_63_s19 : List WInstr := [.block (.empty) (wf_63_s18), .local_get 6,
  .i32_const 96#32, .binop .i32 .add, .local_set 16, .i32_const 1020#32, .local_get 16,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_63_s20 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 16, .local_get 16, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 16,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 96#32, .binop .i32 .sub, .local_tee 6, .local_set 16, .i32_const 1020#32,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_63_s19), .unreachable]

@[expose] def wf_63 : WFunc where
  name := "wasm_fn_62"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32]
  body := wf_63_s20

@[expose] def wf_64_s0 : List WInstr := [.local_get 0, .local_get 1, .i32_const 12#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .local_get 0, .local_get 4, .i32_const 12#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .eq, .br_if 0,
  .local_get 6, .local_get 8, .relop .i32 .lt_u, .local_set 7, .br 1]

@[expose] def wf_64_s1 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .local_get 6, .local_get 8, .relop .i32 .lt_u, .local_set 7, .br 1]

@[expose] def wf_64_s2 : List WInstr := [.block (.empty) (wf_64_s0), .block (.empty) (wf_64_s1),
  .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .load .i32 .w32 false ⟨8, 2⟩,
  .relop .i32 .lt_u, .local_set 7]

@[expose] def wf_64_s3 : List WInstr := [.local_get 0, .local_get 4, .i32_const 12#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .local_get 0, .local_get 3, .i32_const 12#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .relop .i32 .eq, .br_if 0,
  .local_get 8, .local_get 9, .relop .i32 .lt_u, .local_set 7, .br 1]

@[expose] def wf_64_s4 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 8, .local_get 6, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_get 9, .relop .i32 .lt_u, .local_set 7, .br 1]

@[expose] def wf_64_s5 : List WInstr := [.block (.empty) (wf_64_s3), .block (.empty) (wf_64_s4),
  .local_get 7, .load .i32 .w32 false ⟨8, 2⟩, .local_get 6, .load .i32 .w32 false ⟨8, 2⟩,
  .relop .i32 .lt_u, .local_set 7]

@[expose] def wf_64_s6 : List WInstr := [.local_get 3, .i32_const 2#32, .binop .i32 .add,
  .local_tee 3, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_64_s5),
  .local_get 3, .local_get 4, .local_get 7, .select, .local_set 4]

@[expose] def wf_64_s7 : List WInstr := [.block (.empty) (wf_64_s2), .local_get 4, .local_get 1,
  .local_get 7, .select, .local_set 4, .block (.empty) (wf_64_s6), .local_get 4, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 5, .load .i64 .w64 false ⟨0, 2⟩, .local_set 10,
  .local_get 5, .local_get 0, .local_get 4, .i32_const 12#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3, .local_get 5, .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 10,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .local_set 1, .local_get 4, .i32_const 1#32, .binop .i32 .shl, .local_tee 3, .i32_const 1#32,
  .binop .i32 .or, .local_tee 4, .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_64_s8 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 3, .i32_const 1#32, .binop .i32 .or, .local_tee 4, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .loop (.empty) (wf_64_s7)]

@[expose] def wf_64_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .drop, .block (.empty) (wf_64_s8)]

@[expose] def wf_64 : WFunc where
  name := "wasm_fn_63"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_64_s9

@[expose] def wf_65_s0 : List WInstr := [.local_get 11, .local_get 10, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl,
  .local_get 0, .load .i32 .w8 false ⟨0, 0⟩, .local_get 9, .local_get 13, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 0#32, .relop .i32 .ne, .relop .i32 .ne,
  .binop .i32 .or, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .i32_const 4#32, .binop .i32 .add,
  .local_set 11, .local_get 2, .i32_const 4#32, .binop .i32 .add, .local_set 2, .local_get 0,
  .i32_const 1#32, .binop .i32 .add, .local_set 0, .local_get 12, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 12, .br_if 0]

@[expose] def wf_65_s1 : List WInstr := [.local_get 0, .local_get 2, .i32_const 44#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 8,
  .eqz .i32, .br_if 0, .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_set 0,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 2, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .local_get 5, .i32_const 40#32, .binop .i32 .add, .local_set 11, .local_get 8,
  .local_set 12, .loop (.empty) (wf_65_s0)]

@[expose] def wf_65_s2 : List WInstr := [.local_get 12, .local_get 11, .local_get 0,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 1, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 0,
  .binop .i32 .add, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 13, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_65_s3 : List WInstr := [.local_get 0, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 5, .i32_const 56#32, .binop .i32 .add,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 0, .memory_copy]

@[expose] def wf_65_s4 : List WInstr := [.local_get 0, .local_get 11, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_65_s5 : List WInstr := [.local_get 2, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_65_s6 : List WInstr := [.block (.empty) (wf_65_s4), .block (.empty) (wf_65_s5),
  .local_get 12, .i32_const 1#32, .binop .i32 .shl, .local_set 0]

@[expose] def wf_65_s7 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨68, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨60, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 2, .i32_const 24#32, .binop .i32 .div_s, .local_set 12, .local_get 2,
  .i32_const 4294967272#32, .relop .i32 .eq, .br_if 0, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_set 13, .block (.empty) (wf_65_s6), .local_get 3, .local_get 11,
  .local_get 0, .local_get 13, .local_get 0, .local_get 13, .relop .i32 .gt_u, .select,
  .i32_const 24#32, .binop .i32 .mul, .local_tee 12, .call 303, .local_tee 0,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 3, .local_get 0, .local_get 12, .binop .i32 .add,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .local_get 0, .local_get 2, .binop .i32 .add,
  .local_tee 0, .store .i32 .w32 ⟨64, 2⟩]

@[expose] def wf_65_s8 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨3, 0⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_set 0,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .local_set 13,
  .local_get 7, .i32_const 28#32, .binop .i32 .add, .local_set 11, .local_get 0, .local_get 2,
  .binop .i32 .sub, .i32_const 24#32, .binop .i32 .div_s, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 10, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12,
  .i32_const 0#32, .local_set 0, .loop (.empty) (wf_65_s2), .local_get 5, .i32_const 64#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 3⟩, .local_get 5, .local_get 9, .i32_const 4#32, .local_get 9,
  .i32_const 4#32, .relop .i32 .lt_u, .select, .local_tee 0, .store .i32 .w8 ⟨72, 0⟩,
  .block (.empty) (wf_65_s3), .block (.empty) (wf_65_s7), .local_get 0, .local_get 5,
  .load .i64 .w64 false ⟨56, 3⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 12#32,
  .binop .i32 .add, .local_get 5, .i32_const 64#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32,
  .binop .i32 .add, .local_get 5, .i32_const 72#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_65_s9 : List WInstr := [.local_get 0, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨64, 2⟩, .i32_const 24#32, .binop .i32 .add,
  .store .i32 .w32 ⟨64, 2⟩]

@[expose] def wf_65_s10 : List WInstr :=
  wf_65_s8 ++ wf_65_s9

@[expose] def wf_65_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 12, .local_get 3, .relop .i32 .lt_u, .br_if 0, .i32_const 0#32, .local_set 10,
  .br 1]

@[expose] def wf_65_s12 : List WInstr := [.local_get 6, .local_get 12, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .i32_const 0#32, .local_set 11,
  .i32_const 0#32, .local_set 10, .br 1]

@[expose] def wf_65_s13 : List WInstr := [.local_get 1, .local_get 12, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 11, .i32_const 8#32,
  .binop .i32 .shr_u, .local_set 8, .i32_const 1#32, .local_set 10, .local_get 11,
  .i32_const 1#32, .binop .i32 .xor, .local_set 11, .br 1]

@[expose] def wf_65_s14 : List WInstr := [.block (.empty) (wf_65_s11),
  .block (.empty) (wf_65_s12), .block (.empty) (wf_65_s13), .local_get 11, .i32_const 8#32,
  .binop .i32 .shr_u, .local_set 8, .i32_const 1#32, .local_set 10]

@[expose] def wf_65_s15 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 13, .local_get 7, .relop .i32 .ge_u, .br_if 0, .local_get 14, .local_get 13,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 8, .i32_const 8#32,
  .binop .i32 .shl, .local_get 11, .i32_const 255#32, .binop .i32 .and, .binop .i32 .or,
  .i32_const 4294967295#32, .local_get 10, .select, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_65_s16 : List WInstr := [.i32_const 0#32, .local_set 11,
  .block (.empty) (wf_65_s14), .block (.empty) (wf_65_s15), .local_get 4, .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 13, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 2, .i32_const 4#32,
  .binop .i32 .add, .local_set 2, .local_get 9, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 9, .br_if 0]

@[expose] def wf_65_s17 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 7, .i32_const 20#32, .binop .i32 .add,
  .local_set 0, .local_get 3, .load .i32 .w32 false ⟨52, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 14, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 7, .local_get 6, .load .i32 .w32 false ⟨52, 2⟩, .local_get 6,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 3, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .local_get 5, .i32_const 32#32,
  .binop .i32 .add, .local_set 2, .loop (.empty) (wf_65_s16)]

@[expose] def wf_65_s18 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 15, .local_get 15, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 80#32, .binop .i32 .sub, .local_tee 5, .local_set 15,
  .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 2, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 0, .local_get 5, .i32_const 48#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨40, 3⟩,
  .block (.empty) (wf_65_s1), .local_get 5, .local_get 8, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 5, .local_get 5, .i32_const 40#32, .binop .i32 .add, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 7, .load .i32 .w8 false ⟨0, 0⟩, .local_set 0, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32,
  .binop .i32 .add, .local_get 3, .local_get 0, .local_get 5, .call 2,
  .block (.empty) (wf_65_s10), .block (.empty) (wf_65_s17), .local_get 5, .i32_const 80#32,
  .binop .i32 .add, .local_set 15, .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_65 : WFunc where
  name := "wasm_fn_64"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_65_s18

@[expose] def wf_66_s0 : List WInstr := [.local_get 9, .local_get 10, .local_get 8, .select,
  .local_tee 8, .i32_const 1#32, .binop .i32 .and, .br_if 0, .local_get 11, .eqz .i32, .br_if 1,
  .i32_const 1#32, .local_set 7, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 8, .i32_const 1#32,
  .binop .i32 .shr_u, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_66_s1 : List WInstr := [.local_get 11, .br_if 0, .i32_const 1#32, .local_set 7,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .store .i32 .w32 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_66_s2 : List WInstr := [.local_get 7, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .xor, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .local_set 3, .local_get 8, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 8, .br_if 0]

@[expose] def wf_66_s3 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 6, .i32_const 32#32,
  .binop .i32 .add, .local_set 7, .local_get 9, .local_set 8, .loop (.empty) (wf_66_s2)]

@[expose] def wf_66_s4 : List WInstr := [.local_get 9, .local_get 2, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .i32_const 0#32, .local_set 10,
  .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 7, .br 1]

@[expose] def wf_66_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0,
  .local_get 7, .i32_const 4294967040#32, .binop .i32 .and, .local_set 8, .i32_const 1#32,
  .local_set 10, .local_get 7, .i32_const 1#32, .binop .i32 .xor, .local_set 7, .br 1]

@[expose] def wf_66_s6 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 9,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0,
  .block (.empty) (wf_66_s4), .block (.empty) (wf_66_s5), .local_get 7,
  .i32_const 4294967040#32, .binop .i32 .and, .local_set 8, .i32_const 1#32, .local_set 10]

@[expose] def wf_66_s7 : List WInstr := [.local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 4, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0,
  .local_get 4, .local_get 3, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 7,
  .i32_const 255#32, .binop .i32 .and, .local_get 8, .binop .i32 .or, .i32_const 4294967295#32,
  .local_get 10, .select, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_66_s8 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 11, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_get 9, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 0, .local_get 3, .i32_const 0#32, .local_get 3,
  .i32_const 4294967295#32, .relop .i32 .ne, .select, .local_get 8, .i32_const 0#32,
  .local_get 8, .i32_const 4294967295#32, .relop .i32 .ne, .select, .relop .i32 .ne, .br_if 0,
  .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 3, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 5#32, .relop .i32 .ne,
  .br_if 0, .local_get 10, .local_get 9, .local_get 11, .local_get 3,
  .load .i32 .w32 false ⟨16, 2⟩, .relop .i32 .eq, .local_tee 8, .select, .local_tee 12,
  .i32_const 1#32, .binop .i32 .and, .local_set 11, .block (.empty) (wf_66_s0),
  .block (.empty) (wf_66_s1), .local_get 3, .load .i32 .w8 false ⟨1, 0⟩, .local_set 9,
  .i32_const 0#32, .local_set 10, .local_get 6, .i32_const 40#32, .binop .i32 .add]

@[expose] def wf_66_s9 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩, .block (.empty) (wf_66_s3), .local_get 6,
  .local_get 9, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 6, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .i32_const 24#32,
  .binop .i32 .add, .local_get 4, .i32_const 0#32, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .call 2, .local_get 6, .load .i32 .w32 false ⟨24, 2⟩, .local_set 3,
  .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 7, .block (.empty) (wf_66_s6),
  .block (.empty) (wf_66_s7), .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩,
  .i32_const 1#32, .local_set 7]

@[expose] def wf_66_s10 : List WInstr :=
  wf_66_s8 ++ wf_66_s9

@[expose] def wf_66_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 13, .local_get 13, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 13,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 6, .local_set 13, .i32_const 1020#32,
  .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 7,
  .block (.empty) (wf_66_s10), .local_get 6, .i32_const 48#32, .binop .i32 .add, .local_set 13,
  .i32_const 1020#32, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 7]

@[expose] def wf_66 : WFunc where
  name := "wasm_fn_65"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_66_s11

@[expose] def wf_67_s0 : List WInstr := [.local_get 2, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 2, .eqz .i32, .br_if 1, .local_get 2, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 2, .eqz .i32, .br_if 1, .local_get 0, .i32_const 4#32, .binop .i32 .add,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .memory_copy, .return_]

@[expose] def wf_67_s1 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 1,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_67_s2 : List WInstr := [.block (.empty) (wf_67_s0), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .local_get 0, .local_get 2, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 2, .call 289, .local_tee 1, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 0, .local_get 1, .local_get 2, .binop .i32 .add, .local_tee 4,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_67_s1), .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_67_s3 : List WInstr := [.local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_67_s2)]

@[expose] def wf_67 : WFunc where
  name := "wasm_fn_66"
  typeIdx := 4
  locals := [.i32, .i32, .i32]
  body := wf_67_s3

@[expose] def wf_68_s0 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .local_get 4, .local_get 5,
  .local_get 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .lt_s, .select, .local_set 5]

@[expose] def wf_68_s1 : List WInstr := [.local_get 5, .local_get 1, .local_get 6, .local_get 0,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .lt_s, .select, .local_set 5,
  .block (.empty) (wf_68_s0), .local_get 5, .local_get 1, .relop .i32 .eq, .br_if 1,
  .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 0,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_set 1, .local_get 5, .i32_const 1#32,
  .binop .i32 .shl, .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_68_s2 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .loop (.empty) (wf_68_s1)]

@[expose] def wf_68_s3 : List WInstr := [.block (.empty) (wf_68_s2)]

@[expose] def wf_68 : WFunc where
  name := "wasm_fn_67"
  typeIdx := 2
  locals := [.i32, .i32, .i32]
  body := wf_68_s3

@[expose] def funcsS09 : List WFunc := [wf_61, wf_62, wf_63, wf_64, wf_65, wf_66, wf_67, wf_68]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS09
