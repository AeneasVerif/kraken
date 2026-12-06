/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S17 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS17

open LeanQbe.T.Wasm

@[expose] def wf_122_s0 : List WInstr := [.i32_const 636#32, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 928#32, .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .i32_const 0#32,
  .i32_const 636#32, .memory_fill]

@[expose] def wf_122_s1 : List WInstr := [.i32_const 159#32, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 768#32, .binop .i32 .add, .i32_const 1#32, .binop .i32 .add, .i32_const 0#32,
  .i32_const 159#32, .memory_fill]

@[expose] def wf_122_s2 : List WInstr := [.i32_const 256#32, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 512#32, .binop .i32 .add, .i32_const 0#32, .i32_const 256#32, .memory_fill]

@[expose] def wf_122_s3 : List WInstr := [.i32_const 512#32, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .i32_const 512#32, .memory_fill]

@[expose] def wf_122_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 17, .relop .i32 .eq, .br_if 2, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 4294967280#32, .binop .i32 .add, .local_tee 5,
  .br_if 0]

@[expose] def wf_122_s5 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 11,
  .local_set 5, .local_get 4, .local_set 1, .loop (.empty) (wf_122_s4)]

@[expose] def wf_122_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 17, .relop .i32 .eq, .br_if 2, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5,
  .br_if 0]

@[expose] def wf_122_s7 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 512#32, .binop .i32 .add, .local_set 1, .local_get 8, .local_set 5,
  .loop (.empty) (wf_122_s6)]

@[expose] def wf_122_s8 : List WInstr := [.local_get 2, .i32_const 768#32, .binop .i32 .add,
  .local_get 16, .binop .i32 .add, .local_tee 1, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 1, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 15, .i32_const 1#32,
  .binop .i32 .add, .local_tee 15, .i32_const 64#32, .relop .i32 .gt_u, .br_if 4, .local_get 9,
  .i32_const 4294967137#32, .binop .i32 .add, .i32_const 4294967134#32, .relop .i32 .le_u,
  .br_if 4, .local_get 2, .i32_const 768#32, .binop .i32 .add, .local_get 9, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w16 ⟨0, 0⟩, .local_get 2, .i32_const 928#32, .binop .i32 .add,
  .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .local_get 19, .i32_const 1#32, .binop .i32 .shr_u, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_get 18, .i32_const 1#32, .binop .i32 .shr_u,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .i32_const 2#32, .binop .i32 .add, .local_set 9, .br 2]

@[expose] def wf_122_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 9, .relop .i32 .eq, .br_if 2, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 4294967280#32, .binop .i32 .add, .local_tee 5,
  .br_if 0]

@[expose] def wf_122_s10 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 11,
  .local_set 5, .local_get 4, .local_set 1, .loop (.empty) (wf_122_s9)]

@[expose] def wf_122_s11 : List WInstr := [.local_get 19, .i32_const 2#32, .relop .i32 .ge_u,
  .br_if 0, .i64_const 0#64, .local_set 21, .br 3]

@[expose] def wf_122_s12 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 9, .relop .i32 .eq, .br_if 3, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_set 5, .local_get 22,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 22, .br_if 0]

@[expose] def wf_122_s13 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 2,
  .local_set 5, .local_get 2, .i32_const 512#32, .binop .i32 .add, .local_set 1, .local_get 8,
  .local_set 22, .loop (.empty) (wf_122_s12)]

@[expose] def wf_122_s14 : List WInstr := [.block (.empty) (wf_122_s10), .i32_const 1#32,
  .local_set 20, .block (.empty) (wf_122_s11), .block (.empty) (wf_122_s13), .local_get 21,
  .i64_const 18446744073709551360#64, .binop .i64 .and, .local_set 21, .i32_const 0#32,
  .local_set 20, .br 2]

@[expose] def wf_122_s15 : List WInstr := [.block (.empty) (wf_122_s14), .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_set 21,
  .i32_const 1#32, .local_set 20, .br 1]

@[expose] def wf_122_s16 : List WInstr := [.block (.empty) (wf_122_s15), .local_get 5,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 21]

@[expose] def wf_122_s17 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 9, .relop .i32 .eq, .br_if 2, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 4294967280#32, .binop .i32 .add, .local_tee 5,
  .br_if 0]

@[expose] def wf_122_s18 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 11,
  .local_set 5, .local_get 4, .local_set 1, .loop (.empty) (wf_122_s17)]

@[expose] def wf_122_s19 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 9, .relop .i32 .eq, .br_if 1, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_set 5, .local_get 22,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 22, .eqz .i32, .br_if 7, .br 0]

@[expose] def wf_122_s20 : List WInstr := [.loop (.empty) (wf_122_s19)]

@[expose] def wf_122_s21 : List WInstr := [.block (.empty) (wf_122_s18), .i64_const 0#64,
  .local_set 23, .local_get 18, .i32_const 2#32, .relop .i32 .lt_u, .br_if 1, .local_get 8,
  .eqz .i32, .br_if 5, .local_get 2, .local_set 5, .local_get 2, .i32_const 512#32,
  .binop .i32 .add, .local_set 1, .local_get 8, .local_set 22, .block (.empty) (wf_122_s20),
  .local_get 5, .load .i64 .w64 false ⟨0, 3⟩, .local_set 23, .br 1]

@[expose] def wf_122_s22 : List WInstr := [.block (.empty) (wf_122_s21), .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_set 23]

@[expose] def wf_122_s23 : List WInstr := [.block (.empty) (wf_122_s5), .local_get 17,
  .eqz .i32, .br_if 0, .block (.empty) (wf_122_s7), .local_get 17, .local_get 12,
  .relop .i32 .le_u, .br_if 3, .local_get 17, .local_get 14, .relop .i32 .gt_u, .br_if 3,
  .local_get 13, .local_get 17, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 18, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 19, .block (.empty) (wf_122_s8), .local_get 19,
  .i32_const 1#32, .binop .i32 .shr_u, .local_set 9, .block (.empty) (wf_122_s16),
  .local_get 18, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9,
  .block (.empty) (wf_122_s22), .local_get 20, .eqz .i32, .br_if 3, .local_get 8,
  .i32_const 64#32, .relop .i32 .ge_u, .br_if 3, .local_get 2, .i32_const 512#32,
  .binop .i32 .add, .local_get 8, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 8, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 3, .local_get 23,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .binop .i64 .and, .local_get 23,
  .local_get 18, .i32_const 1#32, .binop .i32 .and, .select, .local_get 3, .local_get 21,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .binop .i64 .and, .local_get 21,
  .local_get 19, .i32_const 1#32, .binop .i32 .and, .select, .binop .i64 .and,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 1#32]

@[expose] def wf_122_s24 : List WInstr := [.binop .i32 .add, .local_set 8]

@[expose] def wf_122_s25 : List WInstr :=
  wf_122_s23 ++ wf_122_s24

@[expose] def wf_122_s26 : List WInstr := [.block (.empty) (wf_122_s25), .local_get 16,
  .local_set 9]

@[expose] def wf_122_s27 : List WInstr := [.local_get 2, .i32_const 928#32, .binop .i32 .add,
  .local_get 9, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 16, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 17,
  .block (.empty) (wf_122_s26), .local_get 9, .br_if 0]

@[expose] def wf_122_s28 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .relop .i32 .eq, .br_if 2, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .local_set 4, .local_get 11, .i32_const 4294967280#32, .binop .i32 .add, .local_tee 11,
  .br_if 0]

@[expose] def wf_122_s29 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0,
  .loop (.empty) (wf_122_s28)]

@[expose] def wf_122_s30 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .relop .i32 .eq, .br_if 2, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_set 5, .local_get 8,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .eqz .i32, .br_if 4, .br 0]

@[expose] def wf_122_s31 : List WInstr := [.block (.empty) (wf_122_s29), .i64_const 0#64,
  .local_set 21, .local_get 7, .i32_const 2#32, .relop .i32 .lt_u, .br_if 2, .local_get 8,
  .eqz .i32, .br_if 3, .local_get 2, .local_set 5, .local_get 2, .i32_const 512#32,
  .binop .i32 .add, .local_set 1, .loop (.empty) (wf_122_s30)]

@[expose] def wf_122_s32 : List WInstr := [.block (.empty) (wf_122_s31), .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_set 21, .br 1]

@[expose] def wf_122_s33 : List WInstr := [.block (.empty) (wf_122_s32), .local_get 5,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 21]

@[expose] def wf_122_s34 : List WInstr := [.loop (.empty) (wf_122_s27),
  .block (.empty) (wf_122_s33), .i32_const 1#32, .local_set 1, .local_get 0, .local_get 3,
  .local_get 21, .i64_const 18446744073709551615#64, .binop .i64 .xor, .binop .i64 .and,
  .local_get 21, .local_get 7, .i32_const 1#32, .binop .i32 .and, .select,
  .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_122_s35 : List WInstr := [.block (.empty) (wf_122_s34), .i32_const 0#32,
  .local_set 1, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_122_s36 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 1568#32, .binop .i32 .sub, .local_tee 2, .local_set 24, .i32_const 1020#32,
  .local_get 24, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 3, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 6, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 7, .i32_const 0#32,
  .local_set 8, .block (.empty) (wf_122_s0), .i32_const 1#32, .local_set 9,
  .block (.empty) (wf_122_s1), .block (.empty) (wf_122_s2), .block (.empty) (wf_122_s3),
  .local_get 2, .i32_const 0#32, .store .i32 .w8 ⟨768, 0⟩, .local_get 2, .local_get 7,
  .i32_const 1#32, .binop .i32 .shr_u, .local_tee 10, .store .i32 .w32 ⟨928, 2⟩, .local_get 6,
  .i32_const 4#32, .binop .i32 .shl, .local_set 11, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 1, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12,
  .i32_const 4294967295#32, .binop .i32 .xor, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 13, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_get 1,
  .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .local_get 12, .binop .i32 .add,
  .local_set 14, .i32_const 0#32, .local_set 15, .block (.empty) (wf_122_s35), .local_get 0,
  .local_get 1, .store .i32 .w8 ⟨8, 0⟩, .local_get 2, .i32_const 1568#32, .binop .i32 .add,
  .local_set 24, .i32_const 1020#32, .local_get 24, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_122 : WFunc where
  name := "wasm_fn_121"
  typeIdx := 4
  locals := [.i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i64, .i32]
  body := wf_122_s36

@[expose] def wf_123_s0 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 10,
  .local_get 12, .binop .i32 .add, .local_set 11]

@[expose] def wf_123_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add,
  .i32_const 1#32, .binop .i32 .add, .local_tee 12, .eqz .i32, .br_if 0, .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 289, .local_set 2, .local_get 12,
  .eqz .i32, .br_if 0, .local_get 2, .i32_const 255#32, .local_get 12, .memory_fill]

@[expose] def wf_123_s2 : List WInstr := [.local_get 3, .br_if 0, .local_get 10, .local_set 14,
  .br 1]

@[expose] def wf_123_s3 : List WInstr := [.local_get 17, .i32_const 4294967292#32,
  .relop .i32 .ne, .br_if 0, .local_get 8, .local_set 13, .br 1]

@[expose] def wf_123_s4 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_123_s5 : List WInstr := [.local_get 17, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_123_s6 : List WInstr := [.block (.empty) (wf_123_s4),
  .block (.empty) (wf_123_s5), .local_get 17, .i32_const 1#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_123_s7 : List WInstr := [.local_get 8, .local_get 13, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_123_s3), .local_get 12, .i32_const 1#32, .binop .i32 .add,
  .local_set 13, .block (.empty) (wf_123_s6), .local_get 9, .local_get 8, .local_get 13,
  .local_get 8, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 8, .call 303, .local_tee 9, .local_get 8, .binop .i32 .add, .local_set 13,
  .local_get 9, .local_get 17, .binop .i32 .add, .local_set 8]

@[expose] def wf_123_s8 : List WInstr := [.local_get 11, .local_get 14, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 11, .br 1]

@[expose] def wf_123_s9 : List WInstr := [.local_get 17, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 18, .i32_const 1#32, .binop .i32 .shr_u, .local_get 18, .binop .i32 .add,
  .local_set 11, .br 1]

@[expose] def wf_123_s10 : List WInstr := [.block (.empty) (wf_123_s8),
  .block (.empty) (wf_123_s9), .local_get 17, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 11]

@[expose] def wf_123_s11 : List WInstr := [.local_get 10, .local_get 11, .relop .i32 .ne,
  .br_if 0, .local_get 11, .local_get 14, .binop .i32 .sub, .local_tee 17,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 17, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 18, .i32_const 1#32, .binop .i32 .add, .local_set 10,
  .block (.empty) (wf_123_s10), .local_get 14, .local_get 11, .local_get 10, .local_get 11,
  .local_get 10, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 10,
  .call 303, .local_tee 14, .local_get 10, .binop .i32 .add, .local_set 11, .local_get 14,
  .local_get 17, .binop .i32 .add, .local_set 10]

@[expose] def wf_123_s12 : List WInstr := [.local_get 8, .local_get 9, .binop .i32 .sub,
  .local_tee 17, .i32_const 2#32, .binop .i32 .shr_s, .local_set 12,
  .block (.empty) (wf_123_s7), .local_get 8, .local_get 16, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_123_s11), .local_get 10, .local_get 12, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 15, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 16, .i32_const 2#32,
  .binop .i32 .add, .local_set 16, .local_get 15, .i32_const 4#32, .binop .i32 .add,
  .local_set 15, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 10,
  .i32_const 4#32, .binop .i32 .add, .local_set 10, .local_get 3, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 3, .br_if 0]

@[expose] def wf_123_s13 : List WInstr := [.block (.empty) (wf_123_s2), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 15, .i32_const 2#32, .local_set 16,
  .local_get 10, .local_set 14, .loop (.empty) (wf_123_s12)]

@[expose] def wf_123_s14 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 11, .i32_const 0#32, .local_set 17, .br 1]

@[expose] def wf_123_s15 : List WInstr := [.block (.empty) (wf_123_s14), .i32_const 0#32,
  .local_get 6, .call 303, .local_tee 17, .local_get 6, .binop .i32 .add, .local_set 11]

@[expose] def wf_123_s16 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 15, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 18, .relop .i32 .ne,
  .br_if 0, .local_get 17, .local_set 12, .br 1]

@[expose] def wf_123_s17 : List WInstr := [.local_get 12, .local_get 17, .binop .i32 .sub,
  .local_tee 16, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 12,
  .local_set 11, .local_get 12, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .br 3]

@[expose] def wf_123_s18 : List WInstr := [.local_get 12, .local_get 17, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 12, .br 1]

@[expose] def wf_123_s19 : List WInstr := [.local_get 16, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 11, .binop .i32 .add, .local_set 12, .br 1]

@[expose] def wf_123_s20 : List WInstr := [.block (.empty) (wf_123_s18),
  .block (.empty) (wf_123_s19), .local_get 16, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 12]

@[expose] def wf_123_s21 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_123_s17), .local_get 16, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 11, .i32_const 1#32, .binop .i32 .add, .local_set 3, .block (.empty) (wf_123_s20),
  .local_get 17, .local_get 12, .local_get 3, .local_get 12, .local_get 3, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 17,
  .local_get 12, .binop .i32 .add, .local_set 11, .local_get 17, .local_get 16,
  .binop .i32 .add, .local_set 12]

@[expose] def wf_123_s22 : List WInstr := [.local_get 15, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 16, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_123_s21),
  .local_get 12, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_123_s23 : List WInstr := [.local_get 13, .local_get 9, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_123_s24 : List WInstr := [.local_get 5, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_get 3, .binop .i32 .add,
  .local_set 13, .br 1]

@[expose] def wf_123_s25 : List WInstr := [.block (.empty) (wf_123_s23),
  .block (.empty) (wf_123_s24), .local_get 5, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 13]

@[expose] def wf_123_s26 : List WInstr := [.local_get 8, .local_get 13, .relop .i32 .ne,
  .br_if 0, .local_get 5, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 1#32, .binop .i32 .add, .local_set 8, .block (.empty) (wf_123_s25), .local_get 9,
  .local_get 13, .local_get 8, .local_get 13, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 8, .call 303, .local_tee 9, .local_get 8,
  .binop .i32 .add, .local_set 13, .local_get 9, .local_get 5, .binop .i32 .add, .local_set 8]

@[expose] def wf_123_s27 : List WInstr := [.local_get 2, .local_get 16, .i32_const 1#32,
  .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and, .binop .i32 .add, .local_tee 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0, .local_get 16, .i32_const 4294967294#32, .binop .i32 .and, .local_set 4,
  .local_get 8, .local_get 9, .binop .i32 .sub, .local_tee 5, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 3, .block (.empty) (wf_123_s26), .local_get 8, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .i32_const 4#32, .binop .i32 .add, .local_set 8]

@[expose] def wf_123_s28 : List WInstr := [.local_get 12, .local_get 17, .binop .i32 .sub,
  .local_tee 3, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 12,
  .local_set 11, .br 1]

@[expose] def wf_123_s29 : List WInstr := [.local_get 12, .local_get 17, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 12, .br 1]

@[expose] def wf_123_s30 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 12, .br 1]

@[expose] def wf_123_s31 : List WInstr := [.block (.empty) (wf_123_s29),
  .block (.empty) (wf_123_s30), .local_get 3, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 12]

@[expose] def wf_123_s32 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_123_s28), .local_get 3, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 6, .i32_const 1#32, .binop .i32 .add, .local_set 11, .block (.empty) (wf_123_s31),
  .local_get 17, .local_get 12, .local_get 11, .local_get 12, .local_get 11, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 17,
  .local_get 12, .binop .i32 .add, .local_set 11, .local_get 17, .local_get 3, .binop .i32 .add,
  .local_set 12]

@[expose] def wf_123_s33 : List WInstr := [.block (.empty) (wf_123_s22),
  .block (.empty) (wf_123_s27), .local_get 3, .i32_const 1#32, .binop .i32 .shl, .local_get 16,
  .i32_const 1#32, .binop .i32 .and, .binop .i32 .or, .local_set 16,
  .block (.empty) (wf_123_s32), .local_get 12, .local_get 16, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_123_s34 : List WInstr := [.block (.empty) (wf_123_s33), .local_get 12,
  .i32_const 4#32, .binop .i32 .add, .local_set 12, .local_get 15, .i32_const 4#32,
  .binop .i32 .add, .local_tee 15, .local_get 18, .relop .i32 .ne, .br_if 0]

@[expose] def wf_123_s35 : List WInstr := [.block (.empty) (wf_123_s16), .local_get 17,
  .local_set 12, .loop (.empty) (wf_123_s34)]

@[expose] def wf_123_s36 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .ne,
  .br_if 0, .local_get 3, .local_set 15, .br 1]

@[expose] def wf_123_s37 : List WInstr := [.local_get 11, .i32_const 10#32, .binop .i32 .add,
  .local_tee 8, .i32_const 11#32, .relop .i32 .lt_u, .br_if 0, .local_get 16, .local_get 8,
  .i32_const 20#32, .local_get 8, .i32_const 20#32, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 8, .call 303, .local_tee 16, .local_get 8, .binop .i32 .add,
  .local_set 3]

@[expose] def wf_123_s38 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 9, .local_get 15, .memory_copy]

@[expose] def wf_123_s39 : List WInstr := [.block (.empty) (wf_123_s36),
  .block (.empty) (wf_123_s37), .local_get 16, .i32_const 40#32, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_123_s38), .local_get 8, .local_get 15, .binop .i32 .add, .local_set 15]

@[expose] def wf_123_s40 : List WInstr := [.local_get 3, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_123_s41 : List WInstr := [.local_get 11, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 13, .binop .i32 .add, .local_set 3, .br 1]

@[expose] def wf_123_s42 : List WInstr := [.block (.empty) (wf_123_s40),
  .block (.empty) (wf_123_s41), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 3]

@[expose] def wf_123_s43 : List WInstr := [.local_get 8, .i32_const 2#32, .binop .i32 .shr_s,
  .local_get 10, .local_get 14, .binop .i32 .sub, .local_tee 10, .i32_const 2#32,
  .binop .i32 .shr_s, .binop .i32 .add, .local_tee 15, .local_get 3, .local_get 16,
  .binop .i32 .sub, .local_tee 11, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13,
  .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_123_s42), .local_get 16, .local_get 3,
  .local_get 15, .local_get 3, .local_get 15, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 15, .call 303, .local_tee 16, .local_get 15, .binop .i32 .add,
  .local_set 3]

@[expose] def wf_123_s44 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 14, .local_get 10, .memory_copy]

@[expose] def wf_123_s45 : List WInstr := [.local_get 10, .local_get 14, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_123_s43), .local_get 16, .local_get 8, .binop .i32 .add,
  .local_set 8, .block (.empty) (wf_123_s44), .local_get 8, .local_get 10, .binop .i32 .add,
  .local_tee 15, .local_get 16, .binop .i32 .sub, .local_set 8]

@[expose] def wf_123_s46 : List WInstr := [.local_get 3, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 15, .br 1]

@[expose] def wf_123_s47 : List WInstr := [.local_get 15, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 11, .binop .i32 .add, .local_set 15, .br 1]

@[expose] def wf_123_s48 : List WInstr := [.block (.empty) (wf_123_s46),
  .block (.empty) (wf_123_s47), .local_get 15, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 15]

@[expose] def wf_123_s49 : List WInstr := [.local_get 8, .i32_const 2#32, .binop .i32 .shr_s,
  .local_get 12, .local_get 17, .binop .i32 .sub, .local_tee 12, .i32_const 2#32,
  .binop .i32 .shr_s, .binop .i32 .add, .local_tee 10, .local_get 3, .local_get 16,
  .binop .i32 .sub, .local_tee 15, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11,
  .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_123_s48), .local_get 16, .local_get 15,
  .local_get 10, .local_get 15, .local_get 10, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .call 303, .local_set 16]

@[expose] def wf_123_s50 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 17, .local_get 12, .memory_copy]

@[expose] def wf_123_s51 : List WInstr := [.local_get 12, .local_get 17, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_123_s49), .local_get 16, .local_get 8, .binop .i32 .add,
  .local_set 8, .block (.empty) (wf_123_s50), .local_get 8, .local_get 12, .binop .i32 .add,
  .local_tee 15, .local_get 16, .binop .i32 .sub, .local_set 8]

@[expose] def wf_123_s52 : List WInstr := [.local_get 15, .local_get 16, .relop .i32 .eq,
  .local_tee 12, .br_if 0, .local_get 10, .i32_const 1073741824#32, .relop .i32 .ge_u, .br_if 0,
  .local_get 0, .i32_const 0#32, .local_get 8, .call 303, .local_tee 10,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 10, .local_get 8, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_123_s53 : List WInstr := [.local_get 0, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 8, .i32_const 4#32, .binop .i32 .add,
  .local_tee 8, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_123_s54 : List WInstr := [.local_get 12, .br_if 0, .local_get 16, .local_set 8,
  .loop (.empty) (wf_123_s53)]

@[expose] def wf_123_s55 : List WInstr := [.local_get 17, .eqz .i32, .br_if 0, .local_get 17,
  .call 292]

@[expose] def wf_123_s56 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_123_s57 : List WInstr := [.local_get 14, .eqz .i32, .br_if 0, .local_get 14,
  .call 292]

@[expose] def wf_123_s58 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_123_s59 : List WInstr := [.i32_const 0#32, .local_set 2, .i32_const 0#32,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 5, .binop .i32 .sub, .local_tee 6, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 7, .binop .i32 .add, .i32_const 1#32, .binop .i32 .add, .local_tee 8,
  .i32_const 2#32, .binop .i32 .shl, .i32_const 16#32, .local_get 8, .select, .local_tee 8,
  .call 303, .local_tee 9, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32,
  .local_set 10, .i32_const 0#32, .local_set 11, .block (.empty) (wf_123_s0),
  .block (.empty) (wf_123_s1), .local_get 9, .local_get 8, .binop .i32 .add, .local_set 13,
  .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_set 8, .block (.empty) (wf_123_s13),
  .block (.empty) (wf_123_s15), .block (.empty) (wf_123_s35), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .i32_const 40#32, .call 289, .local_tee 16,
  .i64_const 0#64, .store .i64 .w64 ⟨24, 2⟩, .local_get 16, .local_get 8, .local_get 9,
  .binop .i32 .sub, .local_tee 15, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 16, .local_get 7, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 16, .local_get 3, .store .i32 .w32 ⟨12, 2⟩, .local_get 16, .i32_const 2#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 16, .i64_const 5122576961#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 16, .i32_const 32#32, .binop .i32 .add]

@[expose] def wf_123_s60 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 16, .i32_const 40#32, .binop .i32 .add, .local_set 3, .block (.empty) (wf_123_s39),
  .local_get 15, .local_get 16, .binop .i32 .sub, .local_set 8, .block (.empty) (wf_123_s45),
  .block (.empty) (wf_123_s51), .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 16, .local_get 8,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10, .store .i32 .w32 ⟨36, 2⟩,
  .block (.empty) (wf_123_s52), .block (.empty) (wf_123_s54), .local_get 16, .call 292,
  .block (.empty) (wf_123_s55), .block (.empty) (wf_123_s56), .block (.empty) (wf_123_s57),
  .block (.empty) (wf_123_s58)]

@[expose] def wf_123_s61 : List WInstr :=
  wf_123_s59 ++ wf_123_s60

@[expose] def wf_123 : WFunc where
  name := "wasm_fn_122"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32]
  body := wf_123_s61

@[expose] def wf_124_s0 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_124_s1 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .i32_const 1#32, .binop .i32 .shr_u, .local_get 4, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_124_s2 : List WInstr := [.block (.empty) (wf_124_s0),
  .block (.empty) (wf_124_s1), .local_get 4, .i32_const 1#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_124_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_tee 4, .i32_const 1#32, .binop .i32 .add, .local_tee 5, .eqz .i32, .br_if 0,
  .block (.empty) (wf_124_s2), .local_get 0, .local_get 3, .local_get 2, .local_get 5,
  .local_get 2, .local_get 5, .relop .i32 .gt_u, .select, .local_tee 5, .call 303, .local_tee 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .local_get 5, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 2, .local_get 4, .binop .i32 .add,
  .local_tee 2, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_124_s4 : List WInstr := [.local_get 2, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_124_s5 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_get 3, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_124_s6 : List WInstr := [.block (.empty) (wf_124_s4),
  .block (.empty) (wf_124_s5), .local_get 3, .i32_const 1#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_124_s7 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub, .local_tee 3, .i32_const 1#32,
  .binop .i32 .add, .local_tee 6, .eqz .i32, .br_if 0, .block (.empty) (wf_124_s6),
  .local_get 0, .local_get 5, .local_get 2, .local_get 6, .local_get 2, .local_get 6,
  .relop .i32 .gt_u, .select, .local_tee 6, .call 303, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 2, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 2, .local_get 3, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_124_s8 : List WInstr := [.local_get 2, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_124_s9 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_get 3, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_124_s10 : List WInstr := [.block (.empty) (wf_124_s8),
  .block (.empty) (wf_124_s9), .local_get 3, .i32_const 1#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_124_s11 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub, .local_tee 3, .i32_const 1#32,
  .binop .i32 .add, .local_tee 6, .eqz .i32, .br_if 0, .block (.empty) (wf_124_s10),
  .local_get 0, .local_get 5, .local_get 2, .local_get 6, .local_get 2, .local_get 6,
  .relop .i32 .gt_u, .select, .local_tee 6, .call 303, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 2, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 2, .local_get 3, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_124_s12 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_124_s13 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .i32_const 1#32, .binop .i32 .shr_u, .local_get 4, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_124_s14 : List WInstr := [.block (.empty) (wf_124_s12),
  .block (.empty) (wf_124_s13), .local_get 4, .i32_const 1#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_124_s15 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub, .local_tee 4, .i32_const 1#32,
  .binop .i32 .add, .local_tee 5, .eqz .i32, .br_if 0, .block (.empty) (wf_124_s14),
  .local_get 0, .local_get 3, .local_get 2, .local_get 5, .local_get 2, .local_get 5,
  .relop .i32 .gt_u, .select, .local_tee 5, .call 303, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 2, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 2, .local_get 4, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_124_s16 : List WInstr := [.block (.empty) (wf_124_s3), .local_get 2,
  .local_get 1, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .i32_const 8#32, .binop .i32 .shr_u, .local_set 4,
  .block (.empty) (wf_124_s7), .local_get 2, .local_get 4, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .i32_const 16#32, .binop .i32 .shr_u, .local_set 4,
  .block (.empty) (wf_124_s11), .local_get 2, .local_get 4, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .local_tee 2, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_124_s15), .local_get 2,
  .local_get 1, .i32_const 24#32, .binop .i32 .shr_u, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_124 : WFunc where
  name := "wasm_fn_123"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_124_s16

@[expose] def wf_125_s0 : List WInstr := [.local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_set 5,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4, .br_if 0]

@[expose] def wf_125_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .binop .i32 .add, .i32_const 1#32, .binop .i32 .add, .local_tee 4, .eqz .i32, .br_if 0,
  .local_get 0, .local_get 4, .i32_const 5#32, .binop .i32 .shl, .local_tee 5, .call 289,
  .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .local_get 5,
  .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_set 5,
  .loop (.empty) (wf_125_s0), .local_get 0, .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_125_s2 : List WInstr := [.local_get 5, .i32_const 40#32, .binop .i32 .add,
  .local_get 6, .i64_const 30#64, .binop .i64 .shr_u, .local_get 6, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 56#32, .binop .i32 .add,
  .local_get 6, .i64_const 4354685564936845354#64, .binop .i64 .add, .local_tee 7,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 48#32, .binop .i32 .add,
  .local_get 6, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_tee 7,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add,
  .local_tee 5, .local_get 6]

@[expose] def wf_125_s3 : List WInstr := [.i64_const 7046029254386353131#64, .binop .i64 .add,
  .local_tee 7, .i64_const 30#64, .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i64_const 8709371129873690708#64,
  .binop .i64 .add, .local_set 6, .local_get 4, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 4, .br_if 0]

@[expose] def wf_125_s4 : List WInstr :=
  wf_125_s2 ++ wf_125_s3

@[expose] def wf_125_s5 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 1#32, .binop .i32 .add, .local_tee 5, .i32_const 2#32, .local_get 5,
  .i32_const 2#32, .relop .i32 .gt_u, .select, .i32_const 4294967295#32, .binop .i32 .add,
  .local_set 4, .i64_const 15755400384260043839#64, .local_set 6, .local_get 2, .local_set 5,
  .loop (.empty) (wf_125_s4)]

@[expose] def wf_125_s6 : List WInstr := [.local_get 3, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 6, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 6, .local_get 1, .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 9, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 10, .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 11, .br 1]

@[expose] def wf_125_s7 : List WInstr := [.block (.empty) (wf_125_s6), .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 9, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 10, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .local_set 11]

@[expose] def wf_125_s8 : List WInstr := [.local_get 3, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 7, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 7, .local_get 1, .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 12, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 13, .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 14, .br 1]

@[expose] def wf_125_s9 : List WInstr := [.block (.empty) (wf_125_s8), .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 12, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 13, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .local_set 14]

@[expose] def wf_125_s10 : List WInstr := [.local_get 2, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4#32, .binop .i32 .shl,
  .i32_const 4294967264#32, .binop .i32 .and, .binop .i32 .add, .local_tee 1,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 6, .block (.empty) (wf_125_s7), .local_get 2,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .i32_const 4#32, .binop .i32 .shl, .i32_const 4294967264#32, .binop .i32 .and,
  .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 3⟩, .local_set 7,
  .block (.empty) (wf_125_s9), .local_get 5, .i32_const 56#32, .binop .i32 .add, .local_get 12,
  .local_get 9, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 48#32,
  .binop .i32 .add, .local_get 13, .local_get 10, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 40#32, .binop .i32 .add, .local_get 14, .local_get 11,
  .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add,
  .local_tee 5, .local_get 7, .local_get 6, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_set 4, .local_get 0, .i32_const 1#32,
  .binop .i32 .add, .local_tee 0, .local_get 8, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_125_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 3, .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 5, .local_get 0, .local_get 4, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_set 8, .i32_const 0#32, .local_set 0, .loop (.empty) (wf_125_s10)]

@[expose] def wf_125_s12 : List WInstr := [.local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 2, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_125_s1),
  .block (.empty) (wf_125_s5), .block (.empty) (wf_125_s11)]

@[expose] def wf_125 : WFunc where
  name := "wasm_fn_124"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64]
  body := wf_125_s12

@[expose] def funcsS17 : List WFunc := [wf_122, wf_123, wf_124, wf_125]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS17
