/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S32 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS32

open LeanQbe.T.Wasm

@[expose] def wf_215_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 7,
  .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0, .local_get 7, .local_get 6,
  .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_215_s1 : List WInstr := [.local_get 9, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_215_s2 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_215_s3 : List WInstr := [.block (.empty) (wf_215_s1),
  .block (.empty) (wf_215_s2), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_215_s4 : List WInstr := [.local_get 7, .local_get 9, .relop .i32 .ne, .br_if 0,
  .local_get 9, .local_get 8, .binop .i32 .sub, .local_tee 11, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12,
  .i32_const 1#32, .binop .i32 .add, .local_set 7, .block (.empty) (wf_215_s3), .local_get 8,
  .local_get 9, .local_get 7, .local_get 9, .local_get 7, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 8, .local_get 7,
  .binop .i32 .add, .local_set 9, .local_get 8, .local_get 11, .binop .i32 .add, .local_set 7]

@[expose] def wf_215_s5 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 3, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10,
  .block (.empty) (wf_215_s4), .local_get 7, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7]

@[expose] def wf_215_s6 : List WInstr := [.block (.empty) (wf_215_s5), .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .local_set 3, .local_get 6, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_215_s7 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .i32_const 3#32, .binop .i32 .shl,
  .local_set 6, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .i32_const 0#32,
  .local_set 9, .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 7,
  .loop (.empty) (wf_215_s6)]

@[expose] def wf_215_s8 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 11, .br 1]

@[expose] def wf_215_s9 : List WInstr := [.local_get 3, .local_get 12, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_215_s8), .local_get 10, .i32_const 3#32, .binop .i32 .shr_u,
  .local_set 11]

@[expose] def wf_215_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .local_get 6,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .binop .i32 .sub, .local_tee 10,
  .i32_const 4294967280#32, .relop .i32 .eq, .br_if 0, .i32_const 4#32, .local_set 11,
  .local_get 10, .i32_const 4#32, .binop .i32 .shr_s, .local_tee 13, .i32_const 1#32,
  .binop .i32 .add, .local_set 14, .block (.empty) (wf_215_s9), .local_get 6, .local_get 11,
  .local_get 14, .local_get 11, .local_get 14, .relop .i32 .gt_u, .select, .call 220,
  .local_get 6, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3]

@[expose] def wf_215_s11 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨156, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_215_s12 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨144, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_215_s13 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨132, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_215_s14 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_215_s15 : List WInstr := [.block (.empty) (wf_215_s14), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_215_s16 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 9, .local_get 5, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_set 3, .loop (.empty) (wf_215_s15)]

@[expose] def wf_215_s17 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_215_s18 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_215_s19 : List WInstr := [.block (.empty) (wf_215_s18), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_215_s20 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 5, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_215_s19), .local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 3]

@[expose] def wf_215_s21 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_215_s22 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 16, .local_get 16, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 192#32, .binop .i32 .sub, .local_tee 5,
  .local_set 16, .i32_const 1020#32, .local_get 16, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_215_s0), .local_get 5, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨132, 2⟩, .local_tee 7, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 5, .local_get 6, .load .i32 .w32 false ⟨136, 2⟩, .local_get 7, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨188, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 6, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨184, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .local_get 1,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .call 203, .i32_const 0#32, .local_set 7,
  .local_get 0, .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨120, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨92, 2⟩, .local_get 1,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 1, .local_get 1,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 9,
  .block (.empty) (wf_215_s7), .block (.empty) (wf_215_s10), .local_get 3, .local_get 9,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 7, .store .i32 .w32 ⟨8, 2⟩, .local_get 3,
  .local_get 8, .store .i32 .w32 ⟨4, 2⟩, .local_get 3]

@[expose] def wf_215_s23 : List WInstr := [.local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .local_get 2, .call 121, .local_get 5, .i32_const 136#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 144#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 152#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 160#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 64#32,
  .binop .i32 .add, .i32_const 40#32, .binop .i32 .add, .local_get 5, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 112#32, .binop .i32 .add, .local_get 5, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 120#32,
  .binop .i32 .add, .local_get 5, .i32_const 16#32, .binop .i32 .add, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 1#32, .store .i32 .w16 ⟨64, 1⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨128, 3⟩, .local_get 5, .load .i32 .w32 false ⟨16, 2⟩, .local_set 3,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩, .local_get 5, .local_get 3,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 5, .load .i64 .w64 false ⟨20, 2⟩, .local_set 15,
  .local_get 5, .i64_const 0#64]

@[expose] def wf_215_s24 : List WInstr := [.store .i64 .w64 ⟨20, 2⟩, .local_get 5,
  .local_get 15, .store .i64 .w64 ⟨84, 2⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨96, 3⟩, .local_get 4, .local_get 5,
  .i32_const 64#32, .binop .i32 .add, .call 182, .drop, .block (.empty) (wf_215_s11),
  .block (.empty) (wf_215_s12), .block (.empty) (wf_215_s13), .block (.empty) (wf_215_s16),
  .block (.empty) (wf_215_s17), .block (.empty) (wf_215_s20), .block (.empty) (wf_215_s21),
  .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_get 2, .call 219, .drop, .local_get 5,
  .i32_const 192#32, .binop .i32 .add, .local_set 16, .i32_const 1020#32, .local_get 16,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_215_s25 : List WInstr :=
  wf_215_s22 ++ wf_215_s23 ++ wf_215_s24

@[expose] def wf_215 : WFunc where
  name := "wasm_fn_214"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_215_s25

@[expose] def wf_216_s0 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨4, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 0, .local_get 1, .local_get 2,
  .local_get 3, .call 221, .return_]

@[expose] def wf_216_s1 : List WInstr := [.block (.empty) (wf_216_s0), .local_get 0,
  .local_get 1, .local_get 2, .local_get 3, .call 222]

@[expose] def wf_216 : WFunc where
  name := "wasm_fn_215"
  typeIdx := 2
  locals := []
  body := wf_216_s1

@[expose] def wf_217_s0 : List WInstr := [.local_get 2, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 5,
  .br_if 0, .local_get 1, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .relop .i32 .ge_u, .br_if 2, .local_get 1, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 7, .br 1]

@[expose] def wf_217_s1 : List WInstr := [.block (.empty) (wf_217_s0), .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 1, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 7, .relop .i32 .le_u, .br_if 1, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6]

@[expose] def wf_217_s2 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 4, .block (.empty) (wf_217_s1), .local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 6, .local_get 7, .binop .i32 .add, .local_get 1, .local_get 5, .select,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_217_s3 : List WInstr := [.block (.empty) (wf_217_s2), .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_217_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .eqz .i32, .br_if 0, .local_get 1, .load .i32 .w8 false ⟨272, 0⟩, .i32_const 1#32,
  .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨276, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨280, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_217_s3)]

@[expose] def wf_217_s5 : List WInstr := [.block (.empty) (wf_217_s4)]

@[expose] def wf_217 : WFunc where
  name := "wasm_fn_216"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_217_s5

@[expose] def wf_218_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨276, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨256, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s2 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨272, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_218_s1), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨272, 0⟩]

@[expose] def wf_218_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨228, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨216, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨204, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨192, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨180, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨168, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨156, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_218_s10 : List WInstr := [.block (.empty) (wf_218_s0),
  .block (.empty) (wf_218_s2), .block (.empty) (wf_218_s3), .block (.empty) (wf_218_s4),
  .block (.empty) (wf_218_s5), .block (.empty) (wf_218_s6), .block (.empty) (wf_218_s7),
  .block (.empty) (wf_218_s8), .block (.empty) (wf_218_s9), .local_get 0, .call 194]

@[expose] def wf_218 : WFunc where
  name := "wasm_fn_217"
  typeIdx := 1
  locals := [.i32]
  body := wf_218_s10

@[expose] def wf_219_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_219_s1 : List WInstr := [.local_get 2, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_219_s2 : List WInstr := [.block (.empty) (wf_219_s1), .local_get 2,
  .i32_const 40#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_219_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_219_s2), .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 2]

@[expose] def wf_219_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_219_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_219_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_219_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_219_s8 : List WInstr := [.local_get 2, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_219_s9 : List WInstr := [.block (.empty) (wf_219_s8), .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_219_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_219_s9), .local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_set 2]

@[expose] def wf_219_s11 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_219_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_219_s13 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_219_s0), .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨40, 3⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨40, 3⟩,
  .block (.empty) (wf_219_s3), .block (.empty) (wf_219_s4), .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨52, 2⟩, .store .i64 .w64 ⟨52, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨52, 2⟩,
  .block (.empty) (wf_219_s5), .local_get 0, .local_get 1, .load .i64 .w64 false ⟨72, 3⟩,
  .store .i64 .w64 ⟨72, 3⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨64, 3⟩,
  .store .i64 .w64 ⟨64, 3⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨64, 3⟩, .block (.empty) (wf_219_s6),
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨88, 3⟩, .store .i64 .w64 ⟨88, 3⟩,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨80, 3⟩, .store .i64 .w64 ⟨80, 3⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨80, 3⟩, .block (.empty) (wf_219_s7), .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨104, 3⟩, .store .i64 .w64 ⟨104, 3⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨96, 3⟩, .store .i64 .w64 ⟨96, 3⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨96, 3⟩]

@[expose] def wf_219_s14 : List WInstr := [.block (.empty) (wf_219_s10),
  .block (.empty) (wf_219_s11), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨120, 2⟩,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨112, 3⟩,
  .store .i64 .w64 ⟨112, 3⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨112, 3⟩, .block (.empty) (wf_219_s12),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨124, 2⟩, .store .i64 .w64 ⟨124, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨124, 2⟩, .local_get 0, .return_]

@[expose] def wf_219_s15 : List WInstr :=
  wf_219_s13 ++ wf_219_s14

@[expose] def wf_219_s16 : List WInstr := [.local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 32#32,
  .binop .i32 .add, .local_get 1, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_219_s15),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 0]

@[expose] def wf_219 : WFunc where
  name := "wasm_fn_218"
  typeIdx := 6
  locals := [.i32, .i32, .i32]
  body := wf_219_s16

@[expose] def wf_220_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 4,
  .local_get 2, .local_set 5, .br 1]

@[expose] def wf_220_s1 : List WInstr := [.block (.empty) (wf_220_s0), .local_get 1,
  .i32_const 4#32, .binop .i32 .shl, .call 289, .local_set 4, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_220_s2 : List WInstr := [.local_get 4, .local_get 2, .binop .i32 .add,
  .local_tee 8, .local_get 5, .local_get 2, .binop .i32 .add, .local_tee 3,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_tee 8,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_set 2,
  .local_get 7, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_220_s3 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .eq, .br_if 0,
  .local_get 6, .i32_const 4#32, .binop .i32 .shr_s, .local_set 7, .i32_const 0#32,
  .local_set 2, .loop (.empty) (wf_220_s2)]

@[expose] def wf_220_s4 : List WInstr := [.local_get 5, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_220_s5 : List WInstr := [.block (.empty) (wf_220_s4), .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .local_tee 5, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_220_s6 : List WInstr := [.local_get 5, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_220_s5), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_220_s7 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .call 292]

@[expose] def wf_220_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3,
  .block (.empty) (wf_220_s1), .local_get 3, .local_get 2, .binop .i32 .sub, .local_set 6,
  .block (.empty) (wf_220_s3), .block (.empty) (wf_220_s6), .block (.empty) (wf_220_s7),
  .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 6,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .local_get 1,
  .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_220 : WFunc where
  name := "wasm_fn_219"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_220_s8

@[expose] def wf_221_s0 : List WInstr := [.local_get 7, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_221_s1 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_221_s2 : List WInstr := [.block (.empty) (wf_221_s0),
  .block (.empty) (wf_221_s1), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_221_s3 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 5, .binop .i32 .sub, .local_tee 11, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12,
  .i32_const 1#32, .binop .i32 .add, .local_set 6, .block (.empty) (wf_221_s2), .local_get 5,
  .local_get 7, .local_get 6, .local_get 7, .local_get 6, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 5, .local_get 6,
  .binop .i32 .add, .local_set 7, .local_get 5, .local_get 11, .binop .i32 .add, .local_set 6]

@[expose] def wf_221_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨16, 2⟩, .local_get 8,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .block (.empty) (wf_221_s3),
  .local_get 6, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 4#32,
  .binop .i32 .add, .local_set 8, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6,
  .local_get 9, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_221_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 9, .local_get 8,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 8, .relop .i32 .eq, .br_if 0, .i32_const 0#32,
  .local_set 5, .i32_const 0#32, .local_set 6, .i32_const 0#32, .local_set 7, .local_get 8,
  .local_get 9, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 9, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 8,
  .i32_const 0#32, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .local_tee 10, .call 303,
  .local_tee 6, .local_get 10, .binop .i32 .add, .local_set 7, .local_get 6, .local_set 5,
  .loop (.empty) (wf_221_s4)]

@[expose] def wf_221_s6 : List WInstr := [.i32_const 80#32, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 148#32, .binop .i32 .add, .i32_const 0#32, .i32_const 80#32, .memory_fill]

@[expose] def wf_221_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 272#32, .binop .i32 .sub, .local_tee 4, .local_set 16, .i32_const 1020#32,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 5, .i32_const 0#32,
  .local_set 6, .i32_const 0#32, .local_set 7, .block (.empty) (wf_221_s5), .local_get 3,
  .load .i32 .w32 false ⟨40, 2⟩, .local_set 8, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .load .i64 .w64 false ⟨44, 2⟩, .local_set 13,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 24#32,
  .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 9, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 8, .store .i32 .w32 ⟨40, 2⟩, .local_get 4,
  .local_get 13, .store .i64 .w64 ⟨44, 2⟩, .local_get 4, .local_get 9, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 4, .local_get 3, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .load .i32 .w32 false ⟨56, 2⟩, .local_set 8]

@[expose] def wf_221_s8 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨60, 2⟩,
  .local_set 9, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩, .local_get 3,
  .load .i64 .w64 false ⟨64, 3⟩, .local_set 13, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 3, .load .i64 .w64 false ⟨72, 3⟩, .local_set 14,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨68, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨88, 2⟩, .local_set 10, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 3, .load .i64 .w64 false ⟨80, 3⟩, .local_set 15,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨80, 3⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .local_get 9, .store .i32 .w32 ⟨60, 2⟩, .local_get 4,
  .local_get 13, .store .i64 .w64 ⟨64, 3⟩, .local_get 4, .local_get 14,
  .store .i64 .w64 ⟨72, 3⟩, .local_get 4, .local_get 15, .store .i64 .w64 ⟨80, 3⟩, .local_get 4,
  .local_get 10, .store .i32 .w32 ⟨88, 2⟩, .local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨92, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨96, 2⟩, .local_set 8, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 4, .local_get 8, .store .i32 .w32 ⟨96, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨100, 2⟩, .local_set 8, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 4, .local_get 8, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨104, 2⟩, .local_set 8, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 4, .local_get 8, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 4]

@[expose] def wf_221_s9 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨108, 2⟩,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 3, .load .i32 .w32 false ⟨112, 2⟩, .local_set 8,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .load .i32 .w32 false ⟨116, 2⟩, .local_set 8,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .load .i32 .w32 false ⟨120, 2⟩, .local_set 8,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 3, .load .i32 .w32 false ⟨124, 2⟩, .local_set 8,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 3, .load .i32 .w32 false ⟨128, 2⟩, .local_set 8,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 3, .load .i32 .w32 false ⟨132, 2⟩, .local_set 8,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w8 ⟨144, 0⟩,
  .block (.empty) (wf_221_s6), .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨244, 2⟩,
  .local_get 4, .local_get 5, .store .i32 .w32 ⟨228, 2⟩, .local_get 4, .local_get 6,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 4, .local_get 6, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨240, 2⟩, .local_get 4, .local_get 7,
  .store .i32 .w32 ⟨236, 2⟩]

@[expose] def wf_221_s10 : List WInstr := [.local_get 4, .i32_const 1#32,
  .store .i32 .w8 ⟨248, 0⟩, .local_get 4, .i32_const 10#32, .store .i32 .w32 ⟨252, 2⟩,
  .local_get 4, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 6, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 3,
  .i32_const 10#32, .binop .i32 .mul, .local_tee 8, .local_get 6, .local_get 8,
  .relop .i32 .lt_u, .select, .local_get 3, .i32_const 429496729#32, .relop .i32 .gt_u, .select,
  .store .i32 .w32 ⟨256, 2⟩, .local_get 0, .local_get 1, .local_get 2, .local_get 4, .call 223,
  .local_get 4, .call 224, .drop, .local_get 4, .i32_const 272#32, .binop .i32 .add,
  .local_set 16, .i32_const 1020#32, .local_get 16, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_221_s11 : List WInstr :=
  wf_221_s7 ++ wf_221_s8 ++ wf_221_s9 ++ wf_221_s10

@[expose] def wf_221 : WFunc where
  name := "wasm_fn_220"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i32]
  body := wf_221_s11

@[expose] def wf_222_s0 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .call 228, .drop, .br 2]

@[expose] def wf_222_s1 : List WInstr := [.local_get 1, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 0, .local_get 4, .load .i64 .w64 false ⟨264, 3⟩,
  .store .i64 .w64 ⟨248, 3⟩, .local_get 0, .local_get 4, .load .i64 .w64 false ⟨272, 3⟩,
  .store .i64 .w64 ⟨256, 3⟩, .local_get 0, .local_get 4, .load .i64 .w64 false ⟨280, 3⟩,
  .store .i64 .w64 ⟨264, 3⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨272, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨276, 2⟩]

@[expose] def wf_222_s2 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨304, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_222_s0), .local_get 0,
  .local_get 4, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .local_get 4, .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 0,
  .local_get 4, .load .i64 .w64 false ⟨60, 2⟩, .store .i64 .w64 ⟨44, 2⟩, .local_get 0,
  .local_get 4, .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .local_get 4, .load .i64 .w64 false ⟨24, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 4, .i32_const 16#32, .binop .i32 .add, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨72, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩, .local_get 4, .i32_const 0#32]

@[expose] def wf_222_s3 : List WInstr := [.store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨72, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨104, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨120, 2⟩, .store .i32 .w32 ⟨104, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨108, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨112, 2⟩]

@[expose] def wf_222_s4 : List WInstr := [.local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨116, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨136, 2⟩, .store .i32 .w32 ⟨120, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨136, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨140, 2⟩, .store .i32 .w32 ⟨124, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨144, 2⟩, .store .i32 .w32 ⟨128, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨148, 2⟩, .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨148, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w8 false ⟨160, 0⟩, .store .i32 .w8 ⟨144, 0⟩, .local_get 0, .local_get 4,
  .load .i64 .w64 false ⟨164, 2⟩, .store .i64 .w64 ⟨148, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨172, 2⟩, .store .i32 .w32 ⟨156, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨176, 2⟩, .store .i32 .w32 ⟨160, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨180, 2⟩, .store .i32 .w32 ⟨164, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨176, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨180, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨184, 2⟩, .store .i32 .w32 ⟨168, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨188, 2⟩, .store .i32 .w32 ⟨172, 2⟩, .local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨192, 2⟩, .store .i32 .w32 ⟨176, 2⟩, .local_get 4]

@[expose] def wf_222_s5 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨188, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨196, 2⟩,
  .store .i32 .w32 ⟨180, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨200, 2⟩,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨204, 2⟩,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨196, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨200, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨208, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨212, 2⟩,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨216, 2⟩,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨208, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨212, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨216, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨220, 2⟩,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨224, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨228, 2⟩,
  .store .i32 .w32 ⟨212, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨224, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨232, 2⟩,
  .store .i32 .w32 ⟨216, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨236, 2⟩,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 0]

@[expose] def wf_222_s6 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨240, 2⟩,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨240, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨244, 2⟩,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨248, 2⟩,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨252, 2⟩,
  .store .i32 .w32 ⟨236, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨244, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨248, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨252, 2⟩, .local_get 4, .load .i64 .w64 false ⟨256, 3⟩, .local_set 5,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨248, 0⟩, .local_get 0, .local_get 5,
  .store .i64 .w64 ⟨240, 3⟩, .local_get 0, .local_get 4, .load .i32 .w8 false ⟨288, 0⟩,
  .local_tee 1, .store .i32 .w8 ⟨272, 0⟩, .block (.empty) (wf_222_s1), .local_get 0,
  .local_get 4, .load .i32 .w32 false ⟨292, 2⟩, .store .i32 .w32 ⟨276, 2⟩, .local_get 0,
  .local_get 4, .load .i64 .w64 false ⟨296, 3⟩, .store .i64 .w64 ⟨280, 3⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨288, 0⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨300, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨292, 2⟩, .br 1]

@[expose] def wf_222_s7 : List WInstr :=
  wf_222_s2 ++ wf_222_s3 ++ wf_222_s4 ++ wf_222_s5 ++ wf_222_s6

@[expose] def wf_222_s8 : List WInstr := [.local_get 0, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .relop .i32 .eq, .br_if 0, .local_get 0, .load .i32 .w8 false ⟨288, 0⟩,
  .local_set 1, .block (.empty) (wf_222_s7), .local_get 1, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .call 218, .drop, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨288, 0⟩]

@[expose] def wf_222_s9 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨288, 0⟩, .br_if 0,
  .local_get 0, .load .i32 .w8 false ⟨304, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_get 1, .local_get 2, .local_get 3,
  .local_get 4, .i32_const 352#32, .binop .i32 .add, .local_set 10, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .call 227, .i32_const 1020#32, .local_get 9, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_222_s8), .local_get 0, .local_get 4,
  .load .i32 .w8 false ⟨320, 0⟩, .store .i32 .w8 ⟨304, 0⟩, .local_get 4,
  .load .i32 .w8 false ⟨304, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .call 218, .drop]

@[expose] def wf_222_s10 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨420, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_222_s11 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨408, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_222_s12 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨396, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_222_s13 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨384, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_222_s14 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨372, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_222_s15 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨360, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_222_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 432#32, .binop .i32 .sub, .local_tee 4, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 1,
  .load .i64 .w64 false ⟨8, 2⟩, .local_tee 5, .store .i64 .w64 ⟨344, 3⟩, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 7, .local_get 4, .local_get 1, .load .i64 .w64 false ⟨20, 2⟩, .local_tee 8,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 5, .store .i64 .w64 ⟨8, 3⟩, .local_get 4,
  .local_get 8, .store .i64 .w64 ⟨336, 3⟩, .local_get 4, .i32_const 352#32, .binop .i32 .add,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_get 6, .local_get 7, .local_get 4,
  .local_set 10, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .call 225, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .local_get 2, .local_get 3, .local_get 4, .i32_const 352#32, .binop .i32 .add, .local_get 2,
  .load .i32 .w32 false ⟨16, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7, .local_get 6, .local_get 7, .relop .i32 .lt_u,
  .select, .local_set 11, .local_set 10, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩]

@[expose] def wf_222_s17 : List WInstr := [.i32_const 16#32, .binop .i32 .sub, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .call 226, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_222_s9),
  .block (.empty) (wf_222_s10), .block (.empty) (wf_222_s11), .block (.empty) (wf_222_s12),
  .block (.empty) (wf_222_s13), .block (.empty) (wf_222_s14), .block (.empty) (wf_222_s15),
  .local_get 4, .i32_const 432#32, .binop .i32 .add, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_222_s18 : List WInstr :=
  wf_222_s16 ++ wf_222_s17

@[expose] def wf_222 : WFunc where
  name := "wasm_fn_221"
  typeIdx := 2
  locals := [.i32, .i64, .i32, .i32, .i64, .i32, .i32, .i32]
  body := wf_222_s18

@[expose] def funcsS32 : List WFunc := [wf_215, wf_216, wf_217, wf_218, wf_219, wf_220, wf_221,
  wf_222]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS32
