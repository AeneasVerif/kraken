/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S04 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS04

open LeanQbe.T.Wasm

@[expose] def wf_29_s0 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_29_s1 : List WInstr := [.local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 4294967294#32, .binop .i32 .add, .br_table [0, 1] 3]

@[expose] def wf_29_s2 : List WInstr := [.block (.empty) (wf_29_s1), .local_get 4,
  .i32_const 0#32, .store .i32 .w8 ⟨64, 0⟩, .local_get 4, .local_get 7,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .local_get 0, .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 4, .i32_const 52#32,
  .binop .i32 .add, .local_get 4, .i32_const 68#32, .binop .i32 .add, .call 38, .local_get 4,
  .load .i32 .w8 false ⟨48, 0⟩, .i32_const 1#32, .relop .i32 .eq, .br_if 1, .local_get 4,
  .i32_const 1#32, .store .i32 .w8 ⟨64, 0⟩, .local_get 4, .local_get 7,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .local_get 0, .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 4, .i32_const 52#32,
  .binop .i32 .add, .local_get 4, .i32_const 68#32, .binop .i32 .add, .call 38, .local_get 4,
  .load .i32 .w8 false ⟨48, 0⟩, .br_if 1, .br 2]

@[expose] def wf_29_s3 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨48, 0⟩,
  .i32_const 1#32, .relop .i32 .eq, .br_if 0, .local_get 4, .i32_const 3#32,
  .store .i32 .w8 ⟨64, 0⟩, .local_get 4, .local_get 7, .store .i32 .w32 ⟨60, 2⟩, .local_get 4,
  .local_get 6, .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .local_get 0, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 4, .local_get 4, .i32_const 52#32, .binop .i32 .add, .local_get 4,
  .i32_const 68#32, .binop .i32 .add, .call 38, .local_get 4, .load .i32 .w8 false ⟨48, 0⟩,
  .eqz .i32, .br_if 2]

@[expose] def wf_29_s4 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_29_s5 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_29_s6 : List WInstr := [.block (.empty) (wf_29_s2), .local_get 4,
  .i32_const 2#32, .store .i32 .w8 ⟨64, 0⟩, .local_get 4, .local_get 7,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .local_get 0, .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 4, .i32_const 52#32,
  .binop .i32 .add, .local_get 4, .i32_const 68#32, .binop .i32 .add, .call 38,
  .block (.empty) (wf_29_s3), .local_get 2, .local_get 7, .call 39, .local_get 4, .call 40,
  .local_get 4, .load .i32 .w8 false ⟨48, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 1,
  .block (.empty) (wf_29_s4), .block (.empty) (wf_29_s5), .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .eqz .i32, .br_if 1, .local_get 9, .call 292,
  .br 1]

@[expose] def wf_29_s7 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_29_s8 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 9, .call 292]

@[expose] def wf_29_s9 : List WInstr := [.block (.empty) (wf_29_s6), .local_get 3, .local_get 7,
  .call 39, .local_get 4, .call 40, .local_get 4, .load .i32 .w8 false ⟨48, 0⟩, .i32_const 1#32,
  .relop .i32 .ne, .br_if 0, .block (.empty) (wf_29_s7), .block (.empty) (wf_29_s8),
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_29_s10 : List WInstr := [.block (.empty) (wf_29_s9), .local_get 7,
  .i32_const 20#32, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 4294967276#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_29_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 9, .binop .i32 .sub, .i32_const 20#32,
  .binop .i32 .div_s, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 7, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .binop .i32 .sub, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 7, .i32_const 4294967295#32,
  .relop .i32 .eq, .select, .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .i32_const 20#32,
  .binop .i32 .mul, .local_set 5, .local_get 9, .local_get 10, .i32_const 20#32,
  .binop .i32 .mul, .binop .i32 .add, .local_set 7, .loop (.empty) (wf_29_s10)]

@[expose] def wf_29_s12 : List WInstr := [.block (.empty) (wf_29_s11), .local_get 6,
  .i32_const 1#32, .binop .i32 .add, .local_tee 6, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_29_s13 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_29_s14 : List WInstr := [.local_get 5, .local_get 6, .relop .i32 .eq, .br_if 0,
  .local_get 5, .local_get 6, .binop .i32 .sub, .local_tee 7, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 8, .local_get 4, .local_get 7, .i32_const 1#32,
  .binop .i32 .shr_s, .local_tee 5, .call 289, .local_tee 6, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 4, .local_get 6, .local_get 5, .binop .i32 .add, .local_tee 9,
  .store .i32 .w32 ⟨80, 2⟩, .i32_const 0#32, .local_set 7, .block (.empty) (wf_29_s0),
  .local_get 4, .i32_const 92#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 100#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 108#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨84, 2⟩, .local_get 4, .local_get 9,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 8, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0,
  .i32_const 1#32, .local_set 6, .loop (.empty) (wf_29_s12), .block (.empty) (wf_29_s13),
  .local_get 4, .load .i32 .w32 false ⟨84, 2⟩, .local_set 7]

@[expose] def wf_29_s15 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_29_s16 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_29_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 112#32, .binop .i32 .sub, .local_tee 4, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 5, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_set 6, .i32_const 0#32,
  .local_set 7, .local_get 4, .i32_const 80#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨72, 2⟩,
  .local_get 4, .local_get 0, .store .i32 .w32 ⟨68, 2⟩, .block (.empty) (wf_29_s14),
  .block (.empty) (wf_29_s15), .block (.empty) (wf_29_s16), .local_get 4, .i32_const 112#32,
  .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_29 : WFunc where
  name := "wasm_fn_28"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_29_s17

@[expose] def wf_30_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_30_s1 : List WInstr := [.local_get 4, .i32_const 3#32, .binop .i32 .shr_s,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 3, .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_30_s2 : List WInstr := [.local_get 4, .local_get 0, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 5, .local_get 0,
  .i32_const 1#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_30_s3 : List WInstr := [.block (.empty) (wf_30_s0), .local_get 0,
  .i32_const 0#32, .local_get 4, .local_get 5, .binop .i32 .sub, .local_tee 4, .i32_const 5#32,
  .binop .i32 .shr_s, .local_tee 3, .i32_const 4#32, .local_get 3, .i32_const 4#32,
  .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .call 303,
  .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .local_get 5,
  .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_30_s1), .local_get 0,
  .local_get 3, .local_get 4, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 0, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .relop .i32 .eq, .br_if 0, .local_get 0,
  .local_get 4, .binop .i32 .sub, .i32_const 5#32, .binop .i32 .shr_s, .local_set 5,
  .i32_const 0#32, .local_set 0, .local_get 3, .local_set 4, .loop (.empty) (wf_30_s2)]

@[expose] def wf_30_s4 : List WInstr := [.local_get 3, .local_get 4, .local_get 0, .local_get 2,
  .i32_const 12#32, .binop .i32 .add, .call 41, .local_get 4, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 4, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_30_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 0#32, .local_get 0, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 0,
  .local_get 2, .i32_const 12#32, .binop .i32 .add, .call 41, .local_get 4,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 4, .local_get 0, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_30_s6 : List WInstr := [.local_get 6, .local_get 3, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 0, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 0, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 4, .loop (.empty) (wf_30_s4), .local_get 0, .i32_const 2#32,
  .binop .i32 .shl, .local_get 3, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 4, .loop (.empty) (wf_30_s5)]

@[expose] def wf_30_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 3, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_30_s3), .local_get 2, .local_get 1,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_30_s6), .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_set 7, .i32_const 1020#32, .local_get 7, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_30 : WFunc where
  name := "wasm_fn_29"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_30_s7

@[expose] def wf_31_s0 : List WInstr := [.local_get 4, .i32_const 44#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .local_get 0, .load .i32 .w8 false ⟨8, 0⟩, .relop .i32 .ne,
  .br_if 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 0, .local_get 4, .local_get 1, .local_get 2, .local_get 3, .local_set 7,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .call 42, .i32_const 1020#32, .local_get 6, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_31_s1 : List WInstr := [.block (.empty) (wf_31_s0), .local_get 4,
  .i32_const 48#32, .binop .i32 .add, .local_set 4, .local_get 5, .i32_const 4294967248#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_31_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .i32_const 48#32, .binop .i32 .mul,
  .local_set 5, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4,
  .loop (.empty) (wf_31_s1)]

@[expose] def wf_31_s3 : List WInstr := [.block (.empty) (wf_31_s2)]

@[expose] def wf_31 : WFunc where
  name := "wasm_fn_30"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32]
  body := wf_31_s3

@[expose] def wf_32_s0 : List WInstr := [.local_get 5, .local_get 6, .relop .i32 .ne, .br_if 0,
  .local_get 4, .i32_const 60#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 52#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 44#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨36, 2⟩, .br 1]

@[expose] def wf_32_s1 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_32_s2 : List WInstr := [.local_get 1, .local_get 3, .local_get 5, .local_get 4,
  .i32_const 20#32, .binop .i32 .add, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .local_get 0, .local_get 8, .local_set 15, .local_set 14, .local_set 13, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub,
  .local_tee 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 13, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 12, .local_get 14, .store .i32 .w32 ⟨8, 2⟩, .local_get 12, .local_get 15,
  .store .i32 .w32 ⟨16, 2⟩, .call 48, .i32_const 1020#32, .local_get 12, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 20#32, .binop .i32 .add,
  .local_set 5, .local_get 6, .i32_const 4294967276#32, .binop .i32 .add, .local_tee 6,
  .br_if 0]

@[expose] def wf_32_s3 : List WInstr := [.local_get 9, .local_get 3, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 10, .binop .i32 .sub,
  .i32_const 20#32, .binop .i32 .div_s, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .binop .i32 .sub, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .local_get 5, .i32_const 4294967295#32, .relop .i32 .eq, .select, .local_tee 5,
  .eqz .i32, .br_if 0, .local_get 5, .i32_const 20#32, .binop .i32 .mul, .local_set 6,
  .local_get 10, .local_get 11, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add,
  .local_set 5, .loop (.empty) (wf_32_s2)]

@[expose] def wf_32_s4 : List WInstr := [.block (.empty) (wf_32_s3), .local_get 3,
  .i32_const 1#32, .binop .i32 .add, .local_tee 3, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_32_s5 : List WInstr := [.block (.empty) (wf_32_s0), .local_get 5, .local_get 6,
  .binop .i32 .sub, .local_tee 5, .i32_const 2#32, .binop .i32 .shr_s, .local_set 7,
  .local_get 4, .local_get 5, .i32_const 1#32, .binop .i32 .shr_s, .local_tee 5, .call 289,
  .local_tee 6, .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 6, .local_get 5,
  .binop .i32 .add, .local_tee 8, .store .i32 .w32 ⟨32, 2⟩, .block (.empty) (wf_32_s1),
  .local_get 4, .i32_const 44#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 52#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 60#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨36, 2⟩, .local_get 4, .local_get 8,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 7, .i32_const 2#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 0, .i32_const 12#32, .binop .i32 .add, .local_set 8,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .i32_const 1#32, .local_set 3,
  .loop (.empty) (wf_32_s4), .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5,
  .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_32_s6 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_32_s7 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_32_s8 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_32_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 4, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_set 5,
  .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 6, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨20, 2⟩,
  .block (.empty) (wf_32_s5), .block (.empty) (wf_32_s6), .block (.empty) (wf_32_s7),
  .block (.empty) (wf_32_s8), .local_get 4, .i32_const 64#32, .binop .i32 .add, .local_set 12,
  .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_32 : WFunc where
  name := "wasm_fn_31"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_32_s9

@[expose] def wf_33_s0 : List WInstr := [.local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_set 4, .local_get 5,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_33_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 4, .local_get 5, .binop .i32 .sub, .local_tee 4,
  .i32_const 3#32, .binop .i32 .shl, .call 289, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 3, .local_get 4, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 5,
  .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 3, .local_set 4, .loop (.empty) (wf_33_s0), .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_33_s2 : List WInstr := [.local_get 3, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 4, .local_get 7, .i64_const 30#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 8,
  .i64_const 27#64, .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor,
  .i64_const 10723151780598845931#64, .binop .i64 .mul, .local_tee 8, .i64_const 31#64,
  .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor, .store .i64 .w64 ⟨8, 3⟩, .local_get 4,
  .local_get 7, .i64_const 4354685564936845354#64, .binop .i64 .add, .local_tee 8,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 8, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 8, .i64_const 31#64, .binop .i64 .shr_u, .local_get 8,
  .binop .i64 .xor, .store .i64 .w64 ⟨24, 3⟩, .local_get 4, .local_get 7,
  .i64_const 11400714819323198485#64, .binop .i64 .add, .local_tee 8, .i64_const 30#64,
  .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor, .i64_const 13787848793156543929#64,
  .binop .i64 .mul, .local_tee 8, .i64_const 27#64, .binop .i64 .shr_u, .local_get 8,
  .binop .i64 .xor, .i64_const 10723151780598845931#64, .binop .i64 .mul, .local_tee 8,
  .i64_const 31#64, .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 4, .local_get 7, .i64_const 7046029254386353131#64,
  .binop .i64 .add, .local_tee 8]

@[expose] def wf_33_s3 : List WInstr := [.i64_const 30#64, .binop .i64 .shr_u, .local_get 8,
  .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 8,
  .i64_const 27#64, .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor,
  .i64_const 10723151780598845931#64, .binop .i64 .mul, .local_tee 8, .i64_const 31#64,
  .binop .i64 .shr_u, .local_get 8, .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 7,
  .i64_const 8709371129873690708#64, .binop .i64 .add, .local_set 7, .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_tee 5, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_33_s4 : List WInstr :=
  wf_33_s2 ++ wf_33_s3

@[expose] def wf_33_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .i64_const 15755400384260043839#64, .local_set 7, .loop (.empty) (wf_33_s4)]

@[expose] def wf_33_s6 : List WInstr := [.i32_const 96#32, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .i32_const 96#32, .memory_fill]

@[expose] def wf_33_s7 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 7, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 7, .local_get 5, .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 8, .local_get 5, .load .i64 .w64 false ⟨16, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 11, .local_get 5,
  .load .i64 .w64 false ⟨8, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 12, .br 1]

@[expose] def wf_33_s8 : List WInstr := [.block (.empty) (wf_33_s7), .local_get 5,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 8, .local_get 5, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 11, .local_get 5, .load .i64 .w64 false ⟨8, 3⟩, .local_set 12]

@[expose] def wf_33_s9 : List WInstr := [.local_get 3, .local_get 6, .local_get 0,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .i32_const 4#32, .binop .i32 .shl, .i32_const 4294967264#32, .binop .i32 .and,
  .binop .i32 .add, .local_tee 5, .load .i64 .w64 false ⟨0, 3⟩, .local_set 7,
  .block (.empty) (wf_33_s8), .local_get 4, .local_get 7, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 24#32, .binop .i32 .add, .local_get 8, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_get 11, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .local_get 12, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .local_set 4, .local_get 14, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_33_s10 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 13, .eqz .i32, .br_if 0, .local_get 13, .i32_const 2#32, .binop .i32 .shl,
  .local_set 14, .i32_const 0#32, .local_set 0, .local_get 2, .local_set 4,
  .loop (.empty) (wf_33_s9), .local_get 2, .load .i64 .w64 false ⟨64, 3⟩, .i64_const 0#64,
  .local_get 13, .i32_const 2#32, .relop .i32 .gt_u, .local_tee 4, .select, .local_set 12,
  .local_get 2, .load .i64 .w64 false ⟨32, 3⟩, .local_set 7, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 11]

@[expose] def wf_33_s11 : List Nat := [0, 1, 2, 3, 4, 5, 6]

@[expose] def wf_33_s12 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨0, 0⟩,
  .local_tee 5, .br_table wf_33_s11 7]

@[expose] def wf_33_s13 : List WInstr := [.block (.empty) (wf_33_s12), .local_get 7,
  .local_get 11, .binop .i64 .and, .local_set 8, .br 6]

@[expose] def wf_33_s14 : List WInstr := [.block (.empty) (wf_33_s13), .local_get 7,
  .local_get 11, .binop .i64 .or, .local_set 8, .br 5]

@[expose] def wf_33_s15 : List WInstr := [.block (.empty) (wf_33_s14), .local_get 7,
  .local_get 11, .binop .i64 .xor, .local_set 8, .br 4]

@[expose] def wf_33_s16 : List WInstr := [.block (.empty) (wf_33_s15), .local_get 7,
  .local_get 11, .binop .i64 .xor, .local_get 12, .binop .i64 .xor, .local_set 8, .br 3]

@[expose] def wf_33_s17 : List WInstr := [.block (.empty) (wf_33_s16), .local_get 12,
  .local_get 7, .binop .i64 .or, .local_get 11, .binop .i64 .and, .local_get 12, .local_get 7,
  .binop .i64 .and, .binop .i64 .or, .local_set 8, .br 2]

@[expose] def wf_33_s18 : List WInstr := [.block (.empty) (wf_33_s17), .local_get 7,
  .local_get 11, .binop .i64 .xor, .local_set 10, .local_get 7, .local_get 11, .binop .i64 .and,
  .local_set 8, .br 1]

@[expose] def wf_33_s19 : List WInstr := [.block (.empty) (wf_33_s18), .local_get 12,
  .local_get 7, .binop .i64 .or, .local_get 11, .binop .i64 .and, .local_get 12, .local_get 7,
  .binop .i64 .and, .binop .i64 .or, .local_set 8, .local_get 7, .local_get 11,
  .binop .i64 .xor, .local_get 12, .binop .i64 .xor, .local_set 10]

@[expose] def wf_33_s20 : List Nat := [6, 5, 4, 3, 2, 1, 0]

@[expose] def wf_33_s21 : List WInstr := [.local_get 5, .br_table wf_33_s20 8]

@[expose] def wf_33_s22 : List WInstr := [.block (.empty) (wf_33_s21), .local_get 16,
  .local_get 11, .binop .i64 .or, .local_get 12, .binop .i64 .and, .local_get 16, .local_get 11,
  .binop .i64 .and, .binop .i64 .or, .local_set 7, .local_get 11, .local_get 12,
  .binop .i64 .xor, .local_get 16, .binop .i64 .xor, .local_set 17, .br 7]

@[expose] def wf_33_s23 : List WInstr := [.block (.empty) (wf_33_s22), .local_get 11,
  .local_get 12, .binop .i64 .xor, .local_set 17, .local_get 11, .local_get 12,
  .binop .i64 .and, .local_set 7, .br 6]

@[expose] def wf_33_s24 : List WInstr := [.block (.empty) (wf_33_s23), .local_get 16,
  .local_get 11, .binop .i64 .or, .local_get 12, .binop .i64 .and, .local_get 16, .local_get 11,
  .binop .i64 .and, .binop .i64 .or, .local_set 7, .br 4]

@[expose] def wf_33_s25 : List WInstr := [.block (.empty) (wf_33_s24), .local_get 11,
  .local_get 12, .binop .i64 .xor, .local_get 16, .binop .i64 .xor, .local_set 7, .br 3]

@[expose] def wf_33_s26 : List WInstr := [.block (.empty) (wf_33_s25), .local_get 11,
  .local_get 12, .binop .i64 .xor, .local_set 7, .br 2]

@[expose] def wf_33_s27 : List WInstr := [.block (.empty) (wf_33_s26), .local_get 11,
  .local_get 12, .binop .i64 .or, .local_set 7, .br 1]

@[expose] def wf_33_s28 : List WInstr := [.block (.empty) (wf_33_s27), .local_get 11,
  .local_get 12, .binop .i64 .and, .local_set 7]

@[expose] def wf_33_s29 : List WInstr := [.block (.empty) (wf_33_s28), .i64_const 0#64,
  .local_set 17]

@[expose] def wf_33_s30 : List Nat := [6, 4, 3, 2, 1, 5, 0]

@[expose] def wf_33_s31 : List WInstr := [.local_get 5, .br_table wf_33_s30 7]

@[expose] def wf_33_s32 : List WInstr := [.block (.empty) (wf_33_s31), .local_get 18,
  .local_get 12, .binop .i64 .or, .local_get 16, .binop .i64 .and, .local_get 18, .local_get 12,
  .binop .i64 .and, .binop .i64 .or, .local_set 11, .local_get 12, .local_get 16,
  .binop .i64 .xor, .local_get 18, .binop .i64 .xor, .local_set 15, .br 6]

@[expose] def wf_33_s33 : List WInstr := [.block (.empty) (wf_33_s32), .local_get 18,
  .local_get 12, .binop .i64 .or, .local_get 16, .binop .i64 .and, .local_get 18, .local_get 12,
  .binop .i64 .and, .binop .i64 .or, .local_set 11, .br 5]

@[expose] def wf_33_s34 : List WInstr := [.block (.empty) (wf_33_s33), .local_get 12,
  .local_get 16, .binop .i64 .xor, .local_get 18, .binop .i64 .xor, .local_set 11, .br 4]

@[expose] def wf_33_s35 : List WInstr := [.block (.empty) (wf_33_s34), .local_get 12,
  .local_get 16, .binop .i64 .xor, .local_set 11, .br 3]

@[expose] def wf_33_s36 : List WInstr := [.block (.empty) (wf_33_s35), .local_get 12,
  .local_get 16, .binop .i64 .or, .local_set 11, .br 2]

@[expose] def wf_33_s37 : List WInstr := [.block (.empty) (wf_33_s36), .local_get 12,
  .local_get 16, .binop .i64 .xor, .local_set 15]

@[expose] def wf_33_s38 : List WInstr := [.block (.empty) (wf_33_s37), .local_get 12,
  .local_get 16, .binop .i64 .and, .local_set 11]

@[expose] def wf_33_s39 : List Nat := [6, 4, 3, 2, 1, 5, 0]

@[expose] def wf_33_s40 : List WInstr := [.local_get 5, .br_table wf_33_s39 7]

@[expose] def wf_33_s41 : List WInstr := [.block (.empty) (wf_33_s40), .local_get 20,
  .local_get 16, .binop .i64 .or, .local_get 18, .binop .i64 .and, .local_get 20, .local_get 16,
  .binop .i64 .and, .binop .i64 .or, .local_set 12, .local_get 16, .local_get 18,
  .binop .i64 .xor, .local_get 20, .binop .i64 .xor, .local_set 19, .br 6]

@[expose] def wf_33_s42 : List WInstr := [.block (.empty) (wf_33_s41), .local_get 20,
  .local_get 16, .binop .i64 .or, .local_get 18, .binop .i64 .and, .local_get 20, .local_get 16,
  .binop .i64 .and, .binop .i64 .or, .local_set 12, .br 5]

@[expose] def wf_33_s43 : List WInstr := [.block (.empty) (wf_33_s42), .local_get 16,
  .local_get 18, .binop .i64 .xor, .local_get 20, .binop .i64 .xor, .local_set 12, .br 4]

@[expose] def wf_33_s44 : List WInstr := [.block (.empty) (wf_33_s43), .local_get 16,
  .local_get 18, .binop .i64 .xor, .local_set 12, .br 3]

@[expose] def wf_33_s45 : List WInstr := [.block (.empty) (wf_33_s44), .local_get 16,
  .local_get 18, .binop .i64 .or, .local_set 12, .br 2]

@[expose] def wf_33_s46 : List WInstr := [.block (.empty) (wf_33_s45), .local_get 16,
  .local_get 18, .binop .i64 .xor, .local_set 19]

@[expose] def wf_33_s47 : List WInstr := [.block (.empty) (wf_33_s46), .local_get 16,
  .local_get 18, .binop .i64 .and, .local_set 12]

@[expose] def wf_33_s48 : List WInstr := [.local_get 5, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .local_get 19, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 4, .local_get 15, .store .i64 .w64 ⟨16, 3⟩, .local_get 4, .local_get 17,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 10, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_33_s49 : List WInstr := [.i32_const 0#32, .local_set 4,
  .block (.empty) (wf_33_s6), .i64_const 0#64, .local_set 10, .i64_const 0#64, .local_set 11,
  .i64_const 0#64, .local_set 7, .i64_const 0#64, .local_set 12, .block (.empty) (wf_33_s10),
  .i64_const 0#64, .local_set 8, .block (.empty) (wf_33_s19), .i64_const 0#64, .local_set 15,
  .local_get 2, .load .i64 .w64 false ⟨72, 3⟩, .i64_const 0#64, .local_get 4, .select,
  .local_set 16, .local_get 2, .load .i64 .w64 false ⟨40, 3⟩, .local_set 11, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 12, .i64_const 0#64, .local_set 7, .i64_const 0#64,
  .local_set 17, .block (.empty) (wf_33_s29), .local_get 2, .load .i64 .w64 false ⟨80, 3⟩,
  .i64_const 0#64, .local_get 4, .select, .local_set 18, .local_get 2,
  .load .i64 .w64 false ⟨48, 3⟩, .local_set 12, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 16, .i64_const 0#64, .local_set 11, .block (.empty) (wf_33_s38), .i64_const 0#64,
  .local_set 19, .local_get 2, .load .i64 .w64 false ⟨88, 3⟩, .i64_const 0#64, .local_get 4,
  .select, .local_set 20, .local_get 2, .load .i64 .w64 false ⟨56, 3⟩, .local_set 16,
  .local_get 2, .load .i64 .w64 false ⟨24, 3⟩, .local_set 18, .i64_const 0#64, .local_set 12,
  .block (.empty) (wf_33_s47), .local_get 6, .load .i32 .w8 false ⟨2, 0⟩, .local_set 5,
  .local_get 3, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 5#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 4, .local_get 12, .store .i64 .w64 ⟨24, 3⟩, .local_get 4,
  .local_get 11]

@[expose] def wf_33_s50 : List WInstr := [.store .i64 .w64 ⟨16, 3⟩, .local_get 4, .local_get 7,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 8, .store .i64 .w64 ⟨0, 3⟩,
  .block (.empty) (wf_33_s48), .local_get 6, .i32_const 24#32, .binop .i32 .add, .local_tee 6,
  .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_33_s51 : List WInstr :=
  wf_33_s49 ++ wf_33_s50

@[expose] def wf_33_s52 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_33_s51)]

@[expose] def wf_33_s53 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 96#32, .binop .i32 .sub, .local_tee 2, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 3, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_33_s1),
  .block (.empty) (wf_33_s5), .block (.empty) (wf_33_s52), .local_get 2, .i32_const 96#32,
  .binop .i32 .add, .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_33 : WFunc where
  name := "wasm_fn_32"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i64, .i64, .i64, .i32, .i32, .i64,
    .i64, .i64, .i64, .i64, .i64, .i32]
  body := wf_33_s53

@[expose] def wf_34_s0 : List WInstr := [.local_get 3, .local_tee 4, .i32_const 1#32,
  .binop .i32 .shl, .local_set 3, .local_get 4, .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_34_s1 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_34_s2 : List WInstr := [.local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_34_s1), .local_get 0,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .local_get 2, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .br 1]

@[expose] def wf_34_s3 : List WInstr := [.block (.empty) (wf_34_s2), .local_get 4, .eqz .i32,
  .br_if 1, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_34_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 255#32, .local_get 2, .memory_fill]

@[expose] def wf_34_s5 : List WInstr := [.block (.empty) (wf_34_s3), .block (.empty) (wf_34_s4),
  .local_get 0, .local_get 3, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_34_s6 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 3, .binop .i32 .sub, .i32_const 5#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .local_get 0, .local_get 3, .local_get 1,
  .i32_const 5#32, .binop .i32 .shl, .local_tee 2, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨12, 2⟩, .local_get 0,
  .local_get 4, .local_get 2, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 4]

@[expose] def wf_34_s7 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_set 2, .local_get 0, .local_get 4, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 5, .call 303, .local_tee 3, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 3,
  .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 3,
  .local_get 2, .local_get 4, .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_34_s8 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨44, 2⟩, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_set 2, .local_get 0, .local_get 4,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 3,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 0, .local_get 3, .local_get 5, .binop .i32 .add,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 3, .local_get 2, .local_get 4,
  .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩]

@[expose] def wf_34_s9 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_set 2, .local_get 0, .local_get 4,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 3,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 3, .local_get 5, .binop .i32 .add,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 3, .local_get 2, .local_get 4,
  .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_34_s10 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨68, 2⟩, .local_get 0, .load .i32 .w32 false ⟨60, 2⟩, .local_tee 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨64, 2⟩, .local_set 2, .local_get 0, .local_get 4,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 3,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 3, .local_get 1, .binop .i32 .add,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 3, .local_get 2, .local_get 4,
  .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨64, 2⟩]

@[expose] def wf_34_s11 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_set 2, .i32_const 64#32, .local_set 3, .loop (.empty) (wf_34_s0), .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_34_s5), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨64, 2⟩,
  .block (.empty) (wf_34_s6), .block (.empty) (wf_34_s7), .block (.empty) (wf_34_s8),
  .block (.empty) (wf_34_s9), .block (.empty) (wf_34_s10)]

@[expose] def wf_34 : WFunc where
  name := "wasm_fn_33"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32]
  body := wf_34_s11

@[expose] def wf_35_s0 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 3, .i64_const 1#64, .binop .i64 .and, .local_tee 4, .eqz .i64, .br_if 0,
  .local_get 3, .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 3,
  .local_get 1, .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 5, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 6, .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 7, .br 1]

@[expose] def wf_35_s1 : List WInstr := [.block (.empty) (wf_35_s0), .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 5, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 6, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .local_set 7]

@[expose] def wf_35_s2 : List WInstr := [.local_get 1, .local_get 10, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_35_s3 : List WInstr := [.local_get 12, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_35_s4 : List WInstr := [.block (.empty) (wf_35_s2), .block (.empty) (wf_35_s3),
  .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_35_s5 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 12,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 1#32,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_35_s4), .local_get 0, .local_get 10,
  .local_get 1, .local_get 11, .local_get 1, .local_get 11, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 1,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 1, .local_get 11, .binop .i32 .add,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 1, .local_get 12, .binop .i32 .add, .local_set 1]

@[expose] def wf_35_s6 : List WInstr := [.local_get 1, .local_get 12, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_35_s7 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_35_s8 : List WInstr := [.block (.empty) (wf_35_s6), .block (.empty) (wf_35_s7),
  .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_35_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 12, .binop .i32 .sub, .local_tee 10, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 8,
  .i32_const 1#32, .binop .i32 .add, .local_set 11, .block (.empty) (wf_35_s8), .local_get 0,
  .local_get 12, .local_get 1, .local_get 11, .local_get 1, .local_get 11, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 12,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 12, .local_get 1, .binop .i32 .add,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 12, .local_get 10, .binop .i32 .add, .local_set 1]

@[expose] def wf_35_s10 : List WInstr := [.local_get 9, .local_get 2, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 12, .load .i64 .w64 false ⟨0, 3⟩, .local_get 3,
  .relop .i64 .ne, .br_if 0, .local_get 12, .load .i64 .w64 false ⟨8, 3⟩, .local_get 7,
  .relop .i64 .ne, .br_if 0, .local_get 12, .load .i64 .w64 false ⟨16, 3⟩, .local_get 6,
  .relop .i64 .ne, .br_if 0, .local_get 12, .load .i64 .w64 false ⟨24, 3⟩, .local_get 5,
  .relop .i64 .ne, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 1,
  .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 10, .binop .i32 .sub, .local_tee 12,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 9, .block (.empty) (wf_35_s5), .local_get 1,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨60, 2⟩,
  .local_set 12, .block (.empty) (wf_35_s9), .local_get 1, .i32_const 4294967295#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .local_get 2, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 2,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨64, 2⟩, .local_get 2, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_35_s11 : List WInstr := [.block (.empty) (wf_35_s10), .local_get 10,
  .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_get 11, .binop .i32 .and,
  .local_tee 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_35_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_get 10, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 11, .local_get 7, .i64_const 11400714819323198485#64, .binop .i64 .mul,
  .local_get 6, .i64_const 13787848793156543929#64, .binop .i64 .mul, .binop .i64 .xor,
  .local_get 5, .i64_const 10723151780598845931#64, .binop .i64 .mul, .binop .i64 .xor,
  .local_get 3, .binop .i64 .xor, .local_tee 4, .i64_const 30#64, .binop .i64 .shr_u,
  .local_get 4, .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul,
  .local_tee 4, .i64_const 31#64, .binop .i64 .shr_u, .local_get 4, .binop .i64 .xor, .wrap_i64,
  .binop .i32 .and, .local_tee 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_35_s11)]

@[expose] def wf_35_s13 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_35_s14 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_35_s15 : List WInstr := [.block (.empty) (wf_35_s13),
  .block (.empty) (wf_35_s14), .local_get 11, .i32_const 4#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_35_s16 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 11,
  .i32_const 4294967264#32, .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 1#32,
  .binop .i32 .add, .local_set 13, .block (.empty) (wf_35_s15), .local_get 0, .local_get 9,
  .local_get 2, .local_get 13, .local_get 2, .local_get 13, .relop .i32 .gt_u, .select,
  .i32_const 5#32, .binop .i32 .shl, .local_tee 13, .call 303, .local_tee 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 2, .local_get 13, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 2, .local_get 11, .binop .i32 .add,
  .local_tee 2, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_35_s17 : List WInstr := [.local_get 2, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_35_s18 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_35_s19 : List WInstr := [.block (.empty) (wf_35_s17),
  .block (.empty) (wf_35_s18), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_35_s20 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 9, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 14, .i32_const 1#32, .binop .i32 .add,
  .local_set 13, .block (.empty) (wf_35_s19), .local_get 0, .local_get 11, .local_get 2,
  .local_get 13, .local_get 2, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 13, .call 303, .local_tee 2, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 2, .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 2, .local_get 9, .binop .i32 .add, .local_set 2]

@[expose] def wf_35_s21 : List WInstr := [.local_get 2, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_35_s22 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_35_s23 : List WInstr := [.block (.empty) (wf_35_s21),
  .block (.empty) (wf_35_s22), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_35_s24 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 9, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 14, .i32_const 1#32, .binop .i32 .add,
  .local_set 13, .block (.empty) (wf_35_s23), .local_get 0, .local_get 11, .local_get 2,
  .local_get 13, .local_get 2, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 13, .call 303, .local_tee 2, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 2, .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 2, .local_get 9, .binop .i32 .add, .local_set 2]

@[expose] def wf_35_s25 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_35_s26 : List WInstr := [.local_get 12, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_35_s27 : List WInstr := [.block (.empty) (wf_35_s25),
  .block (.empty) (wf_35_s26), .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_35_s28 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 12, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 12,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_35_s27), .local_get 0, .local_get 9, .local_get 2,
  .local_get 11, .local_get 2, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 2, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 0, .local_get 2, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 2, .local_get 12, .binop .i32 .add, .local_set 2]

@[expose] def wf_35_s29 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_35_s30 : List WInstr := [.local_get 12, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_35_s31 : List WInstr := [.block (.empty) (wf_35_s29),
  .block (.empty) (wf_35_s30), .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_35_s32 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 0, .load .i32 .w32 false ⟨60, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 12, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 12,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 8, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_35_s31), .local_get 0, .local_get 9, .local_get 2,
  .local_get 11, .local_get 2, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 2, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 0, .local_get 2, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 2, .local_get 12, .binop .i32 .add, .local_set 2]

@[expose] def wf_35_s33 : List WInstr := [.block (.empty) (wf_35_s1), .local_get 2,
  .i32_const 1#32, .binop .i32 .shl, .local_get 4, .wrap_i64, .binop .i32 .or, .local_set 8,
  .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_set 9, .block (.empty) (wf_35_s12),
  .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .binop .i32 .sub, .local_set 12, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 2,
  .local_get 9, .binop .i32 .sub, .local_tee 11, .i32_const 5#32, .binop .i32 .shr_s,
  .local_set 10, .block (.empty) (wf_35_s16), .local_get 12, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 12, .local_get 2, .local_get 5, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 2, .local_get 6, .store .i64 .w64 ⟨16, 3⟩, .local_get 2, .local_get 7,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .local_get 3, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_35_s20), .local_get 2, .local_get 12,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩, .block (.empty) (wf_35_s24), .local_get 2, .local_get 12,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_35_s28), .local_get 2, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_35_s32), .local_get 2, .i32_const 4294967295#32]

@[expose] def wf_35_s34 : List WInstr := [.store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨64, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 10, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_35_s35 : List WInstr :=
  wf_35_s33 ++ wf_35_s34

@[expose] def wf_35 : WFunc where
  name := "wasm_fn_34"
  typeIdx := 5
  locals := [.i64, .i64, .i64, .i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_35_s35

@[expose] def funcsS04 : List WFunc := [wf_29, wf_30, wf_31, wf_32, wf_33, wf_34, wf_35]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS04
