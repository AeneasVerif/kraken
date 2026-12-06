/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S33 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS33

open LeanQbe.T.Wasm

@[expose] def wf_223_s0 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 352#32, .binop .i32 .sub, .local_tee 4, .local_set 6, .i32_const 1020#32,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨256, 2⟩, .store .i32 .w32 ⟨332, 2⟩, .local_get 4, .local_get 2,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .load .i64 .w64 false ⟨4, 2⟩,
  .store .i64 .w64 ⟨336, 2⟩, .local_get 4, .local_get 5, .load .i64 .w64 false ⟨12, 2⟩,
  .store .i64 .w64 ⟨344, 2⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_get 2,
  .local_get 3, .local_get 4, .i32_const 332#32, .binop .i32 .add, .call 229, .local_get 4,
  .i32_const 14#32, .binop .i32 .add, .local_get 1, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .call 230, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 2,
  .local_get 4, .load .i32 .w32 false ⟨340, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .local_get 4,
  .load .i32 .w32 false ⟨344, 2⟩, .local_tee 1, .local_get 3, .local_get 1, .relop .i32 .gt_u,
  .select, .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 4, .load .i32 .w16 false ⟨14, 0⟩,
  .store .i32 .w16 ⟨12, 1⟩, .local_get 0, .local_get 4, .i32_const 12#32, .binop .i32 .add,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .call 231, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .call 218, .drop, .local_get 4, .i32_const 352#32, .binop .i32 .add,
  .local_set 6, .i32_const 1020#32]

@[expose] def wf_223_s1 : List WInstr := [.local_get 6, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_223_s2 : List WInstr :=
  wf_223_s0 ++ wf_223_s1

@[expose] def wf_223 : WFunc where
  name := "wasm_fn_222"
  typeIdx := 2
  locals := [.i32, .i32, .i32]
  body := wf_223_s2

@[expose] def wf_224_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨228, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨216, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨204, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨192, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨180, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨168, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨156, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_224_s7 : List WInstr := [.block (.empty) (wf_224_s0),
  .block (.empty) (wf_224_s1), .block (.empty) (wf_224_s2), .block (.empty) (wf_224_s3),
  .block (.empty) (wf_224_s4), .block (.empty) (wf_224_s5), .block (.empty) (wf_224_s6),
  .local_get 0, .call 194]

@[expose] def wf_224 : WFunc where
  name := "wasm_fn_223"
  typeIdx := 1
  locals := [.i32]
  body := wf_224_s7

@[expose] def wf_225_s0 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_225_s1 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_225_s2 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_225_s3 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 80#32, .binop .i32 .sub, .local_tee 5, .local_set 7,
  .i32_const 1020#32, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨72, 3⟩, .local_get 5, .local_get 4,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 6, .store .i64 .w64 ⟨24, 3⟩, .local_get 5,
  .local_get 6, .store .i64 .w64 ⟨16, 3⟩, .local_get 5, .i32_const 36#32, .binop .i32 .add,
  .local_get 2, .local_get 3, .local_get 5, .i32_const 16#32, .binop .i32 .add, .call 253,
  .local_get 5, .local_get 5, .load .i64 .w64 false ⟨72, 3⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 0, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 5, .i32_const 36#32,
  .binop .i32 .add, .call 198, .block (.empty) (wf_225_s0), .block (.empty) (wf_225_s1),
  .block (.empty) (wf_225_s2), .local_get 5, .i32_const 80#32, .binop .i32 .add, .local_set 7,
  .i32_const 1020#32, .local_get 7, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_225 : WFunc where
  name := "wasm_fn_224"
  typeIdx := 2
  locals := [.i32, .i32, .i64, .i32]
  body := wf_225_s3

@[expose] def wf_226_s0 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨340, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_226_s1 : List WInstr := [.local_get 4, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .call 228, .drop, .br 2]

@[expose] def wf_226_s2 : List WInstr := [.local_get 4, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 0, .local_get 6, .load .i64 .w64 false ⟨264, 3⟩,
  .store .i64 .w64 ⟨248, 3⟩, .local_get 0, .local_get 6, .load .i64 .w64 false ⟨272, 3⟩,
  .store .i64 .w64 ⟨256, 3⟩, .local_get 0, .local_get 6, .load .i64 .w64 false ⟨280, 3⟩,
  .store .i64 .w64 ⟨264, 3⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨272, 2⟩,
  .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨276, 2⟩]

@[expose] def wf_226_s3 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨304, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_226_s1), .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .local_get 6, .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨60, 2⟩, .store .i64 .w64 ⟨44, 2⟩, .local_get 0,
  .local_get 6, .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .local_get 6, .load .i64 .w64 false ⟨24, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 6, .i32_const 16#32, .binop .i32 .add, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨72, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩, .local_get 6, .i32_const 0#32]

@[expose] def wf_226_s4 : List WInstr := [.store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨72, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨104, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨120, 2⟩, .store .i32 .w32 ⟨104, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨108, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨112, 2⟩]

@[expose] def wf_226_s5 : List WInstr := [.local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨116, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨136, 2⟩, .store .i32 .w32 ⟨120, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨136, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨140, 2⟩, .store .i32 .w32 ⟨124, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨144, 2⟩, .store .i32 .w32 ⟨128, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨148, 2⟩, .store .i32 .w32 ⟨132, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨148, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w8 false ⟨160, 0⟩, .store .i32 .w8 ⟨144, 0⟩, .local_get 0, .local_get 6,
  .load .i64 .w64 false ⟨164, 2⟩, .store .i64 .w64 ⟨148, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨172, 2⟩, .store .i32 .w32 ⟨156, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨176, 2⟩, .store .i32 .w32 ⟨160, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨180, 2⟩, .store .i32 .w32 ⟨164, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨176, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨180, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨184, 2⟩, .store .i32 .w32 ⟨168, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨188, 2⟩, .store .i32 .w32 ⟨172, 2⟩, .local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨192, 2⟩, .store .i32 .w32 ⟨176, 2⟩, .local_get 6]

@[expose] def wf_226_s6 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨188, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨196, 2⟩,
  .store .i32 .w32 ⟨180, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨200, 2⟩,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨204, 2⟩,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨196, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨200, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨208, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨212, 2⟩,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨216, 2⟩,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨208, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨212, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨216, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨220, 2⟩,
  .store .i32 .w32 ⟨204, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨224, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨228, 2⟩,
  .store .i32 .w32 ⟨212, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨224, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨232, 2⟩,
  .store .i32 .w32 ⟨216, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨236, 2⟩,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 0]

@[expose] def wf_226_s7 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨240, 2⟩,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨240, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨244, 2⟩,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨248, 2⟩,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 0, .local_get 6, .load .i32 .w32 false ⟨252, 2⟩,
  .store .i32 .w32 ⟨236, 2⟩, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨244, 2⟩,
  .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨248, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨252, 2⟩, .local_get 6, .load .i64 .w64 false ⟨256, 3⟩, .local_set 8,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨248, 0⟩, .local_get 0, .local_get 8,
  .store .i64 .w64 ⟨240, 3⟩, .local_get 0, .local_get 6, .load .i32 .w8 false ⟨288, 0⟩,
  .local_tee 4, .store .i32 .w8 ⟨272, 0⟩, .block (.empty) (wf_226_s2), .local_get 0,
  .local_get 6, .load .i32 .w32 false ⟨292, 2⟩, .store .i32 .w32 ⟨276, 2⟩, .local_get 0,
  .local_get 6, .load .i64 .w64 false ⟨296, 3⟩, .store .i64 .w64 ⟨280, 3⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨288, 0⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨300, 2⟩, .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨292, 2⟩, .br 1]

@[expose] def wf_226_s8 : List WInstr :=
  wf_226_s3 ++ wf_226_s4 ++ wf_226_s5 ++ wf_226_s6 ++ wf_226_s7

@[expose] def wf_226_s9 : List WInstr := [.local_get 0, .local_get 6, .i32_const 16#32,
  .binop .i32 .add, .relop .i32 .eq, .br_if 0, .local_get 0, .load .i32 .w8 false ⟨288, 0⟩,
  .local_set 4, .block (.empty) (wf_226_s8), .local_get 4, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .call 218, .drop, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨288, 0⟩]

@[expose] def wf_226_s10 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨304, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .call 218, .drop, .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨304, 0⟩]

@[expose] def wf_226_s11 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨288, 0⟩,
  .br_if 0, .local_get 0, .load .i32 .w8 false ⟨304, 0⟩, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_get 4, .i32_const 0#32,
  .call 256, .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_get 1, .local_get 2,
  .local_get 3, .local_get 6, .i32_const 4#32, .binop .i32 .add, .i32_const 2#32, .local_get 5,
  .local_set 12, .local_set 11, .local_set 10, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 12, .store .i32 .w32 ⟨16, 2⟩,
  .call 255, .i32_const 1020#32, .local_get 9, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_226_s9), .local_get 0, .local_get 6,
  .load .i32 .w8 false ⟨320, 0⟩, .store .i32 .w8 ⟨304, 0⟩, .block (.empty) (wf_226_s10),
  .local_get 6, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_226_s12 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 352#32, .binop .i32 .sub, .local_tee 6, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 340#32, .binop .i32 .add,
  .local_get 4, .i32_const 0#32, .call 254, .local_get 0, .local_get 1, .local_get 2,
  .local_get 3, .local_get 6, .i32_const 340#32, .binop .i32 .add, .i32_const 1#32,
  .local_get 5, .local_set 12, .local_set 11, .local_set 10, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub,
  .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 9, .local_get 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 12,
  .store .i32 .w32 ⟨16, 2⟩, .call 255, .i32_const 1020#32, .local_get 9, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_226_s0),
  .block (.empty) (wf_226_s11), .local_get 6, .i32_const 352#32, .binop .i32 .add, .local_set 9,
  .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_226 : WFunc where
  name := "wasm_fn_225"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_226_s12

@[expose] def wf_227_s0 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 24, .local_get 24, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 272#32, .binop .i32 .sub, .local_tee 5,
  .local_set 24, .i32_const 1020#32, .local_get 24, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨40, 2⟩, .local_set 6, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .load .i64 .w64 false ⟨44, 2⟩, .local_set 7,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 5, .i32_const 32#32,
  .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 24#32,
  .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 8, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 5, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 6, .store .i32 .w32 ⟨40, 2⟩, .local_get 5,
  .local_get 7, .store .i64 .w64 ⟨44, 2⟩, .local_get 5, .local_get 8, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 5, .local_get 3, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .load .i32 .w32 false ⟨56, 2⟩, .local_set 6,
  .local_get 3]

@[expose] def wf_227_s1 : List WInstr := [.load .i32 .w32 false ⟨60, 2⟩, .local_set 8,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩, .local_get 3,
  .load .i64 .w64 false ⟨64, 3⟩, .local_set 7, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 3, .load .i64 .w64 false ⟨72, 3⟩, .local_set 9,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨68, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨88, 2⟩, .local_set 10, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 3, .load .i64 .w64 false ⟨80, 3⟩, .local_set 11,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨80, 3⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 5, .local_get 8, .store .i32 .w32 ⟨60, 2⟩, .local_get 5,
  .local_get 7, .store .i64 .w64 ⟨64, 3⟩, .local_get 5, .local_get 9, .store .i64 .w64 ⟨72, 3⟩,
  .local_get 5, .local_get 11, .store .i64 .w64 ⟨80, 3⟩, .local_get 5, .local_get 10,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 5, .local_get 3, .load .i32 .w32 false ⟨92, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 3, .load .i32 .w32 false ⟨96, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .load .i32 .w32 false ⟨100, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .load .i32 .w32 false ⟨104, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 5, .local_get 3]

@[expose] def wf_227_s2 : List WInstr := [.load .i32 .w32 false ⟨108, 2⟩,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 3, .load .i32 .w32 false ⟨112, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .load .i32 .w32 false ⟨116, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .load .i32 .w32 false ⟨120, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩, .local_get 5, .local_get 6,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 5, .local_get 3, .load .i32 .w32 false ⟨124, 2⟩,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 5, .local_get 3, .load .i32 .w32 false ⟨128, 2⟩,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 3, .load .i32 .w32 false ⟨132, 2⟩, .local_set 6,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 5, .local_get 6, .store .i32 .w32 ⟨132, 2⟩, .local_get 4,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 7, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 3, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_set 6, .local_get 4,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 8, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨28, 2⟩, .local_set 10, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .load .i64 .w64 false ⟨20, 2⟩, .local_set 9,
  .local_get 4]

@[expose] def wf_227_s3 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨40, 2⟩, .local_set 12, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨32, 2⟩, .local_set 13, .local_get 4,
  .load .i32 .w32 false ⟨36, 2⟩, .local_set 14, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨44, 2⟩, .local_set 15, .local_get 4,
  .load .i32 .w32 false ⟨48, 2⟩, .local_set 16, .local_get 4, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 17, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 4, .load .i32 .w32 false ⟨56, 2⟩, .local_set 18,
  .local_get 4, .load .i32 .w32 false ⟨60, 2⟩, .local_set 19, .local_get 4,
  .load .i32 .w32 false ⟨64, 2⟩, .local_set 20, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨68, 2⟩, .local_set 21, .local_get 4, .load .i32 .w32 false ⟨72, 2⟩,
  .local_set 22, .local_get 4, .load .i32 .w32 false ⟨76, 2⟩, .local_set 23, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨76, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 5, .local_get 23, .store .i32 .w32 ⟨224, 2⟩]

@[expose] def wf_227_s4 : List WInstr := [.local_get 5, .local_get 22,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 5, .local_get 21, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 5, .local_get 20, .store .i32 .w32 ⟨212, 2⟩, .local_get 5, .local_get 19,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 5, .local_get 18, .store .i32 .w32 ⟨204, 2⟩,
  .local_get 5, .local_get 17, .store .i32 .w32 ⟨200, 2⟩, .local_get 5, .local_get 16,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 5, .local_get 15, .store .i32 .w32 ⟨192, 2⟩,
  .local_get 5, .local_get 12, .store .i32 .w32 ⟨188, 2⟩, .local_get 5, .local_get 14,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 5, .local_get 13, .store .i32 .w32 ⟨180, 2⟩,
  .local_get 5, .local_get 10, .store .i32 .w32 ⟨176, 2⟩, .local_get 5, .local_get 9,
  .store .i64 .w64 ⟨168, 3⟩, .local_get 5, .local_get 8, .store .i32 .w32 ⟨164, 2⟩,
  .local_get 5, .local_get 6, .store .i32 .w32 ⟨160, 2⟩, .local_get 5, .local_get 3,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 5, .local_get 7, .store .i64 .w64 ⟨148, 2⟩,
  .local_get 5, .i32_const 1#32, .store .i32 .w8 ⟨144, 0⟩, .local_get 5, .i32_const 236#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨228, 2⟩, .local_get 5, .local_get 6, .local_get 3, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨240, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨244, 2⟩, .local_get 5, .i32_const 50#32, .store .i32 .w32 ⟨252, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w8 ⟨248, 0⟩, .local_get 5, .local_get 2]

@[expose] def wf_227_s5 : List WInstr := [.load .i32 .w32 false ⟨16, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .local_get 3, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .i32_const 10#32, .binop .i32 .mul, .local_tee 6,
  .local_get 3, .local_get 6, .relop .i32 .lt_u, .select, .local_get 4, .i32_const 429496729#32,
  .relop .i32 .gt_u, .select, .store .i32 .w32 ⟨256, 2⟩, .local_get 0, .local_get 1,
  .local_get 2, .local_get 5, .call 223, .local_get 5, .call 224, .drop, .local_get 5,
  .i32_const 272#32, .binop .i32 .add, .local_set 24, .i32_const 1020#32, .local_get 24,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_227_s6 : List WInstr :=
  wf_227_s0 ++ wf_227_s1 ++ wf_227_s2 ++ wf_227_s3 ++ wf_227_s4 ++ wf_227_s5

@[expose] def wf_227 : WFunc where
  name := "wasm_fn_226"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i64, .i32, .i64, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_227_s6

@[expose] def wf_228_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨228, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_228_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨256, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_228_s2 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨272, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨248, 3⟩, .store .i64 .w64 ⟨248, 3⟩, .local_get 2, .i32_const 1#32,
  .binop .i32 .and, .eqz .i32, .br_if 2, .block (.empty) (wf_228_s1), .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨264, 3⟩, .store .i64 .w64 ⟨264, 3⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨256, 3⟩, .store .i64 .w64 ⟨256, 3⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨264, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨256, 3⟩, .br 3]

@[expose] def wf_228_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨256, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_228_s4 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_228_s0), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨236, 2⟩,
  .store .i32 .w32 ⟨236, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨228, 2⟩,
  .store .i64 .w64 ⟨228, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨228, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨240, 3⟩, .store .i64 .w64 ⟨240, 3⟩, .local_get 0,
  .load .i32 .w8 false ⟨272, 0⟩, .local_set 2, .block (.empty) (wf_228_s2), .local_get 2,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 2, .block (.empty) (wf_228_s3),
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨272, 0⟩, .br 2]

@[expose] def wf_228_s5 : List WInstr := [.block (.empty) (wf_228_s4), .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨240, 3⟩, .store .i64 .w64 ⟨240, 3⟩, .local_get 0,
  .return_]

@[expose] def wf_228_s6 : List WInstr := [.block (.empty) (wf_228_s5), .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨264, 3⟩, .store .i64 .w64 ⟨264, 3⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨256, 3⟩, .store .i64 .w64 ⟨256, 3⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨272, 0⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨264, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨256, 3⟩]

@[expose] def wf_228_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨276, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_228_s8 : List WInstr := [.local_get 0, .local_get 1, .call 219, .drop,
  .local_get 0, .local_get 1, .load .i32 .w8 false ⟨144, 0⟩, .store .i32 .w8 ⟨144, 0⟩,
  .local_get 0, .i32_const 148#32, .binop .i32 .add, .local_get 1, .i32_const 148#32,
  .binop .i32 .add, .call 189, .drop, .block (.empty) (wf_228_s6), .block (.empty) (wf_228_s7),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨284, 2⟩, .store .i32 .w32 ⟨284, 2⟩,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨276, 2⟩, .store .i64 .w64 ⟨276, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨276, 2⟩, .local_get 0]

@[expose] def wf_228 : WFunc where
  name := "wasm_fn_227"
  typeIdx := 6
  locals := [.i32]
  body := wf_228_s8

@[expose] def wf_229_s0 : List WInstr := [.local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .load .i32 .w32 false ⟨40, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨40, 2⟩, .local_get 2,
  .load .i64 .w64 false ⟨44, 2⟩, .local_set 5, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨44, 2⟩, .local_get 0, .local_get 5, .store .i64 .w64 ⟨44, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 0,
  .i32_const 32#32, .binop .i32 .add, .local_get 2, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 2, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨56, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨60, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨60, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨64, 2⟩]

@[expose] def wf_229_s1 : List WInstr := [.store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨68, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨72, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨72, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 2,
  .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 2, .load .i32 .w32 false ⟨88, 2⟩, .local_set 4,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨92, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨96, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨100, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨104, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 0, .local_get 2]

@[expose] def wf_229_s2 : List WInstr := [.load .i32 .w32 false ⟨112, 2⟩,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨116, 2⟩,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨120, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 2, .load .i32 .w32 false ⟨132, 2⟩, .local_set 4,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 2, .load .i32 .w8 false ⟨144, 0⟩,
  .store .i32 .w8 ⟨144, 0⟩, .local_get 0, .local_get 2, .load .i64 .w64 false ⟨148, 2⟩,
  .store .i64 .w64 ⟨148, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨156, 2⟩,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨160, 2⟩,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨160, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨164, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨164, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨164, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨168, 2⟩, .store .i32 .w32 ⟨168, 2⟩,
  .local_get 0]

@[expose] def wf_229_s3 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨172, 2⟩,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨168, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨172, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨176, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨176, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨176, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨180, 2⟩, .store .i32 .w32 ⟨180, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨184, 2⟩, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨180, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨184, 2⟩, .local_get 2, .load .i32 .w32 false ⟨188, 2⟩, .local_set 4,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨188, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨192, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨196, 2⟩,
  .store .i32 .w32 ⟨196, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨192, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨196, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨200, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨200, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨200, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨204, 2⟩, .store .i32 .w32 ⟨204, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨208, 2⟩, .store .i32 .w32 ⟨208, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨204, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 2, .load .i32 .w32 false ⟨212, 2⟩]

@[expose] def wf_229_s4 : List WInstr := [.local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨212, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨212, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨216, 2⟩, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨220, 2⟩, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨216, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 2, .load .i32 .w32 false ⟨224, 2⟩, .local_set 4,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨224, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨228, 2⟩,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨232, 2⟩,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨228, 2⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨232, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨236, 2⟩, .local_set 4, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨236, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨236, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨240, 3⟩, .store .i64 .w64 ⟨240, 3⟩,
  .local_get 0, .i32_const 248#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .call 232, .local_get 0, .i32_const 284#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨276, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨300, 0⟩,
  .local_get 0, .local_get 3, .store .i32 .w32 ⟨296, 2⟩, .local_get 0, .local_get 2,
  .load .i32 .w8 false ⟨248, 0⟩]

@[expose] def wf_229_s5 : List WInstr := [.store .i32 .w8 ⟨288, 0⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨252, 2⟩, .store .i32 .w32 ⟨292, 2⟩]

@[expose] def wf_229_s6 : List WInstr :=
  wf_229_s0 ++ wf_229_s1 ++ wf_229_s2 ++ wf_229_s3 ++ wf_229_s4 ++ wf_229_s5

@[expose] def wf_229 : WFunc where
  name := "wasm_fn_228"
  typeIdx := 2
  locals := [.i32, .i64]
  body := wf_229_s6

@[expose] def wf_230_s0 : List WInstr := [.local_get 6, .i32_const 1#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_230_s1 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨288, 0⟩, .br_if 0,
  .i32_const 0#32, .local_set 4, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .binop .i32 .add, .local_tee 5, .eqz .i32, .br_if 0,
  .local_get 3, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨212, 2⟩, .local_get 3, .local_get 4, .local_get 6,
  .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨220, 2⟩, .local_get 4, .local_set 6,
  .loop (.empty) (wf_230_s0), .local_get 3, .local_get 7, .store .i32 .w32 ⟨216, 2⟩]

@[expose] def wf_230_s2 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨200, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_230_s3 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_230_s4 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 224#32, .binop .i32 .sub, .local_tee 3, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨212, 2⟩,
  .i32_const 0#32, .local_set 4, .block (.empty) (wf_230_s1), .local_get 3, .i32_const 0#32,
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

@[expose] def wf_230_s5 : List WInstr := [.i32_const 48#32, .binop .i32 .add, .local_set 11,
  .local_set 10, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 11, .store .i32 .w32 ⟨8, 2⟩,
  .call 233, .i32_const 1020#32, .local_get 9, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 48#32, .binop .i32 .add, .call 194, .drop,
  .block (.empty) (wf_230_s2), .block (.empty) (wf_230_s3), .local_get 3, .i32_const 224#32,
  .binop .i32 .add, .local_set 9, .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_230_s6 : List WInstr :=
  wf_230_s4 ++ wf_230_s5

@[expose] def wf_230 : WFunc where
  name := "wasm_fn_229"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32]
  body := wf_230_s6

@[expose] def funcsS33 : List WFunc := [wf_223, wf_224, wf_225, wf_226, wf_227, wf_228, wf_229,
  wf_230]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS33
