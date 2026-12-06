/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S24 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS24

open LeanQbe.T.Wasm

@[expose] def wf_164_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .relop .i32 .eq, .br_if 0, .i32_const 0#32,
  .local_set 13, .i32_const 0#32, .local_set 14, .br 1]

@[expose] def wf_164_s1 : List WInstr := [.block (.empty) (wf_164_s0), .local_get 6,
  .i32_const 20#32, .binop .i32 .add, .local_get 6, .i32_const 44#32, .binop .i32 .add,
  .call 171, .local_get 6, .load .i32 .w32 false ⟨28, 2⟩, .local_set 15, .local_get 6,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 16, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 13, .i32_const 1#32, .local_set 14]

@[expose] def wf_164_s2 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 12,
  .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_164_s3 : List WInstr := [.local_get 9, .i64_const 32#64, .binop .i64 .shr_u,
  .wrap_i64, .local_get 9, .wrap_i64, .local_tee 18, .binop .i32 .add, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 289,
  .local_set 12, .block (.empty) (wf_164_s2), .local_get 12, .local_get 4, .binop .i32 .add,
  .local_set 17]

@[expose] def wf_164_s4 : List WInstr := [.local_get 7, .local_get 20, .relop .i32 .ge_u,
  .br_if 0, .local_get 7, .local_get 19, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .i32_const 1#32, .binop .i32 .shr_u, .local_get 4, .i32_const 4294967295#32, .relop .i32 .eq,
  .select, .local_set 4]

@[expose] def wf_164_s5 : List WInstr := [.local_get 4, .local_get 12, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_get 18, .binop .i32 .add, .local_get 10, .local_get 10, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 10, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .le_u, .br_if 0, .local_get 10,
  .local_get 4, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_164_s6 : List WInstr := [.local_get 7, .local_set 4,
  .block (.empty) (wf_164_s4), .block (.empty) (wf_164_s5), .local_get 8, .i32_const 4#32,
  .binop .i32 .add, .local_set 8, .local_get 19, .i32_const 4#32, .binop .i32 .add,
  .local_set 19, .local_get 11, .local_get 7, .i32_const 1#32, .binop .i32 .add, .local_tee 7,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_164_s7 : List WInstr := [.local_get 10, .local_get 8, .relop .i32 .eq,
  .br_if 0, .local_get 7, .load .i32 .w32 false ⟨52, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 19, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 20, .i32_const 0#32, .local_set 7, .loop (.empty) (wf_164_s6)]

@[expose] def wf_164_s8 : List WInstr := [.local_get 14, .eqz .i32, .br_if 0, .local_get 0,
  .local_get 15, .store .i32 .w32 ⟨180, 2⟩, .local_get 0, .local_get 16,
  .store .i32 .w32 ⟨176, 2⟩, .local_get 0, .local_get 13, .store .i32 .w32 ⟨172, 2⟩]

@[expose] def wf_164_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 21, .local_get 21, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 21,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 6, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 7, .store .i32 .w32 ⟨44, 2⟩, .local_get 6,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 6, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 9,
  .store .i64 .w64 ⟨56, 2⟩, .local_get 6, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 10, .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 11, .store .i32 .w32 ⟨52, 2⟩, .i32_const 0#32, .local_set 12,
  .block (.empty) (wf_164_s1), .i32_const 0#32, .local_set 17, .block (.empty) (wf_164_s3),
  .block (.empty) (wf_164_s7), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add,
  .local_get 7, .call 4, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨48, 3⟩,
  .local_get 0]

@[expose] def wf_164_s10 : List WInstr := [.i32_const 56#32, .binop .i32 .add, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .i32_const 64#32, .binop .i32 .add, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 72#32, .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .local_set 4,
  .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_set 8, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 8, .store .i32 .w32 ⟨84, 2⟩, .local_get 0,
  .local_get 4, .store .i32 .w32 ⟨88, 2⟩, .local_get 0, .local_get 9, .store .i64 .w64 ⟨92, 2⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_set 4,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .i32_const 152#32, .binop .i32 .add, .local_get 5,
  .i32_const 40#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .i32_const 144#32, .binop .i32 .add, .local_get 5, .i32_const 32#32]

@[expose] def wf_164_s11 : List WInstr := [.binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 136#32, .binop .i32 .add, .local_get 5,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .local_get 5, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨128, 3⟩,
  .local_get 0, .i32_const 165#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 0⟩,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨160, 3⟩, .local_get 0, .local_get 14,
  .store .i32 .w8 ⟨184, 0⟩, .local_get 0, .i32_const 160#32, .binop .i32 .add, .local_set 4,
  .local_get 0, .i32_const 48#32, .binop .i32 .add, .local_set 10, .block (.empty) (wf_164_s8),
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨376, 3⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨372, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨368, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨364, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨200, 0⟩, .local_get 0, .local_get 17, .store .i32 .w32 ⟨196, 2⟩,
  .local_get 0, .local_get 17, .store .i32 .w32 ⟨192, 2⟩, .local_get 0, .local_get 12,
  .store .i32 .w32 ⟨188, 2⟩, .local_get 6, .local_get 10, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 6, .local_get 9, .store .i64 .w64 ⟨32, 2⟩, .local_get 6, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 7,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 6, .local_get 8, .local_get 7, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨28, 2⟩, .local_get 6]

@[expose] def wf_164_s12 : List WInstr := [.i32_const 8#32, .binop .i32 .add, .local_get 6,
  .i32_const 20#32, .binop .i32 .add, .call 172, .local_get 4, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .call 173, .drop, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .call 168, .drop, .local_get 6, .i32_const 64#32, .binop .i32 .add, .local_set 21,
  .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_164_s13 : List WInstr :=
  wf_164_s9 ++ wf_164_s10 ++ wf_164_s11 ++ wf_164_s12

@[expose] def wf_164 : WFunc where
  name := "wasm_fn_163"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32]
  body := wf_164_s13

@[expose] def wf_165_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 1, .i32_const 4294967294#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 2#32, .relop .i32 .eq, .br_if 2]

@[expose] def wf_165_s1 : List WInstr := [.block (.empty) (wf_165_s0), .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .local_set 1, .local_get 5, .i32_const 4294967276#32,
  .binop .i32 .add, .local_tee 5, .br_if 0, .br 2]

@[expose] def wf_165_s2 : List WInstr := [.loop (.empty) (wf_165_s1)]

@[expose] def wf_165_s3 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨168, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .call 167, .drop]

@[expose] def wf_165_s4 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨336, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4, .load .i32 .w32 false ⟨172, 2⟩,
  .local_set 1, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨172, 2⟩, .local_get 4,
  .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .load .i64 .w64 false ⟨176, 2⟩,
  .local_set 6, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨176, 2⟩, .local_get 4,
  .local_get 6, .store .i64 .w64 ⟨8, 2⟩, .local_get 4, .local_get 4,
  .load .i64 .w64 false ⟨184, 2⟩, .store .i64 .w64 ⟨16, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨192, 2⟩, .local_set 1, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨24, 2⟩, .local_get 4,
  .load .i64 .w64 false ⟨196, 2⟩, .local_set 6, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨196, 2⟩, .local_get 4, .local_get 6, .store .i64 .w64 ⟨28, 2⟩, .local_get 4,
  .local_get 4, .load .i64 .w64 false ⟨204, 2⟩, .store .i64 .w64 ⟨36, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨212, 2⟩, .store .i32 .w32 ⟨44, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨212, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨204, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨216, 2⟩,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨220, 2⟩,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨216, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨220, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨224, 2⟩, .local_set 1, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨224, 2⟩, .local_get 4]

@[expose] def wf_165_s5 : List WInstr := [.local_get 1, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨228, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨232, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨228, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨232, 2⟩, .local_get 4, .load .i32 .w32 false ⟨236, 2⟩, .local_set 1,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨236, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨240, 2⟩,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨244, 2⟩,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨240, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨244, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨248, 2⟩, .local_set 1, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨248, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨80, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨252, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨256, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨252, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨256, 2⟩, .local_get 4, .load .i32 .w32 false ⟨260, 2⟩, .local_set 1,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨260, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨264, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨268, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 4]

@[expose] def wf_165_s6 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨264, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨268, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨272, 2⟩, .local_set 1, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨272, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨276, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨280, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨276, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨280, 2⟩, .local_get 4, .load .i32 .w32 false ⟨284, 2⟩, .local_set 1,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨284, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨288, 2⟩,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨292, 2⟩,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨288, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨292, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨296, 2⟩, .local_set 1, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨296, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨300, 2⟩, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨304, 2⟩, .store .i32 .w32 ⟨136, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨300, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨304, 2⟩, .local_get 4, .load .i32 .w32 false ⟨308, 2⟩, .local_set 1,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨308, 2⟩]

@[expose] def wf_165_s7 : List WInstr := [.local_get 4, .local_get 1, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨312, 2⟩, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨316, 2⟩, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨312, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨316, 2⟩, .local_get 4, .load .i32 .w32 false ⟨320, 2⟩, .local_set 1,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨320, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨152, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨324, 2⟩,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 4, .local_get 4, .load .i64 .w64 false ⟨328, 2⟩,
  .store .i64 .w64 ⟨160, 2⟩, .local_get 4, .i32_const 1#32, .store .i32 .w8 ⟨168, 0⟩,
  .local_get 0, .i32_const 200#32, .binop .i32 .add, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .call 175, .drop, .block (.empty) (wf_165_s3), .local_get 4,
  .load .i32 .w8 false ⟨336, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 1, .local_get 4,
  .i32_const 172#32, .binop .i32 .add, .call 167, .drop, .br 1]

@[expose] def wf_165_s8 : List WInstr :=
  wf_165_s4 ++ wf_165_s5 ++ wf_165_s6 ++ wf_165_s7

@[expose] def wf_165_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .i32_const 20#32, .binop .i32 .mul,
  .local_set 5, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 3#32, .binop .i32 .add,
  .local_set 1, .block (.empty) (wf_165_s2), .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 1, .local_get 4, .i32_const 2#32, .store .i32 .w16 ⟨4, 1⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨20, 2⟩, .local_get 4, .local_get 3,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 4, .local_get 1, .i32_const 2000000#32, .local_get 1,
  .i32_const 2000000#32, .relop .i32 .gt_u, .select, .store .i32 .w32 ⟨12, 2⟩, .local_get 4,
  .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .i32_const 172#32, .binop .i32 .add, .local_get 0, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .call 174, .block (.empty) (wf_165_s8), .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨368, 0⟩, .local_get 0, .local_get 4, .load .i64 .w64 false ⟨340, 2⟩,
  .store .i64 .w64 ⟨372, 2⟩, .local_get 0, .i32_const 380#32, .binop .i32 .add, .local_get 4,
  .i32_const 348#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_165_s10 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 352#32, .binop .i32 .sub, .local_tee 4, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_165_s9), .local_get 4,
  .i32_const 352#32, .binop .i32 .add, .local_set 7, .i32_const 1020#32, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_165 : WFunc where
  name := "wasm_fn_164"
  typeIdx := 2
  locals := [.i32, .i32, .i64, .i32]
  body := wf_165_s10

@[expose] def wf_166_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .br_if 0, .i32_const 1#32, .local_set 7, .i32_const 0#32, .local_set 8,
  .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_166_s1 : List WInstr := [.local_get 5, .load .i32 .w8 false ⟨32, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 5, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 0, .local_get 5, .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨28, 2⟩, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 6, .local_get 5,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 2, .local_get 6, .local_get 2, .relop .i32 .gt_u,
  .select, .store .i32 .w32 ⟨16, 2⟩, .br 3]

@[expose] def wf_166_s2 : List WInstr := [.local_get 7, .i32_const 3#32, .relop .i32 .eq,
  .br_if 0, .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_tee 2, .local_get 9,
  .relop .i32 .eq, .br_if 2, .br 1]

@[expose] def wf_166_s3 : List WInstr := [.local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 5, .local_get 3, .store .i32 .w32 ⟨64, 2⟩, .local_get 5,
  .local_get 2, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨48, 3⟩, .local_get 5,
  .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .store .i32 .w32 ⟨60, 2⟩, .local_get 5,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 5, .local_get 2, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨72, 2⟩, .local_get 5, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w16 false ⟨0, 1⟩, .store .i32 .w16 ⟨76, 1⟩,
  .local_get 5, .i32_const 12#32, .binop .i32 .add, .local_get 1, .local_get 5,
  .i32_const 48#32, .binop .i32 .add, .call 176, .block (.empty) (wf_166_s1), .local_get 5,
  .load .i32 .w8 false ⟨36, 0⟩, .local_set 7, .local_get 5, .load .i32 .w32 false ⟨44, 2⟩,
  .local_set 10, .local_get 5, .load .i32 .w32 false ⟨40, 2⟩, .local_set 11, .i32_const 1#32,
  .call 304, .local_get 6, .local_get 11, .local_get 6, .local_get 11, .relop .i32 .gt_u,
  .select, .local_set 6, .local_get 10, .local_get 8, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_166_s2)]

@[expose] def wf_166_s4 : List WInstr := [.block (.empty) (wf_166_s0), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .local_get 6, .i32_const 20#32, .binop .i32 .mul,
  .binop .i32 .add, .local_set 9, .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 6,
  .loop (.empty) (wf_166_s3), .i32_const 3#32, .local_set 7]

@[expose] def wf_166_s5 : List WInstr := [.block (.empty) (wf_166_s4), .i32_const 2#32,
  .call 304, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 7,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 0, .local_get 8, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_166_s6 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 12, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 80#32, .binop .i32 .sub, .local_tee 5, .local_set 12,
  .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .call 304,
  .block (.empty) (wf_166_s5), .local_get 5, .i32_const 80#32, .binop .i32 .add, .local_set 12,
  .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_166 : WFunc where
  name := "wasm_fn_165"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_166_s6

@[expose] def wf_167_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨140, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨128, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨104, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s4 : List WInstr := [.local_get 1, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_167_s5 : List WInstr := [.block (.empty) (wf_167_s4), .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_167_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨92, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨96, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_167_s5), .local_get 0, .load .i32 .w32 false ⟨92, 2⟩,
  .local_set 1]

@[expose] def wf_167_s7 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_167_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s13 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_167_s14 : List WInstr := [.block (.empty) (wf_167_s0),
  .block (.empty) (wf_167_s1), .block (.empty) (wf_167_s2), .block (.empty) (wf_167_s3),
  .block (.empty) (wf_167_s6), .block (.empty) (wf_167_s7), .block (.empty) (wf_167_s8),
  .block (.empty) (wf_167_s9), .block (.empty) (wf_167_s10), .block (.empty) (wf_167_s11),
  .block (.empty) (wf_167_s12), .block (.empty) (wf_167_s13), .local_get 0, .call 168]

@[expose] def wf_167 : WFunc where
  name := "wasm_fn_166"
  typeIdx := 1
  locals := [.i32, .i32, .i32]
  body := wf_167_s14

@[expose] def wf_168_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨92, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_168_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_168_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_168_s3 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_168_s4 : List WInstr := [.block (.empty) (wf_168_s3), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_168_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_168_s4), .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 3]

@[expose] def wf_168_s6 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_168_s7 : List WInstr := [.block (.empty) (wf_168_s0),
  .block (.empty) (wf_168_s1), .block (.empty) (wf_168_s2), .block (.empty) (wf_168_s5),
  .block (.empty) (wf_168_s6), .local_get 1, .i32_const 112#32, .binop .i32 .add, .local_tee 1,
  .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_168_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_168_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 1]

@[expose] def wf_168_s9 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_168_s10 : List WInstr := [.block (.empty) (wf_168_s8),
  .block (.empty) (wf_168_s9), .local_get 0]

@[expose] def wf_168 : WFunc where
  name := "wasm_fn_167"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_168_s10

@[expose] def wf_169_s0 : List WInstr := [.local_get 1, .i32_const 127#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 4, .i32_const 16#32, .binop .i32 .add, .i64_const 1#64, .i64_const 0#64,
  .local_get 1, .call 297, .local_get 4, .load .i64 .w64 false ⟨16, 3⟩, .local_set 14,
  .local_get 12, .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 2, .local_get 13,
  .local_get 14, .binop .i64 .and, .local_set 14, .i64_const 0#64, .local_set 15, .br 1]

@[expose] def wf_169_s1 : List WInstr := [.block (.empty) (wf_169_s0), .i64_const 0#64,
  .local_set 14, .i64_const 0#64, .local_set 15, .i64_const 0#64, .local_set 16, .local_get 12,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 2]

@[expose] def wf_169_s2 : List WInstr := [.block (.empty) (wf_169_s1), .i64_const 0#64,
  .local_set 10, .local_get 13, .i64_const 0#64, .local_get 14, .binop .i64 .sub,
  .binop .i64 .and, .local_set 11, .br 2]

@[expose] def wf_169_s3 : List WInstr := [.block (.empty) (wf_169_s2), .local_get 11,
  .local_get 14, .binop .i64 .and, .local_set 14, .local_get 10, .local_get 4,
  .load .i64 .w64 false ⟨24, 3⟩, .binop .i64 .and, .local_set 16]

@[expose] def wf_169_s4 : List WInstr := [.block (.empty) (wf_169_s3), .local_get 11,
  .i64_const 0#64, .local_get 14, .binop .i64 .sub, .binop .i64 .and, .local_set 11,
  .local_get 10, .i64_const 0#64, .local_get 16, .local_get 14, .i64_const 0#64,
  .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub, .binop .i64 .and,
  .local_set 10, .local_get 16, .local_set 15]

@[expose] def wf_169_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .local_get 0, .local_get 7, .binop .i32 .add, .local_tee 9,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 10, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 11, .local_get 2, .load .i32 .w8 false ⟨24, 0⟩, .local_set 12, .local_get 2,
  .load .i64 .w64 false ⟨16, 3⟩, .local_set 13, .block (.empty) (wf_169_s4), .local_get 4,
  .local_get 8, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 8, .store .i64 .w64 ⟨40, 3⟩,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_get 2, .local_get 5, .local_get 14,
  .local_get 15, .local_get 3, .local_set 18, .local_set 19, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 17, .local_get 19, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 17, .local_get 18, .store .i32 .w32 ⟨8, 2⟩, .call 177, .i32_const 1020#32,
  .local_get 17, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .local_get 8, .store .i64 .w64 ⟨32, 3⟩, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .local_get 4, .local_get 8, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 2,
  .local_get 5, .local_get 11, .local_get 10, .local_get 3, .local_set 18, .local_set 19,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub]

@[expose] def wf_169_s6 : List WInstr := [.local_tee 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 17,
  .local_get 19, .store .i64 .w64 ⟨0, 3⟩, .local_get 17, .local_get 18, .store .i32 .w32 ⟨8, 2⟩,
  .call 177, .i32_const 1020#32, .local_get 17, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_169_s7 : List WInstr :=
  wf_169_s5 ++ wf_169_s6

@[expose] def wf_169_s8 : List WInstr := [.block (.empty) (wf_169_s7), .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 6, .local_get 1, .i32_const 1#32,
  .binop .i32 .add, .local_tee 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_169_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 0, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 5, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 5,
  .i32_const 1#32, .binop .i32 .shr_u, .local_tee 6, .i32_const 2#32, .binop .i32 .shl,
  .local_set 7, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .local_set 8, .i32_const 0#32,
  .local_set 1, .loop (.empty) (wf_169_s8)]

@[expose] def wf_169_s10 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 4, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_169_s9), .local_get 4,
  .i32_const 48#32, .binop .i32 .add, .local_set 17, .i32_const 1020#32, .local_get 17,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_169 : WFunc where
  name := "wasm_fn_168"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i64, .i32, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i32,
    .i32, .i64]
  body := wf_169_s10

@[expose] def wf_170_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 14, .local_get 11,
  .binop .i64 .and, .local_set 11, .i64_const 0#64, .local_set 12, .br 1]

@[expose] def wf_170_s1 : List WInstr := [.local_get 6, .i32_const 127#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_set 12, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 13, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 14, .local_get 5, .i32_const 48#32, .binop .i32 .add, .i64_const 1#64,
  .i64_const 0#64, .local_get 6, .call 297, .local_get 5, .load .i64 .w64 false ⟨48, 3⟩,
  .local_set 11, .block (.empty) (wf_170_s0), .local_get 13, .local_get 11, .binop .i64 .and,
  .local_set 11, .local_get 12, .local_get 5, .load .i64 .w64 false ⟨56, 3⟩, .binop .i64 .and,
  .local_set 12]

@[expose] def wf_170_s2 : List WInstr := [.local_get 5, .local_get 9, .store .i64 .w64 ⟨184, 3⟩,
  .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .i64_const 0#64, .local_set 11,
  .i64_const 0#64, .local_set 12, .block (.empty) (wf_170_s1), .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨184, 3⟩, .store .i64 .w64 ⟨40, 3⟩, .local_get 5, .i32_const 40#32,
  .binop .i32 .add, .local_get 3, .local_get 10, .local_get 11, .local_get 12, .local_get 4,
  .local_set 31, .local_set 32, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 30,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 30, .local_get 32, .store .i64 .w64 ⟨0, 3⟩, .local_get 30,
  .local_get 31, .store .i32 .w32 ⟨8, 2⟩, .call 177, .i32_const 1020#32, .local_get 30,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 4#32,
  .binop .i32 .add, .local_set 7, .local_get 8, .local_get 6, .i32_const 1#32, .binop .i32 .add,
  .local_tee 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_170_s3 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .eq, .br_if 0,
  .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .local_set 9, .i32_const 0#32, .local_set 6,
  .loop (.empty) (wf_170_s2)]

@[expose] def wf_170_s4 : List WInstr := [.local_get 6, .i32_const 127#32, .relop .i32 .le_u,
  .br_if 0, .i64_const 0#64, .local_set 11, .br 1]

@[expose] def wf_170_s5 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 14, .local_get 11, .binop .i64 .and, .local_set 11, .br 1]

@[expose] def wf_170_s6 : List WInstr := [.block (.empty) (wf_170_s4), .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .i64_const 1#64, .i64_const 0#64, .local_get 6, .call 297,
  .local_get 5, .load .i64 .w64 false ⟨16, 3⟩, .local_set 11, .block (.empty) (wf_170_s5),
  .local_get 9, .local_get 11, .binop .i64 .and, .local_set 11, .local_get 13, .local_get 5,
  .load .i64 .w64 false ⟨24, 3⟩, .binop .i64 .and, .local_set 12]

@[expose] def wf_170_s7 : List WInstr := [.local_get 25, .br_if 0, .local_get 1, .local_get 17,
  .relop .i32 .eq, .local_get 10, .local_get 17, .relop .i32 .eq, .binop .i32 .xor, .eqz .i32,
  .br_if 0, .local_get 11, .local_set 9, .br 1]

@[expose] def wf_170_s8 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .i64_const 0#64, .local_set 12, .local_get 14, .i64_const 0#64,
  .local_get 11, .binop .i64 .sub, .binop .i64 .and, .local_set 9, .br 1]

@[expose] def wf_170_s9 : List WInstr := [.block (.empty) (wf_170_s7),
  .block (.empty) (wf_170_s8), .local_get 9, .i64_const 0#64, .local_get 11, .binop .i64 .sub,
  .binop .i64 .and, .local_set 9, .local_get 13, .i64_const 0#64, .local_get 12, .local_get 11,
  .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub,
  .binop .i64 .and, .local_set 12]

@[expose] def wf_170_s10 : List WInstr := [.local_get 7, .local_get 0, .relop .i32 .ne,
  .br_if 0, .local_get 22, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 22,
  .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .i64_const 0#64, .store .i64 .w64 ⟨160, 3⟩, .local_get 5, .local_get 7,
  .store .i32 .w32 ⟨156, 2⟩, .i32_const 1#32, .local_set 0, .local_get 5, .i32_const 1#32,
  .store .i32 .w32 ⟨152, 2⟩, .br 1]

@[expose] def wf_170_s11 : List WInstr := [.local_get 0, .i32_const 7#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨68, 2⟩,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨72, 2⟩,
  .store .i64 .w64 ⟨160, 3⟩, .br 2]

@[expose] def wf_170_s12 : List WInstr := [.local_get 7, .local_get 0, .relop .i32 .ge_s,
  .br_if 0, .local_get 5, .i32_const 2#32, .store .i32 .w32 ⟨140, 2⟩, .local_get 5,
  .local_get 0, .store .i32 .w32 ⟨148, 2⟩, .local_get 5, .local_get 7,
  .store .i32 .w32 ⟨144, 2⟩, .local_get 5, .local_get 5, .i32_const 144#32, .binop .i32 .add,
  .store .i32 .w32 ⟨136, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨136, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 64#32, .binop .i32 .add, .local_get 5,
  .call 67, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨64, 2⟩, .local_tee 0,
  .store .i32 .w32 ⟨152, 2⟩, .block (.empty) (wf_170_s11), .local_get 24, .local_get 23,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 24, .i32_const 16#32,
  .binop .i32 .add, .local_get 23, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 24, .i32_const 8#32,
  .binop .i32 .add, .local_get 23, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_170_s13 : List WInstr := [.local_get 0, .i32_const 7#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨68, 2⟩,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨72, 2⟩,
  .store .i64 .w64 ⟨160, 3⟩, .br 1]

@[expose] def wf_170_s14 : List WInstr := [.block (.empty) (wf_170_s10),
  .block (.empty) (wf_170_s12), .local_get 5, .i32_const 2#32, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 5, .local_get 7, .store .i32 .w32 ⟨148, 2⟩, .local_get 5, .local_get 0,
  .store .i32 .w32 ⟨144, 2⟩, .local_get 5, .local_get 5, .i32_const 144#32, .binop .i32 .add,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨128, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 5, .i32_const 64#32, .binop .i32 .add, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .call 67, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨64, 2⟩, .local_tee 0, .store .i32 .w32 ⟨152, 2⟩,
  .block (.empty) (wf_170_s13), .local_get 24, .local_get 23, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 24, .i32_const 16#32, .binop .i32 .add, .local_get 23,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 24, .i32_const 8#32, .binop .i32 .add, .local_get 23, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_170_s15 : List WInstr := [.local_get 0, .i32_const 2#32, .binop .i32 .shl,
  .local_get 5, .load .i32 .w32 false ⟨160, 2⟩, .local_tee 29, .local_get 5,
  .load .i32 .w32 false ⟨156, 2⟩, .local_tee 2, .binop .i32 .sub, .local_get 0, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 6, .select, .local_tee 7, .br_if 0, .i64_const 0#64,
  .local_set 11, .br 1]

@[expose] def wf_170_s16 : List WInstr := [.i64_const 1#64, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32,
  .binop .i32 .shr_u, .extend_i32_u, .binop .i64 .shl, .local_get 11, .binop .i64 .or,
  .local_set 11, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6, .local_get 7,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_170_s17 : List WInstr := [.block (.empty) (wf_170_s15), .local_get 24,
  .local_get 2, .local_get 6, .select, .local_set 6, .i64_const 0#64, .local_set 11,
  .loop (.empty) (wf_170_s16)]

@[expose] def wf_170_s18 : List WInstr := [.local_get 0, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 21, .local_get 24, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 21, .i32_const 16#32, .binop .i32 .add, .local_get 24, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 21,
  .i32_const 8#32, .binop .i32 .add, .local_get 24, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_170_s19 : List WInstr := [.block (.empty) (wf_170_s18), .local_get 5,
  .local_get 29, .store .i32 .w32 ⟨88, 2⟩, .local_get 5, .local_get 2, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 5, .local_get 5, .load .i32 .w32 false ⟨164, 2⟩, .store .i32 .w32 ⟨92, 2⟩]

@[expose] def wf_170_s20 : List WInstr := [.local_get 10, .local_get 1, .binop .i32 .add,
  .local_tee 6, .local_get 8, .relop .i32 .ge_u, .br_if 0, .local_get 20, .local_get 28,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 20, .local_get 18, .local_get 10,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 0, .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_set 13, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 9, .local_get 3, .load .i32 .w8 false ⟨24, 0⟩,
  .local_set 2, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩, .local_set 14, .i64_const 0#64,
  .local_set 12, .block (.empty) (wf_170_s6), .block (.empty) (wf_170_s9), .local_get 26,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 22, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 27, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨152, 3⟩, .block (.empty) (wf_170_s14),
  .block (.empty) (wf_170_s17), .local_get 19, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 19, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .local_get 9, .store .i64 .w64 ⟨64, 3⟩, .local_get 5, .local_get 12,
  .store .i64 .w64 ⟨72, 3⟩, .local_get 5, .local_get 0, .store .i32 .w32 ⟨80, 2⟩,
  .block (.empty) (wf_170_s19), .local_get 5, .local_get 11, .store .i64 .w64 ⟨112, 3⟩,
  .local_get 4, .local_get 5]

@[expose] def wf_170_s21 : List WInstr := [.i32_const 64#32, .binop .i32 .add, .call 78,
  .local_get 5, .load .i32 .w32 false ⟨80, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 5, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_170_s22 : List WInstr :=
  wf_170_s20 ++ wf_170_s21

@[expose] def wf_170_s23 : List WInstr := [.block (.empty) (wf_170_s22), .local_get 10,
  .i32_const 1#32, .binop .i32 .add, .local_tee 10, .local_get 16, .relop .i32 .ne, .br_if 0]

@[expose] def wf_170_s24 : List WInstr := [.local_get 15, .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 28, .i32_const 0#32, .local_set 10,
  .loop (.empty) (wf_170_s23), .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_tee 1,
  .local_get 16, .relop .i32 .ne, .br_if 0]

@[expose] def wf_170_s25 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 15, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 6, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 6,
  .i32_const 1#32, .binop .i32 .shr_u, .local_tee 16, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 17, .local_get 15, .local_get 16, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 18, .local_get 5, .i32_const 96#32,
  .binop .i32 .add, .local_set 19, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 20,
  .local_get 5, .i32_const 84#32, .binop .i32 .add, .local_set 21, .local_get 5,
  .i32_const 152#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_set 22,
  .local_get 5, .i32_const 64#32, .binop .i32 .add, .i32_const 4#32, .binop .i32 .add,
  .local_set 23, .local_get 5, .i32_const 152#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .add, .local_set 24, .local_get 2, .i32_const 1#32, .relop .i32 .ne,
  .local_set 25, .local_get 5, .i32_const 176#32, .binop .i32 .add, .local_set 26, .local_get 5,
  .i32_const 152#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .local_set 27,
  .i32_const 0#32, .local_set 1, .loop (.empty) (wf_170_s24)]

@[expose] def wf_170_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 30, .local_get 30, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 192#32, .binop .i32 .sub, .local_tee 5,
  .local_set 30, .i32_const 1020#32, .local_get 30, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 7, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 8,
  .block (.empty) (wf_170_s3), .block (.empty) (wf_170_s25), .local_get 5, .i32_const 192#32,
  .binop .i32 .add, .local_set 30, .i32_const 1020#32, .local_get 30, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_170 : WFunc where
  name := "wasm_fn_169"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i64, .i64, .i64, .i64, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_170_s26

@[expose] def funcsS24 : List WFunc := [wf_164, wf_165, wf_166, wf_167, wf_168, wf_169, wf_170]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS24
