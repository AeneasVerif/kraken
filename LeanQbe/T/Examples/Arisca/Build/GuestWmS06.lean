/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S06 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS06

open LeanQbe.T.Wasm

@[expose] def wf_40_s0 : List WInstr := [.local_get 15, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .shr_u, .local_get 16, .binop .i32 .add,
  .local_set 14, .br 1]

@[expose] def wf_40_s1 : List WInstr := [.local_get 3, .local_get 1, .relop .i32 .eq,
  .local_tee 1, .br_if 0, .block (.empty) (wf_40_s0), .local_get 16, .i32_const 1#32,
  .binop .i32 .shl, .local_set 14]

@[expose] def wf_40_s2 : List WInstr := [.local_get 19, .local_get 17, .binop .i32 .add,
  .local_tee 3, .local_get 14, .local_get 17, .binop .i32 .add, .local_tee 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_tee 20,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 20, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_tee 20, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 20#32, .binop .i32 .add, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .local_tee 21, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 24#32, .binop .i32 .add, .local_get 1,
  .i32_const 24#32, .binop .i32 .add, .local_tee 22, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 20, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 21, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 22, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 28#32, .binop .i32 .add, .local_get 1,
  .i32_const 28#32, .binop .i32 .add, .local_tee 20, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_get 1,
  .i32_const 32#32, .binop .i32 .add, .local_tee 21, .load .i32 .w32 false ⟨0, 2⟩]

@[expose] def wf_40_s3 : List WInstr := [.store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 36#32, .binop .i32 .add, .local_get 1, .i32_const 36#32, .binop .i32 .add,
  .local_tee 22, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 20,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 21, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 22, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 44#32, .binop .i32 .add, .local_get 1, .i32_const 44#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 3,
  .i32_const 40#32, .binop .i32 .add, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 17, .i32_const 48#32,
  .binop .i32 .add, .local_set 17, .local_get 16, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 16, .br_if 0]

@[expose] def wf_40_s4 : List WInstr :=
  wf_40_s2 ++ wf_40_s3

@[expose] def wf_40_s5 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 17,
  .loop (.empty) (wf_40_s4)]

@[expose] def wf_40_s6 : List WInstr := [.local_get 14, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_40_s7 : List WInstr := [.local_get 14, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_40_s8 : List WInstr := [.local_get 14, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_40_s9 : List WInstr := [.block (.empty) (wf_40_s6), .block (.empty) (wf_40_s7),
  .block (.empty) (wf_40_s8), .local_get 14, .i32_const 48#32, .binop .i32 .add, .local_tee 14,
  .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_40_s10 : List WInstr := [.local_get 14, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_40_s9), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 14]

@[expose] def wf_40_s11 : List WInstr := [.local_get 14, .eqz .i32, .br_if 0, .local_get 14,
  .call 292]

@[expose] def wf_40_s12 : List WInstr := [.local_get 15, .i32_const 4294967248#32,
  .relop .i32 .eq, .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .add, .local_set 17,
  .block (.empty) (wf_40_s1), .local_get 14, .local_get 17, .local_get 14, .local_get 17,
  .relop .i32 .gt_u, .select, .local_tee 18, .i32_const 48#32, .binop .i32 .mul, .call 289,
  .local_set 19, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 14,
  .block (.empty) (wf_40_s5), .block (.empty) (wf_40_s10), .block (.empty) (wf_40_s11),
  .local_get 0, .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 19,
  .local_get 15, .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 0,
  .local_get 19, .local_get 18, .i32_const 48#32, .binop .i32 .mul, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_40_s13 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 4, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 5,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 6, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨4, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_set 7,
  .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_set 8, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 2⟩, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_set 9,
  .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_set 10, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_set 11,
  .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .local_set 12, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨32, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 13,
  .i32_const 4#32, .local_set 14, .local_get 2, .i32_const 8#32, .binop .i32 .add,
  .i32_const 4#32, .binop .i32 .add, .local_get 1, .i32_const 44#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .binop .i32 .sub, .local_tee 15, .i32_const 48#32,
  .binop .i32 .div_s, .local_set 16, .block (.empty) (wf_40_s12), .local_get 3, .local_get 2]

@[expose] def wf_40_s14 : List WInstr := [.load .i32 .w32 false ⟨8, 2⟩,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .i32_const 44#32, .binop .i32 .add, .local_get 2,
  .i32_const 12#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 3, .local_get 12, .store .i32 .w32 ⟨36, 2⟩, .local_get 3, .local_get 11,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 9, .store .i32 .w32 ⟨28, 2⟩, .local_get 3,
  .local_get 10, .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 8, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 3, .local_get 7, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 3,
  .local_get 6, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 13, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 48#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_40_s15 : List WInstr :=
  wf_40_s13 ++ wf_40_s14

@[expose] def wf_40_s16 : List WInstr := [.block (.empty) (wf_40_s15), .local_get 3,
  .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .local_get 1, .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨8, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨20, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨36, 2⟩,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 3, .i32_const 44#32, .binop .i32 .add, .local_get 1,
  .i32_const 44#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨40, 2⟩, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 48#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_40_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 23, .i32_const 1020#32,
  .local_get 23, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_40_s16), .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 23, .i32_const 1020#32, .local_get 23,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_40 : WFunc where
  name := "wasm_fn_39"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_40_s17

@[expose] def wf_41_s0 : List WInstr := [.local_get 9, .local_get 6, .local_get 0, .local_get 5,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 3,
  .load .i32 .w8 false ⟨16, 0⟩, .local_tee 10, .relop .i32 .ne, .br_if 0, .i32_const 0#32,
  .local_set 11, .local_get 8, .local_set 10, .local_get 9, .local_set 12, .local_get 9,
  .br_if 1, .br 2]

@[expose] def wf_41_s1 : List WInstr := [.block (.empty) (wf_41_s0), .local_get 9,
  .local_get 10, .relop .i32 .lt_u, .local_set 3, .br 2]

@[expose] def wf_41_s2 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 13, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .relop .i32 .ne,
  .br_if 1, .local_get 10, .i32_const 4#32, .binop .i32 .add, .local_set 10, .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 12, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 12, .br_if 0]

@[expose] def wf_41_s3 : List WInstr := [.loop (.empty) (wf_41_s2), .br 1]

@[expose] def wf_41_s4 : List WInstr := [.block (.empty) (wf_41_s1), .block (.empty) (wf_41_s3),
  .local_get 13, .local_get 14, .relop .i32 .lt_u, .local_set 3, .i32_const 1#32, .local_set 11]

@[expose] def wf_41_s5 : List WInstr := [.block (.empty) (wf_41_s4), .local_get 11,
  .local_get 3, .binop .i32 .and, .local_set 3]

@[expose] def wf_41_s6 : List WInstr := [.local_get 6, .local_get 0, .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 3,
  .load .i32 .w8 false ⟨16, 0⟩, .local_tee 13, .local_get 6, .local_get 0, .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 10,
  .load .i32 .w8 false ⟨16, 0⟩, .local_tee 14, .relop .i32 .ne, .br_if 0, .i32_const 0#32,
  .local_set 11, .local_get 13, .br_if 1, .br 2]

@[expose] def wf_41_s7 : List WInstr := [.block (.empty) (wf_41_s6), .local_get 13,
  .local_get 14, .relop .i32 .lt_u, .local_set 3, .br 2]

@[expose] def wf_41_s8 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 14, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .ne,
  .br_if 1, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 10,
  .i32_const 4#32, .binop .i32 .add, .local_set 10, .local_get 13, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 13, .br_if 0]

@[expose] def wf_41_s9 : List WInstr := [.loop (.empty) (wf_41_s8), .br 1]

@[expose] def wf_41_s10 : List WInstr := [.block (.empty) (wf_41_s7),
  .block (.empty) (wf_41_s9), .local_get 14, .local_get 5, .relop .i32 .lt_u, .local_set 3,
  .i32_const 1#32, .local_set 11]

@[expose] def wf_41_s11 : List WInstr := [.block (.empty) (wf_41_s10), .local_get 11,
  .local_get 3, .binop .i32 .and, .local_set 3]

@[expose] def wf_41_s12 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_41_s11),
  .local_get 4, .local_get 12, .local_get 3, .select, .local_set 12]

@[expose] def wf_41_s13 : List WInstr := [.block (.empty) (wf_41_s5), .local_get 5,
  .local_get 1, .local_get 3, .select, .local_set 12, .block (.empty) (wf_41_s12),
  .local_get 12, .local_get 1, .relop .i32 .eq, .br_if 1, .local_get 0, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 0, .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 3,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_set 1, .local_get 12, .i32_const 1#32,
  .binop .i32 .shl, .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_41_s14 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 6, .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 5#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 8, .load .i32 .w8 false ⟨16, 0⟩, .local_set 9,
  .loop (.empty) (wf_41_s13)]

@[expose] def wf_41_s15 : List WInstr := [.block (.empty) (wf_41_s14)]

@[expose] def wf_41 : WFunc where
  name := "wasm_fn_40"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_41_s15

@[expose] def wf_42_s0 : List WInstr := [.local_get 5, .i32_const 44#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .local_get 0, .load .i32 .w8 false ⟨9, 0⟩, .relop .i32 .ne,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .relop .i32 .eq, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .br_if 0, .local_get 2, .local_get 1, .local_get 5, .call 46, .eqz .i32, .br_if 0,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 1, .local_get 5, .local_get 0,
  .load .i32 .w8 false ⟨10, 0⟩, .local_get 4, .call 47, .return_]

@[expose] def wf_42_s1 : List WInstr := [.block (.empty) (wf_42_s0), .local_get 5,
  .i32_const 48#32, .binop .i32 .add, .local_set 5, .local_get 6, .i32_const 4294967248#32,
  .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_42_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .i32_const 48#32, .binop .i32 .mul,
  .local_set 6, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .loop (.empty) (wf_42_s1)]

@[expose] def wf_42_s3 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 8, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4,
  .block (.empty) (wf_42_s2)]

@[expose] def wf_42 : WFunc where
  name := "wasm_fn_41"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_42_s3

@[expose] def wf_43_s0 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 4, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 5, .store .i64 .w64 ⟨24, 3⟩, .local_get 4,
  .local_get 2, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 6, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .local_get 5, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 6,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 0, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .local_get 4, .local_get 3, .call 45, .local_set 1, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .local_set 7, .i32_const 1020#32, .local_get 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 1, .i32_const 255#32, .binop .i32 .and]

@[expose] def wf_43 : WFunc where
  name := "wasm_fn_42"
  typeIdx := 3
  locals := [.i32, .i64, .i64, .i32]
  body := wf_43_s0

@[expose] def wf_44_s0 : List WInstr := [.local_get 2, .i32_const 4294967290#32,
  .binop .i32 .add, .br_table [0, 2, 2, 1] 2]

@[expose] def wf_44_s1 : List WInstr := [.block (.empty) (wf_44_s0), .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s2 : List WInstr := [.block (.empty) (wf_44_s1), .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w32 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s3 : List WInstr := [
  .block (.empty) [.local_get 1, .br_table [0, 1, 2, 3] 4], .block (.empty) (wf_44_s2),
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s4 : List WInstr := [.local_get 2, .i32_const 15#32, .binop .i32 .and,
  .i32_const 1#32, .binop .i32 .shl, .load .i32 .w16 false ⟨1032, 1⟩, .local_tee 1,
  .i32_const 65535#32, .relop .i32 .ne, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s5 : List WInstr := [.block (.empty) (wf_44_s3), .block (.empty) (wf_44_s4),
  .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 1,
  .i32_const 15#32, .binop .i32 .shl, .i32_const 65536#32, .binop .i32 .and, .local_get 1,
  .i32_const 1#32, .binop .i32 .and, .i32_const 8#32, .binop .i32 .shl, .binop .i32 .or,
  .local_get 1, .i32_const 3#32, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and,
  .binop .i32 .or, .store .i32 .w32 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s6 : List WInstr := [.local_get 2, .i32_const 105#32, .relop .i32 .eq,
  .br_if 0, .local_get 2, .i32_const 150#32, .relop .i32 .ne, .br_if 1, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s7 : List WInstr := [.block (.empty) (wf_44_s6), .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w32 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s8 : List WInstr := [.block (.empty) (wf_44_s5), .block (.empty) (wf_44_s7),
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s9 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .shl,
  .load .i32 .w16 false ⟨1064, 1⟩, .local_tee 1, .i32_const 65535#32, .relop .i32 .ne, .br_if 0,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s10 : List WInstr := [.block (.empty) (wf_44_s8),
  .block (.empty) (wf_44_s9), .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 0, .local_get 1, .i32_const 22#32, .binop .i32 .shl, .i32_const 16777216#32,
  .binop .i32 .and, .local_get 1, .i32_const 15#32, .binop .i32 .shl, .i32_const 65536#32,
  .binop .i32 .and, .binop .i32 .or, .local_get 1, .i32_const 1#32, .binop .i32 .and,
  .i32_const 8#32, .binop .i32 .shl, .binop .i32 .or, .local_get 1, .i32_const 3#32,
  .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and, .binop .i32 .or,
  .store .i32 .w32 ⟨0, 0⟩, .return_]

@[expose] def wf_44_s11 : List WInstr := [.block (.empty) (wf_44_s10), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_44 : WFunc where
  name := "wasm_fn_43"
  typeIdx := 5
  locals := []
  body := wf_44_s11

@[expose] def wf_45_s0 : List WInstr := [.local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 8, .load .i32 .w16 false ⟨0, 1⟩, .local_get 7, .binop .i32 .and,
  .store .i32 .w16 ⟨0, 1⟩, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 1,
  .local_get 8, .i32_const 2#32, .binop .i32 .add, .local_set 8, .local_get 6,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_45_s1 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .i32_const 1024#32, .local_set 8,
  .loop (.empty) (wf_45_s0)]

@[expose] def wf_45_s2 : List WInstr := [.local_get 4, .i32_const 8#32, .binop .i32 .add,
  .local_get 8, .binop .i32 .add, .local_get 7, .local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967294#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w16 false ⟨0, 1⟩, .local_tee 0, .i32_const 4294967295#32,
  .binop .i32 .xor, .binop .i32 .and, .local_get 0, .local_get 6, .i32_const 1#32,
  .binop .i32 .and, .select, .store .i32 .w16 ⟨0, 1⟩, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .local_set 1, .local_get 2, .local_get 8, .i32_const 2#32, .binop .i32 .add,
  .local_tee 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_45_s3 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 13,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 8, .i32_const 1#32,
  .binop .i32 .shl, .local_set 2, .i32_const 0#32, .local_set 8, .loop (.empty) (wf_45_s2),
  .local_get 4, .load .i32 .w16 false ⟨12, 1⟩, .local_set 0, .local_get 4,
  .load .i32 .w16 false ⟨10, 1⟩, .local_set 6, .local_get 4, .load .i32 .w16 false ⟨8, 1⟩,
  .local_set 1]

@[expose] def wf_45_s4 : List Nat := [0, 1, 2, 3, 4, 5, 6]

@[expose] def wf_45_s5 : List WInstr := [.local_get 13, .load .i32 .w8 false ⟨0, 0⟩,
  .br_table wf_45_s4 7]

@[expose] def wf_45_s6 : List WInstr := [.block (.empty) (wf_45_s5), .local_get 6, .local_get 1,
  .binop .i32 .and, .local_set 8, .br 6]

@[expose] def wf_45_s7 : List WInstr := [.block (.empty) (wf_45_s6), .local_get 6, .local_get 1,
  .binop .i32 .or, .local_set 8, .br 5]

@[expose] def wf_45_s8 : List WInstr := [.block (.empty) (wf_45_s7), .local_get 6, .local_get 1,
  .binop .i32 .xor, .local_set 8, .br 4]

@[expose] def wf_45_s9 : List WInstr := [.block (.empty) (wf_45_s8), .local_get 6, .local_get 1,
  .binop .i32 .xor, .local_get 0, .binop .i32 .xor, .local_set 8, .br 3]

@[expose] def wf_45_s10 : List WInstr := [.block (.empty) (wf_45_s9), .local_get 0,
  .local_get 1, .binop .i32 .or, .local_get 6, .binop .i32 .and, .local_get 0, .local_get 1,
  .binop .i32 .and, .binop .i32 .or, .local_set 8, .br 2]

@[expose] def wf_45_s11 : List WInstr := [.block (.empty) (wf_45_s10), .local_get 6,
  .local_get 1, .binop .i32 .xor, .local_set 14, .local_get 6, .local_get 1, .binop .i32 .and,
  .local_set 8, .br 1]

@[expose] def wf_45_s12 : List WInstr := [.block (.empty) (wf_45_s11), .local_get 0,
  .local_get 1, .binop .i32 .or, .local_get 6, .binop .i32 .and, .local_get 0, .local_get 1,
  .binop .i32 .and, .binop .i32 .or, .local_set 8, .local_get 6, .local_get 1, .binop .i32 .xor,
  .local_get 0, .binop .i32 .xor, .local_set 14]

@[expose] def wf_45_s13 : List WInstr := [.local_get 12, .local_get 9,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 13, .load .i32 .w8 false ⟨1, 0⟩, .local_set 8,
  .i32_const 0#32, .local_set 14, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .i32_const 4#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w16 ⟨0, 1⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .i32_const 0#32, .local_set 0, .i32_const 0#32,
  .local_set 6, .i32_const 0#32, .local_set 1, .block (.empty) (wf_45_s3), .i32_const 0#32,
  .local_set 8, .block (.empty) (wf_45_s12), .local_get 5, .local_get 13,
  .load .i32 .w32 false ⟨16, 2⟩, .i32_const 1#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 8, .store .i32 .w16 ⟨0, 1⟩, .local_get 13, .load .i32 .w8 false ⟨2, 0⟩,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .local_get 13,
  .load .i32 .w32 false ⟨20, 2⟩, .i32_const 1#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 14, .store .i32 .w16 ⟨0, 1⟩]

@[expose] def wf_45_s14 : List WInstr := [.block (.empty) (wf_45_s13), .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_45_s15 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 10,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 12, .loop (.empty) (wf_45_s14)]

@[expose] def wf_45_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_set 4, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .i32_const 0#32, .store .i32 .w16 ⟨0, 1⟩, .i32_const 15#32, .i32_const 255#32,
  .i32_const 65535#32, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6,
  .i32_const 3#32, .relop .i32 .eq, .select, .local_get 6, .i32_const 2#32, .relop .i32 .eq,
  .select, .local_set 7, .block (.empty) (wf_45_s1), .block (.empty) (wf_45_s15), .local_get 5,
  .local_get 3, .i32_const 1#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w16 false ⟨0, 1⟩, .local_get 7, .binop .i32 .and]

@[expose] def wf_45 : WFunc where
  name := "wasm_fn_44"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_45_s16

@[expose] def wf_46_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq, .br_if 0, .local_get 4,
  .local_get 5, .binop .i32 .sub, .i32_const 4294967292#32, .binop .i32 .add,
  .i32_const 4294967292#32, .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 4,
  .eqz .i32, .br_if 0, .local_get 5, .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_46_s1 : List WInstr := [.local_get 4, .br_if 0, .block (.empty) (wf_46_s0),
  .i32_const 1#32, .local_set 4, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_46_s2 : List WInstr := [.local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .local_tee 3, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_46_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .loop (.empty) (wf_46_s2)]

@[expose] def wf_46_s4 : List WInstr := [.local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .local_tee 3, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_46_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 3, .local_get 2, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .loop (.empty) (wf_46_s4)]

@[expose] def wf_46_s6 : List WInstr := [.local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 4, .relop .i32 .ne, .br_if 1, .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 5, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 5, .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_46_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .i32_const 0#32, .local_set 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .load .i32 .w32 false ⟨28, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .binop .i32 .sub, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_get 5, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .local_get 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .select, .local_tee 3, .eqz .i32, .br_if 1, .local_get 3, .i32_const 2#32,
  .binop .i32 .shl, .local_set 5, .local_get 6, .local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 3, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .loop (.empty) (wf_46_s6)]

@[expose] def wf_46_s8 : List WInstr := [.local_get 7, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .eqz .i32, .br_if 0, .i32_const 1#32, .return_]

@[expose] def wf_46_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨28, 2⟩, .local_get 3, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 6, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_tee 5,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .binop .i32 .sub, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 3, .i32_const 4294967295#32, .relop .i32 .eq, .select, .local_tee 5,
  .br_if 0, .i32_const 0#32, .return_]

@[expose] def wf_46_s10 : List WInstr := [.local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 4, .relop .i32 .ne, .local_tee 1, .br_if 1,
  .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 5, .local_set 6,
  .local_get 5, .i32_const 4294967292#32, .binop .i32 .add, .local_set 5, .local_get 6,
  .br_if 0]

@[expose] def wf_46_s11 : List WInstr := [.block (.empty) (wf_46_s7),
  .block (.empty) (wf_46_s8), .block (.empty) (wf_46_s9), .local_get 6, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 3, .local_get 5,
  .i32_const 2#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .add, .local_set 5,
  .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_set 0,
  .loop (.empty) (wf_46_s10)]

@[expose] def wf_46_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_46_s1), .block (.empty) (wf_46_s3),
  .block (.empty) (wf_46_s5), .block (.empty) (wf_46_s11), .local_get 1]

@[expose] def wf_46 : WFunc where
  name := "wasm_fn_45"
  typeIdx := 7
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_46_s12

@[expose] def wf_47_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 7, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_u, .local_tee 8, .i32_const 255#32, .binop .i32 .and, .local_tee 9,
  .eqz .i32, .br_if 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .local_tee 9, .eqz .i32,
  .br_if 0, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_get 7, .local_get 9,
  .memory_copy]

@[expose] def wf_47_s1 : List WInstr := [.local_get 1, .local_get 2, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_47_s2 : List WInstr := [.local_get 0, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_47_s3 : List WInstr := [.block (.empty) (wf_47_s1), .block (.empty) (wf_47_s2),
  .local_get 10, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_47_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 1, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .binop .i32 .sub,
  .local_tee 0, .i32_const 52#32, .binop .i32 .div_s, .local_set 10, .local_get 0,
  .i32_const 4294967244#32, .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 1#32,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_47_s3), .local_get 3, .local_get 2,
  .local_get 1, .local_get 11, .local_get 1, .local_get 11, .relop .i32 .gt_u, .select,
  .i32_const 52#32, .binop .i32 .mul, .local_tee 10, .call 303, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 1, .local_get 10, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 1, .local_get 0, .binop .i32 .add,
  .local_tee 1, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_47_s5 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 4, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .block (.empty) (wf_47_s0),
  .local_get 4, .i32_const 40#32, .binop .i32 .add, .local_tee 9, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 24#32, .binop .i32 .add, .local_tee 7,
  .local_get 0, .i32_const 43#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 4, .i32_const 27#32, .binop .i32 .add, .local_get 1,
  .i32_const 43#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w8 ⟨29, 0⟩, .local_get 4, .local_get 2, .store .i32 .w8 ⟨28, 0⟩, .local_get 4,
  .local_get 0, .load .i32 .w8 false ⟨40, 0⟩, .store .i32 .w8 ⟨20, 0⟩, .local_get 4,
  .local_get 1, .load .i32 .w8 false ⟨40, 0⟩, .store .i32 .w8 ⟨21, 0⟩, .local_get 4,
  .local_get 0, .load .i32 .w16 false ⟨41, 0⟩, .store .i32 .w16 ⟨22, 1⟩, .local_get 4,
  .local_get 1, .load .i32 .w16 false ⟨41, 0⟩, .store .i32 .w16 ⟨25, 0⟩,
  .block (.empty) (wf_47_s4), .local_get 1, .local_get 8, .store .i32 .w8 ⟨8, 0⟩, .local_get 1,
  .local_get 4, .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨12, 2⟩]

@[expose] def wf_47_s6 : List WInstr := [.local_get 1, .i32_const 20#32, .binop .i32 .add,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 28#32, .binop .i32 .add, .local_get 7,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 36#32,
  .binop .i32 .add, .local_get 4, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 44#32,
  .binop .i32 .add, .local_get 9, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 1, .local_get 5, .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 52#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .i32_const 48#32,
  .binop .i32 .add, .local_set 12, .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_47_s7 : List WInstr :=
  wf_47_s5 ++ wf_47_s6

@[expose] def wf_47 : WFunc where
  name := "wasm_fn_46"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_47_s7

@[expose] def funcsS06 : List WFunc := [wf_40, wf_41, wf_42, wf_43, wf_44, wf_45, wf_46, wf_47]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS06
