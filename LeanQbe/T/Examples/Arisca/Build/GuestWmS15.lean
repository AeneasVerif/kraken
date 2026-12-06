/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S15 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS15

open LeanQbe.T.Wasm

@[expose] def wf_107_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 8, .i32_const 6#32, .relop .i32 .gt_u, .br_if 0, .local_get 4, .local_get 1,
  .i32_const 48#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 1, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 3, .local_set 1, .br 1]

@[expose] def wf_107_s1 : List WInstr := [.block (.empty) (wf_107_s0), .local_get 1,
  .i32_const 24#32, .binop .i32 .add, .local_tee 1, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 1, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 1, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 1, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_set 3, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 1]

@[expose] def wf_107_s2 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_107_s3 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_107_s4 : List WInstr := [.block (.empty) (wf_107_s2),
  .block (.empty) (wf_107_s3), .local_get 10, .i32_const 5#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_107_s5 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .i32_const 1#32, .binop .i32 .add, .local_tee 9, .local_get 3,
  .local_get 4, .binop .i32 .sub, .local_tee 10, .i32_const 6#32, .binop .i32 .shr_s,
  .local_tee 11, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_107_s4), .local_get 0,
  .local_get 1, .local_get 9, .local_get 1, .local_get 9, .relop .i32 .gt_u, .select, .call 108,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 1]

@[expose] def wf_107_s6 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 1, .local_get 2, .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨40, 2⟩,
  .local_get 3, .local_get 2, .i32_const 8#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_107_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .local_tee 4, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 32#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨32, 3⟩, .local_get 2, .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨40, 3⟩,
  .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .local_set 5, .local_get 1,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 6, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_set 7, .block (.empty) (wf_107_s1), .block (.empty) (wf_107_s5), .local_get 1,
  .local_get 2, .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1,
  .i64_const 0#64, .store .i64 .w64 ⟨40, 2⟩, .local_get 1, .local_get 8,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_get 2,
  .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i32_const 48#32,
  .binop .i32 .add, .local_tee 3, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_get 2, .i32_const 32#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩]

@[expose] def wf_107_s8 : List WInstr := [.store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_107_s6),
  .local_get 1, .local_get 5, .store .i32 .w32 ⟨36, 2⟩, .local_get 1, .local_get 6,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 7, .store .i32 .w32 ⟨28, 2⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 64#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_107_s9 : List WInstr :=
  wf_107_s7 ++ wf_107_s8

@[expose] def wf_107_s10 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 28#32, .binop .i32 .add, .local_tee 3, .local_get 1,
  .i32_const 28#32, .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 1, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_107_s11 : List WInstr := [.block (.empty) (wf_107_s10), .local_get 3,
  .local_get 1, .load .i64 .w64 false ⟨28, 2⟩, .store .i64 .w64 ⟨28, 2⟩, .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .store .i32 .w32 ⟨36, 2⟩, .local_get 1,
  .i32_const 24#32, .binop .i32 .add, .local_tee 1, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_107_s12 : List WInstr := [.block (.empty) (wf_107_s9), .local_get 3,
  .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 8, .local_get 3, .i32_const 44#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 36#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨28, 2⟩, .local_get 3, .local_get 8, .store .i32 .w32 ⟨24, 2⟩,
  .block (.empty) (wf_107_s11), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_107_s13 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 2, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_107_s12), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_set 12, .i32_const 1020#32, .local_get 12,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_107 : WFunc where
  name := "wasm_fn_106"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_107_s13

@[expose] def wf_108_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 4,
  .br 1]

@[expose] def wf_108_s1 : List WInstr := [.block (.empty) (wf_108_s0), .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .call 289, .local_set 4]

@[expose] def wf_108_s2 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 10, .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_108_s3 : List WInstr := [.block (.empty) (wf_108_s2), .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_108_s4 : List WInstr := [.local_get 4, .local_get 7, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add,
  .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 24#32,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 2,
  .i32_const 40#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 2,
  .i32_const 48#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .local_set 10, .local_get 3, .i32_const 28#32,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_108_s3), .local_get 7, .i32_const 64#32,
  .binop .i32 .add, .local_set 7, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_108_s5 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .eq, .br_if 0,
  .local_get 5, .i32_const 6#32, .binop .i32 .shr_s, .local_set 6, .i32_const 0#32,
  .local_set 7, .loop (.empty) (wf_108_s4)]

@[expose] def wf_108_s6 : List WInstr := [.local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_108_s7 : List WInstr := [.block (.empty) (wf_108_s6), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_108_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_108_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_108_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_108_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3,
  .block (.empty) (wf_108_s1), .local_get 3, .local_get 2, .binop .i32 .sub, .local_set 5,
  .block (.empty) (wf_108_s5), .block (.empty) (wf_108_s8), .block (.empty) (wf_108_s9),
  .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 5,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_108 : WFunc where
  name := "wasm_fn_107"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_108_s10

@[expose] def wf_109_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 0, .i32_const 4#32,
  .binop .i32 .add, .local_set 0, .local_get 2, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 2, .br_if 0]

@[expose] def wf_109_s1 : List WInstr := [.local_get 22, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 2, .local_get 1, .select, .local_set 0,
  .local_get 24, .local_set 2, .local_get 23, .local_set 1, .loop (.empty) (wf_109_s0)]

@[expose] def wf_109_s2 : List WInstr := [.local_get 20, .local_get 18, .binop .i64 .xor,
  .i64_const 4294967295#64, .relop .i64 .gt_u, .br_if 0, .local_get 9, .local_get 21,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 2, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 1, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 1, .select,
  .local_get 22, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_109_s1), .local_get 8,
  .local_get 21, .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 0,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 20, .local_get 15, .eqz .i32, .br_if 3, .local_get 7,
  .local_get 20, .local_get 16, .binop .i64 .add, .binop .i64 .and, .local_set 20,
  .i64_const 0#64, .local_set 18, .br 4]

@[expose] def wf_109_s3 : List WInstr := [.block (.empty) (wf_109_s2), .local_get 13,
  .local_get 19, .i32_const 1#32, .binop .i32 .add, .local_get 10, .binop .i32 .and,
  .local_tee 19, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 20, .wrap_i64, .local_tee 21,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_109_s4 : List WInstr := [.local_get 14, .br_if 0, .local_get 13, .local_get 10,
  .local_get 0, .load .i64 .w64 false ⟨16, 3⟩, .local_tee 18, .wrap_i64, .binop .i32 .and,
  .local_tee 19, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 20, .wrap_i64, .local_tee 21,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0, .i32_const 28#32,
  .binop .i32 .add, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 1, .local_get 0,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 2, .i32_const 7#32, .relop .i32 .lt_u,
  .local_tee 22, .select, .local_set 23, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 1, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 22, .select, .local_tee 22, .i32_const 2#32, .binop .i32 .shl,
  .local_set 24, .loop (.empty) (wf_109_s3)]

@[expose] def wf_109_s5 : List WInstr := [.block (.empty) (wf_109_s4), .local_get 4,
  .i32_const 1#32, .binop .i32 .add, .local_set 4, .br 2]

@[expose] def wf_109_s6 : List WInstr := [.block (.empty) (wf_109_s5), .local_get 5,
  .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .local_get 17, .binop .i64 .add, .local_get 20,
  .local_get 16, .binop .i64 .add, .local_tee 16, .local_get 20, .relop .i64 .lt_u,
  .extend_i32_u, .binop .i64 .add, .binop .i64 .and, .local_set 18, .local_get 6, .local_get 16,
  .binop .i64 .and, .local_set 20]

@[expose] def wf_109_s7 : List WInstr := [.local_get 11, .local_get 12, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 0, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 16,
  .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 17, .binop .i64 .or, .eqz .i64,
  .br_if 0, .block (.empty) (wf_109_s6), .local_get 4, .local_get 20, .local_get 18,
  .binop .i64 .or, .eqz .i64, .binop .i32 .sub, .local_set 4]

@[expose] def wf_109_s8 : List WInstr := [.block (.empty) (wf_109_s7), .local_get 12,
  .i32_const 1#32, .binop .i32 .add, .local_tee 12, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_109_s9 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 0,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 5, .local_get 0, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 6, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩, .local_set 7, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_set 8, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 9, .local_get 0, .load .i32 .w32 false ⟨92, 2⟩, .local_set 10, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 11, .i32_const 0#32, .local_set 12, .local_get 0,
  .load .i32 .w32 false ⟨80, 2⟩, .local_tee 13, .local_get 0, .load .i32 .w32 false ⟨84, 2⟩,
  .relop .i32 .eq, .local_set 14, .local_get 0, .load .i32 .w8 false ⟨24, 0⟩, .i32_const 1#32,
  .binop .i32 .and, .local_set 15, .loop (.empty) (wf_109_s8)]

@[expose] def wf_109_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨76, 2⟩,
  .local_get 1, .binop .i32 .sub, .local_set 4, .block (.empty) (wf_109_s9), .local_get 4]

@[expose] def wf_109 : WFunc where
  name := "wasm_fn_108"
  typeIdx := 3
  locals := [.i32, .i64, .i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64,
    .i64, .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_109_s10

@[expose] def wf_110_s0 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 6, .relop .i32 .eq, .br_if 2, .local_get 9, .i32_const 28#32, .binop .i32 .add,
  .local_set 9, .local_get 7, .local_get 2, .i32_const 1#32, .binop .i32 .add, .local_tee 2,
  .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_110_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 2, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 8, .relop .i32 .eq, .br_if 2, .local_get 2,
  .local_get 8, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 7,
  .i32_const 0#32, .local_set 2, .local_get 8, .local_set 9, .loop (.empty) (wf_110_s0)]

@[expose] def wf_110_s2 : List WInstr := [.local_get 8, .local_get 2, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6,
  .relop .i32 .eq, .br_if 1, .local_get 7, .local_get 9, .i32_const 1#32, .binop .i32 .add,
  .local_get 10, .binop .i32 .and, .local_tee 9, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_110_s3 : List WInstr := [.block (.empty) (wf_110_s1), .local_get 7,
  .local_get 1, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 10, .local_get 6, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 6, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 2, .i32_const 13#32, .binop .i32 .shr_u, .local_get 2,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 2, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 2, .binop .i32 .xor, .binop .i32 .and, .local_tee 9,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 8, .loop (.empty) (wf_110_s2)]

@[expose] def wf_110_s4 : List WInstr := [.local_get 8, .local_get 2, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 9, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8,
  .br_if 0, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .br 2]

@[expose] def wf_110_s5 : List WInstr := [.local_get 4, .i32_const 536870911#32,
  .relop .i32 .gt_u, .br_if 0, .local_get 4, .i32_const 3#32, .binop .i32 .shl, .local_tee 7,
  .i32_const 65536#32, .local_get 7, .i32_const 65536#32, .relop .i32 .gt_u, .select,
  .local_get 2, .relop .i32 .ge_u, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 4, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl, .local_get 2, .extend_i32_u,
  .binop .i64 .or, .store .i64 .w64 ⟨8, 2⟩, .br 2]

@[expose] def wf_110_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_get 2, .i32_const 8192#32, .local_get 2,
  .i32_const 8192#32, .relop .i32 .lt_u, .select, .call 108]

@[expose] def wf_110_s7 : List WInstr := [.local_get 1, .local_get 8, .local_get 3,
  .local_get 6, .call 109, .local_tee 6, .local_get 4, .relop .i32 .le_u, .br_if 0,
  .i32_const 0#32, .local_set 8, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .local_get 4, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl, .local_get 6,
  .extend_i32_u, .binop .i64 .or, .store .i64 .w64 ⟨8, 2⟩, .br 1]

@[expose] def wf_110_s8 : List WInstr := [.block (.empty) (wf_110_s7), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .local_get 6, .store .i32 .w32 ⟨0, 2⟩,
  .i32_const 1#32, .local_set 8]

@[expose] def wf_110_s9 : List WInstr := [.local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .eqz .i32,
  .br_if 0, .local_get 6, .call 292]

@[expose] def wf_110_s10 : List WInstr := [.block (.empty) (wf_110_s9), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_110_s11 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_110_s10), .local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 2]

@[expose] def wf_110_s12 : List WInstr := [.block (.empty) (wf_110_s3),
  .block (.empty) (wf_110_s4), .i32_const 0#32, .i32_const 4294967295#32, .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s, .local_tee 10,
  .local_get 8, .binop .i32 .mul, .local_get 10, .extend_i32_u, .local_get 8, .extend_i32_u,
  .binop .i64 .mul, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .select, .local_get 2,
  .local_get 7, .relop .i32 .eq, .select, .local_set 2, .block (.empty) (wf_110_s5),
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .block (.empty) (wf_110_s6), .local_get 1, .local_get 9,
  .local_get 6, .local_get 5, .local_get 3, .i32_const 20#32, .binop .i32 .add, .local_set 12,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .local_get 12,
  .store .i32 .w32 ⟨0, 2⟩, .call 106, .i32_const 1020#32, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 3, .i32_const 20#32,
  .binop .i32 .add, .local_get 1, .i32_const 124#32, .binop .i32 .add, .call 105, .local_set 6,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 9]

@[expose] def wf_110_s13 : List WInstr := [.local_get 2, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_110_s8),
  .local_get 0, .local_get 8, .store .i32 .w8 ⟨4, 0⟩, .block (.empty) (wf_110_s11),
  .local_get 2, .eqz .i32, .br_if 1, .local_get 2, .call 292, .br 1]

@[expose] def wf_110_s14 : List WInstr :=
  wf_110_s12 ++ wf_110_s13

@[expose] def wf_110_s15 : List WInstr := [.block (.empty) (wf_110_s14), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_110_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 4, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_set 5, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .block (.empty) (wf_110_s15), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_110 : WFunc where
  name := "wasm_fn_109"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_110_s16

@[expose] def wf_111_s0 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 2, .local_get 6, .i32_const 28#32, .binop .i32 .add,
  .local_set 6, .local_get 3, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_tee 4,
  .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_111_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 4, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 2, .local_get 4,
  .local_get 5, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 3,
  .i32_const 0#32, .local_set 4, .local_get 5, .local_set 6, .loop (.empty) (wf_111_s0)]

@[expose] def wf_111_s2 : List WInstr := [.local_get 5, .local_get 4, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 3, .local_get 6, .i32_const 1#32, .binop .i32 .add,
  .local_get 7, .binop .i32 .and, .local_tee 6, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_111_s3 : List WInstr := [.block (.empty) (wf_111_s1), .local_get 3,
  .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 7, .local_get 1, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 4, .i32_const 13#32, .binop .i32 .shr_u, .local_get 4,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 4, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 4, .binop .i32 .xor, .binop .i32 .and, .local_tee 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 5, .loop (.empty) (wf_111_s2)]

@[expose] def wf_111_s4 : List WInstr := [.local_get 14, .i64_const 6#64, .binop .i64 .shl,
  .local_get 14, .i64_const 2#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 4,
  .load .i64 .w32 false ⟨0, 2⟩, .local_tee 16, .i64_const 16#64, .binop .i64 .shr_u,
  .local_get 16, .binop .i64 .xor, .i64_const 9650029189728553579#64, .binop .i64 .mul,
  .binop .i64 .add, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_get 14,
  .binop .i64 .xor, .local_set 14, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_set 4, .local_get 6, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 6,
  .br_if 0]

@[expose] def wf_111_s5 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 13,
  .local_set 6, .local_get 15, .local_set 4, .loop (.empty) (wf_111_s4)]

@[expose] def wf_111_s6 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 6,
  .i32_const 4#32, .binop .i32 .add, .local_set 6, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .local_set 4, .local_get 3, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 3, .br_if 0]

@[expose] def wf_111_s7 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_get 3, .local_get 6, .select, .local_set 4,
  .local_get 13, .local_set 3, .local_get 15, .local_set 6, .loop (.empty) (wf_111_s6)]

@[expose] def wf_111_s8 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 14, .binop .i64 .add, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩,
  .binop .i64 .and, .local_set 14, .i64_const 0#64, .local_set 16, .br 1]

@[expose] def wf_111_s9 : List WInstr := [.block (.empty) (wf_111_s8), .local_get 4,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 6, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add,
  .local_get 4, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 16, .local_get 14, .binop .i64 .add,
  .local_tee 14, .local_get 16, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add,
  .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and, .local_set 16, .local_get 14,
  .local_get 0, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .and, .local_set 14]

@[expose] def wf_111_s10 : List WInstr := [.local_get 14, .local_get 16, .binop .i64 .xor,
  .i64_const 4294967295#64, .relop .i64 .gt_u, .br_if 0, .local_get 21, .local_get 20,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 4,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 6, .local_get 4, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 3, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 6, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 6, .select,
  .local_get 12, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_111_s7), .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_tee 6, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_set 4, .local_get 6,
  .local_get 20, .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 6,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 14, .block (.empty) (wf_111_s9),
  .i32_const 4294967295#32, .i32_const 0#32, .local_get 14, .local_get 16, .binop .i64 .or,
  .eqz .i64, .select, .local_set 4, .br 2]

@[expose] def wf_111_s11 : List WInstr := [.block (.empty) (wf_111_s10), .i32_const 1#32,
  .local_set 4, .local_get 17, .local_get 19, .i32_const 1#32, .binop .i32 .add, .local_get 18,
  .binop .i32 .and, .local_tee 19, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 14, .wrap_i64, .local_tee 20,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_111_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 17, .local_get 0, .load .i32 .w32 false ⟨84, 2⟩, .relop .i32 .eq, .br_if 0,
  .local_get 17, .local_get 0, .load .i32 .w32 false ⟨92, 2⟩, .local_tee 18, .local_get 14,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 14, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 14, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 14, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 14, .i64_const 31#64, .binop .i64 .shr_u, .local_get 14,
  .binop .i64 .xor, .local_tee 16, .wrap_i64, .binop .i32 .and, .local_tee 19, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 14, .wrap_i64,
  .local_tee 20, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 21, .loop (.empty) (wf_111_s11)]

@[expose] def wf_111_s13 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 6, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 4, .i32_const 2147483647#32,
  .binop .i32 .and, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 6, .i32_const 12#32, .binop .i32 .add, .local_get 1, .call 69,
  .local_get 2, .load .i32 .w8 false ⟨28, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 10,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 4, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 11, .select, .local_tee 12, .i32_const 2#32, .binop .i32 .shl,
  .local_set 13, .local_get 12, .extend_i32_u, .i64_const 13787848793156543929#64,
  .binop .i64 .mul, .i64_const 11400714819323198485#64, .binop .i64 .xor, .local_set 14,
  .local_get 9, .local_get 10, .local_get 11, .select, .local_set 15,
  .block (.empty) (wf_111_s5), .i32_const 1#32, .local_set 4, .block (.empty) (wf_111_s12),
  .local_get 8, .local_get 4, .binop .i32 .add, .local_set 8, .local_get 11, .br_if 0,
  .local_get 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_111_s14 : List WInstr := [.block (.empty) (wf_111_s13), .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_tee 5, .local_get 7, .relop .i32 .ne, .br_if 0,
  .br 2]

@[expose] def wf_111_s15 : List WInstr := [.block (.empty) (wf_111_s3), .local_get 0,
  .load .i32 .w32 false ⟨76, 2⟩, .local_set 8, .local_get 5, .local_get 4, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨4, 2⟩, .eqz .i32,
  .br_if 1, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 6, .i32_const 3#32,
  .binop .i32 .shl, .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .binop .i32 .sub, .local_get 6, .i32_const 3#32,
  .relop .i32 .lt_u, .local_tee 6, .select, .local_tee 3, .eqz .i32, .br_if 1, .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .local_get 5, .local_get 6, .select, .local_tee 5,
  .local_get 3, .binop .i32 .add, .local_set 7, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .local_set 9, .loop (.empty) (wf_111_s14)]

@[expose] def wf_111_s16 : List WInstr := [.block (.empty) (wf_111_s15), .local_get 0,
  .load .i32 .w32 false ⟨76, 2⟩, .local_set 8]

@[expose] def wf_111_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 22, .i32_const 1020#32,
  .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_111_s16), .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_set 22, .i32_const 1020#32, .local_get 22,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8]

@[expose] def wf_111 : WFunc where
  name := "wasm_fn_110"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32,
    .i64, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_111_s17

@[expose] def wf_112_s0 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 2, .local_get 6, .i32_const 28#32, .binop .i32 .add,
  .local_set 6, .local_get 3, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_tee 4,
  .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_112_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 4, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 2, .local_get 4,
  .local_get 5, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 3,
  .i32_const 0#32, .local_set 4, .local_get 5, .local_set 6, .loop (.empty) (wf_112_s0)]

@[expose] def wf_112_s2 : List WInstr := [.local_get 5, .local_get 4, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 3, .local_get 6, .i32_const 1#32, .binop .i32 .add,
  .local_get 7, .binop .i32 .and, .local_tee 6, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_112_s3 : List WInstr := [.block (.empty) (wf_112_s1), .local_get 3,
  .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 7, .local_get 1, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 4, .i32_const 13#32, .binop .i32 .shr_u, .local_get 4,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 4, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 4, .binop .i32 .xor, .binop .i32 .and, .local_tee 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 5, .loop (.empty) (wf_112_s2)]

@[expose] def wf_112_s4 : List WInstr := [.local_get 5, .local_get 4, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 6, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4,
  .i32_const 3#32, .binop .i32 .shl, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .local_get 6,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .binop .i32 .sub, .local_get 4, .i32_const 3#32,
  .relop .i32 .lt_u, .local_tee 3, .select, .local_tee 4, .br_if 0, .i32_const 0#32,
  .local_set 1, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .i32_const 0#32, .local_set 8, .br 1]

@[expose] def wf_112_s5 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 6, .i32_const 12#32, .binop .i32 .add, .local_get 5, .local_get 3, .select,
  .local_get 4, .memory_copy]

@[expose] def wf_112_s6 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .i64_const 0#64, .local_set 14, .local_get 0,
  .load .i64 .w64 false ⟨16, 3⟩, .i64_const 0#64, .local_get 13, .binop .i64 .sub,
  .binop .i64 .and, .local_set 15, .br 1]

@[expose] def wf_112_s7 : List WInstr := [.block (.empty) (wf_112_s6), .local_get 0,
  .load .i64 .w64 false ⟨0, 3⟩, .i64_const 0#64, .local_get 13, .binop .i64 .sub,
  .binop .i64 .and, .local_set 15, .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .i64_const 0#64,
  .local_get 12, .local_get 13, .i64_const 0#64, .relop .i64 .ne, .extend_i32_u,
  .binop .i64 .add, .binop .i64 .sub, .binop .i64 .and, .local_set 14]

@[expose] def wf_112_s8 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 3, .i32_const 2#32, .binop .i32 .shl, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 16, .local_get 2, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 17, .binop .i32 .sub,
  .local_get 3, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 4, .select, .local_tee 6,
  .br_if 0, .i64_const 0#64, .local_set 14, .br 1]

@[expose] def wf_112_s9 : List WInstr := [.i64_const 1#64, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32,
  .binop .i32 .shr_u, .extend_i32_u, .binop .i64 .shl, .local_get 14, .binop .i64 .or,
  .local_set 14, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 6,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_112_s10 : List WInstr := [.block (.empty) (wf_112_s8), .local_get 10,
  .local_get 17, .local_get 4, .select, .local_set 4, .i64_const 0#64, .local_set 14,
  .loop (.empty) (wf_112_s9)]

@[expose] def wf_112_s11 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 4, .local_get 2, .load .i32 .w32 false ⟨52, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i32_const 56#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .local_get 9, .i32_const 8#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 9, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨56, 3⟩, .br 4]

@[expose] def wf_112_s12 : List WInstr := [.local_get 3, .i32_const 6#32, .relop .i32 .gt_u,
  .local_tee 18, .br_if 0, .block (.empty) (wf_112_s11), .local_get 4, .local_get 13,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨36, 2⟩, .local_get 4,
  .local_get 16, .store .i32 .w32 ⟨32, 2⟩, .local_get 4, .local_get 17,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨24, 2⟩, .local_get 4,
  .local_get 14, .store .i64 .w64 ⟨16, 3⟩, .local_get 4, .local_get 12, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 4, .local_get 9, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨40, 2⟩,
  .local_get 4, .i32_const 48#32, .binop .i32 .add, .local_get 9, .i32_const 8#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_112_s13 : List WInstr := [.block (.empty) (wf_112_s12), .local_get 11,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 8#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 4,
  .local_get 2, .load .i32 .w32 false ⟨52, 2⟩, .relop .i32 .eq, .br_if 1, .local_get 4,
  .local_get 13, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨40, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨24, 2⟩, .local_get 4,
  .local_get 14, .store .i64 .w64 ⟨16, 3⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 4, .local_get 16, .store .i32 .w32 ⟨32, 2⟩, .local_get 4, .local_get 17,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .local_get 12, .store .i64 .w64 ⟨8, 3⟩, .local_get 4,
  .i32_const 48#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_112_s14 : List WInstr := [.block (.empty) (wf_112_s13), .local_get 2,
  .local_get 4, .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .i32_const 6#32, .relop .i32 .le_u, .br_if 3, .br 2]

@[expose] def wf_112_s15 : List WInstr := [.block (.empty) (wf_112_s14), .local_get 2,
  .i32_const 56#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩]

@[expose] def wf_112_s16 : List WInstr := [.local_get 4, .local_get 19, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_112_s17 : List WInstr := [.local_get 20, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 21, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 21, .binop .i32 .add, .local_set 4, .br 1]

@[expose] def wf_112_s18 : List WInstr := [.block (.empty) (wf_112_s16),
  .block (.empty) (wf_112_s17), .local_get 20, .i32_const 5#32, .binop .i32 .shr_u,
  .local_set 4]

@[expose] def wf_112_s19 : List WInstr := [.local_get 4, .local_get 2,
  .load .i32 .w32 false ⟨44, 2⟩, .local_tee 19, .binop .i32 .sub, .local_tee 20,
  .i32_const 4294967232#32, .relop .i32 .eq, .br_if 0, .local_get 20, .i32_const 6#32,
  .binop .i32 .shr_s, .local_tee 21, .i32_const 1#32, .binop .i32 .add, .local_set 22,
  .block (.empty) (wf_112_s18), .local_get 2, .i32_const 44#32, .binop .i32 .add, .local_get 4,
  .local_get 22, .local_get 4, .local_get 22, .relop .i32 .gt_u, .select, .call 113,
  .local_get 2, .load .i32 .w32 false ⟨48, 2⟩, .local_set 4]

@[expose] def wf_112_s20 : List WInstr := [.local_get 18, .br_if 0, .local_get 4,
  .i32_const 40#32, .binop .i32 .add, .local_tee 3, .local_get 2, .load .i64 .w64 false ⟨56, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 2,
  .i32_const 56#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_112_s21 : List WInstr := [.block (.empty) (wf_112_s15),
  .block (.empty) (wf_112_s19), .local_get 4, .local_get 13, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨40, 2⟩, .local_get 4, .local_get 3,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 14, .store .i64 .w64 ⟨16, 3⟩, .local_get 4,
  .local_get 12, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .i32_const 48#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_112_s20), .local_get 4,
  .local_get 17, .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 4, .local_get 16, .store .i32 .w32 ⟨32, 2⟩, .local_get 2, .local_get 4,
  .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩, .local_get 2,
  .load .i32 .w8 false ⟨36, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 1, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 1]

@[expose] def wf_112_s22 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 4, .i32_const 2147483647#32,
  .binop .i32 .and, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 4, .load .i64 .w64 false ⟨8, 3⟩, .local_set 12, .local_get 4,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 13, .block (.empty) (wf_112_s7), .local_get 4,
  .local_get 15, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 14, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_get 3, .i32_const 12#32,
  .binop .i32 .add, .local_get 1, .call 69, .local_get 2, .load .i32 .w8 false ⟨36, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_112_s10), .local_get 2,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 6, .block (.empty) (wf_112_s21), .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_112_s23 : List WInstr := [.block (.empty) (wf_112_s22), .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_tee 5, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_112_s24 : List WInstr := [.block (.empty) (wf_112_s4), .local_get 4, .call 289,
  .local_set 8, .block (.empty) (wf_112_s5), .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩,
  .local_get 2, .i32_const 44#32, .binop .i32 .add, .local_get 4, .i32_const 3#32,
  .binop .i32 .shr_s, .call 113, .local_get 8, .local_get 4, .binop .i32 .add, .local_set 7,
  .local_get 2, .i32_const 24#32, .binop .i32 .add, .local_set 9, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .local_set 10, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_set 11, .local_get 8, .local_set 5,
  .loop (.empty) (wf_112_s23), .local_get 2, .load .i32 .w32 false ⟨44, 2⟩, .local_set 1]

@[expose] def wf_112_s25 : List WInstr := [.local_get 4, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 4,
  .i32_const 28#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_112_s26 : List WInstr := [.block (.empty) (wf_112_s25), .local_get 4,
  .i32_const 64#32, .binop .i32 .add, .local_tee 4, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_112_s27 : List WInstr := [.local_get 1, .local_get 2,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 6, .relop .i32 .eq, .br_if 0, .local_get 1,
  .local_set 4, .loop (.empty) (wf_112_s26)]

@[expose] def wf_112_s28 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_112_s29 : List WInstr := [.block (.empty) (wf_112_s3),
  .block (.empty) (wf_112_s24), .local_get 0, .local_get 2, .i32_const 44#32, .binop .i32 .add,
  .call 114, .block (.empty) (wf_112_s27), .block (.empty) (wf_112_s28), .local_get 8,
  .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_112_s30 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 2, .local_set 23, .i32_const 1020#32,
  .local_get 23, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_112_s29), .local_get 2,
  .i32_const 80#32, .binop .i32 .add, .local_set 23, .i32_const 1020#32, .local_get 23,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_112 : WFunc where
  name := "wasm_fn_111"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i64,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_112_s30

@[expose] def wf_113_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 4,
  .br 1]

@[expose] def wf_113_s1 : List WInstr := [.block (.empty) (wf_113_s0), .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .call 289, .local_set 4]

@[expose] def wf_113_s2 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 10, .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_113_s3 : List WInstr := [.block (.empty) (wf_113_s2), .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_113_s4 : List WInstr := [.local_get 4, .local_get 7, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add,
  .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 24#32,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 2,
  .i32_const 40#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 2,
  .i32_const 48#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .local_set 10, .local_get 3, .i32_const 28#32,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_113_s3), .local_get 7, .i32_const 64#32,
  .binop .i32 .add, .local_set 7, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_113_s5 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .eq, .br_if 0,
  .local_get 5, .i32_const 6#32, .binop .i32 .shr_s, .local_set 6, .i32_const 0#32,
  .local_set 7, .loop (.empty) (wf_113_s4)]

@[expose] def wf_113_s6 : List WInstr := [.local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_113_s7 : List WInstr := [.block (.empty) (wf_113_s6), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_113_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_113_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_113_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_113_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3,
  .block (.empty) (wf_113_s1), .local_get 3, .local_get 2, .binop .i32 .sub, .local_set 5,
  .block (.empty) (wf_113_s5), .block (.empty) (wf_113_s8), .block (.empty) (wf_113_s9),
  .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 5,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_113 : WFunc where
  name := "wasm_fn_112"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_113_s10

@[expose] def wf_114_s0 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 5, .local_get 9, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_get 9, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_get 9, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_114_s1 : List WInstr := [.block (.empty) (wf_114_s0), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_set 10, .local_get 9,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .local_get 9, .store .i32 .w32 ⟨8, 2⟩, .local_get 2,
  .local_get 10, .store .i64 .w64 ⟨12, 2⟩]

@[expose] def wf_114_s2 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_114_s3 : List WInstr := [.local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 3, .i32_const 24#32, .binop .i32 .add, .local_tee 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .i32_const 28#32, .binop .i32 .add,
  .local_set 9, .block (.empty) (wf_114_s1), .local_get 0, .local_get 2, .i32_const 4#32,
  .binop .i32 .add, .local_get 10, .local_get 3, .call 84, .block (.empty) (wf_114_s2),
  .local_get 3, .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_114_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_set 5, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 6,
  .i32_const 8#32, .binop .i32 .add, .local_set 7, .loop (.empty) (wf_114_s3)]

@[expose] def wf_114_s5 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_114_s4), .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_114 : WFunc where
  name := "wasm_fn_113"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_114_s5

@[expose] def funcsS15 : List WFunc := [wf_107, wf_108, wf_109, wf_110, wf_111, wf_112, wf_113,
  wf_114]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS15
