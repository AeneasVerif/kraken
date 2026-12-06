/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S30 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS30

open LeanQbe.T.Wasm

@[expose] def wf_205_s0 : List WInstr := [.local_get 5, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7, .local_get 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .local_get 2, .local_get 4, .local_get 6,
  .call 303, .local_tee 4, .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨8, 2⟩, .br 1]

@[expose] def wf_205_s1 : List WInstr := [.block (.empty) (wf_205_s0), .local_get 4,
  .local_set 8, .local_get 5, .eqz .i32, .br_if 1]

@[expose] def wf_205_s2 : List WInstr := [.local_get 7, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_205_s3 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_205_s4 : List WInstr := [.block (.empty) (wf_205_s2),
  .block (.empty) (wf_205_s3), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_205_s5 : List WInstr := [.local_get 4, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_get 8, .binop .i32 .sub, .local_tee 9, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10,
  .i32_const 1#32, .binop .i32 .add, .local_set 4, .block (.empty) (wf_205_s4), .local_get 2,
  .local_get 8, .local_get 7, .local_get 4, .local_get 7, .local_get 4, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 303, .local_tee 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 8, .local_get 4, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨8, 2⟩, .local_get 8, .local_get 9, .binop .i32 .add,
  .local_set 4]

@[expose] def wf_205_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .block (.empty) (wf_205_s5),
  .local_get 4, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 6, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_205_s7 : List WInstr := [.block (.empty) (wf_205_s1), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .local_get 4, .local_set 8,
  .loop (.empty) (wf_205_s6)]

@[expose] def wf_205_s8 : List WInstr := [.local_get 4, .local_get 8, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 4, .i32_const 1#32, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .local_set 8, .br 1]

@[expose] def wf_205_s9 : List WInstr := [.local_get 8, .local_get 1, .local_get 4,
  .local_get 3, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 1,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_205_s10 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .local_get 8, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .i32_const 0#32, .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4,
  .local_get 3, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 1,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 1, .local_get 4, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_205_s11 : List WInstr := [.local_get 8, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .i32_const 0#32,
  .relop .i32 .lt_s, .local_get 5, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub,
  .i32_const 1#32, .relop .i32 .eq, .binop .i32 .and, .binop .i32 .add, .local_set 8,
  .local_get 6, .local_set 4, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 1, .br_if 0]

@[expose] def wf_205_s12 : List WInstr := [.block (.empty) (wf_205_s8), .local_get 4,
  .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32, .binop .i32 .add, .local_set 1,
  .loop (.empty) (wf_205_s9), .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_get 8,
  .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add, .local_set 1,
  .loop (.empty) (wf_205_s10), .i32_const 0#32, .local_set 8, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1, .i32_const 2#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add,
  .local_set 1, .i32_const 0#32, .local_set 8, .loop (.empty) (wf_205_s11)]

@[expose] def wf_205_s13 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .i32_const 2#32, .binop .i32 .shl, .local_set 6,
  .block (.empty) (wf_205_s7), .block (.empty) (wf_205_s12), .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8]

@[expose] def wf_205 : WFunc where
  name := "wasm_fn_204"
  typeIdx := 7
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_205_s13

@[expose] def wf_206_s0 : List WInstr := [.local_get 3, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 2, .local_set 6,
  .local_get 3, .local_set 7, .br 1]

@[expose] def wf_206_s1 : List WInstr := [.block (.empty) (wf_206_s0), .local_get 2,
  .local_get 3, .i32_const 16#32, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 7, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3]

@[expose] def wf_206_s2 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨8, 0⟩, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_get 5, .load .i32 .w32 false ⟨92, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨80, 2⟩, .local_get 6, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .binop .i32 .add, .local_get 3, .local_get 3, .i32_const 0#32, .relop .i32 .lt_s, .select,
  .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 3,
  .load .i32 .w8 false ⟨0, 0⟩, .br_table [2, 1, 2] 1]

@[expose] def wf_206_s3 : List WInstr := [.block (.empty) (wf_206_s2), .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .local_get 7, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .br_if 1, .br 2]

@[expose] def wf_206_s4 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 6, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨32, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨28, 2⟩, .binop .i32 .sub, .i32_const 16#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .local_get 7, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .block (.empty) (wf_206_s3), .local_get 3,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .binop .i32 .sub,
  .i32_const 1024#32, .relop .i32 .le_u, .br_if 1]

@[expose] def wf_206_s5 : List WInstr := [.local_get 7, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_206_s6 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_206_s7 : List WInstr := [.block (.empty) (wf_206_s5),
  .block (.empty) (wf_206_s6), .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_206_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 7, .local_get 6,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 7, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .binop .i32 .sub, .local_tee 3,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add, .local_set 11,
  .block (.empty) (wf_206_s7), .local_get 6, .local_get 9, .local_get 7, .local_get 11,
  .local_get 7, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 11, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7,
  .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 7, .local_get 3,
  .binop .i32 .add, .local_set 7]

@[expose] def wf_206_s9 : List WInstr := [.block (.empty) (wf_206_s4), .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .binop .i32 .add,
  .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 7, .relop .i32 .eq, .br_if 1, .local_get 6, .local_get 7, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_206_s8), .local_get 7, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 6, .local_get 7, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_206_s10 : List WInstr := [.local_get 3, .local_get 9, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_206_s11 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 3, .br 1]

@[expose] def wf_206_s12 : List WInstr := [.block (.empty) (wf_206_s10),
  .block (.empty) (wf_206_s11), .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_set 3]

@[expose] def wf_206_s13 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .local_get 6,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .binop .i32 .sub, .local_tee 1,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 1, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add, .local_set 11,
  .block (.empty) (wf_206_s12), .local_get 6, .local_get 9, .local_get 3, .local_get 11,
  .local_get 3, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 11, .call 303, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 3,
  .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 1,
  .binop .i32 .add, .local_set 3]

@[expose] def wf_206_s14 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 3,
  .relop .i32 .eq, .br_if 0, .local_get 7, .local_get 3, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_206_s9), .block (.empty) (wf_206_s13), .local_get 3, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_206_s15 : List WInstr := [.block (.empty) (wf_206_s14), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_tee 2, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_206_s16 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 7, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .local_get 7,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 8, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_206_s15), .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_206_s17 : List WInstr := [.local_get 6, .local_get 2, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 2, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_206_s16),
  .local_get 3, .local_get 6, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_206_s18 : List WInstr := [.local_get 3, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_206_s17)]

@[expose] def wf_206_s19 : List WInstr := [.local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .i32_const 1#32, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨68, 2⟩, .local_tee 2, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 4, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .block (.empty) (wf_206_s1), .local_get 2, .local_get 7, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 7, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_206_s18)]

@[expose] def wf_206 : WFunc where
  name := "wasm_fn_205"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_206_s19

@[expose] def wf_207_s0 : List WInstr := [.local_get 6, .local_get 7, .local_get 5,
  .local_get 4, .i32_const 36#32, .binop .i32 .add, .call 52, .local_get 7,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_207_s1 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 8, .local_get 6, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i32_const 0#32, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5,
  .local_get 4, .i32_const 36#32, .binop .i32 .add, .call 52, .local_get 7,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_207_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨4, 2⟩, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 5,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .i32_const 1#32,
  .binop .i32 .shr_u, .i32_const 4294967295#32, .binop .i32 .add, .local_set 7,
  .loop (.empty) (wf_207_s0), .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_get 6,
  .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add, .local_set 7,
  .loop (.empty) (wf_207_s1)]

@[expose] def wf_207_s3 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨12, 2⟩, .local_get 14, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 5, .local_get 4, .load .i32 .w32 false ⟨56, 2⟩,
  .local_set 19, .br 1]

@[expose] def wf_207_s4 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 7, .i32_const 24#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 5,
  .load .i32 .w8 false ⟨1, 0⟩, .local_tee 7, .br_if 0, .i32_const 1#32, .local_set 5, .br 1]

@[expose] def wf_207_s5 : List WInstr := [.local_get 12, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 20, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 15, .relop .i32 .eq, .br_if 0, .i32_const 0#32, .local_set 5, .local_get 16,
  .local_get 20, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 18, .relop .i32 .ne,
  .br_if 0, .local_get 19, .load .i32 .w32 false ⟨0, 2⟩, .local_get 20, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_207_s6 : List WInstr := [.i32_const 0#32, .local_set 5,
  .block (.empty) (wf_207_s5), .local_get 7, .local_get 5, .local_get 7, .local_get 5,
  .relop .i32 .gt_u, .select, .local_set 7, .local_get 8, .i32_const 4#32, .binop .i32 .add,
  .local_set 8, .local_get 9, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 9,
  .br_if 0]

@[expose] def wf_207_s7 : List WInstr := [.block (.empty) (wf_207_s3), .local_get 4,
  .load .i32 .w32 false ⟨56, 2⟩, .local_set 19, .block (.empty) (wf_207_s4), .local_get 7,
  .i32_const 2#32, .binop .i32 .shl, .local_set 9, .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .local_set 8, .i32_const 0#32, .local_set 7, .loop (.empty) (wf_207_s6),
  .local_get 7, .i32_const 1#32, .binop .i32 .add, .local_set 5]

@[expose] def wf_207_s8 : List WInstr := [.local_get 13, .i64_const 1095216660480#64,
  .binop .i64 .and, .i64_const 4294967296#64, .relop .i64 .ne, .br_if 0,
  .block (.empty) (wf_207_s7), .local_get 17, .local_get 18, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 19, .load .i32 .w32 false ⟨0, 2⟩, .local_get 14, .binop .i32 .add, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_207_s9 : List WInstr := [.local_get 11, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_207_s10 : List WInstr := [.local_get 7, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_207_s11 : List WInstr := [.block (.empty) (wf_207_s9),
  .block (.empty) (wf_207_s10), .local_get 7, .i32_const 2#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_207_s12 : List WInstr := [.local_get 6, .local_get 11, .relop .i32 .ne,
  .br_if 0, .local_get 11, .local_get 10, .binop .i32 .sub, .local_tee 7,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 8, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_207_s11), .local_get 10, .local_get 8, .local_get 6, .local_get 8,
  .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 6,
  .call 303, .local_tee 10, .local_get 6, .binop .i32 .add, .local_set 11, .local_get 10,
  .local_get 7, .binop .i32 .add, .local_set 6]

@[expose] def wf_207_s13 : List WInstr := [.local_get 11, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 20, .br 1]

@[expose] def wf_207_s14 : List WInstr := [.local_get 7, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 20, .br 1]

@[expose] def wf_207_s15 : List WInstr := [.block (.empty) (wf_207_s13),
  .block (.empty) (wf_207_s14), .local_get 7, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 20]

@[expose] def wf_207_s16 : List WInstr := [.local_get 6, .local_get 11, .relop .i32 .ne,
  .br_if 0, .local_get 11, .local_get 10, .binop .i32 .sub, .local_tee 7,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_207_s15), .local_get 10, .local_get 20, .local_get 6, .local_get 20,
  .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 6,
  .call 303, .local_tee 10, .local_get 6, .binop .i32 .add, .local_set 11, .local_get 10,
  .local_get 7, .binop .i32 .add, .local_set 6]

@[expose] def wf_207_s17 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨40, 2⟩,
  .local_get 9, .local_get 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32,
  .binop .i32 .shr_u, .local_tee 8, .i32_const 2#32, .binop .i32 .shl, .local_tee 7,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4, .load .i32 .w32 false ⟨48, 2⟩,
  .relop .i32 .eq, .br_if 0, .local_get 4, .load .i32 .w32 false ⟨52, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨60, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_207_s16), .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 6, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .local_set 6]

@[expose] def wf_207_s18 : List WInstr := [.block (.empty) (wf_207_s17), .local_get 5,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_207_s19 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 12, .local_get 6, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 6,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 13, .wrap_i64, .local_tee 5, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 14, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 15, .relop .i32 .eq, .br_if 0, .local_get 4,
  .load .i32 .w32 false ⟨52, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 16, .local_get 14,
  .binop .i32 .add, .local_tee 17, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨60, 2⟩, .local_tee 18, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_207_s8), .block (.empty) (wf_207_s12), .local_get 6, .i32_const 1#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 6, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_set 6, .local_get 4, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨12, 2⟩, .local_get 14, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 9, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 5,
  .eqz .i32, .br_if 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_set 5,
  .loop (.empty) (wf_207_s18)]

@[expose] def wf_207_s20 : List WInstr := [.block (.empty) (wf_207_s19), .local_get 10,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_207_s21 : List WInstr := [.local_get 7, .local_get 5, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 9,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .i32_const 32#32, .call 303, .local_tee 10, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 10, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 10,
  .i32_const 8#32, .binop .i32 .add, .local_set 6, .local_get 10, .i32_const 32#32,
  .binop .i32 .add, .local_set 11, .loop (.empty) (wf_207_s20), .local_get 10, .eqz .i32,
  .br_if 0, .local_get 10, .call 292]

@[expose] def wf_207_s22 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 7,
  .local_get 6, .local_get 5, .memory_copy]

@[expose] def wf_207_s23 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 7, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .relop .i32 .eq, .br_if 0, .local_get 0,
  .local_get 7, .local_get 6, .binop .i32 .sub, .local_tee 5, .call 289, .local_tee 7,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 7, .local_get 5, .binop .i32 .add,
  .local_tee 8, .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_207_s22), .local_get 0,
  .local_get 8, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_207_s24 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 4, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_207_s2), .local_get 1,
  .local_get 1, .load .i32 .w32 false ⟨60, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨60, 2⟩, .local_get 4,
  .local_get 1, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 7, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 4, .local_get 1, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 9,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨48, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨36, 2⟩, .local_get 4, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 4, .local_get 8, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 5, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨44, 2⟩,
  .block (.empty) (wf_207_s21), .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨24, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨64, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨12, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 4, .i32_const 36#32, .binop .i32 .add, .local_get 1]

@[expose] def wf_207_s25 : List WInstr := [.load .i32 .w32 false ⟨52, 2⟩, .local_get 5,
  .local_get 4, .i32_const 24#32, .binop .i32 .add, .local_get 4, .i32_const 12#32,
  .binop .i32 .add, .local_set 23, .local_set 22, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 21,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 21, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 21,
  .local_get 23, .store .i32 .w32 ⟨8, 2⟩, .call 209, .i32_const 1020#32, .local_get 21,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_207_s23), .local_get 0, .local_get 4, .load .i32 .w32 false ⟨24, 2⟩,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 4, .load .i64 .w64 false ⟨28, 2⟩,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨44, 2⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨40, 0⟩, .local_get 0, .local_get 4,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨32, 2⟩, .local_get 4, .i32_const 64#32,
  .binop .i32 .add, .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_207_s26 : List WInstr :=
  wf_207_s24 ++ wf_207_s25

@[expose] def wf_207 : WFunc where
  name := "wasm_fn_206"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_207_s26

@[expose] def wf_208_s0 : List WInstr := [.local_get 10, .load .i32 .w8 false ⟨528, 0⟩,
  .local_tee 8, .br_table [0, 2, 0] 2]

@[expose] def wf_208_s1 : List WInstr := [.local_get 10, .load .i32 .w8 false ⟨512, 0⟩,
  .local_tee 9, .br_if 0, .block (.empty) (wf_208_s0), .i32_const 2#32, .i32_const 1#32,
  .local_get 8, .i32_const 4294967295#32, .binop .i32 .add, .i32_const 255#32, .binop .i32 .and,
  .i32_const 2#32, .relop .i32 .lt_u, .select, .local_set 1, .local_get 4,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 8, .i32_const 0#32, .local_set 7, .br 4]

@[expose] def wf_208_s2 : List WInstr := [.block (.empty) (wf_208_s1), .local_get 10,
  .i32_const 352#32, .binop .i32 .add, .local_set 12, .local_get 10,
  .load .i32 .w32 false ⟨428, 2⟩, .local_tee 11, .local_get 8, .relop .i32 .le_u, .br_if 1]

@[expose] def wf_208_s3 : List WInstr := [.local_get 11, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 11,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_208_s4 : List WInstr := [.block (.empty) (wf_208_s3), .local_get 11,
  .i32_const 64#32, .binop .i32 .add, .local_tee 11, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_208_s5 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨160, 2⟩,
  .local_tee 9, .local_get 10, .load .i32 .w32 false ⟨164, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_set 11, .loop (.empty) (wf_208_s4)]

@[expose] def wf_208_s6 : List WInstr := [.block (.empty) (wf_208_s2), .local_get 7,
  .load .i64 .w64 false ⟨4, 2⟩, .local_set 13, .i32_const 0#32, .local_set 8, .local_get 7,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 11, .local_get 7, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .i32_const 160#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 7,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 10, .i32_const 160#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .local_get 7, .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .i32_const 160#32, .binop .i32 .add, .i32_const 40#32,
  .binop .i32 .add, .local_get 7, .i32_const 40#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .local_get 11,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 10, .local_get 13, .store .i64 .w64 ⟨164, 2⟩,
  .local_get 10, .local_get 7, .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨176, 3⟩,
  .local_get 1, .local_get 2, .local_get 3, .local_get 10, .i32_const 160#32, .binop .i32 .add,
  .local_get 9, .local_get 12, .local_get 6, .local_set 18, .local_set 17, .local_set 16,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32,
  .binop .i32 .sub, .local_tee 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .local_get 16,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .local_get 17, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_208_s7 : List WInstr := [.local_get 15, .local_get 18,
  .store .i32 .w32 ⟨16, 2⟩, .call 214, .i32_const 1020#32, .local_get 15, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_208_s5), .i32_const 1#32,
  .local_set 7, .local_get 9, .eqz .i32, .br_if 1, .local_get 9, .call 292, .br 1]

@[expose] def wf_208_s8 : List WInstr :=
  wf_208_s6 ++ wf_208_s7

@[expose] def wf_208_s9 : List WInstr := [.block (.empty) (wf_208_s8), .local_get 10,
  .i32_const 16#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .local_get 10,
  .i32_const 352#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .i32_const 16#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 10, .i32_const 352#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .i32_const 16#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_get 10, .i32_const 352#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 10,
  .local_get 10, .load .i64 .w64 false ⟨360, 3⟩, .store .i64 .w64 ⟨24, 3⟩, .local_get 10,
  .local_get 10, .load .i64 .w64 false ⟨352, 3⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 10,
  .load .i32 .w32 false ⟨392, 2⟩, .local_set 7, .i32_const 0#32, .local_set 8, .local_get 10,
  .i32_const 0#32, .store .i32 .w32 ⟨392, 2⟩, .local_get 10, .local_get 7,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 10, .load .i64 .w64 false ⟨396, 2⟩, .local_set 13,
  .local_get 10, .i64_const 0#64, .store .i64 .w64 ⟨396, 2⟩, .local_get 10, .local_get 13,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 10, .local_get 10, .load .i32 .w32 false ⟨404, 2⟩,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 10, .local_get 10, .load .i32 .w32 false ⟨408, 2⟩,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨404, 2⟩,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨408, 2⟩, .local_get 10]

@[expose] def wf_208_s10 : List WInstr := [.load .i32 .w32 false ⟨412, 2⟩, .local_set 7,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨412, 2⟩, .local_get 10, .local_get 7,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 10, .local_get 10, .load .i32 .w32 false ⟨416, 2⟩,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 10, .local_get 10, .load .i32 .w32 false ⟨420, 2⟩,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨416, 2⟩,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨420, 2⟩, .local_get 10,
  .load .i32 .w32 false ⟨424, 2⟩, .local_set 7, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨424, 2⟩, .local_get 10, .local_get 7, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 10, .local_get 11, .store .i32 .w32 ⟨92, 2⟩, .local_get 10, .local_get 10,
  .load .i32 .w32 false ⟨432, 2⟩, .store .i32 .w32 ⟨96, 2⟩, .local_get 10, .local_get 10,
  .load .i32 .w32 false ⟨436, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨432, 2⟩, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨436, 2⟩,
  .local_get 10, .load .i32 .w32 false ⟨440, 2⟩, .local_set 11, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨440, 2⟩, .local_get 10, .local_get 11, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 10, .local_get 10, .load .i32 .w32 false ⟨444, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 10, .local_get 10, .load .i32 .w32 false ⟨448, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 10, .local_get 10, .load .i32 .w32 false ⟨452, 2⟩, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨448, 2⟩, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨452, 2⟩, .local_get 10, .load .i32 .w32 false ⟨456, 2⟩, .local_set 11,
  .local_get 10, .i32_const 0#32]

@[expose] def wf_208_s11 : List WInstr := [.store .i32 .w32 ⟨456, 2⟩, .local_get 10,
  .local_get 11, .store .i32 .w32 ⟨120, 2⟩, .local_get 10, .local_get 10,
  .load .i32 .w32 false ⟨460, 2⟩, .store .i32 .w32 ⟨124, 2⟩, .local_get 10, .local_get 10,
  .load .i32 .w32 false ⟨464, 2⟩, .store .i32 .w32 ⟨128, 2⟩, .local_get 10, .local_get 10,
  .load .i32 .w32 false ⟨468, 2⟩, .store .i32 .w32 ⟨132, 2⟩, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨464, 2⟩, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨468, 2⟩,
  .local_get 10, .load .i32 .w32 false ⟨472, 2⟩, .local_set 11, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨472, 2⟩, .local_get 10, .local_get 11, .store .i32 .w32 ⟨136, 2⟩,
  .local_get 10, .local_get 10, .load .i32 .w32 false ⟨476, 2⟩, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 10, .local_get 10, .load .i32 .w32 false ⟨480, 2⟩, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨476, 2⟩, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨480, 2⟩, .local_get 10, .load .i32 .w32 false ⟨484, 2⟩, .local_set 11,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨484, 2⟩, .local_get 10, .local_get 11,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 10, .local_get 10, .load .i32 .w32 false ⟨496, 2⟩,
  .local_tee 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 10, .local_get 10,
  .load .i32 .w32 false ⟨500, 2⟩, .local_get 11, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨12, 2⟩, .local_get 10, .local_get 10,
  .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .local_get 5,
  .local_get 10, .i32_const 16#32, .binop .i32 .add, .local_get 10, .local_get 6, .local_set 16,
  .i32_const 1020#32]

@[expose] def wf_208_s12 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 15,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .call 215, .i32_const 1020#32, .local_get 15,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .i32_const 16#32,
  .binop .i32 .add, .call 194, .drop, .i32_const 1#32, .local_set 7]

@[expose] def wf_208_s13 : List WInstr :=
  wf_208_s9 ++ wf_208_s10 ++ wf_208_s11 ++ wf_208_s12

@[expose] def wf_208_s14 : List WInstr := [.block (.empty) (wf_208_s13), .i32_const 1#32,
  .local_set 1, .i32_const 0#32, .local_set 11]

@[expose] def wf_208_s15 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨496, 2⟩,
  .local_tee 11, .eqz .i32, .br_if 0, .local_get 11, .call 292]

@[expose] def wf_208_s16 : List WInstr := [.local_get 10, .load .i32 .w8 false ⟨512, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_208_s15), .local_get 10,
  .i32_const 352#32, .binop .i32 .add, .call 194, .drop]

@[expose] def wf_208_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 15, .local_get 15, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 15,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 15, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 15, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .local_get 15,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 8, .local_get 15, .load .i32 .w32 false ⟨40, 2⟩,
  .local_set 9, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 576#32,
  .binop .i32 .sub, .local_tee 10, .local_set 15, .i32_const 1020#32, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 11, .i32_const 0#32, .local_set 12, .local_get 10,
  .i32_const 0#32, .store .i32 .w32 ⟨568, 2⟩, .local_get 10, .local_get 4,
  .store .i32 .w8 ⟨560, 0⟩, .local_get 10, .local_get 3, .store .i32 .w32 ⟨556, 2⟩,
  .local_get 10, .local_get 8, .local_get 11, .local_get 8, .local_get 11, .relop .i32 .lt_u,
  .select, .store .i32 .w32 ⟨564, 2⟩, .local_get 10, .local_get 9, .store .i32 .w32 ⟨572, 2⟩,
  .local_get 10, .i32_const 208#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 10,
  .i32_const 208#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 11,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 10, .i32_const 208#32]

@[expose] def wf_208_s18 : List WInstr := [.binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .local_get 11, .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 13, .local_get 11, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 14, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨40, 2⟩,
  .store .i32 .w32 ⟨248, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 10, .local_get 14, .store .i64 .w64 ⟨208, 3⟩, .local_get 10, .local_get 13,
  .store .i64 .w64 ⟨216, 3⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 4,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨44, 2⟩, .store .i32 .w32 ⟨252, 2⟩,
  .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨44, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨256, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨52, 2⟩,
  .store .i32 .w32 ⟨260, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨264, 2⟩,
  .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨268, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨64, 2⟩,
  .store .i32 .w32 ⟨272, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨276, 2⟩,
  .local_get 11, .i32_const 0#32]

@[expose] def wf_208_s19 : List WInstr := [.store .i32 .w32 ⟨68, 2⟩, .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨72, 2⟩, .store .i32 .w32 ⟨280, 2⟩, .local_get 11,
  .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨284, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨288, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨84, 2⟩,
  .store .i32 .w32 ⟨292, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨296, 2⟩,
  .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨300, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨304, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨100, 2⟩,
  .store .i32 .w32 ⟨308, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨104, 2⟩, .store .i32 .w32 ⟨312, 2⟩,
  .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨316, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨320, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨116, 2⟩,
  .store .i32 .w32 ⟨324, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨120, 2⟩, .store .i32 .w32 ⟨328, 2⟩]

@[expose] def wf_208_s20 : List WInstr := [.local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 10, .local_get 11, .load .i32 .w32 false ⟨124, 2⟩,
  .store .i32 .w32 ⟨332, 2⟩, .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 10, .local_get 11, .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨336, 2⟩,
  .local_get 11, .i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨340, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 10, .i32_const 352#32, .binop .i32 .add, .local_get 4,
  .local_get 10, .i32_const 556#32, .binop .i32 .add, .local_get 10, .i32_const 208#32,
  .binop .i32 .add, .call 213, .local_get 10, .i32_const 208#32, .binop .i32 .add, .call 194,
  .drop, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 11, .store .i32 .w32 ⟨8, 2⟩,
  .block (.empty) (wf_208_s14), .local_get 0, .local_get 11, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 7, .store .i32 .w8 ⟨0, 0⟩,
  .block (.empty) (wf_208_s16), .local_get 10, .i32_const 576#32, .binop .i32 .add,
  .local_set 15, .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_208_s21 : List WInstr :=
  wf_208_s17 ++ wf_208_s18 ++ wf_208_s19 ++ wf_208_s20

@[expose] def wf_208 : WFunc where
  name := "wasm_fn_207"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i32,
    .i32]
  body := wf_208_s21

@[expose] def wf_209_s0 : List WInstr := [.local_get 0, .local_get 1, .local_get 2,
  .local_get 3, .local_get 4, .local_get 5, .i32_const 0#32, .i32_const 65536#32, .local_set 10,
  .local_set 9, .local_set 8, .local_set 7, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 6, .local_get 9, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 6, .local_get 10, .store .i32 .w32 ⟨24, 2⟩, .call 210, .i32_const 1020#32,
  .local_get 6, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .br_if 0,
  .local_get 0, .local_get 1, .local_get 2, .local_get 3, .local_get 4, .local_get 5,
  .i32_const 1#32, .i32_const 0#32, .local_set 10, .local_set 9, .local_set 8, .local_set 7,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32,
  .binop .i32 .sub, .local_tee 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 6,
  .local_get 9, .store .i32 .w32 ⟨16, 2⟩, .local_get 6, .local_get 10, .store .i32 .w32 ⟨24, 2⟩,
  .call 210, .i32_const 1020#32, .local_get 6, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .drop]

@[expose] def wf_209_s1 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 6,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .block (.empty) (wf_209_s0)]

@[expose] def wf_209 : WFunc where
  name := "wasm_fn_208"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_209_s1

@[expose] def funcsS30 : List WFunc := [wf_205, wf_206, wf_207, wf_208, wf_209]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS30
