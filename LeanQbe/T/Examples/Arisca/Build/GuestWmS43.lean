/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S43 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS43

open LeanQbe.T.Wasm

@[expose] def wf_294_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_294_s1 : List WInstr := [.block (.empty) (wf_294_s0), .local_get 2,
  .i32_const 2080#32, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_294_s2 : List WInstr := [.i32_const 0#32, .local_get 0,
  .i32_const 4294967295#32, .binop .i32 .add, .i32_const 4#32, .binop .i32 .shr_u, .local_get 0,
  .i32_const 17#32, .relop .i32 .lt_u, .select, .local_tee 1, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 2, .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 0, .eqz .i32, .br_if 0,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .br_if 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .block (.empty) (wf_294_s1), .local_get 3, .eqz .i32, .br_if 2, .local_get 3,
  .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .return_]

@[expose] def wf_294_s3 : List WInstr := [.local_get 0, .i32_const 256#32, .relop .i32 .gt_u,
  .br_if 0, .block (.empty) (wf_294_s2), .local_get 1, .call 290, .return_]

@[expose] def wf_294_s4 : List WInstr := [.block (.empty) (wf_294_s3), .local_get 0, .call 291,
  .local_set 1]

@[expose] def wf_294_s5 : List WInstr := [.block (.empty) (wf_294_s4), .local_get 1]

@[expose] def wf_294 : WFunc where
  name := "wasm_fn_293"
  typeIdx := 1
  locals := [.i32, .i32, .i32]
  body := wf_294_s5

@[expose] def wf_295_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .local_get 0, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_295_s1 : List WInstr := [.block (.empty) (wf_295_s0), .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .local_get 0, .store .i32 .w32 ⟨2080, 2⟩]

@[expose] def wf_295_s2 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 0, .block (.empty) (wf_295_s1), .local_get 0,
  .eqz .i32, .br_if 0, .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_295_s3 : List WInstr := [.local_get 0, .br_if 0, .block (.empty) (wf_295_s2),
  .local_get 1, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 0, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .call 293, .return_]

@[expose] def wf_295_s4 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_295_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 1,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .local_tee 1, .local_get 2,
  .relop .i32 .lt_u, .br_if 1, .local_get 3, .i32_const 4#32, .binop .i32 .shr_u,
  .i32_const 15#32, .binop .i32 .and, .local_set 3, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .local_get 0, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 0,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_295_s3), .local_get 2, .br_if 1, .local_get 1,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_tee 2,
  .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 0, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 2080#32, .binop .i32 .add,
  .local_set 2, .block (.empty) (wf_295_s4), .local_get 2, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_295_s6 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 8#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 1, .i32_const 0#32, .load .i32 .w32 false ⟨1732, 2⟩,
  .local_tee 2, .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_295_s5),
  .local_get 1, .local_get 3, .call 293]

@[expose] def wf_295_s7 : List WInstr := [.block (.empty) (wf_295_s6)]

@[expose] def wf_295 : WFunc where
  name := "wasm_fn_294"
  typeIdx := 8
  locals := [.i32, .i32, .i32]
  body := wf_295_s7

@[expose] def wf_296_s0 : List WInstr := [.local_get 3, .local_get 1,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 1, .i32_const 1#32,
  .binop .i32 .add, .local_set 1, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_set 3,
  .local_get 2, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2, .br_if 0, .br 2]

@[expose] def wf_296_s1 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .ge_u,
  .br_if 0, .local_get 2, .eqz .i32, .br_if 1, .local_get 0, .local_set 3,
  .loop (.empty) (wf_296_s0)]

@[expose] def wf_296_s2 : List WInstr := [.local_get 3, .local_get 2, .binop .i32 .add,
  .local_get 1, .local_get 2, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 2, .br_if 0]

@[expose] def wf_296_s3 : List WInstr := [.block (.empty) (wf_296_s1), .local_get 0,
  .local_get 1, .relop .i32 .le_u, .br_if 0, .local_get 2, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 4294967295#32, .binop .i32 .add, .local_set 3, .local_get 1,
  .i32_const 4294967295#32, .binop .i32 .add, .local_set 1, .loop (.empty) (wf_296_s2)]

@[expose] def wf_296_s4 : List WInstr := [.block (.empty) (wf_296_s3), .local_get 0]

@[expose] def wf_296 : WFunc where
  name := "wasm_fn_295"
  typeIdx := 7
  locals := [.i32]
  body := wf_296_s4

@[expose] def wf_297_s0 : List WInstr := [.local_get 3, .i32_const 64#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .local_get 3, .i32_const 4294967232#32, .binop .i32 .add,
  .extend_i32_u, .binop .i64 .shl, .local_set 2, .i64_const 0#64, .local_set 1, .br 1]

@[expose] def wf_297_s1 : List WInstr := [.local_get 3, .i32_const 127#32, .binop .i32 .and,
  .local_tee 3, .eqz .i32, .br_if 0, .block (.empty) (wf_297_s0), .local_get 1,
  .i32_const 64#32, .local_get 3, .binop .i32 .sub, .extend_i32_u, .binop .i64 .shr_u,
  .local_get 2, .local_get 3, .extend_i32_u, .local_tee 4, .binop .i64 .shl, .binop .i64 .or,
  .local_set 2, .local_get 1, .local_get 4, .binop .i64 .shl, .local_set 1]

@[expose] def wf_297_s2 : List WInstr := [.block (.empty) (wf_297_s1), .local_get 0,
  .local_get 1, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 2, .store .i64 .w64 ⟨8, 3⟩]

@[expose] def wf_297 : WFunc where
  name := "wasm_fn_296"
  typeIdx := 13
  locals := [.i64]
  body := wf_297_s2

@[expose] def wf_298_s0 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 1#32,
  .binop .i32 .add, .local_set 0, .local_get 2, .i32_const 1#32, .binop .i32 .add, .local_set 2,
  .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1, .br_if 0]

@[expose] def wf_298_s1 : List WInstr := [.local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 240#32, .binop .i32 .and,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 2147483632#32, .binop .i32 .and,
  .i32_const 4294967280#32, .binop .i32 .add, .local_get 1, .i32_const 0#32, .relop .i32 .lt_s,
  .select, .local_tee 1, .local_get 2, .local_get 1, .relop .i32 .lt_u, .select, .local_tee 1,
  .eqz .i32, .br_if 0, .local_get 3, .local_set 2, .loop (.empty) (wf_298_s0)]

@[expose] def wf_298_s2 : List WInstr := [.local_get 2, .call 294, .local_set 3,
  .block (.empty) (wf_298_s1), .local_get 3]

@[expose] def wf_298 : WFunc where
  name := "wasm_fn_297"
  typeIdx := 7
  locals := [.i32]
  body := wf_298_s2

@[expose] def wf_299_s0 : List WInstr := [.local_get 2, .local_get 1, .i32_const 240#32,
  .binop .i32 .and, .i32_const 16#32, .binop .i32 .add, .local_tee 3, .relop .i32 .gt_u,
  .br_if 0, .local_get 0, .return_]

@[expose] def wf_299_s1 : List WInstr := [.local_get 2, .local_get 1, .binop .i32 .add,
  .local_get 0, .local_get 1, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 3, .local_get 1, .i32_const 1#32, .binop .i32 .add,
  .local_tee 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_299_s2 : List WInstr := [.block (.empty) (wf_299_s0), .i32_const 0#32,
  .local_set 1, .local_get 2, .call 294, .local_set 2, .loop (.empty) (wf_299_s1), .local_get 0,
  .call 295, .local_get 2]

@[expose] def wf_299 : WFunc where
  name := "wasm_fn_298"
  typeIdx := 7
  locals := [.i32]
  body := wf_299_s2

@[expose] def wf_300_s0 : List WInstr := [.local_get 6, .i32_const 144#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 5, .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .shr_u, .local_set 5, .br 1]

@[expose] def wf_300_s1 : List WInstr := [.block (.empty) (wf_300_s0), .i32_const 32#32,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 3,
  .binop .i32 .sub, .i32_const 31#32, .local_get 3, .select, .local_set 5]

@[expose] def wf_300_s2 : List WInstr := [.local_get 4, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .br_if 0, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .local_get 3, .store .i32 .w32 ⟨1952, 2⟩, .local_get 3, .br_if 1,
  .i32_const 0#32, .i32_const 0#32, .load .i32 .w32 false ⟨1940, 2⟩, .i32_const 4294967294#32,
  .local_get 5, .binop .i32 .rotl, .binop .i32 .and, .store .i32 .w32 ⟨1940, 2⟩, .br 2]

@[expose] def wf_300_s3 : List WInstr := [.block (.empty) (wf_300_s2), .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .eqz .i32, .br_if 1]

@[expose] def wf_300_s4 : List WInstr := [.block (.empty) (wf_300_s3), .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .local_get 4, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_300_s5 : List WInstr := [.local_get 4, .i32_const 144#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 4, .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .shr_u, .local_set 0, .br 1]

@[expose] def wf_300_s6 : List WInstr := [.block (.empty) (wf_300_s5), .i32_const 32#32,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 0,
  .binop .i32 .sub, .i32_const 31#32, .local_get 0, .select, .local_set 0]

@[expose] def wf_300_s7 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_300_s8 : List WInstr := [.local_get 1, .local_get 2, .binop .i32 .sub,
  .local_tee 4, .i32_const 32#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 2, .i32_const 1#32, .binop .i32 .or,
  .local_tee 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 0, .binop .i32 .add,
  .local_tee 3, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 3,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 2, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .binop .i32 .add,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 0, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_300_s6), .local_get 3, .i32_const 12#32, .binop .i32 .add, .local_get 0,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .load .i32 .w32 false ⟨1952, 2⟩,
  .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 1952#32, .binop .i32 .add,
  .local_set 4, .block (.empty) (wf_300_s7), .local_get 4, .local_get 3,
  .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .i32_const 0#32, .load .i32 .w32 false ⟨1940, 2⟩,
  .i32_const 1#32, .local_get 0, .binop .i32 .shl, .binop .i32 .or, .store .i32 .w32 ⟨1940, 2⟩,
  .i32_const 1#32, .return_]

@[expose] def wf_300_s9 : List WInstr := [.local_get 1, .local_get 0, .binop .i32 .add,
  .local_tee 4, .i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ge_u, .br_if 0,
  .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .i32_const 1#32, .binop .i32 .and,
  .br_if 0, .local_get 5, .i32_const 32#32, .relop .i32 .lt_u, .br_if 0, .local_get 5,
  .i32_const 4294967280#32, .binop .i32 .and, .local_tee 6, .local_get 1, .binop .i32 .add,
  .local_tee 1, .local_get 2, .relop .i32 .lt_u, .br_if 0, .block (.empty) (wf_300_s1),
  .local_get 4, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3,
  .block (.empty) (wf_300_s4), .block (.empty) (wf_300_s8), .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .i32_const 1#32, .local_set 3, .local_get 0, .local_get 1,
  .i32_const 1#32, .binop .i32 .or, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 1, .binop .i32 .add, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 0,
  .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_300_s10 : List WInstr := [.i32_const 0#32, .local_set 3,
  .block (.empty) (wf_300_s9), .local_get 3]

@[expose] def wf_300 : WFunc where
  name := "wasm_fn_299"
  typeIdx := 7
  locals := [.i32, .i32, .i32, .i32]
  body := wf_300_s10

@[expose] def wf_301_s0 : List WInstr := [.local_get 3, .local_get 4, .binop .i32 .sub,
  .i32_const 65535#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .shr_u, .local_tee 4,
  .i32_const 16#32, .local_get 4, .i32_const 16#32, .relop .i32 .gt_u, .select, .memory_grow,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 4, .memory_grow, .drop]

@[expose] def wf_301_s1 : List WInstr := [.local_get 5, .local_get 1, .binop .i32 .add,
  .local_tee 3, .i32_const 0#32, .load .i32 .w32 false ⟨2152, 2⟩, .local_tee 4,
  .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_301_s0), .i32_const 0#32, .memory_size,
  .i32_const 16#32, .binop .i32 .shl, .store .i32 .w32 ⟨2152, 2⟩]

@[expose] def wf_301_s2 : List WInstr := [.local_get 4, .local_get 1, .binop .i32 .add,
  .local_tee 6, .i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 6, .local_get 4, .local_get 5, .binop .i32 .sub, .i32_const 4294901760#32,
  .binop .i32 .add, .relop .i32 .gt_u, .br_if 2, .block (.empty) (wf_301_s1), .i32_const 0#32,
  .local_get 3, .store .i32 .w32 ⟨1728, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .local_get 5, .i32_const 1#32, .binop .i32 .or,
  .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 3, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 3,
  .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .return_]

@[expose] def wf_301_s3 : List WInstr := [.local_get 3, .local_get 0,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 1#32,
  .binop .i32 .add, .local_set 0, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_set 3,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4, .br_if 0]

@[expose] def wf_301_s4 : List WInstr := [.local_get 4, .i32_const 4294967280#32,
  .binop .i32 .add, .local_tee 4, .eqz .i32, .br_if 0, .local_get 5, .local_set 3,
  .loop (.empty) (wf_301_s3)]

@[expose] def wf_301_s5 : List WInstr := [.local_get 2, .i32_const 4294967280#32,
  .binop .i32 .and, .local_tee 4, .local_get 3, .i32_const 16#32, .local_get 3,
  .i32_const 16#32, .relop .i32 .gt_u, .select, .i32_const 15#32, .binop .i32 .add,
  .i32_const 4294967280#32, .binop .i32 .and, .i32_const 16#32, .binop .i32 .add, .local_tee 5,
  .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_301_s2), .local_get 1, .local_get 4,
  .local_get 5, .call 300, .br_if 0, .local_get 3, .call 291, .local_set 5,
  .block (.empty) (wf_301_s4), .local_get 1, .local_get 2, .call 293, .local_get 5,
  .local_set 0]

@[expose] def wf_301_s6 : List WInstr := [.block (.empty) (wf_301_s5), .local_get 0, .return_]

@[expose] def wf_301_s7 : List WInstr := [.block (.empty) (wf_301_s6), .unreachable]

@[expose] def wf_301 : WFunc where
  name := "wasm_fn_300"
  typeIdx := 3
  locals := [.i32, .i32, .i32]
  body := wf_301_s7

@[expose] def funcsS43 : List WFunc := [wf_294, wf_295, wf_296, wf_297, wf_298, wf_299, wf_300,
  wf_301]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS43
