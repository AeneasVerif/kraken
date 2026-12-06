/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S42 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS42

open LeanQbe.T.Wasm

@[expose] def wf_286_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .relop .i32 .ne, .br_if 0, .local_get 0, .local_get 1, .local_get 2,
  .call 287, .return_]

@[expose] def wf_286_s1 : List WInstr := [.block (.empty) (wf_286_s0), .local_get 0,
  .local_get 1, .local_get 2, .call 288]

@[expose] def wf_286 : WFunc where
  name := "wasm_fn_285"
  typeIdx := 5
  locals := []
  body := wf_286_s1

@[expose] def wf_287_s0 : List WInstr := [.local_get 2, .br_table [0, 1, 2, 3, 4, 5] 6]

@[expose] def wf_287_s1 : List WInstr := [.block (.empty) (wf_287_s0), .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 4, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 5, .local_get 0, .i32_const 140#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨136, 1⟩,
  .local_get 1, .i64_const 42949738496#64, .store .i64 .w64 ⟨120, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨116, 1⟩, .local_get 1, .i64_const 42949673216#64,
  .store .i64 .w64 ⟨100, 2⟩, .local_get 1, .i32_const 1#32, .store .i32 .w16 ⟨96, 1⟩,
  .local_get 1, .i64_const 42949673472#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨76, 1⟩, .local_get 1, .i64_const 42949673472#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩,
  .local_get 1, .i64_const 42949673474#64, .store .i64 .w64 ⟨40, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨36, 1⟩, .local_get 1, .i64_const 42949673473#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩,
  .local_get 1, .i64_const 42949673475#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .i32_const 140#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨8, 2⟩, .local_get 1,
  .local_get 5, .i32_const 45000#32, .local_get 5, .i32_const 45000#32, .relop .i32 .lt_u,
  .select, .local_tee 2, .store .i32 .w32 ⟨132, 2⟩, .local_get 1, .local_get 4,
  .i32_const 30000#32, .local_get 4, .i32_const 30000#32, .relop .i32 .lt_u, .select,
  .local_tee 7, .store .i32 .w32 ⟨128, 2⟩, .local_get 1, .local_get 2]

@[expose] def wf_287_s2 : List WInstr := [.store .i32 .w32 ⟨112, 2⟩, .local_get 1, .local_get 7,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 1, .local_get 5, .i32_const 90000#32, .local_get 5,
  .i32_const 90000#32, .relop .i32 .lt_u, .select, .store .i32 .w32 ⟨92, 2⟩, .local_get 1,
  .local_get 4, .i32_const 60000#32, .local_get 4, .i32_const 60000#32, .relop .i32 .lt_u,
  .select, .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 1, .local_get 7, .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .local_get 7, .store .i32 .w32 ⟨48, 2⟩, .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 7, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨12, 2⟩, .local_get 1, .local_get 7,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 6, .store .i32 .w32 ⟨4, 2⟩, .br 6]

@[expose] def wf_287_s3 : List WInstr :=
  wf_287_s1 ++ wf_287_s2

@[expose] def wf_287_s4 : List WInstr := [.block (.empty) (wf_287_s3), .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 7, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 2, .local_get 0, .i32_const 80#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨76, 1⟩,
  .local_get 1, .i64_const 42949738496#64, .store .i64 .w64 ⟨60, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩, .local_get 1, .i64_const 42949673216#64,
  .store .i64 .w64 ⟨40, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨36, 1⟩,
  .local_get 1, .i64_const 42949673473#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .i64_const 42949673475#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 80#32, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 2, .i32_const 100000#32,
  .local_get 2, .i32_const 100000#32, .relop .i32 .lt_u, .select, .local_tee 2,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 1, .local_get 7, .i32_const 150000#32, .local_get 7,
  .i32_const 150000#32, .relop .i32 .lt_u, .select, .local_tee 7, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .local_get 7,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨32, 2⟩, .local_get 1,
  .local_get 7, .store .i32 .w32 ⟨28, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 1, .local_get 7, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4]

@[expose] def wf_287_s5 : List WInstr := [.store .i32 .w32 ⟨4, 2⟩, .br 5]

@[expose] def wf_287_s6 : List WInstr :=
  wf_287_s4 ++ wf_287_s5

@[expose] def wf_287_s7 : List WInstr := [.block (.empty) (wf_287_s6), .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 2, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 7, .local_get 0, .i32_const 20#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩,
  .local_get 1, .local_get 7, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 429496795136#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 20#32, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 2, .i32_const 1500000#32,
  .local_get 2, .i32_const 1500000#32, .relop .i32 .lt_u, .select, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨4, 2⟩, .br 4]

@[expose] def wf_287_s8 : List WInstr := [.block (.empty) (wf_287_s7), .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 2, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 7, .local_get 0, .i32_const 40#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨36, 1⟩,
  .local_get 1, .i64_const 42966515712#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .i64_const 42966450176#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 7, .i32_const 100000#32,
  .local_get 7, .i32_const 100000#32, .relop .i32 .lt_u, .select, .local_tee 7,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 2, .i32_const 150000#32, .local_get 2,
  .i32_const 150000#32, .relop .i32 .lt_u, .select, .local_tee 2, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 1, .local_get 7, .store .i32 .w32 ⟨12, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨4, 2⟩, .br 3]

@[expose] def wf_287_s9 : List WInstr := [.block (.empty) (wf_287_s8), .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 7, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 2, .local_get 0, .i32_const 140#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨136, 1⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨128, 2⟩, .local_get 1,
  .i64_const 42949673472#64, .store .i64 .w64 ⟨120, 2⟩, .local_get 1, .i32_const 257#32,
  .store .i32 .w16 ⟨116, 1⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 1, .i64_const 42949673216#64, .store .i64 .w64 ⟨100, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨96, 1⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i64_const 42949738752#64, .store .i64 .w64 ⟨80, 2⟩,
  .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨76, 1⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .i64_const 42966515712#64, .store .i64 .w64 ⟨60, 2⟩,
  .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 1, .i64_const 42966450176#64, .store .i64 .w64 ⟨40, 2⟩,
  .local_get 1, .i32_const 1#32, .store .i32 .w16 ⟨36, 1⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 1, .i64_const 42949738496#64, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 42949738496#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .local_get 1, .i32_const 140#32, .binop .i32 .add, .local_tee 4]

@[expose] def wf_287_s10 : List WInstr := [.store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 7,
  .i32_const 1500000#32, .local_get 7, .i32_const 1500000#32, .relop .i32 .lt_u, .select,
  .local_tee 2, .store .i32 .w32 ⟨132, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨92, 2⟩, .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨72, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨4, 2⟩, .br 2]

@[expose] def wf_287_s11 : List WInstr :=
  wf_287_s9 ++ wf_287_s10

@[expose] def wf_287_s12 : List WInstr := [.block (.empty) (wf_287_s11), .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 7, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 2, .local_get 0, .i32_const 100#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨96, 1⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i64_const 42966515712#64,
  .store .i64 .w64 ⟨80, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨76, 1⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .i64_const 42966450176#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩,
  .local_get 1, .local_get 2, .store .i32 .w32 ⟨48, 2⟩, .local_get 1,
  .i64_const 429496795136#64, .store .i64 .w64 ⟨40, 2⟩, .local_get 1, .i32_const 257#32,
  .store .i32 .w16 ⟨36, 1⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨28, 2⟩, .local_get 1,
  .i64_const 42949673473#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 1, .i32_const 257#32,
  .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 1,
  .i64_const 42949673475#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .i32_const 100#32, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 1,
  .local_get 7, .i32_const 1500000#32, .local_get 7, .i32_const 1500000#32, .relop .i32 .lt_u,
  .select, .local_tee 2, .store .i32 .w32 ⟨92, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨52, 2⟩, .local_get 1,
  .local_get 2]

@[expose] def wf_287_s13 : List WInstr := [.store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_287_s14 : List WInstr :=
  wf_287_s12 ++ wf_287_s13

@[expose] def wf_287_s15 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨28, 0⟩, .br_if 0,
  .local_get 3, .i32_const 4000000#32, .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .i32_const 12#32,
  .binop .i32 .add, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4000000#32, .relop .i32 .lt_u, .select, .local_set 7]

@[expose] def wf_287_s16 : List WInstr := [.block (.empty) (wf_287_s14), .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .local_set 7, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 2, .block (.empty) (wf_287_s15), .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7, .local_get 0, .i32_const 100#32, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 256#32, .store .i32 .w16 ⟨96, 1⟩,
  .local_get 1, .local_get 7, .store .i32 .w32 ⟨92, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i64_const 42949673473#64, .store .i64 .w64 ⟨80, 2⟩,
  .local_get 1, .i32_const 256#32, .store .i32 .w16 ⟨76, 1⟩, .local_get 1, .local_get 7,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨68, 2⟩, .local_get 1,
  .i64_const 42949673472#64, .store .i64 .w64 ⟨60, 2⟩, .local_get 1, .i32_const 256#32,
  .store .i32 .w16 ⟨56, 1⟩, .local_get 1, .local_get 7, .store .i32 .w32 ⟨52, 2⟩, .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨48, 2⟩, .local_get 1, .i64_const 214765207552#64,
  .store .i64 .w64 ⟨40, 2⟩, .local_get 1, .i32_const 256#32, .store .i32 .w16 ⟨36, 1⟩,
  .local_get 1, .local_get 7, .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 1, .i64_const 429496795136#64, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 1, .i32_const 256#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .local_get 7,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 1, .local_get 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 1,
  .i64_const 42949738752#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .i32_const 100#32]

@[expose] def wf_287_s17 : List WInstr := [.binop .i32 .add, .local_tee 1,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_287_s18 : List WInstr :=
  wf_287_s16 ++ wf_287_s17

@[expose] def wf_287_s19 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_287_s18), .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_287 : WFunc where
  name := "wasm_fn_286"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_287_s19

@[expose] def wf_288_s0 : List Nat := [0, 1, 2, 3, 4, 5, 6]

@[expose] def wf_288_s1 : List WInstr := [.local_get 2, .br_table wf_288_s0 7]

@[expose] def wf_288_s2 : List WInstr := [.block (.empty) (wf_288_s1), .local_get 0,
  .i32_const 120#32, .call 289, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i32_const 257#32, .store .i32 .w16 ⟨116, 1⟩, .local_get 4, .i64_const 42966515712#64,
  .store .i64 .w64 ⟨100, 2⟩, .local_get 4, .i32_const 257#32, .store .i32 .w16 ⟨96, 1⟩,
  .local_get 4, .i64_const 42949738496#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 4,
  .i32_const 257#32, .store .i32 .w16 ⟨76, 1⟩, .local_get 4, .i64_const 42949673216#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 4, .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩,
  .local_get 4, .i64_const 42949673472#64, .store .i64 .w64 ⟨40, 2⟩, .local_get 4,
  .i32_const 257#32, .store .i32 .w16 ⟨36, 1⟩, .local_get 4, .i64_const 42949673474#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 4, .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩,
  .local_get 4, .i64_const 42949673473#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 4,
  .i32_const 120#32, .binop .i32 .add, .local_tee 2, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .local_get 3, .i32_const 90000#32, .local_get 3, .i32_const 90000#32, .relop .i32 .lt_u,
  .select, .local_tee 3, .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .local_get 1,
  .i32_const 100000#32, .local_get 1, .i32_const 100000#32, .relop .i32 .lt_u, .select,
  .local_tee 1, .store .i32 .w32 ⟨108, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 4, .local_get 1, .store .i32 .w32 ⟨88, 2⟩, .local_get 4, .local_get 3,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨68, 2⟩, .local_get 4,
  .local_get 3]

@[expose] def wf_288_s3 : List WInstr := [.store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨32, 2⟩, .local_get 4,
  .local_get 1, .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 4, .local_get 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨4, 2⟩, .return_]

@[expose] def wf_288_s4 : List WInstr :=
  wf_288_s2 ++ wf_288_s3

@[expose] def wf_288_s5 : List WInstr := [.block (.empty) (wf_288_s4), .local_get 0,
  .i32_const 100#32, .call 289, .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨96, 1⟩, .local_get 1, .local_get 5,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 1, .local_get 6, .store .i32 .w32 ⟨88, 2⟩, .local_get 1,
  .i64_const 42949738496#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 1, .i32_const 257#32,
  .store .i32 .w16 ⟨76, 1⟩, .local_get 1, .local_get 5, .store .i32 .w32 ⟨72, 2⟩, .local_get 1,
  .local_get 6, .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .i64_const 42949673472#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩,
  .local_get 1, .local_get 5, .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .local_get 6,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 1, .i64_const 42949673216#64, .store .i64 .w64 ⟨40, 2⟩,
  .local_get 1, .i32_const 257#32, .store .i32 .w16 ⟨36, 1⟩, .local_get 1, .local_get 5,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 6, .store .i32 .w32 ⟨28, 2⟩, .local_get 1,
  .i64_const 42949673474#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 1, .i32_const 257#32,
  .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .local_get 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 1,
  .local_get 6, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 42949673473#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 100#32, .binop .i32 .add,
  .local_tee 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨4, 2⟩,
  .return_]

@[expose] def wf_288_s6 : List WInstr := [.block (.empty) (wf_288_s5), .local_get 0,
  .i32_const 20#32, .call 289, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 3,
  .i64_const 429496795136#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_tee 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .return_]

@[expose] def wf_288_s7 : List WInstr := [.block (.empty) (wf_288_s6), .local_get 0,
  .i32_const 40#32, .call 289, .local_tee 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .i32_const 257#32, .store .i32 .w16 ⟨36, 1⟩, .local_get 1, .local_get 5,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 6, .store .i32 .w32 ⟨28, 2⟩, .local_get 1,
  .i64_const 42966515712#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 1, .i32_const 257#32,
  .store .i32 .w16 ⟨16, 1⟩, .local_get 1, .local_get 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 1,
  .local_get 6, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 42966450176#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .local_tee 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨4, 2⟩,
  .return_]

@[expose] def wf_288_s8 : List WInstr := [.block (.empty) (wf_288_s7), .local_get 0,
  .i32_const 160#32, .call 289, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨156, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨152, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 3, .i64_const 42966515712#64, .store .i64 .w64 ⟨140, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨136, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 3, .i64_const 42966450176#64, .store .i64 .w64 ⟨120, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨116, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 3, .i64_const 42949739008#64, .store .i64 .w64 ⟨100, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨96, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨88, 2⟩, .local_get 3,
  .i64_const 42949738496#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 3, .i32_const 257#32,
  .store .i32 .w16 ⟨76, 1⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨72, 2⟩, .local_get 3,
  .local_get 1, .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .i64_const 42949673472#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 3, .i32_const 257#32, .store .i32 .w16 ⟨56, 1⟩,
  .local_get 3, .local_get 4, .store .i32 .w32 ⟨52, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 3, .i64_const 42949673216#64, .store .i64 .w64 ⟨40, 2⟩,
  .local_get 3, .i32_const 257#32]

@[expose] def wf_288_s9 : List WInstr := [.store .i32 .w16 ⟨36, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨28, 2⟩, .local_get 3,
  .i64_const 42949673474#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 3, .i32_const 257#32,
  .store .i32 .w16 ⟨16, 1⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨12, 2⟩, .local_get 3,
  .local_get 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .i64_const 42949673473#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 3, .i32_const 160#32, .binop .i32 .add,
  .local_tee 1, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨4, 2⟩,
  .return_]

@[expose] def wf_288_s10 : List WInstr :=
  wf_288_s8 ++ wf_288_s9

@[expose] def wf_288_s11 : List WInstr := [.block (.empty) (wf_288_s10), .local_get 0,
  .i32_const 180#32, .call 289, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨176, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨172, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨168, 2⟩,
  .local_get 3, .i64_const 42966515712#64, .store .i64 .w64 ⟨160, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨156, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨152, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 3, .i64_const 42966450176#64, .store .i64 .w64 ⟨140, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨136, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 3, .i64_const 429496795136#64, .store .i64 .w64 ⟨120, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨116, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 3, .i64_const 42949739008#64, .store .i64 .w64 ⟨100, 2⟩, .local_get 3,
  .i32_const 257#32, .store .i32 .w16 ⟨96, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨88, 2⟩, .local_get 3,
  .i64_const 42949738496#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 3, .i32_const 257#32,
  .store .i32 .w16 ⟨76, 1⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨72, 2⟩, .local_get 3,
  .local_get 1, .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .i64_const 42949673472#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 3, .i32_const 257#32]

@[expose] def wf_288_s12 : List WInstr := [.store .i32 .w16 ⟨56, 1⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨48, 2⟩, .local_get 3,
  .i64_const 42949673216#64, .store .i64 .w64 ⟨40, 2⟩, .local_get 3, .i32_const 257#32,
  .store .i32 .w16 ⟨36, 1⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨32, 2⟩, .local_get 3,
  .local_get 1, .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .i64_const 42949673474#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 3, .i32_const 257#32, .store .i32 .w16 ⟨16, 1⟩,
  .local_get 3, .local_get 4, .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .i64_const 42949673473#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .local_get 3, .i32_const 180#32, .binop .i32 .add, .local_tee 1,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨4, 2⟩, .return_]

@[expose] def wf_288_s13 : List WInstr :=
  wf_288_s11 ++ wf_288_s12

@[expose] def wf_288_s14 : List WInstr := [.block (.empty) (wf_288_s13), .local_get 0,
  .i32_const 120#32, .call 289, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i32_const 256#32, .store .i32 .w16 ⟨116, 1⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 4, .i64_const 42966515712#64, .store .i64 .w64 ⟨100, 2⟩,
  .local_get 4, .i32_const 256#32, .store .i32 .w16 ⟨96, 1⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 4, .i64_const 429496795136#64, .store .i64 .w64 ⟨80, 2⟩,
  .local_get 4, .i32_const 256#32, .store .i32 .w16 ⟨76, 1⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .i64_const 42949738496#64, .store .i64 .w64 ⟨60, 2⟩,
  .local_get 4, .i32_const 256#32, .store .i32 .w16 ⟨56, 1⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .i64_const 42949673472#64, .store .i64 .w64 ⟨40, 2⟩,
  .local_get 4, .i32_const 256#32, .store .i32 .w16 ⟨36, 1⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .i64_const 42949673474#64, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 4, .i32_const 256#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .i64_const 42949673473#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .i32_const 120#32, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 3, .i32_const 4000000#32, .local_get 3,
  .i32_const 4000000#32, .relop .i32 .gt_u, .select, .local_tee 1, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 4, .local_get 1, .store .i32 .w32 ⟨92, 2⟩, .local_get 4, .local_get 1]

@[expose] def wf_288_s15 : List WInstr := [.store .i32 .w32 ⟨72, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨32, 2⟩, .local_get 4,
  .local_get 1, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨4, 2⟩,
  .return_]

@[expose] def wf_288_s16 : List WInstr :=
  wf_288_s14 ++ wf_288_s15

@[expose] def wf_288_s17 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 3, .i32_const 1500000#32, .local_get 3, .i32_const 1500000#32, .relop .i32 .lt_u,
  .select, .local_set 4, .local_get 3, .i32_const 100000#32, .local_get 3, .i32_const 100000#32,
  .relop .i32 .lt_u, .select, .local_set 5, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 1, .i32_const 150000#32, .local_get 1, .i32_const 150000#32, .relop .i32 .lt_u,
  .select, .local_set 6, .block (.empty) (wf_288_s16), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_288 : WFunc where
  name := "wasm_fn_287"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32]
  body := wf_288_s17

@[expose] def wf_289_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_289_s1 : List WInstr := [.block (.empty) (wf_289_s0), .local_get 2,
  .i32_const 2080#32, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_289_s2 : List WInstr := [.i32_const 0#32, .local_get 0,
  .i32_const 4294967295#32, .binop .i32 .add, .i32_const 4#32, .binop .i32 .shr_u, .local_get 0,
  .i32_const 17#32, .relop .i32 .lt_u, .select, .local_tee 1, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 2, .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 0, .eqz .i32, .br_if 0,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .br_if 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .block (.empty) (wf_289_s1), .local_get 3, .eqz .i32, .br_if 2, .local_get 3,
  .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .return_]

@[expose] def wf_289_s3 : List WInstr := [.local_get 0, .i32_const 256#32, .relop .i32 .gt_u,
  .br_if 0, .block (.empty) (wf_289_s2), .local_get 1, .call 290, .return_]

@[expose] def wf_289_s4 : List WInstr := [.block (.empty) (wf_289_s3), .local_get 0, .call 291,
  .local_set 1]

@[expose] def wf_289_s5 : List WInstr := [.block (.empty) (wf_289_s4), .local_get 1]

@[expose] def wf_289 : WFunc where
  name := "wasm_fn_288"
  typeIdx := 1
  locals := [.i32, .i32, .i32]
  body := wf_289_s5

@[expose] def wf_290_s0 : List WInstr := [.i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩,
  .br_if 0, .i32_const 0#32, .call 302]

@[expose] def wf_290_s1 : List WInstr := [.local_get 4, .local_get 8, .binop .i32 .add,
  .local_tee 11, .i32_const 80#32, .binop .i32 .add, .local_tee 12, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .i32_const 76#32, .binop .i32 .add, .local_get 2,
  .local_get 8, .binop .i32 .add, .i32_const 72#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 11, .i32_const 72#32, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 10, .i32_const 1#32, .binop .i32 .add, .local_set 10, .local_get 12, .local_set 9,
  .local_get 6, .local_get 8, .local_get 5, .binop .i32 .add, .local_tee 8, .binop .i32 .add,
  .local_get 7, .relop .i32 .le_u, .br_if 0]

@[expose] def wf_290_s2 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_290_s3 : List WInstr := [.local_get 2, .local_get 1, .binop .i32 .add,
  .local_tee 4, .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_tee 5,
  .binop .i32 .add, .i32_const 64#32, .binop .i32 .add, .local_tee 6, .local_get 1,
  .i32_const 65520#32, .binop .i32 .add, .local_tee 7, .relop .i32 .gt_u, .br_if 0,
  .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 9, .i32_const 1#32, .local_set 10,
  .loop (.empty) (wf_290_s1), .local_get 1, .local_get 10, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 1, .i32_const 1#32, .store .i32 .w32 ⟨12, 2⟩, .local_get 1, .local_get 1,
  .local_get 8, .binop .i32 .add, .i32_const 48#32, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩,
  .i32_const 4294967248#32, .local_get 1, .binop .i32 .sub, .local_get 8, .relop .i32 .eq,
  .br_if 1, .local_get 1, .local_get 0, .i32_const 2#32, .binop .i32 .shl, .local_tee 11,
  .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 8, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .i32_const 2080#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_290_s2), .local_get 11, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_290_s4 : List WInstr := [.block (.empty) (wf_290_s3), .local_get 1,
  .i32_const 1#32, .store .i32 .w32 ⟨16, 2⟩, .local_get 1, .i64_const 4294967296#64,
  .store .i64 .w64 ⟨8, 2⟩]

@[expose] def wf_290_s5 : List WInstr := [.block (.empty) (wf_290_s0), .i32_const 65520#32,
  .call 291, .local_tee 1, .local_get 0, .store .i32 .w32 ⟨20, 2⟩, .local_get 1,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 44#32, .binop .i32 .add,
  .i32_const 40#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .local_get 0, .i32_const 4#32, .binop .i32 .shl, .local_tee 2, .i32_const 2147483649#32,
  .binop .i32 .or, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_290_s4),
  .local_get 1, .i32_const 48#32, .binop .i32 .add]

@[expose] def wf_290 : WFunc where
  name := "wasm_fn_289"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_290_s5

@[expose] def wf_291_s0 : List WInstr := [.i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩,
  .br_if 0, .i32_const 0#32, .call 302]

@[expose] def wf_291_s1 : List WInstr := [.local_get 0, .i32_const 16#32, .local_get 0,
  .i32_const 16#32, .relop .i32 .gt_u, .select, .local_tee 0, .i32_const 15#32,
  .binop .i32 .add, .local_tee 1, .i32_const 2147483632#32, .binop .i32 .and, .local_tee 2,
  .i32_const 128#32, .relop .i32 .gt_u, .br_if 0, .local_get 0, .i32_const 4294967295#32,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .shr_u, .local_set 3, .br 1]

@[expose] def wf_291_s2 : List WInstr := [.block (.empty) (wf_291_s1), .i32_const 32#32,
  .local_get 1, .i32_const 15#32, .binop .i32 .or, .unop .i32 .clz, .binop .i32 .sub,
  .local_set 3]

@[expose] def wf_291_s3 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 7, .relop .i32 .ge_u, .br_if 1]

@[expose] def wf_291_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4294967280#32, .binop .i32 .and, .local_tee 8, .local_get 2, .relop .i32 .le_u,
  .br_if 0, .block (.empty) (wf_291_s3), .local_get 8, .local_set 7, .local_get 0, .local_set 6,
  .local_get 8, .local_get 4, .relop .i32 .ne, .br_if 0, .local_get 0, .local_set 6,
  .local_get 4, .local_set 7, .br 3]

@[expose] def wf_291_s5 : List WInstr := [.local_get 0, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 63#32, .relop .i32 .lt_u, .local_set 8, .local_get 1, .i32_const 1#32,
  .binop .i32 .add, .local_set 1, .local_get 8, .br_if 1]

@[expose] def wf_291_s6 : List WInstr := [.block (.empty) (wf_291_s4),
  .block (.empty) (wf_291_s5)]

@[expose] def wf_291_s7 : List WInstr := [.i32_const 0#32, .load .i32 .w32 false ⟨1940, 2⟩,
  .local_tee 5, .local_get 3, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and, .eqz .i32,
  .br_if 0, .local_get 3, .i32_const 2#32, .binop .i32 .shl, .load .i32 .w32 false ⟨1952, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 6, .i32_const 0#32,
  .local_set 7, .i32_const 0#32, .local_set 1, .loop (.empty) (wf_291_s6), .local_get 6,
  .br_if 1]

@[expose] def wf_291_s8 : List WInstr := [.block (.empty) (wf_291_s7), .local_get 3,
  .i32_const 30#32, .relop .i32 .gt_u, .br_if 1, .local_get 5, .i32_const 4294967294#32,
  .local_get 3, .binop .i32 .shl, .binop .i32 .and, .local_tee 0, .eqz .i32, .br_if 1,
  .local_get 0, .unop .i32 .ctz, .i32_const 2#32, .binop .i32 .shl,
  .load .i32 .w32 false ⟨1952, 2⟩, .local_tee 6, .eqz .i32, .br_if 1, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967280#32, .binop .i32 .and, .local_set 7]

@[expose] def wf_291_s9 : List WInstr := [.local_get 7, .i32_const 144#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 7, .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .shr_u, .local_set 2, .br 1]

@[expose] def wf_291_s10 : List WInstr := [.block (.empty) (wf_291_s9), .i32_const 32#32,
  .local_get 7, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 0,
  .binop .i32 .sub, .i32_const 31#32, .local_get 0, .select, .local_set 2]

@[expose] def wf_291_s11 : List WInstr := [.local_get 6, .i32_const 8#32, .binop .i32 .add,
  .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .br_if 0, .local_get 2,
  .i32_const 2#32, .binop .i32 .shl, .local_get 0, .store .i32 .w32 ⟨1952, 2⟩, .local_get 0,
  .br_if 1, .i32_const 0#32, .local_get 5, .i32_const 4294967294#32, .local_get 2,
  .binop .i32 .rotl, .binop .i32 .and, .store .i32 .w32 ⟨1940, 2⟩, .br 2]

@[expose] def wf_291_s12 : List WInstr := [.block (.empty) (wf_291_s11), .local_get 1,
  .i32_const 12#32, .binop .i32 .add, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .eqz .i32, .br_if 1]

@[expose] def wf_291_s13 : List WInstr := [.block (.empty) (wf_291_s12), .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_291_s14 : List WInstr := [.local_get 1, .i32_const 144#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 1, .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .shr_u, .local_set 1, .br 1]

@[expose] def wf_291_s15 : List WInstr := [.block (.empty) (wf_291_s14), .i32_const 32#32,
  .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 1,
  .binop .i32 .sub, .i32_const 31#32, .local_get 1, .select, .local_set 1]

@[expose] def wf_291_s16 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_get 0, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_291_s17 : List WInstr := [.local_get 7, .local_get 4, .binop .i32 .sub,
  .local_tee 1, .i32_const 32#32, .relop .i32 .lt_u, .br_if 0, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 6, .local_get 4, .i32_const 1#32, .binop .i32 .or,
  .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 4, .binop .i32 .add,
  .local_tee 0, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 0,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 4, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7, .binop .i32 .add,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 2, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_291_s15), .local_get 0, .i32_const 12#32, .binop .i32 .add, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .load .i32 .w32 false ⟨1952, 2⟩,
  .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 1952#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_291_s16), .local_get 6, .local_get 0,
  .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .i32_const 0#32, .load .i32 .w32 false ⟨1940, 2⟩,
  .i32_const 1#32, .local_get 1, .binop .i32 .shl, .binop .i32 .or, .store .i32 .w32 ⟨1940, 2⟩,
  .local_get 8, .return_]

@[expose] def wf_291_s18 : List WInstr := [.block (.empty) (wf_291_s8),
  .block (.empty) (wf_291_s10), .local_get 6, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 0, .block (.empty) (wf_291_s13),
  .block (.empty) (wf_291_s17), .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 6, .local_get 7, .i32_const 1#32, .binop .i32 .or, .local_tee 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7, .binop .i32 .add,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 1, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .return_]

@[expose] def wf_291_s19 : List WInstr := [.local_get 1, .local_get 8, .binop .i32 .sub,
  .i32_const 65535#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .shr_u, .local_tee 8,
  .i32_const 16#32, .local_get 8, .i32_const 16#32, .relop .i32 .gt_u, .select, .memory_grow,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 8, .memory_grow, .drop]

@[expose] def wf_291_s20 : List WInstr := [.local_get 0, .local_get 4, .binop .i32 .add,
  .local_tee 1, .i32_const 0#32, .load .i32 .w32 false ⟨2152, 2⟩, .local_tee 8,
  .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_291_s19), .i32_const 0#32, .memory_size,
  .i32_const 16#32, .binop .i32 .shl, .store .i32 .w32 ⟨2152, 2⟩]

@[expose] def wf_291_s21 : List WInstr := [.local_get 0, .i32_const 2147418113#32,
  .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_291_s2), .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_set 4, .block (.empty) (wf_291_s18), .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .local_tee 0, .i32_const 4294901744#32, .local_get 2,
  .binop .i32 .sub, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_291_s20), .i32_const 0#32,
  .local_get 1, .store .i32 .w32 ⟨1728, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .i32_const 1#32, .binop .i32 .or,
  .local_tee 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 1, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add,
  .return_]

@[expose] def wf_291_s22 : List WInstr := [.block (.empty) (wf_291_s0),
  .block (.empty) (wf_291_s21), .unreachable]

@[expose] def wf_291 : WFunc where
  name := "wasm_fn_290"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_291_s22

@[expose] def wf_292_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .local_get 0, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_292_s1 : List WInstr := [.block (.empty) (wf_292_s0), .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .local_get 0, .store .i32 .w32 ⟨2080, 2⟩]

@[expose] def wf_292_s2 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 0, .block (.empty) (wf_292_s1), .local_get 0,
  .eqz .i32, .br_if 0, .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_292_s3 : List WInstr := [.local_get 0, .br_if 0, .block (.empty) (wf_292_s2),
  .local_get 1, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 0, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .call 293, .return_]

@[expose] def wf_292_s4 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_292_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 1,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .local_tee 1, .local_get 2,
  .relop .i32 .lt_u, .br_if 1, .local_get 3, .i32_const 4#32, .binop .i32 .shr_u,
  .i32_const 15#32, .binop .i32 .and, .local_set 3, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .local_get 0, .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 0,
  .store .i32 .w32 ⟨12, 2⟩, .block (.empty) (wf_292_s3), .local_get 2, .br_if 1, .local_get 1,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_tee 2,
  .load .i32 .w32 false ⟨2080, 2⟩, .local_tee 0, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 2080#32, .binop .i32 .add,
  .local_set 2, .block (.empty) (wf_292_s4), .local_get 2, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_292_s6 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 8#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 1, .i32_const 0#32, .load .i32 .w32 false ⟨1732, 2⟩,
  .local_tee 2, .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_292_s5),
  .local_get 1, .local_get 3, .call 293]

@[expose] def wf_292_s7 : List WInstr := [.block (.empty) (wf_292_s6)]

@[expose] def wf_292 : WFunc where
  name := "wasm_fn_291"
  typeIdx := 8
  locals := [.i32, .i32, .i32]
  body := wf_292_s7

@[expose] def wf_293_s0 : List WInstr := [.local_get 0, .i32_const 0#32,
  .load .i32 .w32 false ⟨1732, 2⟩, .local_tee 3, .relop .i32 .gt_u, .br_if 0, .local_get 0,
  .local_set 1, .br 1]

@[expose] def wf_293_s1 : List WInstr := [.local_get 0, .i32_const 4294967288#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 1#32,
  .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 0, .local_set 1, .br 1]

@[expose] def wf_293_s2 : List WInstr := [.local_get 4, .i32_const 32#32, .relop .i32 .ge_u,
  .br_if 0, .local_get 0, .local_set 1, .br 1]

@[expose] def wf_293_s3 : List WInstr := [.local_get 0, .local_get 4, .i32_const 4294967280#32,
  .binop .i32 .and, .local_tee 5, .binop .i32 .sub, .local_tee 1, .local_get 3,
  .relop .i32 .ge_u, .br_if 0, .local_get 0, .local_set 1, .br 1]

@[expose] def wf_293_s4 : List WInstr := [.local_get 5, .i32_const 144#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 4, .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .shr_u, .local_set 4, .br 1]

@[expose] def wf_293_s5 : List WInstr := [.block (.empty) (wf_293_s4), .i32_const 32#32,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 0,
  .binop .i32 .sub, .i32_const 31#32, .local_get 0, .select, .local_set 4]

@[expose] def wf_293_s6 : List WInstr := [.local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .br_if 0, .local_get 4, .i32_const 2#32,
  .binop .i32 .shl, .local_get 0, .store .i32 .w32 ⟨1952, 2⟩, .local_get 0, .br_if 1,
  .i32_const 0#32, .i32_const 0#32, .load .i32 .w32 false ⟨1940, 2⟩, .i32_const 4294967294#32,
  .local_get 4, .binop .i32 .rotl, .binop .i32 .and, .store .i32 .w32 ⟨1940, 2⟩, .br 2]

@[expose] def wf_293_s7 : List WInstr := [.block (.empty) (wf_293_s6), .local_get 3,
  .i32_const 12#32, .binop .i32 .add, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .eqz .i32, .br_if 1]

@[expose] def wf_293_s8 : List WInstr := [.block (.empty) (wf_293_s7), .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_293_s9 : List WInstr := [.block (.empty) (wf_293_s0),
  .block (.empty) (wf_293_s1), .block (.empty) (wf_293_s2), .block (.empty) (wf_293_s3),
  .block (.empty) (wf_293_s5), .local_get 1, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 0, .block (.empty) (wf_293_s8), .local_get 5,
  .local_get 2, .binop .i32 .add, .local_set 2]

@[expose] def wf_293_s10 : List WInstr := [.local_get 4, .i32_const 4294967280#32,
  .binop .i32 .and, .local_tee 5, .i32_const 144#32, .relop .i32 .gt_u, .br_if 0, .local_get 4,
  .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32, .binop .i32 .shr_u, .local_set 6,
  .br 1]

@[expose] def wf_293_s11 : List WInstr := [.block (.empty) (wf_293_s10), .i32_const 32#32,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 4,
  .binop .i32 .sub, .i32_const 31#32, .local_get 4, .select, .local_set 6]

@[expose] def wf_293_s12 : List WInstr := [.local_get 0, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shl, .local_get 4, .store .i32 .w32 ⟨1952, 2⟩, .local_get 4, .br_if 1,
  .i32_const 0#32, .i32_const 0#32, .load .i32 .w32 false ⟨1940, 2⟩, .i32_const 4294967294#32,
  .local_get 6, .binop .i32 .rotl, .binop .i32 .and, .store .i32 .w32 ⟨1940, 2⟩, .br 2]

@[expose] def wf_293_s13 : List WInstr := [.block (.empty) (wf_293_s12), .local_get 0,
  .i32_const 12#32, .binop .i32 .add, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .eqz .i32, .br_if 1]

@[expose] def wf_293_s14 : List WInstr := [.block (.empty) (wf_293_s13), .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .local_get 0, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32,
  .load .i32 .w32 false ⟨1728, 2⟩, .local_set 3]

@[expose] def wf_293_s15 : List WInstr := [.local_get 1, .local_get 2, .binop .i32 .add,
  .local_tee 0, .i32_const 0#32, .load .i32 .w32 false ⟨1728, 2⟩, .local_tee 3,
  .relop .i32 .ge_u, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .i32_const 32#32, .relop .i32 .lt_u, .br_if 0, .local_get 4, .i32_const 1#32,
  .binop .i32 .and, .br_if 0, .block (.empty) (wf_293_s11), .local_get 0, .i32_const 12#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .block (.empty) (wf_293_s14),
  .local_get 5, .local_get 2, .binop .i32 .add, .local_tee 2, .local_get 1, .binop .i32 .add,
  .local_set 0]

@[expose] def wf_293_s16 : List WInstr := [.local_get 0, .local_get 3, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_get 1, .store .i32 .w32 ⟨1728, 2⟩, .return_]

@[expose] def wf_293_s17 : List WInstr := [.local_get 2, .i32_const 144#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 2, .i32_const 4294967264#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .shr_u, .local_set 0, .br 1]

@[expose] def wf_293_s18 : List WInstr := [.block (.empty) (wf_293_s17), .i32_const 32#32,
  .local_get 2, .i32_const 4294967295#32, .binop .i32 .add, .unop .i32 .clz, .local_tee 0,
  .binop .i32 .sub, .i32_const 31#32, .local_get 0, .select, .local_set 0]

@[expose] def wf_293_s19 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_293_s20 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 1, .i32_const 32#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 1, .i32_const 4294967280#32, .binop .i32 .and, .local_set 2,
  .block (.empty) (wf_293_s9), .block (.empty) (wf_293_s15), .block (.empty) (wf_293_s16),
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 4294967288#32, .binop .i32 .add,
  .local_tee 0, .i32_const 0#32, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_293_s18), .local_get 1, .i32_const 12#32,
  .binop .i32 .add, .local_get 0, .i32_const 2#32, .binop .i32 .shl, .local_tee 3,
  .load .i32 .w32 false ⟨1952, 2⟩, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 1952#32, .binop .i32 .add, .local_set 3, .block (.empty) (wf_293_s19),
  .local_get 3, .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .i32_const 0#32,
  .load .i32 .w32 false ⟨1940, 2⟩, .i32_const 1#32, .local_get 0, .binop .i32 .shl,
  .binop .i32 .or, .store .i32 .w32 ⟨1940, 2⟩]

@[expose] def wf_293_s21 : List WInstr := [.block (.empty) (wf_293_s20)]

@[expose] def wf_293 : WFunc where
  name := "wasm_fn_292"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_293_s21

@[expose] def funcsS42 : List WFunc := [wf_286, wf_287, wf_288, wf_289, wf_290, wf_291, wf_292,
  wf_293]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS42
