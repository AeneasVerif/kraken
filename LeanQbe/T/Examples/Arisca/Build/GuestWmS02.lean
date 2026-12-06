/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S02 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS02

open LeanQbe.T.Wasm

@[expose] def wf_16_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .br_if 0, .local_get 0, .local_get 1, .call 17, .drop, .br 1]

@[expose] def wf_16_s1 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_16_s2 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_16_s3 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_16_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_16_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_16_s6 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_16_s7 : List WInstr := [.local_get 3, .i32_const 8#32, .binop .i32 .add,
  .local_get 0, .local_get 2, .load .i32 .w8 false ⟨0, 0⟩, .call 18, .local_get 0, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .call 19, .drop, .block (.empty) (wf_16_s1),
  .block (.empty) (wf_16_s2), .block (.empty) (wf_16_s3), .block (.empty) (wf_16_s4),
  .block (.empty) (wf_16_s5), .block (.empty) (wf_16_s6), .local_get 2, .i32_const 1#32,
  .binop .i32 .add, .local_set 2, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 1, .br_if 0]

@[expose] def wf_16_s8 : List WInstr := [.block (.empty) (wf_16_s0), .local_get 0, .local_get 1,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .load .i32 .w8 false ⟨0, 0⟩,
  .call 18, .local_get 4, .i32_const 1#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .add, .local_set 1, .local_get 2, .i32_const 1#32,
  .binop .i32 .add, .local_set 2, .loop (.empty) (wf_16_s7)]

@[expose] def wf_16_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 3, .local_set 5, .i32_const 1020#32,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_16_s8), .local_get 3,
  .i32_const 80#32, .binop .i32 .add, .local_set 5, .i32_const 1020#32, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_16 : WFunc where
  name := "wasm_fn_15"
  typeIdx := 5
  locals := [.i32, .i32, .i32]
  body := wf_16_s9

@[expose] def wf_17_s0 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_17_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 3, .binop .i32 .sub, .local_tee 2, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .local_get 2, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_17_s0), .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_17_s2 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_17_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 3, .binop .i32 .sub, .local_tee 2, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 4, .local_get 2, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨20, 2⟩, .block (.empty) (wf_17_s2), .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_17_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_17_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 3, .binop .i32 .sub, .local_tee 2, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 4, .local_get 2, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨32, 2⟩, .block (.empty) (wf_17_s4), .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_17_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_17_s7 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 3, .binop .i32 .sub, .local_tee 2, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 4, .local_get 2, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨44, 2⟩, .block (.empty) (wf_17_s6), .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨40, 2⟩]

@[expose] def wf_17_s8 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 3, .local_get 2, .memory_copy]

@[expose] def wf_17_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 3, .binop .i32 .sub, .local_tee 2, .call 289,
  .local_tee 4, .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 0, .local_get 4, .local_get 2, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨56, 2⟩, .block (.empty) (wf_17_s8), .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_17_s10 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 2,
  .local_get 4, .local_get 1, .memory_copy]

@[expose] def wf_17_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨60, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 2, .local_get 4, .binop .i32 .sub, .local_tee 1, .call 289,
  .local_tee 2, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 0, .local_get 2, .local_get 1, .binop .i32 .add, .local_tee 3,
  .store .i32 .w32 ⟨68, 2⟩, .block (.empty) (wf_17_s10), .local_get 0, .local_get 3,
  .store .i32 .w32 ⟨64, 2⟩]

@[expose] def wf_17_s12 : List WInstr := [.local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩,
  .block (.empty) (wf_17_s1), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨12, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨20, 2⟩, .block (.empty) (wf_17_s3),
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨24, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨32, 2⟩, .block (.empty) (wf_17_s5), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨36, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨44, 2⟩,
  .block (.empty) (wf_17_s7), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨48, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .block (.empty) (wf_17_s9),
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨60, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨68, 2⟩, .block (.empty) (wf_17_s11), .local_get 0]

@[expose] def wf_17 : WFunc where
  name := "wasm_fn_16"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32]
  body := wf_17_s12

@[expose] def wf_18_s0 : List WInstr := [.local_get 2, .br_table [0, 1, 2, 3, 4, 5] 6]

@[expose] def wf_18_s1 : List WInstr := [.block (.empty) (wf_18_s0), .local_get 0, .local_get 1,
  .i32_const 20#32, .i32_const 0#32, .i32_const 0#32, .local_set 4, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .call 20, .i32_const 1020#32, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_18_s2 : List WInstr := [.block (.empty) (wf_18_s1), .local_get 0, .local_get 1,
  .i32_const 64#32, .i32_const 1#32, .i32_const 0#32, .local_set 4, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .call 20, .i32_const 1020#32, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_18_s3 : List WInstr := [.block (.empty) (wf_18_s2), .local_get 0, .local_get 1,
  .i32_const 32#32, .i32_const 1#32, .i32_const 1#32, .local_set 4, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .call 20, .i32_const 1020#32, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_18_s4 : List WInstr := [.block (.empty) (wf_18_s3), .local_get 0, .local_get 1,
  .i32_const 2#32, .call 21, .return_]

@[expose] def wf_18_s5 : List WInstr := [.block (.empty) (wf_18_s4), .local_get 0, .local_get 1,
  .i32_const 3#32, .call 21, .return_]

@[expose] def wf_18_s6 : List WInstr := [.block (.empty) (wf_18_s5), .local_get 0, .local_get 1,
  .i32_const 0#32, .call 21, .return_]

@[expose] def wf_18_s7 : List WInstr := [.block (.empty) (wf_18_s6), .local_get 0, .local_get 1,
  .call 17, .drop]

@[expose] def wf_18 : WFunc where
  name := "wasm_fn_17"
  typeIdx := 5
  locals := [.i32, .i32]
  body := wf_18_s7

@[expose] def wf_19_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_19_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_19_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_19_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_19_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_19_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_19_s6 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_19_s0), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 1,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_19_s1), .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨20, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨12, 2⟩, .block (.empty) (wf_19_s2), .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨32, 2⟩, .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨24, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨24, 2⟩,
  .block (.empty) (wf_19_s3), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨44, 2⟩,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨36, 2⟩,
  .store .i64 .w64 ⟨36, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨36, 2⟩, .block (.empty) (wf_19_s4),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨48, 2⟩, .store .i64 .w64 ⟨48, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨48, 2⟩, .block (.empty) (wf_19_s5)]

@[expose] def wf_19_s7 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨60, 2⟩, .store .i64 .w64 ⟨60, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨60, 2⟩]

@[expose] def wf_19_s8 : List WInstr :=
  wf_19_s6 ++ wf_19_s7

@[expose] def wf_19_s9 : List WInstr := [.block (.empty) (wf_19_s8), .local_get 0]

@[expose] def wf_19 : WFunc where
  name := "wasm_fn_18"
  typeIdx := 6
  locals := [.i32]
  body := wf_19_s9

@[expose] def wf_20_s0 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .eq,
  .local_tee 9, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 10, .i32_const 0#32,
  .local_set 7, .br 1]

@[expose] def wf_20_s1 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_20_s2 : List WInstr := [.block (.empty) (wf_20_s0), .local_get 8, .call 289,
  .local_set 7, .block (.empty) (wf_20_s1), .local_get 7, .local_get 8, .binop .i32 .add,
  .local_set 10]

@[expose] def wf_20_s3 : List WInstr := [.local_get 7, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_tee 6, .local_get 11, .relop .i32 .ne, .br_if 0]

@[expose] def wf_20_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨40, 2⟩, .local_tee 11, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_20_s3)]

@[expose] def wf_20_s5 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_20_s6 : List WInstr := [.local_get 9, .br_if 0, .local_get 5, .local_get 8,
  .call 289, .local_tee 6, .store .i32 .w32 ⟨96, 2⟩, .local_get 5, .local_get 6, .local_get 8,
  .binop .i32 .add, .local_tee 11, .store .i32 .w32 ⟨104, 2⟩, .block (.empty) (wf_20_s5),
  .local_get 5, .local_get 11, .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_20_s7 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 8,
  .i32_const 0#32, .local_get 11, .memory_fill]

@[expose] def wf_20_s8 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 11, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .local_get 5, .local_get 11, .local_get 8, .binop .i32 .sub, .i32_const 24#32,
  .binop .i32 .div_s, .i32_const 2#32, .binop .i32 .shl, .local_tee 11, .call 289, .local_tee 8,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 5, .local_get 8, .local_get 11, .binop .i32 .add,
  .local_tee 3, .store .i32 .w32 ⟨56, 2⟩, .block (.empty) (wf_20_s7), .local_get 5,
  .local_get 3, .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_20_s9 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 1,
  .local_get 5, .i32_const 124#32, .binop .i32 .add, .local_get 5, .i32_const 24#32,
  .binop .i32 .add, .local_get 5, .i32_const 96#32, .binop .i32 .add, .local_get 5,
  .i32_const 112#32, .binop .i32 .add, .local_set 13, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 12,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .call 25,
  .i32_const 1020#32, .local_get 12, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_20_s10 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_20_s11 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_20_s12 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_20_s13 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_20_s14 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_20_s15 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .call 292]

@[expose] def wf_20_s16 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨148, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_20_s17 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨136, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_20_s18 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_20_s19 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_20_s20 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 12, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 160#32, .binop .i32 .sub, .local_tee 5,
  .local_set 12, .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 7, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 8,
  .block (.empty) (wf_20_s2), .block (.empty) (wf_20_s4), .local_get 5, .i32_const 124#32,
  .binop .i32 .add, .local_get 1, .i32_const 4#32, .i32_const 3#32, .local_get 4, .select,
  .local_get 2, .local_get 3, .local_set 13, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 12,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .call 15,
  .i32_const 1020#32, .local_get 12, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨112, 2⟩, .local_get 5, .i32_const 96#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨96, 3⟩, .i32_const 0#32, .local_set 6,
  .block (.empty) (wf_20_s6), .local_get 5, .i32_const 60#32, .binop .i32 .add, .local_get 1,
  .call 4, .local_get 5, .i32_const 48#32]

@[expose] def wf_20_s21 : List WInstr := [.binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨48, 3⟩, .block (.empty) (wf_20_s8), .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 5, .local_get 7, .store .i32 .w32 ⟨28, 2⟩, .local_get 5,
  .local_get 10, .local_get 7, .binop .i32 .sub, .local_tee 8, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 5, .local_get 5, .i32_const 44#32, .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 5, .local_get 5, .i32_const 48#32, .binop .i32 .add, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 5, .local_get 5, .i32_const 60#32, .binop .i32 .add, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 1, .local_get 5, .i32_const 124#32, .binop .i32 .add, .local_get 5,
  .i32_const 24#32, .binop .i32 .add, .local_get 5, .i32_const 96#32, .binop .i32 .add,
  .local_get 5, .i32_const 112#32, .binop .i32 .add, .local_set 13, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 13, .store .i32 .w32 ⟨0, 2⟩,
  .call 24, .i32_const 1020#32, .local_get 12, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_20_s9), .local_get 5, .local_get 1,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 11, .store .i32 .w32 ⟨8, 2⟩, .local_get 5, .local_get 8, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 5, .local_get 7]

@[expose] def wf_20_s22 : List WInstr := [.store .i32 .w32 ⟨16, 2⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨116, 2⟩, .local_get 11, .binop .i32 .sub, .i32_const 52#32,
  .binop .i32 .div_s, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 5, .i32_const 4#32,
  .binop .i32 .add, .call 26, .block (.empty) (wf_20_s10), .block (.empty) (wf_20_s11),
  .block (.empty) (wf_20_s12), .block (.empty) (wf_20_s13), .block (.empty) (wf_20_s14),
  .block (.empty) (wf_20_s15), .block (.empty) (wf_20_s16), .block (.empty) (wf_20_s17),
  .block (.empty) (wf_20_s18), .block (.empty) (wf_20_s19), .local_get 5, .i32_const 160#32,
  .binop .i32 .add, .local_set 12, .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_20_s23 : List WInstr :=
  wf_20_s20 ++ wf_20_s21 ++ wf_20_s22

@[expose] def wf_20 : WFunc where
  name := "wasm_fn_19"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_20_s23

@[expose] def wf_21_s0 : List WInstr := [.local_get 6, .local_get 5, .relop .i32 .ne, .br_if 0,
  .local_get 3, .i32_const 40#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨40, 3⟩, .i32_const 0#32, .local_set 7, .i32_const 0#32, .local_set 5, .br 1]

@[expose] def wf_21_s1 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_21_s2 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 255#32, .local_get 6, .memory_fill]

@[expose] def wf_21_s3 : List WInstr := [.block (.empty) (wf_21_s0), .local_get 3, .local_get 6,
  .local_get 5, .binop .i32 .sub, .local_tee 6, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 4, .call 289, .local_tee 5, .store .i32 .w32 ⟨56, 2⟩, .local_get 3, .local_get 5,
  .local_get 4, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨64, 2⟩,
  .block (.empty) (wf_21_s1), .local_get 3, .local_get 7, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 3, .local_get 6, .call 289, .local_tee 4, .store .i32 .w32 ⟨40, 2⟩, .local_get 3,
  .local_get 4, .local_get 6, .binop .i32 .add, .local_tee 8, .store .i32 .w32 ⟨48, 2⟩,
  .block (.empty) (wf_21_s2), .local_get 3, .local_get 8, .store .i32 .w32 ⟨44, 2⟩]

@[expose] def wf_21_s4 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_21_s5 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .call 292]

@[expose] def wf_21_s6 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_21_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 3, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨76, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨68, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 5,
  .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_set 6, .local_get 3, .i32_const 56#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩, .block (.empty) (wf_21_s3),
  .local_get 1, .local_get 2, .local_get 3, .i32_const 68#32, .binop .i32 .add, .local_get 3,
  .i32_const 56#32, .binop .i32 .add, .local_get 3, .i32_const 40#32, .binop .i32 .add,
  .local_set 10, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .call 27, .i32_const 1020#32, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 36#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 3, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 3, .i64_const 0#64]

@[expose] def wf_21_s8 : List WInstr := [.store .i64 .w64 ⟨28, 2⟩, .local_get 3, .local_get 5,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 7, .local_get 5, .binop .i32 .sub,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨72, 2⟩,
  .local_get 1, .binop .i32 .sub, .i32_const 44#32, .binop .i32 .div_s, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨44, 2⟩, .local_get 4, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 3,
  .call 28, .block (.empty) (wf_21_s4), .block (.empty) (wf_21_s5), .block (.empty) (wf_21_s6),
  .local_get 3, .i32_const 80#32, .binop .i32 .add, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_21_s9 : List WInstr :=
  wf_21_s7 ++ wf_21_s8

@[expose] def wf_21 : WFunc where
  name := "wasm_fn_20"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_21_s9

@[expose] def wf_22_s0 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 7, .br_if 0, .i32_const 1#32, .local_set 8, .i32_const 0#32, .local_set 9,
  .local_get 1, .local_set 10, .i32_const 0#32, .local_set 11, .i32_const 0#32, .local_set 12,
  .i32_const 0#32, .local_set 13, .i32_const 0#32, .local_set 14, .local_get 6, .br_if 1, .br 2]

@[expose] def wf_22_s1 : List WInstr := [.local_get 6, .br_if 0, .local_get 0, .local_set 10,
  .br 1]

@[expose] def wf_22_s2 : List WInstr := [.block (.empty) (wf_22_s0), .i32_const 0#32,
  .local_set 8, .i32_const 1#32, .local_set 9, .block (.empty) (wf_22_s1), .local_get 0,
  .local_set 10, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .local_get 0, .local_get 11, .local_get 12, .relop .i32 .gt_u, .select, .local_set 10,
  .local_get 11, .local_get 12, .relop .i32 .le_u, .local_set 9, .i32_const 1#32, .local_set 8]

@[expose] def wf_22_s3 : List WInstr := [.local_get 8, .local_get 6, .relop .i32 .lt_u,
  .br_if 0, .i32_const 1#32, .local_set 14, .i32_const 0#32, .local_set 11, .local_get 15,
  .local_set 9, .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 13, .br 3]

@[expose] def wf_22_s4 : List WInstr := [.local_get 9, .local_get 7, .relop .i32 .lt_u,
  .br_if 0, .block (.empty) (wf_22_s3), .local_get 8, .i32_const 1#32, .binop .i32 .add,
  .local_set 10, .local_get 1, .local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 11, .br 1]

@[expose] def wf_22_s5 : List WInstr := [.local_get 8, .local_get 6, .relop .i32 .lt_u,
  .br_if 0, .local_get 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 11, .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_22_s6 : List WInstr := [.local_get 10, .local_get 12, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 10, .local_get 9,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 3]

@[expose] def wf_22_s7 : List WInstr := [.local_get 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 11, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .local_get 1, .local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 13, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12,
  .relop .i32 .lt_u, .br_if 0, .block (.empty) (wf_22_s6), .local_get 8, .i32_const 1#32,
  .binop .i32 .add, .local_set 10, .local_get 13, .local_set 11, .br 2]

@[expose] def wf_22_s8 : List WInstr := [.block (.empty) (wf_22_s5), .block (.empty) (wf_22_s7),
  .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9]

@[expose] def wf_22_s9 : List WInstr := [.block (.empty) (wf_22_s4), .block (.empty) (wf_22_s8),
  .local_get 8, .local_set 10]

@[expose] def wf_22_s10 : List WInstr := [.local_get 10, .local_get 6, .relop .i32 .lt_u,
  .br_if 0, .i32_const 2#32, .local_set 14, .i32_const 0#32, .local_set 12, .local_get 15,
  .local_set 9, .i32_const 0#32, .local_set 13, .br 3]

@[expose] def wf_22_s11 : List WInstr := [.local_get 9, .local_get 7, .relop .i32 .lt_u,
  .br_if 0, .block (.empty) (wf_22_s10), .local_get 10, .i32_const 1#32, .binop .i32 .add,
  .local_set 8, .local_get 1, .local_get 10, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 12, .br 1]

@[expose] def wf_22_s12 : List WInstr := [.local_get 10, .local_get 6, .relop .i32 .lt_u,
  .br_if 0, .local_get 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 12, .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_22_s13 : List WInstr := [.local_get 8, .local_get 13, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .add, .local_set 8, .local_get 9,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 3]

@[expose] def wf_22_s14 : List WInstr := [.local_get 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 12, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .local_get 1, .local_get 10, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 14, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .relop .i32 .lt_u, .br_if 0,
  .block (.empty) (wf_22_s13), .local_get 10, .i32_const 1#32, .binop .i32 .add, .local_set 8,
  .local_get 14, .local_set 12, .br 2]

@[expose] def wf_22_s15 : List WInstr := [.block (.empty) (wf_22_s12),
  .block (.empty) (wf_22_s14), .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9]

@[expose] def wf_22_s16 : List WInstr := [.block (.empty) (wf_22_s11),
  .block (.empty) (wf_22_s15), .local_get 10, .local_set 8]

@[expose] def wf_22_s17 : List WInstr := [.local_get 8, .local_get 6, .relop .i32 .lt_u,
  .br_if 0, .i32_const 3#32, .local_set 14, .i32_const 0#32, .local_set 13, .br 3]

@[expose] def wf_22_s18 : List WInstr := [.local_get 9, .local_get 7, .relop .i32 .lt_u,
  .br_if 0, .block (.empty) (wf_22_s17), .local_get 8, .i32_const 1#32, .binop .i32 .add,
  .local_set 0, .local_get 1, .local_get 8, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 10, .br 1]

@[expose] def wf_22_s19 : List WInstr := [.local_get 8, .local_get 6, .relop .i32 .lt_u,
  .br_if 0, .local_get 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 10, .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_22_s20 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 0, .local_get 9,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 3]

@[expose] def wf_22_s21 : List WInstr := [.local_get 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 10, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0,
  .local_get 1, .local_get 8, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 13, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .relop .i32 .lt_u, .br_if 0,
  .block (.empty) (wf_22_s20), .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 0,
  .local_get 13, .local_set 10, .br 2]

@[expose] def wf_22_s22 : List WInstr := [.block (.empty) (wf_22_s19),
  .block (.empty) (wf_22_s21), .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_set 9]

@[expose] def wf_22_s23 : List WInstr := [.block (.empty) (wf_22_s18),
  .block (.empty) (wf_22_s22), .local_get 8, .local_set 0]

@[expose] def wf_22_s24 : List WInstr := [.block (.empty) (wf_22_s23), .local_get 2,
  .i32_const 3#32, .relop .i32 .eq, .br_if 2, .local_get 9, .local_get 7, .relop .i32 .lt_u,
  .br_if 2, .local_get 0, .local_get 6, .relop .i32 .lt_u, .br_if 2, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 13, .i32_const 4#32, .local_set 14]

@[expose] def wf_22_s25 : List WInstr := [.block (.empty) (wf_22_s2), .local_get 2, .eqz .i32,
  .br_if 1, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .local_set 15,
  .block (.empty) (wf_22_s9), .local_get 2, .i32_const 1#32, .relop .i32 .eq, .br_if 1,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11, .block (.empty) (wf_22_s16),
  .local_get 2, .i32_const 2#32, .relop .i32 .eq, .br_if 1, .local_get 12,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 12, .block (.empty) (wf_22_s24), .local_get 15,
  .local_set 9]

@[expose] def wf_22_s26 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 3, .br 1]

@[expose] def wf_22_s27 : List WInstr := [.local_get 8, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .relop .i32 .ne, .br_if 0, .local_get 9,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_22_s28 : List WInstr := [.block (.empty) (wf_22_s27), .local_get 6,
  .local_get 2, .relop .i32 .le_u, .br_if 3]

@[expose] def wf_22_s29 : List WInstr := [.block (.empty) (wf_22_s28), .local_get 9,
  .local_get 7, .relop .i32 .ge_u, .br_if 1, .local_get 0, .i32_const 4#32, .binop .i32 .add,
  .local_set 0, .local_get 1, .local_get 10, .relop .i32 .lt_u, .local_set 6, .local_get 1,
  .i32_const 1#32, .binop .i32 .add, .local_set 1, .local_get 6, .br_if 0]

@[expose] def wf_22_s30 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .i32_const 1#32,
  .local_set 1, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_set 0,
  .loop (.empty) (wf_22_s29)]

@[expose] def wf_22_s31 : List WInstr := [.local_get 8, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 7, .local_get 10, .relop .i32 .gt_u, .br_if 0, .i32_const 0#32, .local_set 9,
  .block (.empty) (wf_22_s30), .local_get 9, .local_get 7, .relop .i32 .eq, .br_if 3]

@[expose] def wf_22_s32 : List WInstr := [.block (.empty) (wf_22_s31), .local_get 8,
  .i32_const 20#32, .binop .i32 .add, .local_tee 8, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_22_s33 : List WInstr := [.block (.empty) (wf_22_s26), .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .relop .i32 .eq, .br_if 0, .local_get 5, .load .i32 .w8 false ⟨24, 0⟩,
  .local_set 10, .loop (.empty) (wf_22_s32)]

@[expose] def wf_22_s34 : List WInstr := [.local_get 3, .local_get 0, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_22_s35 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_get 1, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_22_s36 : List WInstr := [.block (.empty) (wf_22_s34),
  .block (.empty) (wf_22_s35), .local_get 1, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_22_s37 : List WInstr := [.local_get 9, .i32_const 4294967276#32,
  .relop .i32 .eq, .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_22_s36), .local_get 4, .local_get 0, .local_get 1, .local_get 6,
  .local_get 1, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 20#32, .binop .i32 .mul,
  .local_tee 1, .call 303, .local_tee 0, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 0,
  .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 0,
  .local_get 9, .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_22_s38 : List WInstr := [.local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .binop .i32 .sub, .local_tee 9, .i32_const 20#32,
  .binop .i32 .div_s, .local_set 1, .block (.empty) (wf_22_s37), .local_get 5, .i32_const 8#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 16, .local_get 5, .load .i64 .w64 false ⟨8, 2⟩, .local_set 17, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 16, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .local_get 17, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 20#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩,
  .br 1]

@[expose] def wf_22_s39 : List WInstr := [.block (.empty) (wf_22_s25), .local_get 5,
  .local_get 14, .store .i32 .w32 ⟨24, 2⟩, .local_get 5, .local_get 13,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 5, .local_get 12, .store .i32 .w32 ⟨16, 2⟩, .local_get 5,
  .local_get 11, .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .local_get 9, .store .i32 .w32 ⟨8, 2⟩,
  .block (.empty) (wf_22_s33), .block (.empty) (wf_22_s38), .local_get 3, .local_get 5,
  .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 20#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_22_s40 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 18, .local_get 18, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 5, .local_set 18,
  .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .load .i32 .w8 false ⟨16, 0⟩, .local_set 6, .block (.empty) (wf_22_s39), .local_get 5,
  .i32_const 32#32, .binop .i32 .add, .local_set 18, .i32_const 1020#32, .local_get 18,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_22 : WFunc where
  name := "wasm_fn_21"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64,
    .i32]
  body := wf_22_s40

@[expose] def wf_23_s0 : List WInstr := [.local_get 18, .local_get 7, .local_get 17,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 19, .local_get 18, .local_get 19, .relop .i32 .gt_u,
  .select, .local_set 18, .local_get 19, .local_get 15, .local_get 19, .local_get 15,
  .relop .i32 .lt_u, .select, .local_set 15, .local_get 17, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .local_get 19, .local_get 16, .binop .i32 .add, .local_set 16, .local_get 14,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_23_s1 : List WInstr := [.local_get 0, .local_get 1, .i32_const 20#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 12, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 13, .eqz .i32, .br_if 0, .local_get 13, .i32_const 2#32, .binop .i32 .shl,
  .local_set 14, .i32_const 4294967295#32, .local_set 15, .i32_const 0#32, .local_set 16,
  .local_get 12, .local_set 17, .i32_const 0#32, .local_set 18, .loop (.empty) (wf_23_s0),
  .local_get 18, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 9, .local_get 16,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 11, .local_get 15,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 10]

@[expose] def wf_23_s2 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 20, .br_if 0, .i32_const 4294967295#32, .local_set 18, .i32_const 4294967295#32,
  .local_set 19, .br 1]

@[expose] def wf_23_s3 : List WInstr := [.local_get 18, .local_get 7, .local_get 17,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 19, .local_get 18, .local_get 19, .relop .i32 .gt_u,
  .select, .local_set 18, .local_get 19, .local_get 15, .local_get 19, .local_get 15,
  .relop .i32 .lt_u, .select, .local_set 15, .local_get 17, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .local_get 19, .local_get 16, .binop .i32 .add, .local_set 16, .local_get 14,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_23_s4 : List WInstr := [.block (.empty) (wf_23_s2), .local_get 20,
  .i32_const 2#32, .binop .i32 .shl, .local_set 14, .i32_const 4294967295#32, .local_set 15,
  .i32_const 0#32, .local_set 16, .local_get 6, .local_set 17, .i32_const 0#32, .local_set 18,
  .loop (.empty) (wf_23_s3), .local_get 18, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 18, .local_get 16, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 19,
  .local_get 15, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 8]

@[expose] def wf_23_s5 : List WInstr := [.local_get 13, .local_get 20, .relop .i32 .eq,
  .br_if 0, .local_get 13, .local_get 20, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s6 : List WInstr := [.local_get 10, .local_get 8, .relop .i32 .eq, .br_if 0,
  .local_get 10, .local_get 8, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s7 : List WInstr := [.local_get 11, .local_get 19, .relop .i32 .eq,
  .br_if 0, .local_get 11, .local_get 19, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s8 : List WInstr := [.local_get 9, .local_get 18, .relop .i32 .eq, .br_if 0,
  .local_get 9, .local_get 18, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s9 : List WInstr := [.local_get 19, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 15, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .relop .i32 .ne,
  .br_if 1, .local_get 19, .i32_const 4#32, .binop .i32 .add, .local_set 19, .local_get 6,
  .i32_const 4#32, .binop .i32 .add, .local_set 6, .local_get 13, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 13, .br_if 0]

@[expose] def wf_23_s10 : List WInstr := [.loop (.empty) (wf_23_s9), .br 1]

@[expose] def wf_23_s11 : List WInstr := [.block (.empty) [.local_get 13, .br_if 0, .br 1],
  .block (.empty) (wf_23_s10), .local_get 15, .local_get 18, .relop .i32 .lt_u, .local_set 19,
  .i32_const 1#32, .local_set 17]

@[expose] def wf_23_s12 : List WInstr := [.block (.empty) (wf_23_s5),
  .block (.empty) (wf_23_s6), .block (.empty) (wf_23_s7), .block (.empty) (wf_23_s8),
  .i32_const 0#32, .local_set 17, .local_get 12, .local_set 19, .block (.empty) (wf_23_s11),
  .local_get 17, .local_get 19, .binop .i32 .and, .local_set 19]

@[expose] def wf_23_s13 : List WInstr := [.local_get 18, .local_get 7, .local_get 17,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 19, .local_get 18, .local_get 19, .relop .i32 .gt_u,
  .select, .local_set 18, .local_get 19, .local_get 15, .local_get 19, .local_get 15,
  .relop .i32 .lt_u, .select, .local_set 15, .local_get 17, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .local_get 19, .local_get 16, .binop .i32 .add, .local_set 16, .local_get 14,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_23_s14 : List WInstr := [.local_get 0, .local_get 6, .i32_const 20#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 8, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 20,
  .eqz .i32, .br_if 0, .local_get 20, .i32_const 2#32, .binop .i32 .shl, .local_set 14,
  .i32_const 4294967295#32, .local_set 15, .i32_const 0#32, .local_set 16, .local_get 8,
  .local_set 17, .i32_const 0#32, .local_set 18, .loop (.empty) (wf_23_s13), .local_get 18,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 22, .local_get 16,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 9, .local_get 15,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 11]

@[expose] def wf_23_s15 : List WInstr := [.local_get 18, .local_get 7, .local_get 17,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 19, .local_get 18, .local_get 19, .relop .i32 .gt_u,
  .select, .local_set 18, .local_get 19, .local_get 15, .local_get 19, .local_get 15,
  .relop .i32 .lt_u, .select, .local_set 15, .local_get 17, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .local_get 19, .local_get 16, .binop .i32 .add, .local_set 16, .local_get 14,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_23_s16 : List WInstr := [.local_get 13, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .i32_const 2#32, .binop .i32 .shl,
  .local_set 14, .i32_const 4294967295#32, .local_set 15, .i32_const 0#32, .local_set 16,
  .local_get 13, .local_set 17, .i32_const 0#32, .local_set 18, .loop (.empty) (wf_23_s15),
  .local_get 18, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 21, .local_get 16,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 19, .local_get 15,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 4]

@[expose] def wf_23_s17 : List WInstr := [.local_get 20, .local_get 10, .relop .i32 .eq,
  .br_if 0, .local_get 20, .local_get 10, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s18 : List WInstr := [.local_get 11, .local_get 4, .relop .i32 .eq,
  .br_if 0, .local_get 11, .local_get 4, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s19 : List WInstr := [.local_get 9, .local_get 19, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 19, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s20 : List WInstr := [.local_get 22, .local_get 21, .relop .i32 .eq,
  .br_if 0, .local_get 22, .local_get 21, .relop .i32 .lt_u, .local_set 19, .br 1]

@[expose] def wf_23_s21 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 19, .local_get 13, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 15, .relop .i32 .ne,
  .br_if 1, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 13,
  .i32_const 4#32, .binop .i32 .add, .local_set 13, .local_get 20, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 20, .br_if 0]

@[expose] def wf_23_s22 : List WInstr := [.loop (.empty) (wf_23_s21), .br 1]

@[expose] def wf_23_s23 : List WInstr := [.block (.empty) [.local_get 20, .br_if 0, .br 1],
  .block (.empty) (wf_23_s22), .local_get 19, .local_get 15, .relop .i32 .lt_u, .local_set 19,
  .i32_const 1#32, .local_set 18]

@[expose] def wf_23_s24 : List WInstr := [.block (.empty) (wf_23_s17),
  .block (.empty) (wf_23_s18), .block (.empty) (wf_23_s19), .block (.empty) (wf_23_s20),
  .i32_const 0#32, .local_set 18, .block (.empty) (wf_23_s23), .local_get 18, .local_get 19,
  .binop .i32 .and, .local_set 19]

@[expose] def wf_23_s25 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 5, .local_get 2, .relop .i32 .ge_u, .br_if 0, .local_get 0, .local_get 5,
  .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add, .local_set 13, .i32_const 0#32,
  .local_set 4, .i32_const 4294967295#32, .local_set 21, .i32_const 4294967295#32,
  .local_set 22, .i32_const 0#32, .local_set 11, .i32_const 4294967295#32, .local_set 9,
  .block (.empty) (wf_23_s14), .i32_const 4294967295#32, .local_set 19,
  .block (.empty) (wf_23_s16), .block (.empty) (wf_23_s24), .local_get 5, .local_get 6,
  .local_get 19, .select, .local_set 6]

@[expose] def wf_23_s26 : List WInstr := [.local_get 0, .local_get 5, .i32_const 20#32,
  .binop .i32 .mul, .binop .i32 .add, .local_set 6, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .i32_const 0#32, .local_set 8,
  .i32_const 4294967295#32, .local_set 9, .i32_const 0#32, .local_set 10,
  .i32_const 4294967295#32, .local_set 11, .block (.empty) (wf_23_s1),
  .block (.empty) (wf_23_s4), .block (.empty) (wf_23_s12), .local_get 5, .local_get 1,
  .local_get 19, .select, .local_set 6, .block (.empty) (wf_23_s25), .local_get 6, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 12, .load .i64 .w64 false ⟨0, 2⟩, .local_set 23,
  .local_get 12, .local_get 0, .local_get 6, .i32_const 20#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 19, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 12, .i32_const 16#32, .binop .i32 .add, .local_tee 15,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 18, .local_get 15, .local_get 19, .i32_const 16#32,
  .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 12, .i32_const 8#32, .binop .i32 .add, .local_tee 15, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 24, .local_get 15, .local_get 19, .i32_const 8#32, .binop .i32 .add, .local_tee 17,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 19, .local_get 23,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .local_get 18, .store .i32 .w8 ⟨0, 0⟩, .local_get 17,
  .local_get 24, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .local_set 1]

@[expose] def wf_23_s27 : List WInstr := [.local_get 6, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .lt_u,
  .br_if 0]

@[expose] def wf_23_s28 : List WInstr :=
  wf_23_s26 ++ wf_23_s27

@[expose] def wf_23_s29 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .loop (.empty) (wf_23_s28)]

@[expose] def wf_23_s30 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .drop, .block (.empty) (wf_23_s29)]

@[expose] def wf_23 : WFunc where
  name := "wasm_fn_22"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i64, .i64]
  body := wf_23_s30

@[expose] def funcsS02 : List WFunc := [wf_16, wf_17, wf_18, wf_19, wf_20, wf_21, wf_22, wf_23]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS02
