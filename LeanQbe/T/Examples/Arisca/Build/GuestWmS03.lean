/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S03 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS03

open LeanQbe.T.Wasm

@[expose] def wf_24_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 0, .local_get 5, .i32_const 6#32, .store .i32 .w8 ⟨18, 0⟩, .local_get 5,
  .i32_const 1027#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨68, 2⟩, .local_get 0, .i32_const 5#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 0, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 8,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 5, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 8, .binop .i32 .sub, .i32_const 48#32, .binop .i32 .div_s,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 2,
  .local_get 3, .local_get 4, .call 31, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_24_s1 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 6, .local_get 5, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 6, .local_set 1, .loop (.empty) (wf_24_s0)]

@[expose] def wf_24_s2 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_24_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 0, .local_get 5, .i32_const 2#32, .store .i32 .w16 ⟨16, 1⟩, .local_get 5,
  .i32_const 5#32, .store .i32 .w8 ⟨18, 0⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨44, 2⟩, .local_get 0, .i32_const 5#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 0, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 8,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 5, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 8, .binop .i32 .sub, .i32_const 48#32, .binop .i32 .div_s,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 2,
  .local_get 3, .local_get 4, .call 31, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_24_s4 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 6, .local_get 5, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 6, .local_set 1, .loop (.empty) (wf_24_s3)]

@[expose] def wf_24_s5 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_24_s6 : List WInstr := [.local_get 1, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_24_s7 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_24_s8 : List WInstr := [.local_get 1, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_24_s9 : List WInstr := [.block (.empty) (wf_24_s6), .block (.empty) (wf_24_s7),
  .block (.empty) (wf_24_s8), .local_get 1, .i32_const 48#32, .binop .i32 .add, .local_tee 1,
  .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_24_s10 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_24_s9), .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 1]

@[expose] def wf_24_s11 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_24_s12 : List WInstr := [.block (.empty) (wf_24_s10),
  .block (.empty) (wf_24_s11), .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_tee 2,
  .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_24_s13 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 2, .local_get 5, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_24_s12), .local_get 5, .load .i32 .w32 false ⟨44, 2⟩,
  .local_set 2]

@[expose] def wf_24_s14 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_24_s15 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_24_s16 : List WInstr := [.local_get 1, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_24_s17 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_24_s18 : List WInstr := [.local_get 1, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_24_s19 : List WInstr := [.block (.empty) (wf_24_s16),
  .block (.empty) (wf_24_s17), .block (.empty) (wf_24_s18), .local_get 1, .i32_const 48#32,
  .binop .i32 .add, .local_tee 1, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_24_s20 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_24_s19), .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 1]

@[expose] def wf_24_s21 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_24_s22 : List WInstr := [.block (.empty) (wf_24_s20),
  .block (.empty) (wf_24_s21), .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_tee 2,
  .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_24_s23 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 2, .local_get 5, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_24_s22), .local_get 5, .load .i32 .w32 false ⟨68, 2⟩,
  .local_set 2]

@[expose] def wf_24_s24 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_24_s25 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_24_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 80#32, .binop .i32 .sub, .local_tee 5, .local_set 9,
  .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 56#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 56#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩, .local_get 0, .local_get 1,
  .local_get 5, .i32_const 56#32, .binop .i32 .add, .local_get 5, .i32_const 32#32,
  .binop .i32 .add, .call 29, .local_get 5, .i32_const 20#32, .binop .i32 .add, .local_get 5,
  .i32_const 56#32, .binop .i32 .add, .call 30, .block (.empty) (wf_24_s1),
  .block (.empty) (wf_24_s2), .local_get 5, .i32_const 20#32, .binop .i32 .add, .local_get 5,
  .i32_const 32#32, .binop .i32 .add, .call 30, .block (.empty) (wf_24_s4),
  .block (.empty) (wf_24_s5), .block (.empty) (wf_24_s13), .block (.empty) (wf_24_s14),
  .block (.empty) (wf_24_s15), .block (.empty) (wf_24_s23)]

@[expose] def wf_24_s27 : List WInstr := [.block (.empty) (wf_24_s24),
  .block (.empty) (wf_24_s25), .local_get 5, .i32_const 80#32, .binop .i32 .add, .local_set 9,
  .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_24_s28 : List WInstr :=
  wf_24_s26 ++ wf_24_s27

@[expose] def wf_24 : WFunc where
  name := "wasm_fn_23"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_24_s28

@[expose] def wf_25_s0 : List WInstr := [.i32_const 72#32, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 68#32, .binop .i32 .add, .i32_const 0#32, .i32_const 72#32, .memory_fill]

@[expose] def wf_25_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 1, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 0, .local_get 5, .i32_const 68#32, .binop .i32 .add, .local_get 6,
  .local_get 8, .call 35]

@[expose] def wf_25_s2 : List WInstr := [.block (.empty) (wf_25_s1), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 6, .i32_const 32#32,
  .binop .i32 .add, .local_set 6, .local_get 7, .local_get 8, .i32_const 1#32, .binop .i32 .add,
  .local_tee 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_25_s3 : List WInstr := [.local_get 7, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .load .i32 .w32 false ⟨140, 2⟩, .i32_const 32#32, .binop .i32 .add,
  .local_set 6, .i32_const 4#32, .local_set 1, .i32_const 1#32, .local_set 8,
  .loop (.empty) (wf_25_s2)]

@[expose] def wf_25_s4 : List WInstr := [.local_get 1, .local_get 6, .local_get 8, .call 36,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_25_s5 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 9, .local_get 1, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 184#32, .binop .i32 .add, .i32_const 32#32,
  .binop .i32 .add, .local_tee 7, .local_get 1, .i32_const 32#32, .binop .i32 .add,
  .local_tee 10, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 184#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_tee 11,
  .local_get 1, .i32_const 24#32, .binop .i32 .add, .local_tee 12, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 184#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_tee 13, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .local_tee 14, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 184#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .local_tee 15,
  .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_tee 16, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .local_get 6, .i32_const 32#32, .binop .i32 .add,
  .local_tee 17, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 12,
  .local_get 6, .i32_const 24#32, .binop .i32 .add, .local_tee 10, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 14, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .local_tee 12, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 16,
  .local_get 6, .i32_const 8#32, .binop .i32 .add]

@[expose] def wf_25_s6 : List WInstr := [.local_tee 14, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .local_get 9, .store .i64 .w64 ⟨184, 3⟩, .local_get 17,
  .local_get 7, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .local_get 11, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 12,
  .local_get 13, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 14,
  .local_get 15, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6,
  .local_get 5, .load .i64 .w64 false ⟨184, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1,
  .i32_const 0#32, .local_get 8, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8,
  .call 36, .local_get 6, .i32_const 4294967256#32, .binop .i32 .add, .local_set 6,
  .local_get 8, .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_25_s7 : List WInstr :=
  wf_25_s5 ++ wf_25_s6

@[expose] def wf_25_s8 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨176, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨172, 2⟩, .local_tee 1, .binop .i32 .sub,
  .i32_const 40#32, .binop .i32 .div_s, .local_tee 8, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 6, .loop (.empty) (wf_25_s4), .local_get 8, .i32_const 40#32,
  .binop .i32 .mul, .local_get 1, .binop .i32 .add, .i32_const 4294967256#32, .binop .i32 .add,
  .local_set 6, .loop (.empty) (wf_25_s7), .local_get 5, .load .i32 .w32 false ⟨176, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨172, 2⟩, .local_tee 1, .binop .i32 .sub,
  .i32_const 40#32, .binop .i32 .div_s, .local_set 8]

@[expose] def wf_25_s9 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨128, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s10 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s11 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨104, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s12 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨92, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s13 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s14 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s15 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_25_s16 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨172, 2⟩,
  .local_tee 1, .local_get 5, .load .i32 .w32 false ⟨176, 2⟩, .relop .i32 .eq, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_set 1, .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 6, .local_get 5, .i32_const 140#32,
  .binop .i32 .add, .local_get 0, .call 33, .block (.empty) (wf_25_s0), .local_get 5,
  .i32_const 68#32, .binop .i32 .add, .local_get 1, .local_get 6, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 7, .call 34, .block (.empty) (wf_25_s3),
  .block (.empty) (wf_25_s8), .local_get 5, .local_get 8, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 5, .local_get 1, .store .i32 .w32 ⟨52, 2⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨140, 2⟩, .local_tee 1, .store .i32 .w32 ⟨60, 2⟩, .local_get 5,
  .local_get 5, .load .i32 .w32 false ⟨144, 2⟩, .local_get 1, .binop .i32 .sub, .i32_const 5#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨64, 2⟩, .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨160, 2⟩, .local_tee 6, .store .i32 .w32 ⟨44, 2⟩, .local_get 5,
  .local_get 5, .load .i32 .w32 false ⟨164, 2⟩, .local_get 6, .binop .i32 .sub,
  .i32_const 40#32, .binop .i32 .div_s, .store .i32 .w32 ⟨48, 2⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨52, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨60, 2⟩, .store .i64 .w64 ⟨24, 3⟩, .local_get 5, .local_get 5,
  .load .i64 .w64 false ⟨44, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 5,
  .i32_const 24#32, .binop .i32 .add, .local_get 5]

@[expose] def wf_25_s17 : List WInstr := [.i32_const 68#32, .binop .i32 .add, .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .local_get 2, .local_get 3, .local_get 4, .local_set 22, .local_set 21, .local_set 20,
  .local_set 19, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 18,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .local_get 20, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 18, .local_get 21, .store .i32 .w32 ⟨16, 2⟩, .local_get 18, .local_get 22,
  .store .i32 .w32 ⟨24, 2⟩, .call 37, .i32_const 1020#32, .local_get 18, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_25_s9),
  .block (.empty) (wf_25_s10), .block (.empty) (wf_25_s11), .block (.empty) (wf_25_s12),
  .block (.empty) (wf_25_s13), .block (.empty) (wf_25_s14), .block (.empty) (wf_25_s15),
  .local_get 5, .load .i32 .w32 false ⟨172, 2⟩, .local_set 1]

@[expose] def wf_25_s18 : List WInstr :=
  wf_25_s16 ++ wf_25_s17

@[expose] def wf_25_s19 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_25_s20 : List WInstr := [.local_get 1, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s21 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s22 : List WInstr := [.local_get 1, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_25_s23 : List WInstr := [.block (.empty) (wf_25_s20),
  .block (.empty) (wf_25_s21), .block (.empty) (wf_25_s22), .local_get 1, .i32_const 40#32,
  .binop .i32 .add, .local_tee 1, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_25_s24 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨160, 2⟩,
  .local_tee 1, .local_get 5, .load .i32 .w32 false ⟨164, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_25_s23), .local_get 5, .load .i32 .w32 false ⟨160, 2⟩,
  .local_set 1]

@[expose] def wf_25_s25 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_25_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 18, .local_get 18, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 224#32, .binop .i32 .sub, .local_tee 5,
  .local_set 18, .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .store .i32 .w32 ⟨152, 2⟩,
  .local_get 5, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_get 6, .binop .i32 .sub,
  .store .i32 .w32 ⟨156, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨152, 2⟩,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 5, .i32_const 160#32, .binop .i32 .add, .local_get 0,
  .local_get 1, .local_get 5, .i32_const 32#32, .binop .i32 .add, .call 32,
  .block (.empty) (wf_25_s18), .block (.empty) (wf_25_s19), .block (.empty) (wf_25_s24),
  .block (.empty) (wf_25_s25), .local_get 5, .i32_const 224#32, .binop .i32 .add, .local_set 18,
  .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_25 : WFunc where
  name := "wasm_fn_24"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32]
  body := wf_25_s26

@[expose] def wf_26_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 8, .eqz .i32, .br_if 0, .i32_const 0#32, .local_get 8, .i32_const 44#32,
  .binop .i32 .mul, .local_tee 8, .call 303, .local_tee 6, .local_get 8, .binop .i32 .add,
  .local_set 7]

@[expose] def wf_26_s1 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 9, .i32_const 0#32, .local_set 10, .i32_const 0#32, .local_set 11,
  .br 1]

@[expose] def wf_26_s2 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 9,
  .i32_const 255#32, .local_get 4, .memory_fill]

@[expose] def wf_26_s3 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 10,
  .i32_const 0#32, .local_get 3, .memory_fill]

@[expose] def wf_26_s4 : List WInstr := [.block (.empty) (wf_26_s1), .local_get 3, .local_get 4,
  .binop .i32 .sub, .local_tee 4, .i32_const 2#32, .binop .i32 .shr_s, .local_set 3,
  .local_get 4, .call 289, .local_set 9, .block (.empty) (wf_26_s2), .local_get 3, .call 289,
  .local_set 10, .block (.empty) (wf_26_s3), .local_get 9, .local_get 4, .binop .i32 .add,
  .local_set 5, .local_get 10, .local_get 3, .binop .i32 .add, .local_set 11]

@[expose] def wf_26_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .br_if 0,
  .local_get 6, .local_set 12, .br 1]

@[expose] def wf_26_s6 : List WInstr := [.local_get 18, .load .i32 .w8 false ⟨25, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 10, .local_get 18,
  .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_26_s7 : List WInstr := [.local_get 3, .local_get 4, .i32_const 4294967293#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_get 4, .load .i32 .w8 false ⟨0, 0⟩,
  .relop .i32 .ne, .binop .i32 .add, .local_set 3, .local_get 4, .i32_const 1#32,
  .binop .i32 .add, .local_set 4, .local_get 8, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 8, .br_if 0]

@[expose] def wf_26_s8 : List WInstr := [.local_get 18, .load .i32 .w8 false ⟨32, 0⟩,
  .local_tee 19, .i32_const 6#32, .relop .i32 .gt_u, .br_if 0, .local_get 3, .local_get 15,
  .binop .i32 .add, .local_set 4, .local_get 19, .i32_const 2#32, .binop .i32 .shl,
  .load .i32 .w32 false ⟨1628, 2⟩, .local_set 8, .i32_const 0#32, .local_set 3,
  .loop (.empty) (wf_26_s7), .local_get 3, .i32_const 1#32, .binop .i32 .and, .local_set 4]

@[expose] def wf_26_s9 : List WInstr := [.local_get 4, .local_get 18,
  .load .i32 .w8 false ⟨24, 0⟩, .relop .i32 .eq, .br_if 0, .local_get 10, .local_get 18,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 18, .load .i32 .w8 false ⟨32, 0⟩, .local_set 19]

@[expose] def wf_26_s10 : List WInstr := [.local_get 18, .load .i32 .w8 false ⟨8, 0⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 8, .eqz .i32, .br_if 0, .local_get 2, .local_get 18, .i32_const 12#32,
  .binop .i32 .add, .local_get 8, .memory_copy]

@[expose] def wf_26_s11 : List WInstr := [.local_get 7, .local_get 12, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_26_s12 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 23, .i32_const 1#32, .binop .i32 .shr_u, .local_get 23, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_26_s13 : List WInstr := [.block (.empty) (wf_26_s11),
  .block (.empty) (wf_26_s12), .local_get 23, .i32_const 1#32, .binop .i32 .shl, .local_set 7]

@[expose] def wf_26_s14 : List WInstr := [.local_get 8, .i32_const 4294967252#32,
  .relop .i32 .eq, .br_if 0, .local_get 23, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_26_s13), .local_get 12, .local_get 7, .local_get 6, .local_get 7,
  .local_get 6, .relop .i32 .gt_u, .select, .i32_const 44#32, .binop .i32 .mul, .local_tee 6,
  .call 303, .local_tee 12, .local_get 6, .binop .i32 .add, .local_set 7, .local_get 12,
  .local_get 8, .binop .i32 .add, .local_set 6]

@[expose] def wf_26_s15 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i32_const 40#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .local_tee 18, .local_get 2, .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 40#32, .binop .i32 .add, .i32_const 24#32,
  .binop .i32 .add, .local_tee 20, .local_get 16, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 40#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_tee 21, .local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 40#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .local_tee 22, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨40, 3⟩,
  .local_get 7, .local_get 12, .binop .i32 .sub, .local_tee 8, .i32_const 44#32,
  .binop .i32 .div_s, .local_set 23, .block (.empty) (wf_26_s14), .local_get 6, .local_get 3,
  .store .i32 .w8 ⟨3, 0⟩, .local_get 6, .i32_const 2#32, .store .i32 .w8 ⟨2, 0⟩, .local_get 6,
  .local_get 4, .store .i32 .w8 ⟨1, 0⟩, .local_get 6, .local_get 19, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 6, .local_get 2, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨4, 2⟩,
  .local_get 6, .i32_const 12#32, .binop .i32 .add, .local_get 22, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_26_s16 : List WInstr := [.local_get 6, .i32_const 20#32, .binop .i32 .add,
  .local_get 21, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6,
  .i32_const 28#32, .binop .i32 .add, .local_get 20, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 36#32, .binop .i32 .add, .local_get 18,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_26_s17 : List WInstr :=
  wf_26_s15 ++ wf_26_s16

@[expose] def wf_26_s18 : List WInstr := [.block (.empty) (wf_26_s17), .local_get 6,
  .local_get 3, .store .i32 .w8 ⟨3, 0⟩, .local_get 6, .i32_const 2#32, .store .i32 .w8 ⟨2, 0⟩,
  .local_get 6, .local_get 4, .store .i32 .w8 ⟨1, 0⟩, .local_get 6, .local_get 19,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨4, 2⟩, .local_get 6, .i32_const 12#32, .binop .i32 .add, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 20#32, .binop .i32 .add, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6,
  .i32_const 28#32, .binop .i32 .add, .local_get 16, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 36#32, .binop .i32 .add, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_26_s19 : List WInstr := [.local_get 9, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .local_get 14, .i32_const 52#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 18, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 18, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_26_s6),
  .i32_const 0#32, .local_set 4, .block (.empty) (wf_26_s8), .block (.empty) (wf_26_s9),
  .local_get 16, .local_get 18, .load .i64 .w64 false ⟨36, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 17, .local_get 18, .i32_const 44#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨7, 0⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 18, .load .i32 .w8 false ⟨33, 0⟩, .local_set 3, .block (.empty) (wf_26_s10),
  .local_get 13, .local_get 18, .load .i32 .w16 false ⟨29, 0⟩, .store .i32 .w16 ⟨0, 0⟩,
  .local_get 13, .i32_const 2#32, .binop .i32 .add, .local_get 18, .i32_const 31#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 2,
  .local_get 18, .load .i64 .w64 false ⟨0, 2⟩, .i64_const 32#64, .binop .i64 .rotl,
  .store .i64 .w64 ⟨16, 3⟩, .block (.empty) (wf_26_s18), .local_get 15, .i32_const 52#32,
  .binop .i32 .add, .local_set 15, .local_get 6, .i32_const 44#32, .binop .i32 .add,
  .local_set 6, .local_get 14, .i32_const 1#32, .binop .i32 .add, .local_tee 14, .local_get 1]

@[expose] def wf_26_s20 : List WInstr := [.load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .lt_u,
  .br_if 0]

@[expose] def wf_26_s21 : List WInstr :=
  wf_26_s19 ++ wf_26_s20

@[expose] def wf_26_s22 : List WInstr := [.block (.empty) (wf_26_s5), .local_get 2,
  .i32_const 12#32, .binop .i32 .add, .local_set 13, .i32_const 0#32, .local_set 14,
  .i32_const 29#32, .local_set 15, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .local_tee 16, .i32_const 8#32, .binop .i32 .add, .local_set 17, .local_get 6, .local_set 12,
  .loop (.empty) (wf_26_s21)]

@[expose] def wf_26_s23 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 10,
  .call 292]

@[expose] def wf_26_s24 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_26_s25 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_26_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 2, .local_set 24, .i32_const 1020#32,
  .local_get 24, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨12, 2⟩, .local_set 4, .local_get 3,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 3, .i32_const 0#32, .local_set 5, .i32_const 0#32,
  .local_set 6, .i32_const 0#32, .local_set 7, .block (.empty) (wf_26_s0),
  .block (.empty) (wf_26_s4), .block (.empty) (wf_26_s22), .local_get 2, .local_get 10,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .i32_const 1#32, .store .i32 .w8 ⟨76, 0⟩,
  .local_get 2, .local_get 11, .local_get 10, .binop .i32 .sub, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 2, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 2, .local_get 1, .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨68, 2⟩,
  .local_get 2, .local_get 9, .store .i32 .w32 ⟨60, 2⟩, .local_get 2, .local_get 5,
  .local_get 9, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 2, .local_get 12, .store .i32 .w32 ⟨44, 2⟩, .local_get 2, .local_get 6,
  .local_get 12, .binop .i32 .sub, .i32_const 44#32, .binop .i32 .div_s,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 2, .i32_const 40#32, .binop .i32 .add,
  .call 28, .block (.empty) (wf_26_s23), .block (.empty) (wf_26_s24),
  .block (.empty) (wf_26_s25), .local_get 2, .i32_const 80#32, .binop .i32 .add, .local_set 24,
  .i32_const 1020#32, .local_get 24, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_26 : WFunc where
  name := "wasm_fn_25"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_26_s26

@[expose] def wf_27_s0 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 0#32, .local_get 6, .memory_fill]

@[expose] def wf_27_s1 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .eq, .br_if 0,
  .local_get 5, .local_get 8, .i32_const 1#32, .binop .i32 .shr_s, .local_tee 6, .call 289,
  .local_tee 7, .store .i32 .w32 ⟨152, 2⟩, .local_get 5, .local_get 7, .local_get 6,
  .binop .i32 .add, .local_tee 8, .store .i32 .w32 ⟨160, 2⟩, .block (.empty) (wf_27_s0),
  .local_get 5, .local_get 8, .store .i32 .w32 ⟨156, 2⟩]

@[expose] def wf_27_s2 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 7, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_u, .local_tee 18, .i32_const 255#32, .binop .i32 .and, .local_tee 6,
  .eqz .i32, .br_if 0, .local_get 6, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .eqz .i32,
  .br_if 0, .local_get 5, .local_get 7, .local_get 6, .memory_copy]

@[expose] def wf_27_s3 : List WInstr := [.local_get 5, .load .i32 .w8 false ⟨84, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_27_s4 : List WInstr := [.local_get 6, .local_get 19, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_27_s5 : List WInstr := [.local_get 17, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_27_s6 : List WInstr := [.block (.empty) (wf_27_s4), .block (.empty) (wf_27_s5),
  .local_get 20, .i32_const 1#32, .binop .i32 .shl, .local_set 6]

@[expose] def wf_27_s7 : List WInstr := [.local_get 6, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 17,
  .i32_const 4294967252#32, .relop .i32 .eq, .br_if 0, .local_get 20, .i32_const 1#32,
  .binop .i32 .add, .local_set 21, .block (.empty) (wf_27_s6), .local_get 2, .local_get 19,
  .local_get 6, .local_get 21, .local_get 6, .local_get 21, .relop .i32 .gt_u, .select,
  .i32_const 44#32, .binop .i32 .mul, .local_tee 20, .call 303, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 6, .local_get 20, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_get 6, .local_get 17, .binop .i32 .add,
  .local_tee 6, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_27_s8 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s9 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s10 : List WInstr := [.local_get 5, .load .i32 .w8 false ⟨92, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 12, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 13, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 12, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨7, 0⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .load .i32 .w8 false ⟨88, 0⟩, .local_set 16,
  .block (.empty) (wf_27_s2), .local_get 10, .local_get 11, .load .i32 .w16 false ⟨0, 0⟩,
  .store .i32 .w16 ⟨0, 0⟩, .local_get 10, .i32_const 2#32, .binop .i32 .add, .local_get 11,
  .i32_const 2#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 5, .local_get 5, .load .i32 .w32 false ⟨44, 2⟩, .store .i32 .w32 ⟨16, 2⟩,
  .block (.empty) (wf_27_s3), .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_get 17,
  .binop .i32 .add, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 19, .binop .i32 .sub, .local_tee 17,
  .i32_const 44#32, .binop .i32 .div_s, .local_tee 20, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_27_s7), .local_get 6, .i32_const 1#32, .store .i32 .w16 ⟨2, 1⟩,
  .local_get 6, .local_get 18, .store .i32 .w8 ⟨1, 0⟩, .local_get 6, .local_get 5,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 6, .i32_const 12#32,
  .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 20#32]

@[expose] def wf_27_s11 : List WInstr := [.binop .i32 .add, .local_get 12,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 28#32,
  .binop .i32 .add, .local_get 14, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 36#32, .binop .i32 .add, .local_get 15, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .local_get 16, .store .i32 .w8 ⟨0, 0⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 44#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_27_s8), .block (.empty) (wf_27_s9), .local_get 7,
  .eqz .i32, .br_if 2, .local_get 7, .call 292, .br 2]

@[expose] def wf_27_s12 : List WInstr :=
  wf_27_s10 ++ wf_27_s11

@[expose] def wf_27_s13 : List WInstr := [.local_get 5, .local_get 1, .store .i32 .w8 ⟨108, 0⟩,
  .local_get 5, .local_get 6, .store .i32 .w32 ⟨104, 2⟩, .local_get 5, .local_get 8,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 5, .local_get 0, .store .i32 .w32 ⟨96, 2⟩, .local_get 5,
  .i32_const 44#32, .binop .i32 .add, .local_get 5, .i32_const 96#32, .binop .i32 .add,
  .local_get 5, .i32_const 148#32, .binop .i32 .add, .call 38, .block (.empty) (wf_27_s12),
  .local_get 6, .i32_const 20#32, .binop .i32 .add, .local_set 6, .local_get 7,
  .i32_const 4294967276#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_27_s14 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨140, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨136, 2⟩, .local_tee 16, .binop .i32 .sub,
  .i32_const 20#32, .binop .i32 .div_s, .local_get 5, .load .i32 .w32 false ⟨112, 2⟩,
  .local_get 8, .i32_const 2#32, .binop .i32 .shl, .local_tee 17, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 18, .binop .i32 .sub, .local_get 5,
  .load .i32 .w32 false ⟨124, 2⟩, .local_get 17, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 6, .i32_const 4294967295#32, .relop .i32 .eq, .select, .local_tee 6,
  .eqz .i32, .br_if 0, .local_get 6, .i32_const 20#32, .binop .i32 .mul, .local_set 7,
  .local_get 16, .local_get 18, .i32_const 20#32, .binop .i32 .mul, .binop .i32 .add,
  .local_set 6, .loop (.empty) (wf_27_s13)]

@[expose] def wf_27_s15 : List WInstr := [.block (.empty) (wf_27_s14), .local_get 8,
  .i32_const 1#32, .binop .i32 .add, .local_tee 8, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_27_s16 : List WInstr := [.local_get 9, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 12#32, .binop .i32 .add, .local_set 10, .local_get 5,
  .i32_const 85#32, .binop .i32 .add, .local_set 11, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .local_tee 12, .i32_const 8#32, .binop .i32 .add, .local_set 13,
  .local_get 5, .i32_const 24#32, .binop .i32 .add, .local_set 14, .local_get 5,
  .i32_const 32#32, .binop .i32 .add, .local_set 15, .i32_const 1#32, .local_set 8,
  .loop (.empty) (wf_27_s15)]

@[expose] def wf_27_s17 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨136, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s18 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s19 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s20 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨176, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s21 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨164, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s22 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨152, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_27_s23 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 22, .local_get 22, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 192#32, .binop .i32 .sub, .local_tee 5,
  .local_set 22, .i32_const 1020#32, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 6, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 7, .local_get 5, .i32_const 160#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨152, 2⟩,
  .local_get 5, .local_get 0, .store .i32 .w32 ⟨148, 2⟩, .local_get 6, .local_get 7,
  .binop .i32 .sub, .local_tee 8, .i32_const 2#32, .binop .i32 .shr_s, .local_set 9,
  .block (.empty) (wf_27_s1), .local_get 5, .i32_const 188#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 148#32, .binop .i32 .add,
  .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .i32_const 148#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨164, 2⟩,
  .local_get 5, .i32_const 112#32, .binop .i32 .add, .local_get 0, .i32_const 2#32,
  .i32_const 3#32, .local_get 1, .i32_const 2#32, .relop .i32 .lt_u, .select, .i32_const 20#32,
  .i32_const 0#32, .local_set 23, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub]

@[expose] def wf_27_s24 : List WInstr := [.local_tee 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 22,
  .local_get 23, .store .i32 .w32 ⟨0, 2⟩, .call 15, .i32_const 1020#32, .local_get 22,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_27_s16),
  .block (.empty) (wf_27_s17), .block (.empty) (wf_27_s18), .block (.empty) (wf_27_s19),
  .block (.empty) (wf_27_s20), .block (.empty) (wf_27_s21), .block (.empty) (wf_27_s22),
  .local_get 5, .i32_const 192#32, .binop .i32 .add, .local_set 22, .i32_const 1020#32,
  .local_get 22, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_27_s25 : List WInstr :=
  wf_27_s23 ++ wf_27_s24

@[expose] def wf_27 : WFunc where
  name := "wasm_fn_26"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_27_s25

@[expose] def wf_28_s0 : List WInstr := [.i32_const 72#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 0#32, .i32_const 72#32, .memory_fill]

@[expose] def wf_28_s1 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 5, .local_get 6, .memory_copy]

@[expose] def wf_28_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 5,
  .local_get 2, .local_get 6, .call 289, .local_tee 8, .store .i32 .w32 ⟨96, 2⟩, .local_get 2,
  .local_get 8, .local_get 6, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨104, 2⟩,
  .block (.empty) (wf_28_s1), .local_get 2, .local_get 4, .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_28_s3 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 255#32, .local_get 7, .memory_fill]

@[expose] def wf_28_s4 : List WInstr := [.local_get 6, .local_get 3,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 3, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 12,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .lt_u, .br_if 0,
  .i32_const 0#32, .local_set 12, .br 1]

@[expose] def wf_28_s5 : List WInstr := [.local_get 12, .local_get 6, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .i32_const 0#32, .local_set 11,
  .i32_const 0#32, .local_set 12, .br 1]

@[expose] def wf_28_s6 : List WInstr := [.block (.empty) (wf_28_s4), .block (.empty) (wf_28_s5),
  .local_get 12, .i32_const 255#32, .binop .i32 .and, .local_set 11, .local_get 12,
  .i32_const 8#32, .binop .i32 .shr_u, .local_set 13, .i32_const 1#32, .local_set 12]

@[expose] def wf_28_s7 : List WInstr := [.local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 14,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0,
  .local_get 14, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 13, .i32_const 8#32, .binop .i32 .shl, .local_get 11, .binop .i32 .or,
  .i32_const 4294967295#32, .local_get 12, .select, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_28_s8 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .local_get 0, .call 1, .local_set 4, .i32_const 0#32, .local_set 11,
  .block (.empty) (wf_28_s6), .block (.empty) (wf_28_s7), .local_get 5, .local_get 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_28_s9 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 9, .local_get 3, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_28_s8)]

@[expose] def wf_28_s10 : List WInstr := [.local_get 9, .local_get 2,
  .load .i32 .w32 false ⟨68, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 9,
  .i32_const 32#32, .call 303, .local_tee 4, .store .i32 .w32 ⟨60, 2⟩, .local_get 2,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨68, 2⟩, .local_get 4,
  .local_set 9]

@[expose] def wf_28_s11 : List WInstr := [.local_get 9, .i32_const 255#32, .binop .i32 .and,
  .br_if 0, .local_get 2, .local_get 14, .store .i32 .w32 ⟨56, 2⟩, .local_get 2, .local_get 12,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .local_get 7, .store .i32 .w32 ⟨48, 2⟩, .local_get 2,
  .local_get 5, .store .i32 .w32 ⟨44, 2⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨52, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨44, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 1, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_get 3, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_get 2, .i32_const 60#32, .binop .i32 .add, .local_set 20,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 20,
  .store .i32 .w32 ⟨0, 2⟩, .call 62, .i32_const 1020#32, .local_get 19, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨64, 2⟩,
  .local_set 6, .local_get 2, .load .i32 .w32 false ⟨60, 2⟩, .local_set 4, .br 1]

@[expose] def wf_28_s12 : List WInstr := [.local_get 5, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_28_s11), .local_get 2, .local_get 14, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 2, .local_get 12, .store .i32 .w32 ⟨36, 2⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨36, 2⟩, .store .i64 .w64 ⟨24, 3⟩, .local_get 1, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .local_get 2, .i32_const 96#32, .binop .i32 .add,
  .local_get 3, .local_get 0, .local_get 2, .i32_const 72#32, .binop .i32 .add, .local_set 21,
  .local_set 20, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 19,
  .local_get 20, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 21, .store .i32 .w32 ⟨8, 2⟩,
  .call 63, .i32_const 1020#32, .local_get 19, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_28_s13 : List WInstr := [.local_get 6, .i32_const 4294967292#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 9, .local_get 2, .local_get 6,
  .i32_const 4294967288#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨64, 2⟩,
  .block (.empty) (wf_28_s12), .local_get 4, .local_set 9, .local_get 4, .local_get 6,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_28_s14 : List WInstr := [.local_get 5, .local_get 11,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .local_tee 10,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 13,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_28_s10), .local_get 9, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 9,
  .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨64, 2⟩, .local_get 9,
  .local_get 6, .relop .i32 .eq, .br_if 0, .loop (.empty) (wf_28_s13)]

@[expose] def wf_28_s15 : List WInstr := [.local_get 6, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_28_s16 : List WInstr := [.local_get 13, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u, .local_get 17, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_28_s17 : List WInstr := [.block (.empty) (wf_28_s15),
  .block (.empty) (wf_28_s16), .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_set 6]

@[expose] def wf_28_s18 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 6, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 16, .binop .i32 .sub,
  .local_tee 13, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 13,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 17, .i32_const 1#32, .binop .i32 .add,
  .local_set 18, .block (.empty) (wf_28_s17), .local_get 0, .local_get 16, .local_get 6,
  .local_get 18, .local_get 6, .local_get 18, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 18, .call 303, .local_tee 6, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 6, .local_get 18, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 6, .local_get 13, .binop .i32 .add, .local_set 6]

@[expose] def wf_28_s19 : List WInstr := [.block (.empty) (wf_28_s14), .local_get 11,
  .load .i32 .w8 false ⟨0, 0⟩, .local_get 8, .local_get 10, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 0#32, .relop .i32 .ne, .binop .i32 .xor, .local_set 3,
  .local_get 13, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .block (.empty) (wf_28_s18),
  .local_get 0, .local_get 6, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 6, .local_get 10, .i32_const 1#32, .binop .i32 .shl, .local_get 3, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .or, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .i32_const 4#32,
  .binop .i32 .add, .local_tee 11, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_28_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 11, .local_get 3, .load .i32 .w32 false ⟨40, 2⟩, .local_tee 15, .relop .i32 .eq,
  .br_if 0, .local_get 7, .i32_const 2#32, .binop .i32 .shr_s, .local_set 7, .local_get 2,
  .load .i32 .w32 false ⟨88, 2⟩, .local_get 2, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 12,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 14, .i32_const 0#32,
  .local_set 4, .i32_const 0#32, .local_set 9, .loop (.empty) (wf_28_s19), .local_get 4,
  .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_28_s21 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_28_s22 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 5, .binop .i32 .sub, .local_set 7, .i32_const 0#32, .local_set 8,
  .local_get 2, .i32_const 104#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨96, 3⟩, .block (.empty) (wf_28_s2),
  .local_get 2, .i32_const 84#32, .binop .i32 .add, .local_get 1, .call 61, .local_get 2,
  .local_get 7, .call 289, .local_tee 5, .store .i32 .w32 ⟨72, 2⟩, .local_get 2, .local_get 5,
  .local_get 7, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨80, 2⟩,
  .block (.empty) (wf_28_s3), .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 6, .store .i32 .w32 ⟨76, 2⟩, .block (.empty) (wf_28_s9),
  .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .block (.empty) (wf_28_s20), .local_get 5, .call 292,
  .block (.empty) (wf_28_s21), .local_get 2, .load .i32 .w32 false ⟨96, 2⟩, .local_tee 6,
  .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_28_s23 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 112#32, .binop .i32 .sub, .local_tee 2, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨16, 2⟩, .local_set 4, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 5, .block (.empty) (wf_28_s0), .local_get 0,
  .i32_const 0#32, .i32_const 16#32, .call 303, .local_tee 6, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 6, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 6,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .i32_const 0#32,
  .i32_const 16#32, .call 303, .local_tee 6, .store .i32 .w32 ⟨48, 2⟩, .local_get 6,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 6, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_28_s22), .local_get 2,
  .i32_const 112#32, .binop .i32 .add, .local_set 19, .i32_const 1020#32, .local_get 19,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_28 : WFunc where
  name := "wasm_fn_27"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_28_s23

@[expose] def funcsS03 : List WFunc := [wf_24, wf_25, wf_26, wf_27, wf_28]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS03
