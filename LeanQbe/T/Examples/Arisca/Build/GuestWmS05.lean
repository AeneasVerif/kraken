/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S05 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS05

open LeanQbe.T.Wasm

@[expose] def wf_36_s0 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 1, .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .local_set 9, .local_get 10, .i32_const 4#32,
  .binop .i32 .add, .local_set 10, .local_get 11, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 11, .eqz .i32, .br_if 4, .br 0]

@[expose] def wf_36_s1 : List WInstr := [.loop (.empty) (wf_36_s0)]

@[expose] def wf_36_s2 : List WInstr := [.local_get 0, .local_get 1, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 6, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 7,
  .local_get 0, .local_get 5, .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 8, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 9, .relop .i32 .ne, .br_if 0,
  .local_get 6, .local_set 9, .local_get 8, .local_set 10, .local_get 7, .local_set 11,
  .local_get 7, .eqz .i32, .br_if 2, .block (.empty) (wf_36_s1), .local_get 6, .local_set 9,
  .br 1]

@[expose] def wf_36_s3 : List WInstr := [.block (.empty) (wf_36_s2), .local_get 7, .local_get 9,
  .relop .i32 .lt_u, .local_set 9, .br 2]

@[expose] def wf_36_s4 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .ne,
  .br_if 1, .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_set 9, .local_get 8,
  .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 7, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 7, .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_36_s5 : List WInstr := [.loop (.empty) (wf_36_s4)]

@[expose] def wf_36_s6 : List WInstr := [.block (.empty) (wf_36_s5), .local_get 10,
  .local_get 11, .relop .i32 .lt_u, .local_set 12]

@[expose] def wf_36_s7 : List WInstr := [.block (.empty) (wf_36_s3), .block (.empty) (wf_36_s6),
  .local_get 10, .local_get 11, .relop .i32 .ne, .local_get 12, .binop .i32 .and, .local_set 9,
  .br 1]

@[expose] def wf_36_s8 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨20, 0⟩,
  .local_tee 9, .local_get 8, .load .i32 .w8 false ⟨20, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s9 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨21, 0⟩,
  .local_tee 9, .local_get 8, .load .i32 .w8 false ⟨21, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s10 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 9, .local_get 8, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s11 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨25, 0⟩,
  .local_tee 9, .local_get 8, .load .i32 .w8 false ⟨25, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s12 : List WInstr := [.block (.empty) (wf_36_s7),
  .block (.empty) (wf_36_s8), .block (.empty) (wf_36_s9), .block (.empty) (wf_36_s10),
  .block (.empty) (wf_36_s11), .local_get 6, .load .i32 .w32 false ⟨32, 2⟩, .local_get 8,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .lt_u, .local_set 9]

@[expose] def wf_36_s13 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .local_set 9, .local_get 10, .i32_const 4#32,
  .binop .i32 .add, .local_set 10, .local_get 8, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 8, .eqz .i32, .br_if 3, .br 0]

@[expose] def wf_36_s14 : List WInstr := [.local_get 0, .local_get 11, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 12,
  .local_get 0, .local_get 4, .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 5, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 9, .relop .i32 .ne, .br_if 0,
  .local_get 7, .local_set 9, .local_get 5, .local_set 10, .local_get 12, .local_set 8,
  .local_get 12, .eqz .i32, .br_if 2, .loop (.empty) (wf_36_s13)]

@[expose] def wf_36_s15 : List WInstr := [.block (.empty) (wf_36_s14), .local_get 12,
  .local_get 9, .relop .i32 .lt_u, .local_set 9, .br 2]

@[expose] def wf_36_s16 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 9, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .relop .i32 .ne,
  .br_if 1, .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_set 5, .local_get 12, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 12, .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_36_s17 : List WInstr := [.loop (.empty) (wf_36_s16)]

@[expose] def wf_36_s18 : List WInstr := [.block (.empty) (wf_36_s17), .local_get 9,
  .local_get 10, .relop .i32 .lt_u, .local_set 8]

@[expose] def wf_36_s19 : List WInstr := [.block (.empty) (wf_36_s15),
  .block (.empty) (wf_36_s18), .local_get 9, .local_get 10, .relop .i32 .ne, .local_get 8,
  .binop .i32 .and, .local_set 9, .br 1]

@[expose] def wf_36_s20 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨20, 0⟩,
  .local_tee 9, .local_get 5, .load .i32 .w8 false ⟨20, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s21 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨21, 0⟩,
  .local_tee 9, .local_get 5, .load .i32 .w8 false ⟨21, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s22 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 9, .local_get 5, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s23 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨25, 0⟩,
  .local_tee 9, .local_get 5, .load .i32 .w8 false ⟨25, 0⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 9, .local_get 10, .relop .i32 .lt_u, .local_set 9, .br 1]

@[expose] def wf_36_s24 : List WInstr := [.block (.empty) (wf_36_s19),
  .block (.empty) (wf_36_s20), .block (.empty) (wf_36_s21), .block (.empty) (wf_36_s22),
  .block (.empty) (wf_36_s23), .local_get 7, .load .i32 .w32 false ⟨32, 2⟩, .local_get 5,
  .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .lt_u, .local_set 9]

@[expose] def wf_36_s25 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_36_s24),
  .local_get 4, .local_get 11, .local_get 9, .select, .local_set 11]

@[expose] def wf_36_s26 : List WInstr := [.block (.empty) (wf_36_s12), .local_get 5,
  .local_get 1, .local_get 9, .select, .local_set 11, .block (.empty) (wf_36_s25),
  .local_get 11, .local_get 1, .relop .i32 .eq, .br_if 1, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .local_tee 10, .local_get 6,
  .i32_const 32#32, .binop .i32 .add, .local_tee 8, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .i32_const 24#32,
  .binop .i32 .add, .local_tee 7, .local_get 6, .i32_const 24#32, .binop .i32 .add,
  .local_tee 5, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 1,
  .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_tee 12, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .local_tee 4, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .local_tee 13, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 14, .local_get 6, .local_get 0, .local_get 11,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 9,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .local_get 9,
  .i32_const 32#32, .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .local_get 9]

@[expose] def wf_36_s27 : List WInstr := [.i32_const 24#32, .binop .i32 .add, .local_tee 8,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 12, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .local_tee 5, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 13, .local_get 9, .i32_const 8#32, .binop .i32 .add,
  .local_tee 12, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .local_get 14, .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .local_get 10,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .local_get 7,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 12, .local_get 4,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 9, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .local_set 1,
  .local_get 11, .i32_const 1#32, .binop .i32 .shl, .local_tee 4, .i32_const 1#32,
  .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_36_s28 : List WInstr :=
  wf_36_s26 ++ wf_36_s27

@[expose] def wf_36_s29 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .loop (.empty) (wf_36_s28)]

@[expose] def wf_36_s30 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_set 3, .block (.empty) (wf_36_s29)]

@[expose] def wf_36 : WFunc where
  name := "wasm_fn_35"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_36_s30

@[expose] def wf_37_s0 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 10,
  .i32_const 0#32, .local_get 9, .memory_fill]

@[expose] def wf_37_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 9, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_get 9, .local_get 10, .binop .i32 .sub, .i32_const 1#32,
  .binop .i32 .shr_s, .local_tee 9, .call 289, .local_tee 10, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 8, .local_get 10, .local_get 9, .binop .i32 .add, .local_tee 11,
  .store .i32 .w32 ⟨96, 2⟩, .block (.empty) (wf_37_s0), .local_get 8, .local_get 11,
  .store .i32 .w32 ⟨92, 2⟩]

@[expose] def wf_37_s2 : List WInstr := [.local_get 3, .local_get 4, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne,
  .br_if 3, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 9,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_37_s3 : List WInstr := [.local_get 19, .eqz .i32, .br_if 0,
  .loop (.empty) (wf_37_s2)]

@[expose] def wf_37_s4 : List WInstr := [.local_get 16, .local_get 10, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 11, .load .i32 .w8 false ⟨16, 0⟩,
  .local_get 19, .relop .i32 .ne, .br_if 1, .local_get 1, .local_set 3, .local_get 19,
  .local_set 9, .block (.empty) (wf_37_s3), .local_get 11, .load .i32 .w8 false ⟨20, 0⟩,
  .local_get 1, .load .i32 .w8 false ⟨20, 0⟩, .relop .i32 .ne, .br_if 1, .local_get 11,
  .load .i32 .w8 false ⟨21, 0⟩, .local_get 1, .load .i32 .w8 false ⟨21, 0⟩, .relop .i32 .ne,
  .br_if 1, .local_get 11, .load .i32 .w8 false ⟨24, 0⟩, .local_get 1,
  .load .i32 .w8 false ⟨24, 0⟩, .relop .i32 .ne, .br_if 1, .local_get 20, .local_get 10,
  .i32_const 1#32, .binop .i32 .add, .local_tee 10, .local_get 11, .load .i32 .w8 false ⟨25, 0⟩,
  .select, .local_set 20, .local_get 4, .i32_const 40#32, .binop .i32 .add, .local_set 4,
  .local_get 10, .local_get 12, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_37_s5 : List WInstr := [.loop (.empty) (wf_37_s4), .local_get 18,
  .local_set 10]

@[expose] def wf_37_s6 : List WInstr := [.local_get 20, .local_get 17, .relop .i32 .le_u,
  .br_if 0, .local_get 20, .local_get 10, .relop .i32 .ge_u, .br_if 0, .local_get 8,
  .local_get 15, .store .i64 .w64 ⟨56, 3⟩, .local_get 1, .local_get 1,
  .load .i32 .w8 false ⟨23, 0⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .local_get 1, .local_get 1,
  .load .i32 .w8 false ⟨22, 0⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 1, .local_get 1,
  .load .i32 .w8 false ⟨21, 0⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 1, .local_get 1,
  .load .i32 .w8 false ⟨20, 0⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 11, .local_get 1, .load .i32 .w8 false ⟨24, 0⟩,
  .local_set 18, .local_get 8, .local_get 15, .store .i64 .w64 ⟨24, 3⟩, .local_get 8,
  .i32_const 64#32, .binop .i32 .add, .local_get 0, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .local_get 2, .local_get 11, .local_get 4, .local_get 9, .local_get 3,
  .local_get 18, .local_get 8, .i32_const 84#32, .binop .i32 .add, .local_get 8,
  .i32_const 72#32, .binop .i32 .add, .local_set 28, .local_set 27, .local_set 26,
  .local_set 25, .local_set 24, .local_set 23, .local_set 22, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 64#32, .binop .i32 .sub]

@[expose] def wf_37_s7 : List WInstr := [.local_tee 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 21,
  .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 21, .local_get 23, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 21, .local_get 24, .store .i32 .w32 ⟨16, 2⟩, .local_get 21, .local_get 25,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 21, .local_get 26, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 21, .local_get 27, .store .i32 .w32 ⟨40, 2⟩, .local_get 21, .local_get 28,
  .store .i32 .w32 ⟨48, 2⟩, .call 49, .i32_const 1020#32, .local_get 21, .i32_const 64#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .load .i32 .w8 false ⟨68, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 8, .local_get 19,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 8, .local_get 1, .store .i32 .w32 ⟨32, 2⟩, .local_get 8,
  .local_get 13, .store .i64 .w64 ⟨40, 3⟩, .local_get 8, .local_get 14,
  .store .i64 .w64 ⟨48, 3⟩, .local_get 8, .local_get 14, .store .i64 .w64 ⟨16, 3⟩, .local_get 8,
  .local_get 13, .store .i64 .w64 ⟨8, 3⟩, .local_get 8, .local_get 8,
  .load .i64 .w64 false ⟨32, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .local_get 8, .i32_const 8#32, .binop .i32 .add, .local_get 17,
  .local_get 20, .local_get 10, .local_get 8, .load .i32 .w32 false ⟨64, 2⟩, .local_get 9,
  .local_get 3, .local_get 8, .local_get 5, .local_get 6, .local_get 7, .local_set 29,
  .local_set 28, .local_set 27, .local_set 26, .local_set 25, .local_set 24, .local_set 23]

@[expose] def wf_37_s8 : List WInstr := [.local_set 22, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 64#32, .binop .i32 .sub, .local_tee 21,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 21, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 21,
  .local_get 23, .store .i32 .w32 ⟨8, 2⟩, .local_get 21, .local_get 24,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 21, .local_get 25, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 21, .local_get 26, .store .i32 .w32 ⟨32, 2⟩, .local_get 21, .local_get 27,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 21, .local_get 28, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 21, .local_get 29, .store .i32 .w32 ⟨56, 2⟩, .call 50, .i32_const 1020#32,
  .local_get 21, .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_37_s9 : List WInstr :=
  wf_37_s6 ++ wf_37_s7 ++ wf_37_s8

@[expose] def wf_37_s10 : List WInstr := [.local_get 12, .local_get 10, .local_tee 17,
  .i32_const 1#32, .binop .i32 .add, .local_tee 3, .local_get 12, .local_get 3,
  .relop .i32 .gt_u, .select, .local_set 18, .local_get 16, .local_get 17, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 1, .load .i32 .w8 false ⟨16, 0⟩, .local_set 19,
  .i32_const 0#32, .local_set 4, .local_get 17, .local_set 20, .block (.empty) (wf_37_s5),
  .block (.empty) (wf_37_s9), .local_get 10, .local_get 12, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_37_s11 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 12, .eqz .i32, .br_if 0, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .local_set 13,
  .local_get 3, .load .i64 .w64 false ⟨0, 2⟩, .local_set 14, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 15, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 16, .i32_const 0#32, .local_set 10, .loop (.empty) (wf_37_s10), .local_get 8,
  .load .i32 .w32 false ⟨72, 2⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_37_s12 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_37_s13 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨100, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_37_s14 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨88, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_37_s15 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 21, .local_get 21, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 21,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 21, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 21, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 128#32, .binop .i32 .sub, .local_tee 8,
  .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .i32_const 96#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .local_get 0, .store .i32 .w32 ⟨84, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨88, 2⟩, .block (.empty) (wf_37_s1), .local_get 8, .i32_const 84#32,
  .binop .i32 .add, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 116#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 108#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨100, 2⟩,
  .local_get 8, .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨72, 2⟩, .block (.empty) (wf_37_s11), .block (.empty) (wf_37_s12),
  .block (.empty) (wf_37_s13), .block (.empty) (wf_37_s14), .local_get 8, .i32_const 128#32,
  .binop .i32 .add, .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_37 : WFunc where
  name := "wasm_fn_36"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_37_s15

@[expose] def wf_38_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨12, 0⟩,
  .local_tee 5, .i32_const 3#32, .relop .i32 .gt_u, .br_if 0, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .load .i32 .w32 false ⟨1656, 2⟩, .local_set 4]

@[expose] def wf_38_s1 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 7, .relop .i32 .eq, .br_if 1, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .local_set 5, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6,
  .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_38_s2 : List WInstr := [.local_get 4, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 6,
  .relop .i32 .ne, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 7,
  .local_get 6, .eqz .i32, .br_if 1, .local_get 4, .local_set 6, .loop (.empty) (wf_38_s1)]

@[expose] def wf_38_s3 : List WInstr := [.block (.empty) (wf_38_s2), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨48, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_38_s4 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .call 292]

@[expose] def wf_38_s5 : List WInstr := [.local_get 6, .local_get 2,
  .load .i32 .w32 false ⟨24, 2⟩, .local_get 5, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_38_s4), .local_get 2, .local_get 6, .call 289, .local_tee 5,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 2, .local_get 5, .local_get 6, .binop .i32 .add,
  .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_38_s6 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 0#32, .local_get 6, .memory_fill]

@[expose] def wf_38_s7 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 8, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .binop .i32 .sub,
  .local_tee 9, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .load .i32 .w32 false ⟨16, 2⟩, .local_get 10, .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub,
  .local_tee 6, .relop .i32 .ge_u, .br_if 0, .local_get 2, .local_get 5,
  .store .i32 .w32 ⟨20, 2⟩, .block (.empty) (wf_38_s5), .block (.empty) (wf_38_s6),
  .i32_const 1#32, .local_set 11, .local_get 2, .i32_const 1#32, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 2, .local_get 5, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .br 1]

@[expose] def wf_38_s8 : List WInstr := [.local_get 5, .local_get 8, .relop .i32 .eq, .br_if 0,
  .local_get 9, .i32_const 4294967292#32, .binop .i32 .add, .i32_const 4294967292#32,
  .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 6, .eqz .i32, .br_if 0,
  .local_get 5, .i32_const 0#32, .local_get 6, .memory_fill]

@[expose] def wf_38_s9 : List WInstr := [.block (.empty) (wf_38_s7), .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨40, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 11,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 11, .br_if 0, .block (.empty) (wf_38_s8),
  .i32_const 1#32, .local_set 11, .local_get 2, .i32_const 1#32, .store .i32 .w32 ⟨40, 2⟩]

@[expose] def wf_38_s10 : List WInstr := [.local_get 8, .local_get 2,
  .load .i32 .w32 false ⟨36, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 8,
  .i32_const 32#32, .call 303, .local_tee 8, .store .i32 .w32 ⟨28, 2⟩, .local_get 2,
  .local_get 8, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_38_s11 : List WInstr := [.local_get 16, .local_get 15, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 21, .br 1]

@[expose] def wf_38_s12 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 21, .i32_const 1#32, .binop .i32 .shr_u, .local_get 21, .binop .i32 .add,
  .local_set 21, .br 1]

@[expose] def wf_38_s13 : List WInstr := [.block (.empty) (wf_38_s11),
  .block (.empty) (wf_38_s12), .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_set 21]

@[expose] def wf_38_s14 : List WInstr := [.local_get 17, .local_get 16, .relop .i32 .ne,
  .br_if 0, .local_get 16, .local_get 15, .binop .i32 .sub, .local_tee 8,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 21, .i32_const 1#32, .binop .i32 .add, .local_set 9,
  .block (.empty) (wf_38_s13), .local_get 15, .local_get 21, .local_get 9, .local_get 21,
  .local_get 9, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 9,
  .call 303, .local_tee 15, .local_get 9, .binop .i32 .add, .local_set 16, .local_get 15,
  .local_get 8, .binop .i32 .add, .local_set 17]

@[expose] def wf_38_s15 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_38_s14), .local_get 17, .local_get 6, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 17, .i32_const 4#32, .binop .i32 .add, .local_set 17]

@[expose] def wf_38_s16 : List WInstr := [.local_get 13, .local_get 12, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_38_s17 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_38_s18 : List WInstr := [.block (.empty) (wf_38_s16),
  .block (.empty) (wf_38_s17), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_38_s19 : List WInstr := [.local_get 14, .local_get 13, .relop .i32 .ne,
  .br_if 0, .local_get 13, .local_get 12, .binop .i32 .sub, .local_tee 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 9, .i32_const 1#32, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_38_s18), .local_get 12, .local_get 9, .local_get 8, .local_get 9,
  .local_get 8, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 8,
  .call 303, .local_tee 12, .local_get 8, .binop .i32 .add, .local_set 13, .local_get 12,
  .local_get 6, .binop .i32 .add, .local_set 14]

@[expose] def wf_38_s20 : List WInstr := [.local_get 22, .i64_const 1095216660480#64,
  .binop .i64 .and, .i64_const 4294967296#64, .relop .i64 .ne, .br_if 0,
  .block (.empty) (wf_38_s15), .block (.empty) (wf_38_s19), .local_get 14, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 14, .i32_const 4#32, .binop .i32 .add, .local_set 14,
  .br 1]

@[expose] def wf_38_s21 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .relop .i32 .eq, .br_if 1, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_set 6, .local_get 9, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9,
  .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_38_s22 : List WInstr := [.loop (.empty) (wf_38_s21)]

@[expose] def wf_38_s23 : List WInstr := [.local_get 19, .local_get 18, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_38_s24 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_38_s25 : List WInstr := [.block (.empty) (wf_38_s23),
  .block (.empty) (wf_38_s24), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_38_s26 : List WInstr := [.local_get 20, .local_get 19, .relop .i32 .ne,
  .br_if 0, .local_get 19, .local_get 18, .binop .i32 .sub, .local_tee 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 9, .i32_const 1#32, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_38_s25), .local_get 18, .local_get 9, .local_get 8, .local_get 9,
  .local_get 8, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 8,
  .call 303, .local_tee 18, .local_get 8, .binop .i32 .add, .local_set 19, .local_get 18,
  .local_get 6, .binop .i32 .add, .local_set 20]

@[expose] def wf_38_s27 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 6, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 9, .eqz .i32, .br_if 0,
  .block (.empty) (wf_38_s22), .block (.empty) (wf_38_s26), .local_get 20, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 20, .i32_const 4#32, .binop .i32 .add, .local_set 20,
  .br 1]

@[expose] def wf_38_s28 : List WInstr := [.local_get 21, .local_get 8, .binop .i32 .sub,
  .local_tee 6, .i32_const 4294967288#32, .relop .i32 .ne, .br_if 0, .local_get 21,
  .local_set 24, .br 1]

@[expose] def wf_38_s29 : List WInstr := [.local_get 21, .local_get 8, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 21, .br 1]

@[expose] def wf_38_s30 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 24, .i32_const 1#32, .binop .i32 .shr_u, .local_get 24, .binop .i32 .add,
  .local_set 21, .br 1]

@[expose] def wf_38_s31 : List WInstr := [.block (.empty) (wf_38_s29),
  .block (.empty) (wf_38_s30), .local_get 6, .i32_const 2#32, .binop .i32 .shr_u, .local_set 21]

@[expose] def wf_38_s32 : List WInstr := [.local_get 21, .local_get 2,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 24, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_38_s28), .local_get 6, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 24,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .block (.empty) (wf_38_s31), .local_get 2,
  .local_get 8, .local_get 21, .local_get 9, .local_get 21, .local_get 9, .relop .i32 .gt_u,
  .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 9, .call 303, .local_tee 8,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 2, .local_get 8, .local_get 9, .binop .i32 .add,
  .local_tee 24, .store .i32 .w32 ⟨36, 2⟩, .local_get 8, .local_get 6, .binop .i32 .add,
  .local_set 21]

@[expose] def wf_38_s33 : List WInstr := [.local_get 24, .local_get 8, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 24, .br 1]

@[expose] def wf_38_s34 : List WInstr := [.local_get 23, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 25, .i32_const 1#32, .binop .i32 .shr_u, .local_get 25, .binop .i32 .add,
  .local_set 24, .br 1]

@[expose] def wf_38_s35 : List WInstr := [.block (.empty) (wf_38_s33),
  .block (.empty) (wf_38_s34), .local_get 23, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 24]

@[expose] def wf_38_s36 : List WInstr := [.local_get 5, .local_get 24, .relop .i32 .ne,
  .br_if 0, .local_get 24, .local_get 8, .binop .i32 .sub, .local_tee 23,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 23, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 25, .i32_const 1#32, .binop .i32 .add, .local_set 5,
  .block (.empty) (wf_38_s35), .local_get 2, .local_get 8, .local_get 24, .local_get 5,
  .local_get 24, .local_get 5, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 5, .call 303, .local_tee 8, .store .i32 .w32 ⟨28, 2⟩, .local_get 2, .local_get 8,
  .local_get 5, .binop .i32 .add, .local_tee 24, .store .i32 .w32 ⟨36, 2⟩, .local_get 8,
  .local_get 23, .binop .i32 .add, .local_set 5]

@[expose] def wf_38_s37 : List WInstr := [.local_get 21, .local_get 6, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9,
  .block (.empty) (wf_38_s36), .local_get 5, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 5, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_tee 5, .store .i32 .w32 ⟨32, 2⟩, .local_get 6,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_38_s38 : List WInstr := [.block (.empty) (wf_38_s20), .local_get 2,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 6,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 5, .relop .i32 .le_u,
  .br_if 0, .local_get 6, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_tee 23,
  .binop .i32 .add, .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_get 11, .relop .i32 .eq,
  .br_if 0, .local_get 6, .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_38_s27),
  .block (.empty) (wf_38_s32), .local_get 21, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 21, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 21,
  .i32_const 8#32, .binop .i32 .add, .local_tee 5, .store .i32 .w32 ⟨32, 2⟩, .local_get 10,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 23, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 21, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 6, .eqz .i32,
  .br_if 0, .local_get 6, .i32_const 2#32, .binop .i32 .shl, .local_set 6,
  .loop (.empty) (wf_38_s37)]

@[expose] def wf_38_s39 : List WInstr := [.local_get 5, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 21, .load .i64 .w64 false ⟨0, 2⟩, .local_set 22, .local_get 2,
  .local_get 21, .store .i32 .w32 ⟨32, 2⟩, .local_get 22, .wrap_i64, .local_set 5,
  .block (.empty) (wf_38_s38), .local_get 2, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 8,
  .local_get 2, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_38_s40 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .eqz .i32,
  .br_if 1, .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_tee 5, .local_get 20,
  .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_38_s41 : List WInstr := [.loop (.empty) (wf_38_s40)]

@[expose] def wf_38_s42 : List WInstr := [.local_get 20, .local_get 18, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_get 4, .relop .i32 .ne, .br_if 0, .local_get 18,
  .local_get 20, .relop .i32 .eq, .br_if 1, .local_get 18, .local_set 5,
  .block (.empty) (wf_38_s41), .local_get 5, .local_get 20, .relop .i32 .eq, .br_if 1]

@[expose] def wf_38_s43 : List WInstr := [.block (.empty) (wf_38_s42), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨48, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_38_s44 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨31, 0⟩, .br_if 0,
  .i32_const 0#32, .local_set 2, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_38_s45 : List WInstr := [.block (.empty) (wf_38_s44), .local_get 0,
  .local_get 3, .load .i32 .w8 false ⟨27, 0⟩, .store .i32 .w8 ⟨40, 0⟩, .local_get 0,
  .local_get 16, .store .i32 .w32 ⟨36, 2⟩, .local_get 0, .local_get 17,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 15, .store .i32 .w32 ⟨28, 2⟩, .local_get 0,
  .local_get 13, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 14,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 12, .store .i32 .w32 ⟨16, 2⟩, .local_get 0,
  .local_get 19, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 20, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 18, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .load .i32 .w16 false ⟨28, 0⟩,
  .store .i32 .w16 ⟨41, 0⟩, .local_get 0, .i32_const 43#32, .binop .i32 .add, .local_get 3,
  .i32_const 27#32, .binop .i32 .add, .i32_const 3#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .i32_const 0#32, .local_set 15,
  .local_get 0, .i32_const 67305474#32, .local_get 5, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .shr_u, .i32_const 0#32, .local_get 5, .i32_const 4#32, .relop .i32 .lt_u,
  .select, .store .i32 .w8 ⟨44, 0⟩, .i32_const 1#32, .local_set 2, .i32_const 0#32,
  .local_set 12, .i32_const 0#32, .local_set 18]

@[expose] def wf_38_s46 : List WInstr := [.block (.empty) (wf_38_s43), .local_get 3,
  .local_get 4, .store .i32 .w32 ⟨44, 2⟩, .local_get 3, .local_get 18, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 3, .local_get 12, .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 14,
  .local_get 12, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 5,
  .local_get 3, .local_get 3, .load .i64 .w64 false ⟨40, 2⟩, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 3, .local_get 3, .load .i64 .w64 false ⟨32, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 2, .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 5, .call 43, .local_set 2, .local_get 3, .i32_const 27#32,
  .binop .i32 .add, .local_get 1, .load .i32 .w8 false ⟨12, 0⟩, .local_tee 5, .local_get 2,
  .call 44, .block (.empty) (wf_38_s45), .local_get 0, .local_get 2, .store .i32 .w8 ⟨48, 0⟩]

@[expose] def wf_38_s47 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .local_get 15,
  .call 292]

@[expose] def wf_38_s48 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_38_s49 : List WInstr := [.block (.empty) (wf_38_s3),
  .block (.empty) (wf_38_s9), .local_get 2, .local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨32, 2⟩, .block (.empty) (wf_38_s10), .local_get 8,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 8, .local_get 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 8, .i32_const 8#32, .binop .i32 .add, .local_tee 5,
  .store .i32 .w32 ⟨32, 2⟩, .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 13,
  .i32_const 0#32, .local_set 14, .i32_const 0#32, .local_set 15, .i32_const 0#32,
  .local_set 16, .i32_const 0#32, .local_set 17, .i32_const 0#32, .local_set 18,
  .i32_const 0#32, .local_set 19, .i32_const 0#32, .local_set 20, .loop (.empty) (wf_38_s39),
  .block (.empty) (wf_38_s46), .block (.empty) (wf_38_s47), .block (.empty) (wf_38_s48),
  .local_get 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_38_s50 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 3, .local_set 26, .i32_const 1020#32,
  .local_get 26, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4,
  .block (.empty) (wf_38_s0), .block (.empty) (wf_38_s49), .local_get 3, .i32_const 48#32,
  .binop .i32 .add, .local_set 26, .i32_const 1020#32, .local_get 26, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_38 : WFunc where
  name := "wasm_fn_37"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_38_s50

@[expose] def wf_39_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 4#32,
  .binop .i32 .shr_s, .i32_const 2#32, .binop .i32 .add, .local_get 4, .local_get 3,
  .binop .i32 .sub, .local_tee 7, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u,
  .br_if 4, .local_get 0, .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 7, .i32_const 1#32,
  .binop .i32 .shr_s, .local_tee 7, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_get 3,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .gt_u, .br_if 1, .br 2]

@[expose] def wf_39_s1 : List WInstr := [.block (.empty) (wf_39_s0), .i32_const 64#32,
  .local_set 7, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .binop .i32 .sub,
  .i32_const 255#32, .relop .i32 .gt_u, .br_if 1]

@[expose] def wf_39_s2 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_39_s3 : List WInstr := [.block (.empty) (wf_39_s1), .block (.empty) (wf_39_s2),
  .local_get 0, .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_tee 8, .call 289,
  .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .local_get 8,
  .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .br 1]

@[expose] def wf_39_s4 : List WInstr := [.block (.empty) (wf_39_s3), .local_get 7,
  .i32_const 2#32, .binop .i32 .shl, .local_set 8]

@[expose] def wf_39_s5 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 255#32, .local_get 8, .memory_fill]

@[expose] def wf_39_s6 : List WInstr := [.local_get 12, .i64_const 6#64, .binop .i64 .shl,
  .local_get 12, .i64_const 2#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 7,
  .load .i64 .w32 false ⟨0, 2⟩, .local_tee 13, .i64_const 30#64, .binop .i64 .shr_u,
  .local_get 13, .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul,
  .binop .i64 .add, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_get 12,
  .binop .i64 .xor, .local_set 12, .local_get 7, .i32_const 4#32, .binop .i32 .add,
  .local_set 7, .local_get 8, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 8,
  .br_if 0]

@[expose] def wf_39_s7 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .i32_const 2#32, .binop .i32 .shl, .local_set 8, .loop (.empty) (wf_39_s6)]

@[expose] def wf_39_s8 : List WInstr := [.local_get 7, .local_get 9, .binop .i32 .and,
  .local_tee 8, .i32_const 1#32, .binop .i32 .add, .local_set 7, .local_get 3, .local_get 8,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 8,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_39_s9 : List WInstr := [.local_get 6, .local_get 11, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨16, 0⟩, .local_tee 8,
  .extend_i32_u, .i64_const 11400714819323198485#64, .binop .i64 .xor, .local_set 12,
  .block (.empty) (wf_39_s7), .local_get 12, .i64_const 30#64, .binop .i64 .shr_u,
  .local_get 12, .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul,
  .local_tee 12, .i64_const 31#64, .binop .i64 .shr_u, .local_get 12, .binop .i64 .xor,
  .wrap_i64, .local_set 7, .loop (.empty) (wf_39_s8), .local_get 8, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .i32_const 1#32, .binop .i32 .add, .local_tee 11,
  .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_39_s10 : List WInstr := [.block (.empty) (wf_39_s4),
  .block (.empty) (wf_39_s5), .local_get 0, .local_get 3, .local_get 7, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨4, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 6, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 9, .local_get 5, .local_get 6, .binop .i32 .sub, .i32_const 5#32,
  .binop .i32 .shr_s, .local_set 10, .i32_const 0#32, .local_set 11, .loop (.empty) (wf_39_s9)]

@[expose] def wf_39_s11 : List WInstr := [.local_get 12, .i64_const 6#64, .binop .i64 .shl,
  .local_get 12, .i64_const 2#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 7,
  .load .i64 .w32 false ⟨0, 2⟩, .local_tee 13, .i64_const 30#64, .binop .i64 .shr_u,
  .local_get 13, .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul,
  .binop .i64 .add, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_get 12,
  .binop .i64 .xor, .local_set 12, .local_get 7, .i32_const 4#32, .binop .i32 .add,
  .local_set 7, .local_get 8, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 8,
  .br_if 0]

@[expose] def wf_39_s12 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .i32_const 2#32, .binop .i32 .shl, .local_set 8, .local_get 1, .local_set 7,
  .loop (.empty) (wf_39_s11)]

@[expose] def wf_39_s13 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 1, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 8, .i32_const 4#32,
  .binop .i32 .add, .local_set 8, .local_get 9, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 9, .eqz .i32, .br_if 4, .br 0]

@[expose] def wf_39_s14 : List WInstr := [.local_get 6, .local_get 7, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 10, .load .i32 .w8 false ⟨16, 0⟩,
  .local_get 11, .relop .i32 .ne, .br_if 0, .local_get 10, .local_set 7, .local_get 1,
  .local_set 8, .local_get 11, .local_set 9, .local_get 11, .eqz .i32, .br_if 3,
  .loop (.empty) (wf_39_s13)]

@[expose] def wf_39_s15 : List WInstr := [.block (.empty) (wf_39_s14), .local_get 3,
  .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_get 14, .binop .i32 .and,
  .local_tee 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_39_s16 : List WInstr := [.local_get 3, .local_get 14, .local_get 12,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 12, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 12, .i64_const 31#64,
  .binop .i64 .shr_u, .local_get 12, .binop .i64 .xor, .wrap_i64, .binop .i32 .and,
  .local_tee 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_39_s15)]

@[expose] def wf_39_s17 : List WInstr := [.local_get 5, .local_get 6, .relop .i32 .eq,
  .local_tee 3, .eqz .i32, .br_if 0, .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_39_s18 : List WInstr := [.local_get 15, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_39_s19 : List WInstr := [.block (.empty) (wf_39_s17),
  .block (.empty) (wf_39_s18), .local_get 15, .i32_const 4#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_39_s20 : List WInstr := [.local_get 1, .local_get 3, .binop .i32 .add,
  .local_tee 7, .local_get 9, .local_get 3, .binop .i32 .add, .local_tee 8,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .local_get 8, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 8, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 24#32,
  .binop .i32 .add, .local_get 8, .i32_const 24#32, .binop .i32 .add, .local_tee 6,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 28#32,
  .binop .i32 .add, .local_get 8, .i32_const 28#32, .binop .i32 .add, .local_tee 10,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 20#32,
  .binop .i32 .add, .local_get 8, .i32_const 20#32, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_set 3, .local_get 11, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 11, .br_if 0]

@[expose] def wf_39_s21 : List WInstr := [.local_get 3, .br_if 0, .i32_const 0#32, .local_set 3,
  .local_get 14, .local_set 11, .loop (.empty) (wf_39_s20)]

@[expose] def wf_39_s22 : List WInstr := [.local_get 7, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_39_s23 : List WInstr := [.local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_39_s24 : List WInstr := [.local_get 7, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_39_s25 : List WInstr := [.block (.empty) (wf_39_s22),
  .block (.empty) (wf_39_s23), .block (.empty) (wf_39_s24), .local_get 7, .i32_const 48#32,
  .binop .i32 .add, .local_tee 7, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_39_s26 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 7, .local_get 9, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_39_s25), .local_get 9, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 7]

@[expose] def wf_39_s27 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_39_s28 : List WInstr := [.block (.empty) (wf_39_s26),
  .block (.empty) (wf_39_s27), .local_get 9, .i32_const 32#32, .binop .i32 .add, .local_tee 9,
  .local_get 11, .relop .i32 .ne, .br_if 0]

@[expose] def wf_39_s29 : List WInstr := [.local_get 9, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 11, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_39_s28), .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_set 9]

@[expose] def wf_39_s30 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_39_s31 : List WInstr := [.local_get 15, .i32_const 4294967264#32,
  .relop .i32 .eq, .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .add, .local_set 7,
  .block (.empty) (wf_39_s19), .local_get 8, .local_get 7, .local_get 8, .local_get 7,
  .relop .i32 .gt_u, .select, .local_tee 18, .i32_const 5#32, .binop .i32 .shl, .call 289,
  .local_set 1, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_set 9,
  .block (.empty) (wf_39_s21), .block (.empty) (wf_39_s29), .block (.empty) (wf_39_s30),
  .local_get 0, .local_get 1, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 1,
  .local_get 15, .binop .i32 .add, .local_tee 5, .store .i32 .w32 ⟨16, 2⟩, .local_get 0,
  .local_get 1, .local_get 18, .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_39_s32 : List WInstr := [.local_get 5, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 16, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .local_tee 17, .local_get 1, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .block (.empty) (wf_39_s31), .local_get 5, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .local_get 16, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 17, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 10, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨16, 2⟩, .br 1]

@[expose] def wf_39_s33 : List WInstr := [.block (.empty) (wf_39_s32), .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_set 12, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 13, .local_get 5, .i32_const 16#32, .binop .i32 .add,
  .local_get 1, .i32_const 16#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 12,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .local_get 13, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .i32_const 0#32, .store .i32 .w32 ⟨28, 2⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 10, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_39_s34 : List WInstr := [.block (.empty) (wf_39_s16), .local_get 5,
  .local_get 6, .binop .i32 .sub, .local_tee 15, .i32_const 5#32, .binop .i32 .shr_s,
  .local_set 14, .block (.empty) (wf_39_s33), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_39_s35 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_39_s10), .local_get 1,
  .load .i32 .w8 false ⟨16, 0⟩, .local_tee 11, .extend_i32_u,
  .i64_const 11400714819323198485#64, .binop .i64 .xor, .local_set 12, .local_get 4,
  .local_get 3, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 14, .block (.empty) (wf_39_s12), .block (.empty) (wf_39_s34),
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .i32_const 20#32, .binop .i32 .add]

@[expose] def wf_39 : WFunc where
  name := "wasm_fn_38"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32,
    .i32, .i32, .i32, .i32]
  body := wf_39_s35

@[expose] def funcsS05 : List WFunc := [wf_36, wf_37, wf_38, wf_39]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS05
