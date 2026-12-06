/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S07 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS07

open LeanQbe.T.Wasm

@[expose] def wf_48_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .eqz .i32,
  .br_if 1, .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 0, .local_get 8,
  .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_48_s1 : List WInstr := [.loop (.empty) (wf_48_s0)]

@[expose] def wf_48_s2 : List WInstr := [.block (.empty) (wf_48_s1), .local_get 0, .local_get 8,
  .relop .i32 .ne, .br_if 2]

@[expose] def wf_48_s3 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 8, .local_get 9, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .i32_const 0#32, .local_get 10, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 10,
  .local_get 7, .i32_const 95#32, .binop .i32 .add, .call 52, .local_get 0,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 0, .local_get 10, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_48_s4 : List WInstr := [.local_get 9, .local_get 8, .relop .i32 .eq, .br_if 0,
  .local_get 0, .i32_const 2#32, .binop .i32 .shr_s, .local_set 10, .local_get 9, .local_set 0,
  .block (.empty) (wf_48_s2), .local_get 10, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 9, .i32_const 1#32, .local_get 10, .local_get 7, .i32_const 95#32,
  .binop .i32 .add, .call 52, .local_get 9, .i32_const 0#32, .local_get 10, .local_get 7,
  .i32_const 95#32, .binop .i32 .add, .call 52, .local_get 10, .i32_const 2#32,
  .binop .i32 .shl, .local_get 9, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 0, .loop (.empty) (wf_48_s3)]

@[expose] def wf_48_s5 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 8, .local_get 7, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 0, .i32_const 16#32, .relop .i32 .ne, .br_if 0, .local_get 7,
  .load .i32 .w32 false ⟨84, 2⟩, .local_get 7, .load .i32 .w32 false ⟨80, 2⟩, .binop .i32 .sub,
  .i32_const 240#32, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_48_s4), .local_get 7,
  .i32_const 4#32, .store .i32 .w32 ⟨48, 2⟩, .local_get 7, .local_get 9,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 0, .store .i32 .w32 ⟨36, 2⟩, .local_get 7, .local_get 7,
  .load .i32 .w32 false ⟨72, 2⟩, .local_get 0, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨40, 2⟩, .local_get 7, .local_get 7,
  .load .i64 .w64 false ⟨44, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 7, .local_get 7,
  .load .i64 .w64 false ⟨36, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .local_get 7, .i32_const 8#32, .binop .i32 .add,
  .local_get 1, .call 45, .local_get 4, .call 53, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 0, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 9, .local_get 5, .local_get 7, .i32_const 52#32, .binop .i32 .add, .call 54,
  .local_get 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_48_s6 : List WInstr := [.local_get 7, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 10, .binop .i32 .sub, .i32_const 10#32,
  .binop .i32 .div_s, .store .i32 .w32 ⟨32, 2⟩, .local_get 7, .local_get 7,
  .load .i64 .w64 false ⟨28, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 1,
  .local_get 9, .local_get 0, .binop .i32 .sub, .i32_const 40#32, .binop .i32 .div_s,
  .local_get 7, .local_get 6, .local_set 12, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 11,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .call 55,
  .i32_const 1020#32, .local_get 11, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_48_s7 : List WInstr :=
  wf_48_s5 ++ wf_48_s6

@[expose] def wf_48_s8 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_48_s9 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_48_s10 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨16, 0⟩,
  .i32_const 4#32, .relop .i32 .ne, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 52#32, .binop .i32 .add,
  .local_get 0, .local_get 1, .local_get 2, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .local_set 12, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 11,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .call 51, .i32_const 1020#32, .local_get 11,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_48_s7),
  .block (.empty) (wf_48_s8), .block (.empty) (wf_48_s9), .local_get 7,
  .load .i32 .w32 false ⟨56, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_48_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 11, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 11,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 11, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 96#32,
  .binop .i32 .sub, .local_tee 7, .local_set 11, .i32_const 1020#32, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_48_s10), .local_get 7, .i32_const 96#32,
  .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_48 : WFunc where
  name := "wasm_fn_47"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_48_s11

@[expose] def wf_49_s0 : List WInstr := [.local_get 11, .load .i32 .w32 false ⟨48, 2⟩,
  .local_get 11, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 15, .binop .i32 .sub,
  .i32_const 8#32, .relop .i32 .ne, .br_if 0, .local_get 11, .load .i32 .w32 false ⟨72, 2⟩,
  .local_get 12, .binop .i32 .sub, .i32_const 64#32, .relop .i32 .gt_u, .br_if 0, .local_get 11,
  .local_get 11, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 17, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 11, .load .i32 .w32 false ⟨60, 2⟩, .local_set 21, .local_get 11, .i32_const 2#32,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 11, .local_get 21, .local_get 17, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨20, 2⟩, .local_get 11, .local_get 5,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 11, .local_get 4, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 11, .local_get 11, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 11, .local_get 11, .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 11, .local_get 11, .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 16, .local_get 19, .local_get 9, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .local_get 11, .local_get 10, .call 43, .local_tee 10, .i32_const 15#32, .binop .i32 .xor,
  .local_get 10, .local_get 16, .i32_const 1#32, .binop .i32 .and, .select, .local_get 8,
  .relop .i32 .eq, .local_tee 17, .select, .local_set 19, .i32_const 1#32, .local_get 20,
  .local_get 17, .select, .local_set 20]

@[expose] def wf_49_s1 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_49_s2 : List WInstr := [.local_get 11, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_49_s3 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .local_get 15,
  .call 292]

@[expose] def wf_49_s4 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 16, .i32_const 1#32, .binop .i32 .shr_u, .local_tee 10, .local_get 7,
  .relop .i32 .eq, .br_if 0, .local_get 10, .local_get 6, .relop .i32 .eq, .br_if 0,
  .local_get 10, .local_get 4, .relop .i32 .eq, .br_if 0, .local_get 10, .local_get 5,
  .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 40#32, .binop .i32 .add, .local_get 1,
  .local_get 10, .local_get 4, .local_get 5, .local_get 3, .local_set 24, .local_set 23,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 22, .local_get 23,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 22, .local_get 24, .store .i32 .w32 ⟨8, 2⟩, .call 59,
  .i32_const 1020#32, .local_get 22, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .i32_const 3#32, .local_set 17, .local_get 11,
  .load .i32 .w32 false ⟨68, 2⟩, .local_set 12, .block (.empty) (wf_49_s0),
  .block (.empty) (wf_49_s1), .block (.empty) (wf_49_s2), .block (.empty) (wf_49_s3),
  .local_get 17, .br_table [0, 3, 3, 0] 3]

@[expose] def wf_49_s5 : List WInstr := [.block (.empty) (wf_49_s4), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_tee 2, .local_get 18, .relop .i32 .ne, .br_if 0]

@[expose] def wf_49_s6 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 10, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 18, .relop .i32 .eq,
  .br_if 0, .local_get 9, .i32_const 16#32, .binop .i32 .add, .local_set 3, .local_get 0,
  .load .i32 .w8 false ⟨4, 0⟩, .local_set 20, .loop (.empty) (wf_49_s5)]

@[expose] def wf_49_s7 : List WInstr := [.block (.empty) (wf_49_s6), .local_get 0,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_49_s8 : List WInstr := [.block (.empty) (wf_49_s7), .local_get 0,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 20, .store .i32 .w8 ⟨4, 0⟩]

@[expose] def wf_49_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 22, .local_get 22, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 22,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 22, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 22, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .local_get 22,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 8, .local_get 22, .load .i32 .w32 false ⟨40, 2⟩,
  .local_set 9, .local_get 22, .load .i32 .w32 false ⟨48, 2⟩, .local_set 10, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 112#32, .binop .i32 .sub, .local_tee 11,
  .local_set 22, .i32_const 1020#32, .local_get 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 11,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .local_get 5, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 2, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 13,
  .local_get 12, .local_get 4, .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 12, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 14, .binop .i64 .or,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .i64_const 0#64, .local_get 8,
  .i32_const 1#32, .binop .i32 .and, .local_tee 15, .select, .local_get 14, .local_get 13,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .binop .i64 .and, .i64_const 0#64,
  .local_get 8, .i32_const 2#32, .binop .i32 .and, .local_tee 16, .select, .binop .i64 .or,
  .local_get 13, .local_get 14, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .binop .i64 .and, .i64_const 0#64, .local_get 8]

@[expose] def wf_49_s10 : List WInstr := [.i32_const 4#32, .binop .i32 .and, .local_tee 17,
  .select, .binop .i64 .or, .local_get 13, .local_get 14, .binop .i64 .and, .i64_const 0#64,
  .local_get 8, .i32_const 8#32, .binop .i32 .and, .local_tee 18, .select, .binop .i64 .or,
  .store .i64 .w64 ⟨80, 3⟩, .local_get 11, .local_get 2, .load .i64 .w64 false ⟨8, 3⟩,
  .local_tee 13, .local_get 12, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 14, .binop .i64 .or,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .i64_const 0#64, .local_get 15, .select,
  .local_get 14, .local_get 13, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .binop .i64 .and, .i64_const 0#64, .local_get 16, .select, .binop .i64 .or, .local_get 13,
  .local_get 14, .i64_const 18446744073709551615#64, .binop .i64 .xor, .binop .i64 .and,
  .i64_const 0#64, .local_get 17, .select, .binop .i64 .or, .local_get 13, .local_get 14,
  .binop .i64 .and, .i64_const 0#64, .local_get 18, .select, .binop .i64 .or,
  .store .i64 .w64 ⟨88, 3⟩, .local_get 11, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩,
  .local_tee 13, .local_get 12, .load .i64 .w64 false ⟨16, 3⟩, .local_tee 14, .binop .i64 .or,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .i64_const 0#64, .local_get 15, .select,
  .local_get 14, .local_get 13, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .binop .i64 .and, .i64_const 0#64, .local_get 16, .select, .binop .i64 .or, .local_get 13,
  .local_get 14, .i64_const 18446744073709551615#64]

@[expose] def wf_49_s11 : List WInstr := [.binop .i64 .xor, .binop .i64 .and, .i64_const 0#64,
  .local_get 17, .select, .binop .i64 .or, .local_get 13, .local_get 14, .binop .i64 .and,
  .i64_const 0#64, .local_get 18, .select, .binop .i64 .or, .store .i64 .w64 ⟨96, 3⟩,
  .local_get 11, .local_get 2, .load .i64 .w64 false ⟨24, 3⟩, .local_tee 13, .local_get 12,
  .load .i64 .w64 false ⟨24, 3⟩, .local_tee 14, .binop .i64 .or,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .i64_const 0#64, .local_get 15, .select,
  .local_get 14, .local_get 13, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .binop .i64 .and, .i64_const 0#64, .local_get 16, .select, .binop .i64 .or, .local_get 13,
  .local_get 14, .i64_const 18446744073709551615#64, .binop .i64 .xor, .binop .i64 .and,
  .i64_const 0#64, .local_get 17, .select, .binop .i64 .or, .local_get 13, .local_get 14,
  .binop .i64 .and, .i64_const 0#64, .local_get 18, .select, .binop .i64 .or,
  .store .i64 .w64 ⟨104, 3⟩, .local_get 3, .local_get 11, .i32_const 80#32, .binop .i32 .add,
  .local_get 10, .call 58, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 19,
  .block (.empty) (wf_49_s8), .local_get 11, .i32_const 112#32, .binop .i32 .add, .local_set 22,
  .i32_const 1020#32, .local_get 22, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_49_s12 : List WInstr :=
  wf_49_s9 ++ wf_49_s10 ++ wf_49_s11

@[expose] def wf_49 : WFunc where
  name := "wasm_fn_48"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_49_s12

@[expose] def wf_50_s0 : List WInstr := [.local_get 8, .i32_const 32#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .local_get 13, .relop .i32 .eq, .br_if 0,
  .local_get 1, .local_get 18, .relop .i32 .eq, .br_if 0, .local_get 19, .local_get 1,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 12, .local_get 14,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 12, .local_get 15, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 12, .local_get 15, .store .i64 .w64 ⟨8, 3⟩, .local_get 12, .local_get 14,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 17, .local_get 8, .local_get 12, .i32_const 8#32,
  .binop .i32 .add, .local_get 5, .local_get 6, .local_get 7, .local_get 12, .local_get 9,
  .local_get 10, .local_get 11, .local_set 26, .local_set 25, .local_set 24, .local_set 23,
  .local_set 22, .local_set 21, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 48#32, .binop .i32 .sub, .local_tee 20,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 20, .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 20,
  .local_get 22, .store .i32 .w32 ⟨8, 2⟩, .local_get 20, .local_get 23,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 20, .local_get 24, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 20, .local_get 25, .store .i32 .w32 ⟨32, 2⟩, .local_get 20, .local_get 26,
  .store .i32 .w32 ⟨40, 2⟩, .call 60, .i32_const 1020#32, .local_get 20, .i32_const 48#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .br_if 3, .local_get 0]

@[expose] def wf_50_s1 : List WInstr := [.i32_const 1#32, .binop .i32 .add, .local_tee 0,
  .local_get 4, .relop .i32 .ge_u, .br_if 3, .local_get 17, .load .i32 .w32 false ⟨32, 2⟩,
  .local_set 18, .br 2]

@[expose] def wf_50_s2 : List WInstr :=
  wf_50_s0 ++ wf_50_s1

@[expose] def wf_50_s3 : List WInstr := [.block (.empty) (wf_50_s2), .local_get 8,
  .i32_const 40#32, .binop .i32 .add, .local_set 8, .local_get 0, .i32_const 1#32,
  .binop .i32 .add, .local_tee 0, .local_get 4, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_50_s4 : List WInstr := [.local_get 16, .local_get 0, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_set 8, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 19, .loop (.empty) (wf_50_s3)]

@[expose] def wf_50_s5 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 16, .local_get 2, .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 17, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 18, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 18, .local_get 13, .relop .i32 .eq,
  .br_if 0, .local_get 3, .local_get 4, .relop .i32 .ge_u, .br_if 0, .local_get 3, .local_set 0,
  .loop (.empty) (wf_50_s4)]

@[expose] def wf_50_s6 : List WInstr := [.block (.empty) (wf_50_s5), .local_get 2,
  .i32_const 1#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_50_s7 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .ge_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_set 13, .local_get 8,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 14, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 15, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 16,
  .loop (.empty) (wf_50_s6)]

@[expose] def wf_50_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 20, .local_get 20, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 20,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 20, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 20, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .local_get 20,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 8, .local_get 20, .load .i32 .w32 false ⟨40, 2⟩,
  .local_set 9, .local_get 20, .load .i32 .w32 false ⟨48, 2⟩, .local_set 10, .local_get 20,
  .load .i32 .w32 false ⟨56, 2⟩, .local_set 11, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 12,
  .local_set 20, .i32_const 1020#32, .local_get 20, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_50_s7), .local_get 12, .i32_const 32#32, .binop .i32 .add, .local_set 20,
  .i32_const 1020#32, .local_get 20, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_50 : WFunc where
  name := "wasm_fn_49"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_50_s8

@[expose] def wf_51_s0 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_51_s1 : List WInstr := [.local_get 8, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 6, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_51_s0), .local_get 4, .local_get 8, .call 289, .local_tee 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_51_s2 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_51_s3 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .binop .i32 .sub,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub, .local_tee 8, .relop .i32 .ge_u, .br_if 0,
  .local_get 4, .local_get 6, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_51_s1),
  .block (.empty) (wf_51_s2), .i32_const 1#32, .local_set 9, .local_get 4, .i32_const 1#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 6, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_51_s4 : List WInstr := [.local_get 6, .local_get 5, .relop .i32 .eq, .br_if 0,
  .local_get 7, .i32_const 4294967292#32, .binop .i32 .add, .i32_const 4294967292#32,
  .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 8, .eqz .i32, .br_if 0,
  .local_get 6, .i32_const 0#32, .local_get 8, .memory_fill]

@[expose] def wf_51_s5 : List WInstr := [.block (.empty) (wf_51_s3), .local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨24, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 9,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 9, .br_if 0, .block (.empty) (wf_51_s4), .i32_const 1#32,
  .local_set 9, .local_get 4, .i32_const 1#32, .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_51_s6 : List WInstr := [.local_get 5, .local_get 4,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 4, .local_get 5,
  .i32_const 32#32, .call 303, .local_tee 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 4,
  .local_get 5, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_51_s7 : List WInstr := [.local_get 14, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_51_s8 : List WInstr := [.local_get 5, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_51_s9 : List WInstr := [.block (.empty) (wf_51_s7), .block (.empty) (wf_51_s8),
  .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_51_s10 : List WInstr := [.local_get 15, .local_get 14, .relop .i32 .ne,
  .br_if 0, .local_get 14, .local_get 13, .binop .i32 .sub, .local_tee 5,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 5, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 7, .i32_const 1#32, .binop .i32 .add, .local_set 2,
  .block (.empty) (wf_51_s9), .local_get 13, .local_get 7, .local_get 2, .local_get 7,
  .local_get 2, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 2,
  .call 303, .local_tee 13, .local_get 2, .binop .i32 .add, .local_set 14, .local_get 13,
  .local_get 5, .binop .i32 .add, .local_set 15]

@[expose] def wf_51_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 6, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_51_s10), .local_get 15, .local_get 8, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 15, .i32_const 4#32, .binop .i32 .add, .local_set 15]

@[expose] def wf_51_s12 : List WInstr := [.local_get 11, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_51_s13 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_51_s14 : List WInstr := [.block (.empty) (wf_51_s12),
  .block (.empty) (wf_51_s13), .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_51_s15 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ne,
  .br_if 0, .local_get 11, .local_get 10, .binop .i32 .sub, .local_tee 8,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 2, .i32_const 1#32, .binop .i32 .add, .local_set 5,
  .block (.empty) (wf_51_s14), .local_get 10, .local_get 2, .local_get 5, .local_get 2,
  .local_get 5, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 5,
  .call 303, .local_tee 10, .local_get 5, .binop .i32 .add, .local_set 11, .local_get 10,
  .local_get 8, .binop .i32 .add, .local_set 12]

@[expose] def wf_51_s16 : List WInstr := [.local_get 19, .i64_const 1095216660480#64,
  .binop .i64 .and, .i64_const 4294967296#64, .relop .i64 .ne, .br_if 0,
  .block (.empty) (wf_51_s11), .block (.empty) (wf_51_s15), .local_get 12, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .i32_const 4#32, .binop .i32 .add, .local_set 12,
  .br 1]

@[expose] def wf_51_s17 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 6, .relop .i32 .eq, .br_if 1, .local_get 8, .i32_const 4#32, .binop .i32 .add,
  .local_set 8, .local_get 2, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2,
  .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_51_s18 : List WInstr := [.loop (.empty) (wf_51_s17)]

@[expose] def wf_51_s19 : List WInstr := [.local_get 17, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_51_s20 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_51_s21 : List WInstr := [.block (.empty) (wf_51_s19),
  .block (.empty) (wf_51_s20), .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_51_s22 : List WInstr := [.local_get 18, .local_get 17, .relop .i32 .ne,
  .br_if 0, .local_get 17, .local_get 16, .binop .i32 .sub, .local_tee 8,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 2, .i32_const 1#32, .binop .i32 .add, .local_set 5,
  .block (.empty) (wf_51_s21), .local_get 16, .local_get 2, .local_get 5, .local_get 2,
  .local_get 5, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 5,
  .call 303, .local_tee 16, .local_get 5, .binop .i32 .add, .local_set 17, .local_get 16,
  .local_get 8, .binop .i32 .add, .local_set 18]

@[expose] def wf_51_s23 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨16, 0⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .block (.empty) (wf_51_s18), .block (.empty) (wf_51_s22),
  .local_get 18, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 18, .i32_const 4#32,
  .binop .i32 .add, .local_set 18, .br 1]

@[expose] def wf_51_s24 : List WInstr := [.local_get 7, .local_get 5, .binop .i32 .sub,
  .local_tee 8, .i32_const 4294967288#32, .relop .i32 .ne, .br_if 0, .local_get 7,
  .local_set 21, .br 1]

@[expose] def wf_51_s25 : List WInstr := [.local_get 7, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_51_s26 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 21, .i32_const 1#32, .binop .i32 .shr_u, .local_get 21, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_51_s27 : List WInstr := [.block (.empty) (wf_51_s25),
  .block (.empty) (wf_51_s26), .local_get 8, .i32_const 2#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_51_s28 : List WInstr := [.local_get 7, .local_get 4,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 21, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_51_s24), .local_get 8, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 21,
  .i32_const 1#32, .binop .i32 .add, .local_set 2, .block (.empty) (wf_51_s27), .local_get 4,
  .local_get 5, .local_get 7, .local_get 2, .local_get 7, .local_get 2, .relop .i32 .gt_u,
  .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 2, .call 303, .local_tee 5,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 5, .local_get 2, .binop .i32 .add,
  .local_tee 21, .store .i32 .w32 ⟨20, 2⟩, .local_get 5, .local_get 8, .binop .i32 .add,
  .local_set 7]

@[expose] def wf_51_s29 : List WInstr := [.local_get 21, .local_get 5, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 21, .br 1]

@[expose] def wf_51_s30 : List WInstr := [.local_get 20, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 22, .i32_const 1#32, .binop .i32 .shr_u, .local_get 22, .binop .i32 .add,
  .local_set 21, .br 1]

@[expose] def wf_51_s31 : List WInstr := [.block (.empty) (wf_51_s29),
  .block (.empty) (wf_51_s30), .local_get 20, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 21]

@[expose] def wf_51_s32 : List WInstr := [.local_get 6, .local_get 21, .relop .i32 .ne,
  .br_if 0, .local_get 21, .local_get 5, .binop .i32 .sub, .local_tee 20,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 20, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 22, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_51_s31), .local_get 4, .local_get 5, .local_get 21, .local_get 6,
  .local_get 21, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 6, .call 303, .local_tee 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 4, .local_get 5,
  .local_get 6, .binop .i32 .add, .local_tee 21, .store .i32 .w32 ⟨20, 2⟩, .local_get 5,
  .local_get 20, .binop .i32 .add, .local_set 6]

@[expose] def wf_51_s33 : List WInstr := [.local_get 7, .local_get 8, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2,
  .block (.empty) (wf_51_s32), .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 6, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .local_get 8,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_51_s34 : List WInstr := [.block (.empty) (wf_51_s16), .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 6, .relop .i32 .le_u,
  .br_if 0, .local_get 8, .local_get 6, .i32_const 2#32, .binop .i32 .shl, .local_tee 20,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_set 8,
  .block (.empty) (wf_51_s23), .block (.empty) (wf_51_s28), .local_get 7, .i32_const 1#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 7, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .local_get 7, .i32_const 8#32, .binop .i32 .add, .local_tee 6, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_get 20, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 8, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 7, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 8,
  .eqz .i32, .br_if 0, .local_get 8, .i32_const 2#32, .binop .i32 .shl, .local_set 8,
  .loop (.empty) (wf_51_s33)]

@[expose] def wf_51_s35 : List WInstr := [.local_get 6, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 7, .load .i64 .w64 false ⟨0, 2⟩, .local_set 19, .local_get 4,
  .local_get 7, .store .i32 .w32 ⟨16, 2⟩, .local_get 19, .wrap_i64, .local_set 6,
  .block (.empty) (wf_51_s34), .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5,
  .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_51_s36 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 23, .local_get 23, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 36#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .i32_const 28#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .block (.empty) (wf_51_s5), .local_get 4, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_51_s6), .local_get 5,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 5, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_tee 6,
  .store .i32 .w32 ⟨16, 2⟩, .i32_const 0#32, .local_set 10, .i32_const 0#32, .local_set 11,
  .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 13, .i32_const 0#32,
  .local_set 14, .i32_const 0#32, .local_set 15, .i32_const 0#32, .local_set 16,
  .i32_const 0#32, .local_set 17, .i32_const 0#32, .local_set 18, .loop (.empty) (wf_51_s35),
  .local_get 0, .local_get 17, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 18,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 14, .store .i32 .w32 ⟨36, 2⟩, .local_get 0]

@[expose] def wf_51_s37 : List WInstr := [.local_get 15, .store .i32 .w32 ⟨32, 2⟩, .local_get 0,
  .local_get 16, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 13, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 0, .local_get 11, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 12,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 10, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_51_s38 : List WInstr :=
  wf_51_s36 ++ wf_51_s37

@[expose] def wf_51 : WFunc where
  name := "wasm_fn_50"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_51_s38

@[expose] def wf_52_s0 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .local_get 4, .local_get 5,
  .local_get 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .lt_u, .select, .local_set 5]

@[expose] def wf_52_s1 : List WInstr := [.local_get 5, .local_get 1, .local_get 6, .local_get 0,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .lt_u, .select, .local_set 5,
  .block (.empty) (wf_52_s0), .local_get 5, .local_get 1, .relop .i32 .eq, .br_if 1,
  .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 0,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_set 1, .local_get 5, .i32_const 1#32,
  .binop .i32 .shl, .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_52_s2 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .loop (.empty) (wf_52_s1)]

@[expose] def wf_52_s3 : List WInstr := [.block (.empty) (wf_52_s2)]

@[expose] def wf_52 : WFunc where
  name := "wasm_fn_51"
  typeIdx := 2
  locals := [.i32, .i32, .i32]
  body := wf_52_s3

@[expose] def wf_53_s0 : List WInstr := [.local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .i32_const 1576#32,
  .local_get 1, .call 56, .local_get 0, .i32_const 1580#32, .local_get 1, .call 56,
  .local_get 0, .i32_const 1584#32, .local_get 1, .call 56, .local_get 0, .i32_const 1588#32,
  .local_get 1, .call 56, .local_get 0, .i32_const 1592#32, .local_get 1, .call 56,
  .local_get 0, .i32_const 1596#32, .local_get 1, .call 56]

@[expose] def wf_53 : WFunc where
  name := "wasm_fn_52"
  typeIdx := 4
  locals := []
  body := wf_53_s0

@[expose] def wf_54_s0 : List WInstr := [.local_get 3, .local_get 13, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_54_s1 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_54_s2 : List WInstr := [.block (.empty) (wf_54_s0), .block (.empty) (wf_54_s1),
  .local_get 14, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_54_s3 : List WInstr := [.local_get 1, .i32_const 4294967256#32,
  .relop .i32 .eq, .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .add, .local_set 15,
  .block (.empty) (wf_54_s2), .local_get 0, .local_get 1, .local_get 15, .local_get 1,
  .local_get 15, .relop .i32 .gt_u, .select, .call 57, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 3]

@[expose] def wf_54_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨36, 2⟩, .local_set 5, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨32, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 6,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨12, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 7, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 8, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 9, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 10, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨16, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨28, 2⟩, .local_set 11, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩,
  .local_set 12, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨24, 2⟩, .local_get 3,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .binop .i32 .sub, .local_tee 1,
  .i32_const 40#32, .binop .i32 .div_s, .local_set 14, .block (.empty) (wf_54_s3), .local_get 3,
  .local_get 5, .store .i32 .w32 ⟨36, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 3, .local_get 11, .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .local_get 12,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 10, .store .i32 .w32 ⟨20, 2⟩, .local_get 3,
  .local_get 9, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 6, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_54_s5 : List WInstr := [.local_get 3, .local_get 7, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 3, .local_get 8, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_54_s6 : List WInstr :=
  wf_54_s4 ++ wf_54_s5

@[expose] def wf_54_s7 : List WInstr := [.block (.empty) (wf_54_s6), .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨8, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .store .i32 .w32 ⟨16, 2⟩, .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .store .i32 .w32 ⟨24, 2⟩, .local_get 1,
  .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 3, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_54_s8 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .block (.empty) (wf_54_s7), .local_get 0, .local_get 3, .i32_const 40#32,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_54 : WFunc where
  name := "wasm_fn_53"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_54_s8

@[expose] def wf_55_s0 : List WInstr := [.local_get 3, .local_get 21, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_55_s1 : List WInstr := [.local_get 22, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 23, .i32_const 1#32, .binop .i32 .shr_u, .local_get 23, .binop .i32 .add,
  .local_set 3, .br 1]

@[expose] def wf_55_s2 : List WInstr := [.block (.empty) (wf_55_s0), .block (.empty) (wf_55_s1),
  .local_get 23, .i32_const 1#32, .binop .i32 .shl, .local_set 3]

@[expose] def wf_55_s3 : List WInstr := [.local_get 22, .i32_const 4294967256#32,
  .relop .i32 .eq, .br_if 0, .local_get 23, .i32_const 1#32, .binop .i32 .add, .local_set 24,
  .block (.empty) (wf_55_s2), .local_get 4, .local_get 21, .local_get 3, .local_get 24,
  .local_get 3, .local_get 24, .relop .i32 .gt_u, .select, .i32_const 40#32, .binop .i32 .mul,
  .local_tee 23, .call 303, .local_tee 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 3,
  .local_get 23, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 3,
  .local_get 22, .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_55_s4 : List WInstr := [.local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 5, .i32_const 8#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 19, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .local_tee 20, .local_get 0, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 0, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 21, .binop .i32 .sub, .local_tee 22, .i32_const 40#32, .binop .i32 .div_s,
  .local_set 23, .block (.empty) (wf_55_s3), .local_get 3, .local_get 5,
  .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 15,
  .store .i32 .w8 ⟨24, 0⟩, .local_get 3, .local_get 16, .store .i32 .w8 ⟨23, 0⟩, .local_get 3,
  .local_get 17, .store .i32 .w8 ⟨22, 0⟩, .local_get 3, .local_get 18, .store .i32 .w8 ⟨21, 0⟩,
  .local_get 3, .local_get 6, .store .i32 .w8 ⟨20, 0⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_get 19, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 20, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨36, 2⟩, .local_get 3,
  .local_get 1, .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 11]

@[expose] def wf_55_s5 : List WInstr := [.store .i32 .w8 ⟨29, 0⟩, .local_get 3, .local_get 12,
  .store .i32 .w8 ⟨28, 0⟩, .local_get 3, .local_get 13, .store .i32 .w8 ⟨27, 0⟩, .local_get 3,
  .local_get 14, .store .i32 .w8 ⟨26, 0⟩, .local_get 3, .local_get 10, .store .i32 .w8 ⟨25, 0⟩,
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 40#32, .binop .i32 .add, .local_set 3,
  .br 1]

@[expose] def wf_55_s6 : List WInstr :=
  wf_55_s4 ++ wf_55_s5

@[expose] def wf_55_s7 : List WInstr := [.block (.empty) (wf_55_s6), .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_set 25, .local_get 0,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 26, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 25,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 26, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .local_get 15, .store .i32 .w8 ⟨24, 0⟩, .local_get 3, .local_get 16, .store .i32 .w8 ⟨23, 0⟩,
  .local_get 3, .local_get 17, .store .i32 .w8 ⟨22, 0⟩, .local_get 3, .local_get 18,
  .store .i32 .w8 ⟨21, 0⟩, .local_get 3, .local_get 6, .store .i32 .w8 ⟨20, 0⟩, .local_get 3,
  .local_get 2, .store .i32 .w32 ⟨36, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 3, .local_get 11, .store .i32 .w8 ⟨29, 0⟩, .local_get 3, .local_get 12,
  .store .i32 .w8 ⟨28, 0⟩, .local_get 3, .local_get 13, .store .i32 .w8 ⟨27, 0⟩, .local_get 3,
  .local_get 14, .store .i32 .w8 ⟨26, 0⟩, .local_get 3, .local_get 10, .store .i32 .w8 ⟨25, 0⟩,
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 40#32, .binop .i32 .add, .local_set 3]

@[expose] def wf_55_s8 : List WInstr := [.local_get 8, .local_get 9, .binop .i32 .add,
  .local_tee 6, .load .i32 .w8 false ⟨0, 0⟩, .local_set 10, .local_get 6, .i32_const 9#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 11, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 12, .local_get 6, .i32_const 7#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 13, .local_get 6, .i32_const 6#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 14, .local_get 6, .i32_const 5#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 15, .local_get 6, .i32_const 4#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 16, .local_get 6, .i32_const 3#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 17, .local_get 6, .i32_const 2#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 18, .local_get 6, .i32_const 1#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 6, .block (.empty) (wf_55_s7),
  .local_get 4, .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 7, .local_get 9,
  .i32_const 10#32, .binop .i32 .add, .local_tee 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_55_s9 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .i32_const 10#32, .binop .i32 .mul,
  .local_set 7, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 3, .i32_const 0#32, .local_set 9,
  .loop (.empty) (wf_55_s8)]

@[expose] def wf_55_s10 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 27, .local_get 27, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 5, .local_set 27,
  .i32_const 1020#32, .local_get 27, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_55_s9),
  .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_set 27, .i32_const 1020#32,
  .local_get 27, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_55 : WFunc where
  name := "wasm_fn_54"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32]
  body := wf_55_s10

@[expose] def funcsS07 : List WFunc := [wf_48, wf_49, wf_50, wf_51, wf_52, wf_53, wf_54, wf_55]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS07
