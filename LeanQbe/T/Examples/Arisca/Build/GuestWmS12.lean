/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S12 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS12

open LeanQbe.T.Wasm

@[expose] def wf_83_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 6,
  .br 1]

@[expose] def wf_83_s1 : List WInstr := [.block (.empty) (wf_83_s0), .local_get 1,
  .i32_const 40#32, .binop .i32 .mul, .call 289, .local_set 6]

@[expose] def wf_83_s2 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .local_get 11, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 10, .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 10,
  .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_83_s3 : List WInstr := [.block (.empty) (wf_83_s2), .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .local_get 3, .i32_const 20#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_83_s4 : List WInstr := [.local_get 6, .local_get 7, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add,
  .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 12#32,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 12#32, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 10, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_83_s3), .local_get 7, .i32_const 40#32,
  .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 5, .br_if 0]

@[expose] def wf_83_s5 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 7, .loop (.empty) (wf_83_s4)]

@[expose] def wf_83_s6 : List WInstr := [.local_get 2, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_83_s7 : List WInstr := [.block (.empty) (wf_83_s6), .local_get 2,
  .i32_const 40#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_83_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_83_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2]

@[expose] def wf_83_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_83_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_tee 4, .i32_const 40#32, .binop .i32 .div_s, .local_set 5, .block (.empty) (wf_83_s1),
  .block (.empty) (wf_83_s5), .block (.empty) (wf_83_s8), .block (.empty) (wf_83_s9),
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .local_get 4,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_83 : WFunc where
  name := "wasm_fn_82"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_83_s10

@[expose] def wf_84_s0 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 5, .binop .i64 .and, .local_set 5, .i64_const 0#64, .local_set 6, .br 1]

@[expose] def wf_84_s1 : List WInstr := [.block (.empty) (wf_84_s0), .local_get 0,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and,
  .local_set 6, .local_get 0, .load .i64 .w64 false ⟨0, 3⟩, .local_get 5, .binop .i64 .and,
  .local_set 5]

@[expose] def wf_84_s2 : List WInstr := [.local_get 5, .i64_const 6#64, .binop .i64 .shl,
  .local_get 5, .i64_const 2#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 3,
  .load .i64 .w32 false ⟨0, 2⟩, .local_tee 6, .i64_const 16#64, .binop .i64 .shr_u,
  .local_get 6, .binop .i64 .xor, .i64_const 9650029189728553579#64, .binop .i64 .mul,
  .binop .i64 .add, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_get 5,
  .binop .i64 .xor, .local_set 5, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3,
  .local_get 14, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_84_s3 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 13,
  .local_set 14, .local_get 10, .local_set 3, .loop (.empty) (wf_84_s2)]

@[expose] def wf_84_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 14, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 2, .local_get 14,
  .i32_const 4#32, .binop .i32 .add, .local_set 14, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .local_set 3, .local_get 20, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 20, .br_if 0]

@[expose] def wf_84_s5 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 20, .local_get 14, .select, .local_set 3,
  .local_get 13, .local_set 20, .local_get 10, .local_set 14, .loop (.empty) (wf_84_s4)]

@[expose] def wf_84_s6 : List WInstr := [.local_get 5, .local_get 6, .binop .i64 .xor,
  .i64_const 4294967295#64, .relop .i64 .gt_u, .br_if 0, .local_get 19, .local_get 18,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 3,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 14, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 20, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 14, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 14, .select,
  .local_get 12, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_84_s5), .local_get 0,
  .local_get 18, .local_get 4, .i32_const 32#32, .binop .i32 .add, .call 85, .drop, .br 3]

@[expose] def wf_84_s7 : List WInstr := [.block (.empty) (wf_84_s6), .local_get 15,
  .local_get 17, .i32_const 1#32, .binop .i32 .add, .local_get 16, .binop .i32 .and,
  .local_tee 17, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 5, .wrap_i64, .local_tee 18,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_84_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 15, .local_get 0, .load .i32 .w32 false ⟨84, 2⟩, .relop .i32 .eq, .br_if 0,
  .local_get 15, .local_get 0, .load .i32 .w32 false ⟨92, 2⟩, .local_tee 16, .local_get 6,
  .wrap_i64, .binop .i32 .and, .local_tee 17, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 5, .wrap_i64, .local_tee 18,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 19, .loop (.empty) (wf_84_s7)]

@[expose] def wf_84_s9 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_tee 3, .local_get 7,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 7, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_84_s10 : List WInstr := [.block (.empty) (wf_84_s9), .local_get 1,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 3, .local_get 1, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 11, .store .i32 .w32 ⟨12, 2⟩, .local_get 4,
  .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 3, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_84_s11 : List WInstr := [.local_get 5, .local_get 6, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_tee 7,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 3,
  .select, .local_set 10, .local_get 9, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 11, .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_get 3, .select, .local_tee 12, .i32_const 2#32, .binop .i32 .shl, .local_set 13,
  .local_get 12, .extend_i32_u, .i64_const 13787848793156543929#64, .binop .i64 .mul,
  .i64_const 11400714819323198485#64, .binop .i64 .xor, .local_set 5,
  .block (.empty) (wf_84_s3), .local_get 5, .i64_const 30#64, .binop .i64 .shr_u, .local_get 5,
  .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 5,
  .i64_const 27#64, .binop .i64 .shr_u, .local_get 5, .binop .i64 .xor,
  .i64_const 10723151780598845931#64, .binop .i64 .mul, .local_tee 5, .i64_const 31#64,
  .binop .i64 .shr_u, .local_get 5, .binop .i64 .xor, .local_set 6, .block (.empty) (wf_84_s8),
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 4, .local_get 9, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_84_s10), .local_get 0, .local_get 4, .i32_const 4#32]

@[expose] def wf_84_s12 : List WInstr := [.binop .i32 .add, .local_get 6, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .call 86, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_84_s13 : List WInstr :=
  wf_84_s11 ++ wf_84_s12

@[expose] def wf_84_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 4, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 5, .block (.empty) (wf_84_s1), .local_get 4, .local_get 5,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 4, .local_get 6, .store .i64 .w64 ⟨40, 3⟩,
  .block (.empty) (wf_84_s13), .local_get 4, .i32_const 48#32, .binop .i32 .add, .local_set 21,
  .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_84 : WFunc where
  name := "wasm_fn_83"
  typeIdx := 9
  locals := [.i32, .i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32]
  body := wf_84_s14

@[expose] def wf_85_s0 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 5, .binop .i64 .add, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩, .binop .i64 .and,
  .local_set 5, .i64_const 0#64, .local_set 6, .br 1]

@[expose] def wf_85_s1 : List WInstr := [.block (.empty) (wf_85_s0), .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 4, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add,
  .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 6, .local_get 5, .binop .i64 .add,
  .local_tee 5, .local_get 6, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 0,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and, .local_set 6, .local_get 5, .local_get 0,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .and, .local_set 5]

@[expose] def wf_85_s2 : List WInstr := [.local_get 5, .local_get 6, .binop .i64 .or, .eqz .i64,
  .br_if 0, .local_get 4, .local_get 5, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 6,
  .store .i64 .w64 ⟨8, 3⟩, .br 1]

@[expose] def wf_85_s3 : List WInstr := [.local_get 7, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_tee 9,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .local_get 9, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .local_get 9, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_85_s4 : List WInstr := [.block (.empty) (wf_85_s3), .local_get 3, .local_get 4,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨8, 2⟩]

@[expose] def wf_85_s5 : List WInstr := [.local_get 4, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_85_s6 : List WInstr := [.local_get 2, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_85_s7 : List WInstr := [.block (.empty) (wf_85_s5), .block (.empty) (wf_85_s6),
  .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_85_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨72, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨64, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 2, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 2,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_85_s7), .local_get 0, .local_get 9, .local_get 4,
  .local_get 11, .local_get 4, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 4, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 0, .local_get 4, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 4, .local_get 2, .binop .i32 .add, .local_set 4]

@[expose] def wf_85_s9 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .call 102, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 4, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 4,
  .br_if 0]

@[expose] def wf_85_s10 : List WInstr := [.local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 2, .binop .i32 .sub, .local_get 7, .i32_const 7#32, .relop .i32 .lt_u,
  .local_tee 7, .select, .local_tee 4, .eqz .i32, .br_if 0, .local_get 8, .local_get 2,
  .local_get 7, .select, .local_set 1, .loop (.empty) (wf_85_s9)]

@[expose] def wf_85_s11 : List WInstr := [.block (.empty) (wf_85_s2), .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_get 1, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 4, .i32_const 12#32, .binop .i32 .add, .local_tee 2,
  .local_get 4, .load .i64 .w64 false ⟨0, 3⟩, .call 101, .local_get 3, .i32_const 28#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 7, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .local_set 8, .block (.empty) (wf_85_s4), .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .i32_const 2147483647#32, .binop .i32 .and, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_get 1, .i32_const 4#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 4, .i64_const 0#64, .store .i64 .w64 ⟨8, 3⟩, .local_get 4,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_85_s8), .local_get 4,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4]

@[expose] def wf_85_s12 : List WInstr := [.i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨76, 2⟩,
  .i32_const 4294967295#32, .binop .i32 .add, .store .i32 .w32 ⟨76, 2⟩,
  .block (.empty) (wf_85_s10), .local_get 7, .br_if 0, .local_get 2, .eqz .i32, .br_if 0,
  .local_get 2, .call 292]

@[expose] def wf_85_s13 : List WInstr :=
  wf_85_s11 ++ wf_85_s12

@[expose] def wf_85_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_get 1, .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 4,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 5, .block (.empty) (wf_85_s1),
  .block (.empty) (wf_85_s13), .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_set 12,
  .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .i32_const 1#32]

@[expose] def wf_85 : WFunc where
  name := "wasm_fn_84"
  typeIdx := 7
  locals := [.i32, .i32, .i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_85_s14

@[expose] def wf_86_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 4, .relop .i32 .eq, .br_if 0,
  .local_get 0, .local_get 4, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 4,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .load .i32 .w32 false ⟨8, 2⟩, .i32_const 2147483647#32, .binop .i32 .and,
  .local_set 6, .br 1]

@[expose] def wf_86_s1 : List WInstr := [.local_get 4, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_86_s2 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_86_s3 : List WInstr := [.block (.empty) (wf_86_s1), .block (.empty) (wf_86_s2),
  .local_get 5, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_86_s4 : List WInstr := [.local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨60, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 8,
  .i32_const 4294967256#32, .relop .i32 .eq, .br_if 0, .local_get 0, .i32_const 52#32,
  .binop .i32 .add, .local_set 9, .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_86_s3), .local_get 9, .local_get 4, .local_get 6, .local_get 4,
  .local_get 6, .relop .i32 .gt_u, .select, .call 83, .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .local_set 4]

@[expose] def wf_86_s5 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_86_s6 : List WInstr := [.local_get 4, .local_get 7, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_86_s5), .local_get 8, .i32_const 3#32, .binop .i32 .shr_u, .local_set 6]

@[expose] def wf_86_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_tee 7, .binop .i32 .sub,
  .local_tee 8, .i32_const 4294967280#32, .relop .i32 .eq, .br_if 0, .i32_const 4#32,
  .local_set 6, .local_get 8, .i32_const 4#32, .binop .i32 .shr_s, .local_tee 10,
  .i32_const 1#32, .binop .i32 .add, .local_set 9, .block (.empty) (wf_86_s6), .local_get 0,
  .local_get 7, .local_get 6, .local_get 9, .local_get 6, .local_get 9, .relop .i32 .gt_u,
  .select, .i32_const 4#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 4, .local_get 6, .binop .i32 .add,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .local_get 8, .binop .i32 .add, .local_set 4]

@[expose] def wf_86_s8 : List WInstr := [.block (.empty) (wf_86_s0), .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 7, .binop .i32 .sub, .local_tee 8, .i32_const 40#32, .binop .i32 .div_s,
  .local_set 5, .block (.empty) (wf_86_s4), .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .i32_const 40#32, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩, .block (.empty) (wf_86_s7),
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨44, 2⟩, .i32_const 0#32, .local_set 6]

@[expose] def wf_86_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨84, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 0, .i32_const 16#32, .local_set 4, .br 1]

@[expose] def wf_86_s10 : List WInstr := [.block (.empty) (wf_86_s9), .local_get 0,
  .load .i32 .w32 false ⟨76, 2⟩, .i32_const 10#32, .binop .i32 .mul, .i32_const 10#32,
  .binop .i32 .add, .local_get 4, .local_get 8, .binop .i32 .sub, .local_tee 4, .i32_const 3#32,
  .binop .i32 .shr_s, .i32_const 7#32, .binop .i32 .mul, .relop .i32 .lt_u, .br_if 1,
  .local_get 4, .i32_const 2#32, .binop .i32 .shr_s, .local_set 4]

@[expose] def wf_86_s11 : List WInstr := [.block (.empty) (wf_86_s10), .local_get 0,
  .local_get 4, .call 100, .local_get 0, .load .i32 .w32 false ⟨80, 2⟩, .local_set 8]

@[expose] def wf_86_s12 : List WInstr := [.local_get 8, .local_get 4, .i32_const 1#32,
  .binop .i32 .add, .local_get 9, .binop .i32 .and, .local_tee 4, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_86_s13 : List WInstr := [.local_get 8, .local_get 0,
  .load .i32 .w32 false ⟨92, 2⟩, .local_tee 9, .local_get 2, .wrap_i64, .binop .i32 .and,
  .local_tee 4, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_86_s12)]

@[expose] def wf_86_s14 : List WInstr := [.local_get 8, .i32_const 7#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 8, .eqz .i32, .br_if 0,
  .local_get 8, .call 292]

@[expose] def wf_86_s15 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 4, .local_get 1, .load .i64 .w64 false ⟨4, 2⟩, .store .i64 .w64 ⟨16, 2⟩,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_get 1, .i32_const 20#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .i32_const 24#32, .binop .i32 .add, .local_get 1, .i32_const 12#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_86_s16 : List WInstr := [.local_get 4, .i32_const 12#32, .binop .i32 .add,
  .local_tee 7, .local_get 1, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_86_s14),
  .local_get 7, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_86_s15), .local_get 4, .local_get 1,
  .load .i64 .w64 false ⟨4, 2⟩, .store .i64 .w64 ⟨16, 2⟩, .local_get 4, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨24, 2⟩, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_set 8]

@[expose] def wf_86_s17 : List WInstr := [.local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .local_get 6, .call 103, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 8, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_86_s18 : List WInstr := [.local_get 8, .i32_const 2#32, .binop .i32 .shl,
  .local_get 4, .load .i32 .w32 false ⟨20, 2⟩, .local_get 4, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 7, .binop .i32 .sub, .local_get 8, .i32_const 7#32, .relop .i32 .lt_u,
  .local_tee 9, .select, .local_tee 8, .eqz .i32, .br_if 0, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .local_get 7, .local_get 9, .select, .local_set 4,
  .loop (.empty) (wf_86_s17)]

@[expose] def wf_86_s19 : List WInstr := [.block (.empty) (wf_86_s8),
  .block (.empty) (wf_86_s11), .block (.empty) (wf_86_s13), .local_get 7, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 2, .i64_const 32#64, .binop .i64 .shr_u,
  .store .i64 .w32 ⟨4, 2⟩, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_get 5,
  .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 5, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨12, 2⟩, .local_set 8,
  .block (.empty) (wf_86_s16), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨76, 2⟩,
  .i32_const 1#32, .binop .i32 .add, .store .i32 .w32 ⟨76, 2⟩, .local_get 4, .local_get 2,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 6, .i32_const 2147483648#32,
  .binop .i32 .or, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_86_s18)]

@[expose] def wf_86 : WFunc where
  name := "wasm_fn_85"
  typeIdx := 9
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_86_s19

@[expose] def wf_87_s0 : List WInstr := [.local_get 3, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 3, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_87_s1 : List WInstr := [.block (.empty) (wf_87_s0), .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_87_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_87_s1), .local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_set 3]

@[expose] def wf_87_s3 : List WInstr := [.local_get 3, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_87_s4 : List WInstr := [.block (.empty) (wf_87_s3), .local_get 3,
  .i32_const 40#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_87_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_87_s4), .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 3]

@[expose] def wf_87_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨80, 2⟩, .local_tee 3, .binop .i32 .sub,
  .i32_const 2049#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨84, 2⟩, .br 1]

@[expose] def wf_87_s7 : List WInstr := [.local_get 3, .i64_const 4294967295#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_tee 3,
  .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_87_s8 : List WInstr := [.block (.empty) (wf_87_s6), .local_get 3, .local_get 4,
  .relop .i32 .eq, .br_if 0, .loop (.empty) (wf_87_s7)]

@[expose] def wf_87_s9 : List WInstr := [.local_get 1, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 7, .local_get 5, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .i32_const 8#32, .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_87_s10 : List WInstr := [.block (.empty) (wf_87_s9), .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_set 10, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 2,
  .local_get 10, .store .i64 .w64 ⟨12, 2⟩]

@[expose] def wf_87_s11 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_87_s12 : List WInstr := [.local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 9, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 3, .i32_const 20#32, .binop .i32 .add,
  .local_set 5, .block (.empty) (wf_87_s10), .local_get 0, .local_get 2, .i32_const 4#32,
  .binop .i32 .add, .local_get 10, .local_get 3, .call 84, .block (.empty) (wf_87_s11),
  .local_get 3, .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 6, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_87_s13 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_set 7, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 8,
  .i32_const 8#32, .binop .i32 .add, .local_set 9, .loop (.empty) (wf_87_s12)]

@[expose] def wf_87_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 2, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .i32_const 32#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_87_s2),
  .local_get 0, .local_get 3, .store .i32 .w32 ⟨116, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .store .i32 .w32 ⟨44, 2⟩, .block (.empty) (wf_87_s5), .local_get 0, .local_get 3,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨68, 2⟩,
  .block (.empty) (wf_87_s8), .block (.empty) (wf_87_s13), .local_get 2, .i32_const 32#32,
  .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_87 : WFunc where
  name := "wasm_fn_86"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_87_s14

@[expose] def wf_88_s0 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_88_s1 : List WInstr := [.local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .local_tee 4, .binop .i32 .sub, .local_tee 5, .local_get 0,
  .load .i32 .w32 false ⟨48, 2⟩, .local_get 3, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_88_s0), .local_get 0, .local_get 5, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨40, 2⟩, .local_get 0,
  .local_get 3, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩]

@[expose] def wf_88_s2 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 4, .local_get 5, .memory_copy]

@[expose] def wf_88_s3 : List WInstr := [.local_get 2, .local_get 4, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_88_s2), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩]

@[expose] def wf_88_s4 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_88_s5 : List WInstr := [.local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨64, 2⟩, .local_tee 4, .binop .i32 .sub, .local_tee 5, .local_get 0,
  .load .i32 .w32 false ⟨72, 2⟩, .local_get 3, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_88_s4), .local_get 0, .local_get 5, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨64, 2⟩, .local_get 0,
  .local_get 3, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨72, 2⟩]

@[expose] def wf_88_s6 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 4, .local_get 5, .memory_copy]

@[expose] def wf_88_s7 : List WInstr := [.local_get 2, .local_get 4, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_88_s6), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨68, 2⟩]

@[expose] def wf_88_s8 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_88_s9 : List WInstr := [.local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨80, 2⟩, .local_tee 4, .binop .i32 .sub, .local_tee 5, .local_get 0,
  .load .i32 .w32 false ⟨88, 2⟩, .local_get 3, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_88_s8), .local_get 0, .local_get 5, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨80, 2⟩, .local_get 0,
  .local_get 3, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨88, 2⟩]

@[expose] def wf_88_s10 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 4, .local_get 5, .memory_copy]

@[expose] def wf_88_s11 : List WInstr := [.local_get 2, .local_get 4, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_88_s10), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨84, 2⟩]

@[expose] def wf_88_s12 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_88_s13 : List WInstr := [.local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨96, 2⟩, .local_tee 4, .binop .i32 .sub, .local_tee 5, .local_get 0,
  .load .i32 .w32 false ⟨104, 2⟩, .local_get 3, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_88_s12), .local_get 0, .local_get 5, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨96, 2⟩, .local_get 0,
  .local_get 3, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨104, 2⟩]

@[expose] def wf_88_s14 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 4, .local_get 5, .memory_copy]

@[expose] def wf_88_s15 : List WInstr := [.local_get 2, .local_get 4, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_88_s14), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_88_s16 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq, .br_if 0,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨32, 3⟩, .local_get 1,
  .load .i32 .w32 false ⟨44, 2⟩, .local_set 2, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_tee 3, .store .i32 .w32 ⟨44, 2⟩,
  .block (.empty) (wf_88_s1), .block (.empty) (wf_88_s3), .local_get 0, .i32_const 52#32,
  .binop .i32 .add, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨56, 2⟩, .call 89, .local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .local_set 2, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨64, 2⟩, .local_tee 3,
  .store .i32 .w32 ⟨68, 2⟩, .block (.empty) (wf_88_s5), .block (.empty) (wf_88_s7),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨84, 2⟩, .local_set 2, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨80, 2⟩, .local_tee 3, .store .i32 .w32 ⟨84, 2⟩,
  .block (.empty) (wf_88_s9), .block (.empty) (wf_88_s11), .local_get 0, .local_get 1]

@[expose] def wf_88_s17 : List WInstr := [.load .i32 .w32 false ⟨92, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩, .local_set 2,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨96, 2⟩, .local_tee 3,
  .store .i32 .w32 ⟨100, 2⟩, .block (.empty) (wf_88_s13), .block (.empty) (wf_88_s15),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 0, .i32_const 112#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .call 90]

@[expose] def wf_88_s18 : List WInstr :=
  wf_88_s16 ++ wf_88_s17

@[expose] def wf_88_s19 : List WInstr := [.block (.empty) (wf_88_s18)]

@[expose] def wf_88 : WFunc where
  name := "wasm_fn_87"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32]
  body := wf_88_s19

@[expose] def wf_89_s0 : List WInstr := [.local_get 3, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_89_s1 : List WInstr := [.block (.empty) (wf_89_s0), .local_get 3,
  .i32_const 40#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_89_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_89_s1), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_89_s3 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_89_s4 : List WInstr := [.local_get 6, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_89_s3), .local_get 0, .local_get 6, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 3, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_89_s5 : List WInstr := [.local_get 2, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .local_get 10, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 8, .i32_const 16#32, .binop .i32 .add, .local_get 10, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 8,
  .i32_const 8#32, .binop .i32 .add, .local_get 10, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_89_s6 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 2, .local_get 3, .memory_copy]

@[expose] def wf_89_s7 : List WInstr := [.block (.empty) (wf_89_s5), .local_get 4,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_tee 10, .local_get 4, .local_get 2,
  .binop .i32 .sub, .local_tee 3, .call 289, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 4, .local_get 3,
  .binop .i32 .add, .local_tee 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_89_s6),
  .local_get 10, .local_get 8, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_89_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .binop .i32 .add, .local_tee 3, .local_get 1, .local_get 5, .binop .i32 .add,
  .local_tee 4, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 12#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_tee 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_tee 9, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 12#32, .binop .i32 .add, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_set 10, .block (.empty) (wf_89_s7),
  .local_get 5, .i32_const 40#32, .binop .i32 .add, .local_set 5, .local_get 7,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_89_s9 : List WInstr := [.local_get 2, .local_get 1, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 5, .loop (.empty) (wf_89_s8), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_89_s10 : List WInstr := [.block (.empty) (wf_89_s2), .local_get 0,
  .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 1, .binop .i32 .sub,
  .local_tee 6, .i32_const 40#32, .binop .i32 .div_s, .local_set 7, .block (.empty) (wf_89_s4),
  .block (.empty) (wf_89_s9)]

@[expose] def wf_89 : WFunc where
  name := "wasm_fn_88"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_89_s10

@[expose] def wf_90_s0 : List WInstr := [.local_get 3, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 3, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_90_s1 : List WInstr := [.block (.empty) (wf_90_s0), .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_90_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_90_s1), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_90_s3 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_90_s4 : List WInstr := [.local_get 6, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_90_s3), .local_get 0, .local_get 6, .call 289, .local_tee 3,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 3, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_90_s5 : List WInstr := [.local_get 2, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 9, .local_get 10, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 9, .i32_const 8#32, .binop .i32 .add, .local_get 10, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_90_s6 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 5,
  .local_get 2, .local_get 3, .memory_copy]

@[expose] def wf_90_s7 : List WInstr := [.block (.empty) (wf_90_s5), .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_tee 10, .local_get 5, .local_get 2,
  .binop .i32 .sub, .local_tee 3, .call 289, .local_tee 5, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 9, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 5, .local_get 3,
  .binop .i32 .add, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_90_s6),
  .local_get 10, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_90_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .binop .i32 .add, .local_tee 3, .local_get 1, .local_get 4, .binop .i32 .add,
  .local_tee 5, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_tee 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .i32_const 12#32, .binop .i32 .add, .local_tee 9, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 12#32, .binop .i32 .add, .local_set 10,
  .block (.empty) (wf_90_s7), .local_get 4, .i32_const 28#32, .binop .i32 .add, .local_set 4,
  .local_get 7, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_90_s9 : List WInstr := [.local_get 2, .local_get 1, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 4, .loop (.empty) (wf_90_s8), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_90_s10 : List WInstr := [.block (.empty) (wf_90_s2), .local_get 0,
  .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 1, .binop .i32 .sub,
  .local_tee 6, .i32_const 28#32, .binop .i32 .div_s, .local_set 7, .block (.empty) (wf_90_s4),
  .block (.empty) (wf_90_s9)]

@[expose] def wf_90 : WFunc where
  name := "wasm_fn_89"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_90_s10

@[expose] def funcsS12 : List WFunc := [wf_83, wf_84, wf_85, wf_86, wf_87, wf_88, wf_89, wf_90]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS12
