/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S18 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS18

open LeanQbe.T.Wasm

@[expose] def wf_126_s0 : List WInstr := [.local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_set 5,
  .local_get 6, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6, .br_if 0]

@[expose] def wf_126_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 5, .local_get 6, .binop .i32 .sub, .local_tee 5,
  .i32_const 3#32, .binop .i32 .shl, .call 289, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 4, .local_get 5, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6,
  .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 4, .local_set 5, .loop (.empty) (wf_126_s0), .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_126_s2 : List WInstr := [.local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 6, .local_get 5, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i32_const 24#32, .binop .i32 .add, .local_get 5, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .local_get 5, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 4#32,
  .binop .i32 .add, .local_set 0, .local_get 5, .i32_const 32#32, .binop .i32 .add,
  .local_set 5, .local_get 2, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2,
  .br_if 0]

@[expose] def wf_126_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .add,
  .local_set 5, .local_get 6, .local_get 0, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 2, .loop (.empty) (wf_126_s2)]

@[expose] def wf_126_s4 : List WInstr := [.i32_const 96#32, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 0#32, .i32_const 96#32, .memory_fill]

@[expose] def wf_126_s5 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 11, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 11, .local_get 6, .load .i64 .w64 false ⟨24, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 14, .local_get 6,
  .load .i64 .w64 false ⟨16, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 10, .local_get 6, .load .i64 .w64 false ⟨8, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 12, .br 1]

@[expose] def wf_126_s6 : List WInstr := [.block (.empty) (wf_126_s5), .local_get 6,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 14, .local_get 6, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 10, .local_get 6, .load .i64 .w64 false ⟨8, 3⟩, .local_set 12]

@[expose] def wf_126_s7 : List WInstr := [.local_get 4, .local_get 7, .local_get 0,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .i32_const 4#32, .binop .i32 .shl, .i32_const 4294967264#32, .binop .i32 .and,
  .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨0, 3⟩, .local_set 11,
  .block (.empty) (wf_126_s6), .local_get 5, .local_get 11, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 24#32, .binop .i32 .add, .local_get 14, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_get 10, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_get 12, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_set 5, .local_get 1, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_126_s8 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 13, .eqz .i32, .br_if 0, .local_get 13, .i32_const 2#32, .binop .i32 .shl,
  .local_set 1, .i32_const 0#32, .local_set 0, .local_get 3, .local_set 5,
  .loop (.empty) (wf_126_s7), .local_get 3, .load .i64 .w64 false ⟨64, 3⟩, .i64_const 0#64,
  .local_get 13, .i32_const 2#32, .relop .i32 .gt_u, .local_tee 5, .select, .local_set 12,
  .local_get 3, .load .i64 .w64 false ⟨32, 3⟩, .local_set 11, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 10]

@[expose] def wf_126_s9 : List Nat := [0, 1, 2, 3, 4, 5, 6]

@[expose] def wf_126_s10 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨0, 0⟩,
  .local_tee 6, .br_table wf_126_s9 7]

@[expose] def wf_126_s11 : List WInstr := [.block (.empty) (wf_126_s10), .local_get 11,
  .local_get 10, .binop .i64 .and, .local_set 14, .br 6]

@[expose] def wf_126_s12 : List WInstr := [.block (.empty) (wf_126_s11), .local_get 11,
  .local_get 10, .binop .i64 .or, .local_set 14, .br 5]

@[expose] def wf_126_s13 : List WInstr := [.block (.empty) (wf_126_s12), .local_get 11,
  .local_get 10, .binop .i64 .xor, .local_set 14, .br 4]

@[expose] def wf_126_s14 : List WInstr := [.block (.empty) (wf_126_s13), .local_get 11,
  .local_get 10, .binop .i64 .xor, .local_get 12, .binop .i64 .xor, .local_set 14, .br 3]

@[expose] def wf_126_s15 : List WInstr := [.block (.empty) (wf_126_s14), .local_get 12,
  .local_get 11, .binop .i64 .or, .local_get 10, .binop .i64 .and, .local_get 12, .local_get 11,
  .binop .i64 .and, .binop .i64 .or, .local_set 14, .br 2]

@[expose] def wf_126_s16 : List WInstr := [.block (.empty) (wf_126_s15), .local_get 11,
  .local_get 10, .binop .i64 .xor, .local_set 9, .local_get 11, .local_get 10, .binop .i64 .and,
  .local_set 14, .br 1]

@[expose] def wf_126_s17 : List WInstr := [.block (.empty) (wf_126_s16), .local_get 12,
  .local_get 11, .binop .i64 .or, .local_get 10, .binop .i64 .and, .local_get 12, .local_get 11,
  .binop .i64 .and, .binop .i64 .or, .local_set 14, .local_get 11, .local_get 10,
  .binop .i64 .xor, .local_get 12, .binop .i64 .xor, .local_set 9]

@[expose] def wf_126_s18 : List Nat := [6, 5, 4, 3, 2, 1, 0]

@[expose] def wf_126_s19 : List WInstr := [.local_get 6, .br_table wf_126_s18 8]

@[expose] def wf_126_s20 : List WInstr := [.block (.empty) (wf_126_s19), .local_get 16,
  .local_get 10, .binop .i64 .or, .local_get 12, .binop .i64 .and, .local_get 16, .local_get 10,
  .binop .i64 .and, .binop .i64 .or, .local_set 11, .local_get 10, .local_get 12,
  .binop .i64 .xor, .local_get 16, .binop .i64 .xor, .local_set 17, .br 7]

@[expose] def wf_126_s21 : List WInstr := [.block (.empty) (wf_126_s20), .local_get 10,
  .local_get 12, .binop .i64 .xor, .local_set 17, .local_get 10, .local_get 12,
  .binop .i64 .and, .local_set 11, .br 6]

@[expose] def wf_126_s22 : List WInstr := [.block (.empty) (wf_126_s21), .local_get 16,
  .local_get 10, .binop .i64 .or, .local_get 12, .binop .i64 .and, .local_get 16, .local_get 10,
  .binop .i64 .and, .binop .i64 .or, .local_set 11, .br 4]

@[expose] def wf_126_s23 : List WInstr := [.block (.empty) (wf_126_s22), .local_get 10,
  .local_get 12, .binop .i64 .xor, .local_get 16, .binop .i64 .xor, .local_set 11, .br 3]

@[expose] def wf_126_s24 : List WInstr := [.block (.empty) (wf_126_s23), .local_get 10,
  .local_get 12, .binop .i64 .xor, .local_set 11, .br 2]

@[expose] def wf_126_s25 : List WInstr := [.block (.empty) (wf_126_s24), .local_get 10,
  .local_get 12, .binop .i64 .or, .local_set 11, .br 1]

@[expose] def wf_126_s26 : List WInstr := [.block (.empty) (wf_126_s25), .local_get 10,
  .local_get 12, .binop .i64 .and, .local_set 11]

@[expose] def wf_126_s27 : List WInstr := [.block (.empty) (wf_126_s26), .i64_const 0#64,
  .local_set 17]

@[expose] def wf_126_s28 : List Nat := [6, 4, 3, 2, 1, 5, 0]

@[expose] def wf_126_s29 : List WInstr := [.local_get 6, .br_table wf_126_s28 7]

@[expose] def wf_126_s30 : List WInstr := [.block (.empty) (wf_126_s29), .local_get 18,
  .local_get 12, .binop .i64 .or, .local_get 16, .binop .i64 .and, .local_get 18, .local_get 12,
  .binop .i64 .and, .binop .i64 .or, .local_set 10, .local_get 12, .local_get 16,
  .binop .i64 .xor, .local_get 18, .binop .i64 .xor, .local_set 15, .br 6]

@[expose] def wf_126_s31 : List WInstr := [.block (.empty) (wf_126_s30), .local_get 18,
  .local_get 12, .binop .i64 .or, .local_get 16, .binop .i64 .and, .local_get 18, .local_get 12,
  .binop .i64 .and, .binop .i64 .or, .local_set 10, .br 5]

@[expose] def wf_126_s32 : List WInstr := [.block (.empty) (wf_126_s31), .local_get 12,
  .local_get 16, .binop .i64 .xor, .local_get 18, .binop .i64 .xor, .local_set 10, .br 4]

@[expose] def wf_126_s33 : List WInstr := [.block (.empty) (wf_126_s32), .local_get 12,
  .local_get 16, .binop .i64 .xor, .local_set 10, .br 3]

@[expose] def wf_126_s34 : List WInstr := [.block (.empty) (wf_126_s33), .local_get 12,
  .local_get 16, .binop .i64 .or, .local_set 10, .br 2]

@[expose] def wf_126_s35 : List WInstr := [.block (.empty) (wf_126_s34), .local_get 12,
  .local_get 16, .binop .i64 .xor, .local_set 15]

@[expose] def wf_126_s36 : List WInstr := [.block (.empty) (wf_126_s35), .local_get 12,
  .local_get 16, .binop .i64 .and, .local_set 10]

@[expose] def wf_126_s37 : List Nat := [6, 4, 3, 2, 1, 5, 0]

@[expose] def wf_126_s38 : List WInstr := [.local_get 6, .br_table wf_126_s37 7]

@[expose] def wf_126_s39 : List WInstr := [.block (.empty) (wf_126_s38), .local_get 20,
  .local_get 16, .binop .i64 .or, .local_get 18, .binop .i64 .and, .local_get 20, .local_get 16,
  .binop .i64 .and, .binop .i64 .or, .local_set 12, .local_get 16, .local_get 18,
  .binop .i64 .xor, .local_get 20, .binop .i64 .xor, .local_set 19, .br 6]

@[expose] def wf_126_s40 : List WInstr := [.block (.empty) (wf_126_s39), .local_get 20,
  .local_get 16, .binop .i64 .or, .local_get 18, .binop .i64 .and, .local_get 20, .local_get 16,
  .binop .i64 .and, .binop .i64 .or, .local_set 12, .br 5]

@[expose] def wf_126_s41 : List WInstr := [.block (.empty) (wf_126_s40), .local_get 16,
  .local_get 18, .binop .i64 .xor, .local_get 20, .binop .i64 .xor, .local_set 12, .br 4]

@[expose] def wf_126_s42 : List WInstr := [.block (.empty) (wf_126_s41), .local_get 16,
  .local_get 18, .binop .i64 .xor, .local_set 12, .br 3]

@[expose] def wf_126_s43 : List WInstr := [.block (.empty) (wf_126_s42), .local_get 16,
  .local_get 18, .binop .i64 .or, .local_set 12, .br 2]

@[expose] def wf_126_s44 : List WInstr := [.block (.empty) (wf_126_s43), .local_get 16,
  .local_get 18, .binop .i64 .xor, .local_set 19]

@[expose] def wf_126_s45 : List WInstr := [.block (.empty) (wf_126_s44), .local_get 16,
  .local_get 18, .binop .i64 .and, .local_set 12]

@[expose] def wf_126_s46 : List WInstr := [.local_get 6, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .local_get 7, .load .i32 .w32 false ⟨20, 2⟩, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 5, .local_get 19, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 5, .local_get 15, .store .i64 .w64 ⟨16, 3⟩, .local_get 5, .local_get 17,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 5, .local_get 9, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_126_s47 : List WInstr := [.i32_const 0#32, .local_set 5,
  .block (.empty) (wf_126_s4), .i64_const 0#64, .local_set 9, .i64_const 0#64, .local_set 10,
  .i64_const 0#64, .local_set 11, .i64_const 0#64, .local_set 12, .block (.empty) (wf_126_s8),
  .i64_const 0#64, .local_set 14, .block (.empty) (wf_126_s17), .i64_const 0#64, .local_set 15,
  .local_get 3, .load .i64 .w64 false ⟨72, 3⟩, .i64_const 0#64, .local_get 5, .select,
  .local_set 16, .local_get 3, .load .i64 .w64 false ⟨40, 3⟩, .local_set 10, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 12, .i64_const 0#64, .local_set 11, .i64_const 0#64,
  .local_set 17, .block (.empty) (wf_126_s27), .local_get 3, .load .i64 .w64 false ⟨80, 3⟩,
  .i64_const 0#64, .local_get 5, .select, .local_set 18, .local_get 3,
  .load .i64 .w64 false ⟨48, 3⟩, .local_set 12, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 16, .i64_const 0#64, .local_set 10, .block (.empty) (wf_126_s36), .i64_const 0#64,
  .local_set 19, .local_get 3, .load .i64 .w64 false ⟨88, 3⟩, .i64_const 0#64, .local_get 5,
  .select, .local_set 20, .local_get 3, .load .i64 .w64 false ⟨56, 3⟩, .local_set 16,
  .local_get 3, .load .i64 .w64 false ⟨24, 3⟩, .local_set 18, .i64_const 0#64, .local_set 12,
  .block (.empty) (wf_126_s45), .local_get 7, .load .i32 .w8 false ⟨2, 0⟩, .local_set 6,
  .local_get 4, .local_get 7, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 5#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 5, .local_get 12, .store .i64 .w64 ⟨24, 3⟩, .local_get 5,
  .local_get 10]

@[expose] def wf_126_s48 : List WInstr := [.store .i64 .w64 ⟨16, 3⟩, .local_get 5,
  .local_get 11, .store .i64 .w64 ⟨8, 3⟩, .local_get 5, .local_get 14, .store .i64 .w64 ⟨0, 3⟩,
  .block (.empty) (wf_126_s46), .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_tee 7,
  .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_126_s49 : List WInstr :=
  wf_126_s47 ++ wf_126_s48

@[expose] def wf_126_s50 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_126_s49)]

@[expose] def wf_126_s51 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 96#32, .binop .i32 .sub, .local_tee 3, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 4, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_126_s1),
  .block (.empty) (wf_126_s3), .block (.empty) (wf_126_s50), .local_get 3, .i32_const 96#32,
  .binop .i32 .add, .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_126 : WFunc where
  name := "wasm_fn_125"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64,
    .i64, .i64, .i64, .i64, .i32]
  body := wf_126_s51

@[expose] def wf_127_s0 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_127_s1 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 2, .local_set 6, .i32_const 1020#32,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 36#32, .binop .i32 .add,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .call 125, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 3, .store .i32 .w32 ⟨28, 2⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨40, 2⟩, .local_get 3, .binop .i32 .sub, .i32_const 5#32,
  .binop .i32 .shr_s, .local_tee 4, .store .i32 .w32 ⟨32, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨28, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 5,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .call 128, .local_get 2, .local_get 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 2, .local_get 3, .store .i32 .w32 ⟨20, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 1, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 72#32,
  .binop .i32 .add, .local_get 1, .local_get 2, .call 126, .block (.empty) (wf_127_s0),
  .local_get 2, .i32_const 48#32, .binop .i32 .add, .local_set 6, .i32_const 1020#32,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_127 : WFunc where
  name := "wasm_fn_126"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_127_s1

@[expose] def wf_128_s0 : List WInstr := [.i32_const 72#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 0#32, .i32_const 72#32, .memory_fill]

@[expose] def wf_128_s1 : List WInstr := [.local_get 4, .local_tee 1, .i32_const 1#32,
  .binop .i32 .shl, .local_set 4, .local_get 1, .local_get 8, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_128_s2 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 255#32, .local_get 1, .memory_fill]

@[expose] def wf_128_s3 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 0,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 289, .local_tee 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 1, .binop .i32 .add,
  .local_tee 8, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_128_s2), .local_get 0,
  .local_get 8, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_128_s4 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 0#32, .local_get 7, .i32_const 5#32, .binop .i32 .shl, .local_tee 4, .call 303,
  .local_tee 1, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 1, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 1, .local_get 4, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 0, .i32_const 0#32, .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_tee 1,
  .call 303, .local_tee 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 4, .local_get 1, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .i32_const 0#32, .local_get 1, .call 303,
  .local_tee 4, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 4, .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 0, .i32_const 0#32, .local_get 1, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .local_get 4, .store .i32 .w32 ⟨48, 2⟩, .local_get 0,
  .local_get 4, .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩, .local_get 0,
  .i32_const 0#32, .local_get 1, .call 303, .local_tee 4, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 0, .local_get 4, .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 4,
  .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨68, 2⟩]

@[expose] def wf_128_s5 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 9, .i64_const 1#64, .binop .i64 .and, .eqz .i64, .br_if 0, .local_get 3,
  .local_get 9, .i64_const 18446744073709551615#64, .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .local_get 1, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .local_get 1, .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .store .i64 .w64 ⟨16, 3⟩, .local_get 3,
  .local_get 1, .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .store .i64 .w64 ⟨24, 3⟩, .local_get 0,
  .local_get 3, .local_get 8, .i32_const 1#32, .binop .i32 .add, .call 129, .br 1]

@[expose] def wf_128_s6 : List WInstr := [.local_get 4, .i32_const 4294967295#32,
  .binop .i32 .add, .local_get 5, .relop .i32 .lt_u, .br_if 0, .block (.empty) (wf_128_s5),
  .local_get 0, .local_get 1, .local_get 8, .call 129]

@[expose] def wf_128_s7 : List WInstr := [.block (.empty) (wf_128_s6), .local_get 1,
  .i32_const 32#32, .binop .i32 .add, .local_set 1, .local_get 8, .i32_const 2#32,
  .binop .i32 .add, .local_set 8, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_tee 4,
  .local_get 6, .relop .i32 .le_u, .br_if 0]

@[expose] def wf_128_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 10, .i32_const 1020#32,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_128_s0), .i32_const 0#32,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 4, .local_get 4,
  .local_get 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .add,
  .local_tee 6, .relop .i32 .gt_u, .select, .i32_const 1#32, .binop .i32 .add, .local_tee 7,
  .i32_const 1#32, .binop .i32 .shl, .local_set 8, .i32_const 64#32, .local_set 4,
  .loop (.empty) (wf_128_s1), .block (.empty) (wf_128_s3), .i32_const 0#32, .local_set 8,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_128_s4), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 1, .i32_const 0#32, .local_set 4,
  .loop (.empty) (wf_128_s7), .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_set 10,
  .i32_const 1020#32, .local_get 10, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_128 : WFunc where
  name := "wasm_fn_127"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_128_s8

@[expose] def wf_129_s0 : List WInstr := [.local_get 12, .local_get 5, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 12, .br 1]

@[expose] def wf_129_s1 : List WInstr := [.local_get 14, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .i32_const 1#32, .binop .i32 .shr_u, .local_get 4, .binop .i32 .add,
  .local_set 12, .br 1]

@[expose] def wf_129_s2 : List WInstr := [.block (.empty) (wf_129_s0),
  .block (.empty) (wf_129_s1), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 12]

@[expose] def wf_129_s3 : List WInstr := [.local_get 12, .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 14,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 4, .i32_const 1#32,
  .binop .i32 .add, .local_set 6, .block (.empty) (wf_129_s2), .local_get 0, .local_get 5,
  .local_get 12, .local_get 6, .local_get 12, .local_get 6, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 12,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 12, .local_get 6, .binop .i32 .add,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 12, .local_get 14, .binop .i32 .add, .local_set 12]

@[expose] def wf_129_s4 : List WInstr := [.local_get 12, .local_get 14, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 12, .br 1]

@[expose] def wf_129_s5 : List WInstr := [.local_get 5, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_get 1, .binop .i32 .add,
  .local_set 12, .br 1]

@[expose] def wf_129_s6 : List WInstr := [.block (.empty) (wf_129_s4),
  .block (.empty) (wf_129_s5), .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_set 12]

@[expose] def wf_129_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 12, .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 12, .local_get 14, .binop .i32 .sub, .local_tee 5, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 5, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1,
  .i32_const 1#32, .binop .i32 .add, .local_set 6, .block (.empty) (wf_129_s6), .local_get 0,
  .local_get 14, .local_get 12, .local_get 6, .local_get 12, .local_get 6, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 14,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 14, .local_get 12, .binop .i32 .add,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 14, .local_get 5, .binop .i32 .add, .local_set 12]

@[expose] def wf_129_s8 : List WInstr := [.local_get 4, .local_get 13, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 10, .relop .i64 .ne, .br_if 0, .local_get 14, .load .i64 .w64 false ⟨8, 3⟩,
  .local_get 7, .relop .i64 .ne, .br_if 0, .local_get 14, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 8, .relop .i64 .ne, .br_if 0, .local_get 14, .load .i64 .w64 false ⟨24, 3⟩,
  .local_get 9, .relop .i64 .ne, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 12, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 5, .binop .i32 .sub,
  .local_tee 14, .i32_const 2#32, .binop .i32 .shr_s, .local_set 4, .block (.empty) (wf_129_s3),
  .local_get 12, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 12,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨60, 2⟩, .local_set 14, .block (.empty) (wf_129_s7), .local_get 12,
  .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 14, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .local_get 13, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 13, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 12, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨64, 2⟩, .local_get 13,
  .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .br 3]

@[expose] def wf_129_s9 : List WInstr := [.block (.empty) (wf_129_s8), .local_get 5,
  .local_get 12, .i32_const 1#32, .binop .i32 .add, .local_get 6, .binop .i32 .and,
  .local_tee 12, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_129_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 6,
  .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 7, .i64_const 11400714819323198485#64,
  .binop .i64 .mul, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩, .local_tee 8,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .binop .i64 .xor, .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .local_tee 9, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .binop .i64 .xor, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 10,
  .binop .i64 .xor, .local_tee 11, .i64_const 30#64, .binop .i64 .shr_u, .local_get 11,
  .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 11,
  .i64_const 31#64, .binop .i64 .shr_u, .local_get 11, .binop .i64 .xor, .wrap_i64,
  .binop .i32 .and, .local_tee 12, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_129_s9)]

@[expose] def wf_129_s11 : List WInstr := [.local_get 13, .local_get 4, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_129_s12 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_set 13, .br 1]

@[expose] def wf_129_s13 : List WInstr := [.block (.empty) (wf_129_s11),
  .block (.empty) (wf_129_s12), .local_get 6, .i32_const 4#32, .binop .i32 .shr_u,
  .local_set 13]

@[expose] def wf_129_s14 : List WInstr := [.local_get 6, .i32_const 4294967264#32,
  .relop .i32 .eq, .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_set 1,
  .block (.empty) (wf_129_s13), .local_get 0, .local_get 4, .local_get 13, .local_get 1,
  .local_get 13, .local_get 1, .relop .i32 .gt_u, .select, .i32_const 5#32, .binop .i32 .shl,
  .local_tee 1, .call 303, .local_tee 13, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 13,
  .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 13,
  .local_get 6, .binop .i32 .add, .local_tee 13, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_129_s15 : List WInstr := [.local_get 13, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3, .i32_const 24#32,
  .binop .i32 .add, .local_tee 15, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_tee 16, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_tee 17, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_129_s14),
  .local_get 13, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 13, .i32_const 24#32, .binop .i32 .add, .local_get 15,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 13, .i32_const 16#32,
  .binop .i32 .add, .local_get 16, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 13, .i32_const 8#32, .binop .i32 .add, .local_get 17, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .br 1]

@[expose] def wf_129_s16 : List WInstr := [.block (.empty) (wf_129_s15), .local_get 13,
  .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 13,
  .i32_const 24#32, .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 13, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 13, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_129_s17 : List WInstr := [.local_get 13, .local_get 6, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_129_s18 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 13, .br 1]

@[expose] def wf_129_s19 : List WInstr := [.block (.empty) (wf_129_s17),
  .block (.empty) (wf_129_s18), .local_get 4, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 13]

@[expose] def wf_129_s20 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 13, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 13, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 6, .binop .i32 .sub,
  .local_tee 4, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 15, .i32_const 1#32, .binop .i32 .add,
  .local_set 1, .block (.empty) (wf_129_s19), .local_get 0, .local_get 6, .local_get 13,
  .local_get 1, .local_get 13, .local_get 1, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 13, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 13, .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 13, .local_get 4, .binop .i32 .add, .local_set 13]

@[expose] def wf_129_s21 : List WInstr := [.local_get 13, .local_get 6, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_129_s22 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 13, .br 1]

@[expose] def wf_129_s23 : List WInstr := [.block (.empty) (wf_129_s21),
  .block (.empty) (wf_129_s22), .local_get 4, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 13]

@[expose] def wf_129_s24 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 13, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 13, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 6, .binop .i32 .sub,
  .local_tee 4, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 15, .i32_const 1#32, .binop .i32 .add,
  .local_set 1, .block (.empty) (wf_129_s23), .local_get 0, .local_get 6, .local_get 13,
  .local_get 1, .local_get 13, .local_get 1, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 13, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 13, .local_get 1, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 13, .local_get 4, .binop .i32 .add, .local_set 13]

@[expose] def wf_129_s25 : List WInstr := [.local_get 13, .local_get 4, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_129_s26 : List WInstr := [.local_get 14, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_get 1,
  .binop .i32 .add, .local_set 13, .br 1]

@[expose] def wf_129_s27 : List WInstr := [.block (.empty) (wf_129_s25),
  .block (.empty) (wf_129_s26), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 13]

@[expose] def wf_129_s28 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 13, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 13, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_tee 14, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 14,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_129_s27), .local_get 0, .local_get 4, .local_get 13,
  .local_get 6, .local_get 13, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 13, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 0, .local_get 13, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 13, .local_get 14, .binop .i32 .add, .local_set 13]

@[expose] def wf_129_s29 : List WInstr := [.local_get 13, .local_get 4, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_129_s30 : List WInstr := [.local_get 14, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_get 1,
  .binop .i32 .add, .local_set 13, .br 1]

@[expose] def wf_129_s31 : List WInstr := [.block (.empty) (wf_129_s29),
  .block (.empty) (wf_129_s30), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 13]

@[expose] def wf_129_s32 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 13, .local_get 0, .load .i32 .w32 false ⟨68, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 13, .local_get 0, .load .i32 .w32 false ⟨60, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_tee 14, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 14,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 1, .i32_const 1#32, .binop .i32 .add,
  .local_set 6, .block (.empty) (wf_129_s31), .local_get 0, .local_get 4, .local_get 13,
  .local_get 6, .local_get 13, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 13, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 0, .local_get 13, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 13, .local_get 14, .binop .i32 .add, .local_set 13]

@[expose] def wf_129_s33 : List WInstr := [.block (.empty) (wf_129_s10), .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .binop .i32 .sub,
  .local_set 14, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 13, .local_get 4,
  .binop .i32 .sub, .local_tee 6, .i32_const 5#32, .binop .i32 .shr_s, .local_set 5,
  .block (.empty) (wf_129_s16), .local_get 14, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 14, .block (.empty) (wf_129_s20), .local_get 13, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 13, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩, .block (.empty) (wf_129_s24), .local_get 13, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 13, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_129_s28), .local_get 13, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 13, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_129_s32), .local_get 13,
  .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 13,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨64, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 12, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 5, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_129_s34 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 18, .i32_const 1020#32,
  .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 4, .block (.empty) (wf_129_s33), .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .local_set 18, .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_129 : WFunc where
  name := "wasm_fn_128"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_129_s34

@[expose] def wf_130_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨72, 2⟩, .local_get 1, .i32_const 5#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 7, .i64_const 1#64,
  .binop .i64 .and, .local_tee 8, .eqz .i64, .br_if 0, .local_get 7,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 7, .local_get 6,
  .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 9, .local_get 6, .load .i64 .w64 false ⟨16, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 10, .local_get 6, .load .i64 .w64 false ⟨8, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 11, .br 1]

@[expose] def wf_130_s1 : List WInstr := [.block (.empty) (wf_130_s0), .local_get 6,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 9, .local_get 6, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 10, .local_get 6, .load .i64 .w64 false ⟨8, 3⟩, .local_set 11]

@[expose] def wf_130_s2 : List WInstr := [.local_get 12, .local_get 4, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 12, .br 1]

@[expose] def wf_130_s3 : List WInstr := [.local_get 13, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u, .local_get 17, .binop .i32 .add,
  .local_set 12, .br 1]

@[expose] def wf_130_s4 : List WInstr := [.block (.empty) (wf_130_s2),
  .block (.empty) (wf_130_s3), .local_get 13, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 12]

@[expose] def wf_130_s5 : List WInstr := [.local_get 18, .local_get 12, .relop .i32 .ne,
  .br_if 0, .local_get 12, .local_get 4, .binop .i32 .sub, .local_tee 13,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 13, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 17, .i32_const 1#32, .binop .i32 .add, .local_set 18,
  .block (.empty) (wf_130_s4), .local_get 2, .local_get 4, .local_get 12, .local_get 18,
  .local_get 12, .local_get 18, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 18, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 4,
  .local_get 18, .binop .i32 .add, .local_tee 12, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .local_get 13, .binop .i32 .add, .local_set 18]

@[expose] def wf_130_s6 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨48, 2⟩,
  .local_get 6, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 16, .binop .i32 .xor, .local_set 15,
  .block (.empty) (wf_130_s5), .local_get 18, .local_get 15, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 18, .i32_const 4#32, .binop .i32 .add, .local_tee 18,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 5, .load .i32 .w32 false ⟨60, 2⟩, .local_get 6,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0, .br 4]

@[expose] def wf_130_s7 : List WInstr := [.local_get 17, .local_get 6, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 18, .load .i64 .w64 false ⟨0, 3⟩, .local_get 7,
  .relop .i64 .ne, .br_if 0, .local_get 18, .load .i64 .w64 false ⟨8, 3⟩, .local_get 11,
  .relop .i64 .ne, .br_if 0, .local_get 18, .load .i64 .w64 false ⟨16, 3⟩, .local_get 10,
  .relop .i64 .ne, .br_if 0, .local_get 18, .load .i64 .w64 false ⟨24, 3⟩, .local_get 9,
  .relop .i64 .ne, .br_if 0, .local_get 5, .load .i32 .w32 false ⟨24, 2⟩, .local_get 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 2, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 12, .local_get 4, .local_set 18,
  .loop (.empty) (wf_130_s6)]

@[expose] def wf_130_s8 : List WInstr := [.block (.empty) (wf_130_s7), .local_get 12,
  .local_get 15, .i32_const 1#32, .binop .i32 .add, .local_get 13, .binop .i32 .and,
  .local_tee 15, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_130_s9 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 12, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .local_get 12, .local_get 6, .local_get 12, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 13, .local_get 11,
  .i64_const 11400714819323198485#64, .binop .i64 .mul, .local_get 10,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .binop .i64 .xor, .local_get 9,
  .i64_const 10723151780598845931#64, .binop .i64 .mul, .binop .i64 .xor, .local_get 7,
  .binop .i64 .xor, .local_tee 14, .i64_const 30#64, .binop .i64 .shr_u, .local_get 14,
  .binop .i64 .xor, .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 14,
  .i64_const 31#64, .binop .i64 .shr_u, .local_get 14, .binop .i64 .xor, .wrap_i64,
  .binop .i32 .and, .local_tee 15, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 8, .wrap_i64, .local_set 16, .local_get 5, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 17, .loop (.empty) (wf_130_s8)]

@[expose] def wf_130_s10 : List WInstr := [.block (.empty) (wf_130_s9), .local_get 4,
  .local_set 18]

@[expose] def wf_130_s11 : List WInstr := [.local_get 1, .local_get 0,
  .load .i64 .w64 false ⟨20, 2⟩, .local_tee 7, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64,
  .relop .i32 .ge_u, .br_if 0, .local_get 7, .wrap_i64, .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 3, .local_get 6,
  .store .i32 .w32 ⟨8, 2⟩, .i32_const 1#32, .local_set 6, .br 1]

@[expose] def wf_130_s12 : List WInstr := [.block (.empty) (wf_130_s11), .i32_const 0#32,
  .local_set 6, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨8, 0⟩]

@[expose] def wf_130_s13 : List WInstr := [.local_get 1, .local_get 0,
  .load .i64 .w64 false ⟨12, 2⟩, .local_tee 7, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64,
  .relop .i32 .ge_u, .br_if 0, .local_get 7, .wrap_i64, .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 3, .local_get 6,
  .store .i32 .w32 ⟨16, 2⟩, .i32_const 1#32, .local_set 6, .br 1]

@[expose] def wf_130_s14 : List WInstr := [.block (.empty) (wf_130_s13), .i32_const 0#32,
  .local_set 6, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨16, 0⟩]

@[expose] def wf_130_s15 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .load .i32 .w32 false ⟨52, 2⟩, .local_get 6,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 6, .local_get 1, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 3, .local_get 6,
  .store .i32 .w32 ⟨24, 2⟩, .i32_const 1#32, .local_set 6, .br 1]

@[expose] def wf_130_s16 : List WInstr := [.block (.empty) (wf_130_s15), .i32_const 0#32,
  .local_set 6, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨24, 0⟩]

@[expose] def wf_130_s17 : List WInstr := [.local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 12, .load .i32 .w32 false ⟨0, 2⟩, .local_get 15, .relop .i32 .eq, .br_if 1,
  .local_get 4, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_tee 6, .binop .i32 .add,
  .local_get 18, .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_130_s18 : List WInstr := [.loop (.empty) (wf_130_s17)]

@[expose] def wf_130_s19 : List WInstr := [.local_get 4, .local_get 18, .relop .i32 .eq,
  .local_tee 1, .br_if 0, .i32_const 0#32, .local_set 6, .block (.empty) (wf_130_s18),
  .local_get 12, .local_get 18, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 17, .relop .i32 .lt_u, .br_if 2, .local_get 4, .local_get 17,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 15, .local_get 6, .local_get 12,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_130_s20 : List WInstr := [.local_get 15, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .relop .i32 .le_u,
  .br_if 2]

@[expose] def wf_130_s21 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .i32_const 4#32,
  .local_set 12, .br 1]

@[expose] def wf_130_s22 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 12, .br 1]

@[expose] def wf_130_s23 : List WInstr := [.block (.empty) (wf_130_s21),
  .block (.empty) (wf_130_s22), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 12]

@[expose] def wf_130_s24 : List WInstr := [.local_get 18, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_set 18, .block (.empty) (wf_130_s23), .local_get 2, .local_get 4,
  .local_get 12, .local_get 18, .local_get 12, .local_get 18, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 18, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 4, .local_get 18, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 6, .binop .i32 .add, .local_set 18]

@[expose] def wf_130_s25 : List WInstr := [.local_get 17, .local_get 18, .local_get 4,
  .binop .i32 .sub, .local_tee 6, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12,
  .relop .i32 .ge_u, .br_if 0, .local_get 4, .local_get 17, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 16,
  .block (.empty) (wf_130_s24), .local_get 18, .local_get 16, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 18, .i32_const 4#32, .binop .i32 .add, .local_tee 18,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .local_get 5, .binop .i32 .add, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_130_s26 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .i32_const 4#32,
  .local_set 12, .br 1]

@[expose] def wf_130_s27 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 12, .br 1]

@[expose] def wf_130_s28 : List WInstr := [.block (.empty) (wf_130_s26),
  .block (.empty) (wf_130_s27), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 12]

@[expose] def wf_130_s29 : List WInstr := [.local_get 18, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_set 18, .block (.empty) (wf_130_s28), .local_get 2, .local_get 4,
  .local_get 12, .local_get 18, .local_get 12, .local_get 18, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 18, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 4, .local_get 18, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 6, .binop .i32 .add, .local_set 18]

@[expose] def wf_130_s30 : List WInstr := [.block (.empty) (wf_130_s19), .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6,
  .block (.empty) (wf_130_s20), .local_get 15, .local_get 12, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 12, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_get 6, .binop .i32 .add, .i32_const 1#32, .binop .i32 .shl,
  .i32_const 1#32, .binop .i32 .or, .relop .i32 .gt_u, .br_if 1, .block (.empty) (wf_130_s25),
  .block (.empty) (wf_130_s29), .local_get 18, .local_get 15, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .local_get 18, .i32_const 4#32, .binop .i32 .add, .local_tee 18,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_130_s31 : List WInstr := [.local_get 3, .i32_const 8#32, .binop .i32 .add,
  .local_get 13, .binop .i32 .add, .local_tee 6, .load .i32 .w8 false ⟨4, 0⟩, .i32_const 1#32,
  .relop .i32 .ne, .br_if 0, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_set 15,
  .block (.empty) (wf_130_s30), .local_get 17, .i32_const 1#32, .binop .i32 .add, .local_set 17]

@[expose] def wf_130_s32 : List WInstr := [.block (.empty) (wf_130_s31), .local_get 13,
  .i32_const 8#32, .binop .i32 .add, .local_tee 13, .i32_const 24#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_130_s33 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_130_s1), .block (.empty) (wf_130_s10), .block (.empty) (wf_130_s12),
  .local_get 3, .local_get 6, .store .i32 .w8 ⟨12, 0⟩, .block (.empty) (wf_130_s14),
  .local_get 3, .local_get 6, .store .i32 .w8 ⟨20, 0⟩, .block (.empty) (wf_130_s16),
  .local_get 3, .local_get 6, .store .i32 .w8 ⟨28, 0⟩, .i32_const 0#32, .local_set 17,
  .i32_const 0#32, .local_set 13, .loop (.empty) (wf_130_s32), .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_set 19, .i32_const 1020#32, .local_get 19, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_130 : WFunc where
  name := "wasm_fn_129"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i32, .i32, .i64, .i32, .i32,
    .i32, .i32, .i32]
  body := wf_130_s33

@[expose] def funcsS18 : List WFunc := [wf_126, wf_127, wf_128, wf_129, wf_130]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS18
