/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S40 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS40

open LeanQbe.T.Wasm

@[expose] def wf_272_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0, .local_get 4, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5, .relop .i32 .ge_u, .br_if 2, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 6, .br 1]

@[expose] def wf_272_s1 : List WInstr := [.block (.empty) (wf_272_s0), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 4, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 6, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 5]

@[expose] def wf_272_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .local_get 6, .binop .i32 .add, .local_get 4, .local_get 4, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 5, .load .i32 .w8 false ⟨0, 0⟩, .br_table [0, 1, 2] 1]

@[expose] def wf_272_s3 : List WInstr := [.block (.empty) (wf_272_s2), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩, .br 3]

@[expose] def wf_272_s4 : List WInstr := [.block (.empty) (wf_272_s3), .local_get 0,
  .local_get 1, .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_get 2, .call 243,
  .br 2]

@[expose] def wf_272_s5 : List WInstr := [.local_get 4, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 3, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨564, 2⟩]

@[expose] def wf_272_s6 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨320, 0⟩, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w8 false ⟨336, 0⟩, .store .i32 .w8 ⟨1, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_272_s7 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨304, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_272_s8 : List WInstr := [.block (.empty) (wf_272_s6), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .i32_const 160#32, .binop .i32 .add, .call 219,
  .drop, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 276#32,
  .binop .i32 .add, .local_get 2, .load .i32 .w32 false ⟨280, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨304, 2⟩, .local_get 3, .load .i32 .w32 false ⟨308, 2⟩, .call 251,
  .drop, .local_get 0, .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩, .local_get 3,
  .load .i32 .w8 false ⟨320, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_272_s7), .local_get 3, .i32_const 160#32, .binop .i32 .add, .call 194,
  .drop]

@[expose] def wf_272_s9 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .call 98, .eqz .i32, .br_if 0,
  .block (.empty) (wf_272_s1), .block (.empty) (wf_272_s4), .local_get 3, .i32_const 0#32,
  .store .i32 .w8 ⟨564, 0⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨556, 2⟩, .local_get 3,
  .local_get 5, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨560, 2⟩, .local_get 3,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨552, 2⟩, .local_get 3,
  .local_get 2, .load .i32 .w8 false ⟨12, 0⟩, .local_tee 4, .store .i32 .w8 ⟨568, 0⟩,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_set 6, .block (.empty) (wf_272_s5),
  .local_get 3, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .store .i32 .w32 ⟨572, 2⟩,
  .local_get 0, .local_get 3, .i32_const 552#32, .binop .i32 .add, .call 246, .local_get 0,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 1, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 3, .i32_const 368#32, .binop .i32 .add,
  .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 3,
  .i32_const 368#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨360, 2⟩,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨376, 3⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨368, 3⟩,
  .local_get 3, .i32_const 160#32, .binop .i32 .add]

@[expose] def wf_272_s10 : List WInstr := [.local_get 3, .i32_const 368#32, .binop .i32 .add,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .call 81, .local_get 3, .i32_const 400#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .local_tee 7, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 400#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .local_tee 8, .local_get 4, .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 400#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_tee 9, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_set 10, .local_get 4,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 11, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨40, 2⟩, .store .i32 .w32 ⟨440, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨44, 2⟩,
  .store .i32 .w32 ⟨444, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨48, 2⟩, .store .i32 .w32 ⟨448, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨48, 2⟩, .local_get 3, .local_get 10,
  .store .i64 .w64 ⟨408, 3⟩, .local_get 3, .local_get 11, .store .i64 .w64 ⟨400, 3⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨452, 2⟩,
  .local_get 4]

@[expose] def wf_272_s11 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨456, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨460, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨64, 2⟩,
  .store .i32 .w32 ⟨464, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨468, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨72, 2⟩, .store .i32 .w32 ⟨472, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨476, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨80, 2⟩,
  .store .i32 .w32 ⟨480, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨484, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨488, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨92, 2⟩,
  .store .i32 .w32 ⟨492, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨96, 2⟩,
  .store .i32 .w32 ⟨496, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨500, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_272_s12 : List WInstr := [.local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨104, 2⟩, .store .i32 .w32 ⟨504, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨108, 2⟩,
  .store .i32 .w32 ⟨508, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨112, 2⟩,
  .store .i32 .w32 ⟨512, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨516, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨120, 2⟩, .store .i32 .w32 ⟨520, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨124, 2⟩,
  .store .i32 .w32 ⟨524, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 3, .local_get 4, .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨528, 2⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨532, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .local_get 3, .i32_const 160#32, .binop .i32 .add,
  .call 219, .drop, .local_get 3, .i32_const 160#32, .binop .i32 .add, .call 194, .drop,
  .local_get 6, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 4, .local_get 2,
  .load .i32 .w8 false ⟨12, 0⟩, .select, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6,
  .local_get 5, .load .i32 .w8 false ⟨1, 0⟩, .local_set 12, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .i32_const 16#32]

@[expose] def wf_272_s13 : List WInstr := [.binop .i32 .add, .local_get 9,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 8,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .local_get 7,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 5,
  .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨368, 2⟩, .local_get 3, .local_get 12,
  .store .i32 .w8 ⟨372, 0⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨384, 2⟩, .local_get 3,
  .local_get 6, .store .i32 .w32 ⟨376, 2⟩, .local_get 3, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 248#32, .binop .i32 .add,
  .i32_const 0#32, .local_get 4, .load .i32 .w8 false ⟨272, 0⟩, .select,
  .store .i32 .w32 ⟨380, 2⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨400, 3⟩,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨408, 3⟩,
  .store .i64 .w64 ⟨24, 3⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨440, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨444, 2⟩,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨440, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨444, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨448, 2⟩, .local_set 4, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨448, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨64, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨452, 2⟩, .store .i32 .w32 ⟨68, 2⟩]

@[expose] def wf_272_s14 : List WInstr := [.local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨456, 2⟩, .store .i32 .w32 ⟨72, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨452, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨456, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨460, 2⟩, .local_set 4, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨460, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨76, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨464, 2⟩, .store .i32 .w32 ⟨80, 2⟩, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨468, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨464, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨468, 2⟩, .local_get 3, .load .i32 .w32 false ⟨472, 2⟩, .local_set 4,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨472, 2⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨476, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨480, 2⟩,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨484, 2⟩,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨480, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨484, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨488, 2⟩, .local_set 4, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨488, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨492, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨496, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨500, 2⟩]

@[expose] def wf_272_s15 : List WInstr := [.store .i32 .w32 ⟨116, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨496, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨500, 2⟩, .local_get 3, .load .i32 .w32 false ⟨504, 2⟩, .local_set 4,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨504, 2⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨508, 2⟩,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨512, 2⟩,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨516, 2⟩,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨512, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨516, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨520, 2⟩, .local_set 4, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨520, 2⟩, .local_get 3, .local_get 4, .store .i32 .w32 ⟨136, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨524, 2⟩, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨528, 2⟩, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨524, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨528, 2⟩, .local_get 3, .load .i32 .w32 false ⟨532, 2⟩, .local_set 4,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨532, 2⟩, .local_get 3, .local_get 4,
  .store .i32 .w32 ⟨148, 2⟩, .local_get 3, .i32_const 160#32, .binop .i32 .add, .local_get 1,
  .local_get 3, .i32_const 368#32, .binop .i32 .add, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .call 213, .local_get 3, .i32_const 16#32, .binop .i32 .add]

@[expose] def wf_272_s16 : List WInstr := [.call 194, .drop, .block (.empty) (wf_272_s8),
  .local_get 3, .i32_const 400#32, .binop .i32 .add, .call 194, .drop, .br 1]

@[expose] def wf_272_s17 : List WInstr :=
  wf_272_s9 ++ wf_272_s10 ++ wf_272_s11 ++ wf_272_s12 ++ wf_272_s13 ++ wf_272_s14 ++ wf_272_s15
  ++ wf_272_s16

@[expose] def wf_272_s18 : List WInstr := [.block (.empty) (wf_272_s17), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩]

@[expose] def wf_272_s19 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 576#32, .binop .i32 .sub, .local_tee 3, .local_set 13, .i32_const 1020#32,
  .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 144#32,
  .binop .i32 .add, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .call 241,
  .block (.empty) (wf_272_s18), .local_get 3, .i32_const 576#32, .binop .i32 .add,
  .local_set 13, .i32_const 1020#32, .local_get 13, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_272 : WFunc where
  name := "wasm_fn_271"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32]
  body := wf_272_s19

@[expose] def wf_273_s0 : List WInstr := [.local_get 21, .i32_const 1#32, .binop .i32 .and,
  .local_tee 22, .eqz .i32, .br_if 0, .local_get 12, .i32_const 24#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 19, .i32_const 1#32, .binop .i32 .and, .br_if 6, .br 5]

@[expose] def wf_273_s1 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 9, .local_get 7, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0,
  .local_get 7, .local_get 9, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_273_s2 : List WInstr := [.local_get 9, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .le_u, .br_if 0, .i32_const 1#32, .local_set 7,
  .br 1]

@[expose] def wf_273_s3 : List WInstr := [.block (.empty) (wf_273_s2), .local_get 7,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_u,
  .br_if 1, .i32_const 2#32, .local_set 7]

@[expose] def wf_273_s4 : List WInstr := [.block (.empty) (wf_273_s3), .local_get 0,
  .local_get 7, .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .br 7]

@[expose] def wf_273_s5 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨56, 0⟩, .br_if 0,
  .local_get 6, .load .i32 .w8 false ⟨60, 0⟩, .local_tee 9, .i32_const 3#32, .relop .i32 .gt_u,
  .br_if 1, .local_get 9, .i32_const 1#32, .relop .i32 .eq, .br_if 1, .local_get 0,
  .local_get 9, .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .br 12]

@[expose] def wf_273_s6 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 9, .local_get 7, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0,
  .local_get 7, .local_get 9, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_273_s7 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨28, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 4, .local_get 5,
  .local_get 6, .i32_const 24#32, .binop .i32 .add, .call 245, .br 3]

@[expose] def wf_273_s8 : List WInstr := [.local_get 9, .extend_i32_u, .i64_const 1000#64,
  .binop .i64 .mul, .local_get 2, .load .i64 .w32 false ⟨292, 2⟩, .i64_const 1000#64,
  .binop .i64 .add, .local_get 17, .binop .i64 .mul, .relop .i64 .ge_u, .br_if 0,
  .block (.empty) (wf_273_s7), .local_get 6, .local_get 7, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 6, .i32_const 1#32, .store .i32 .w8 ⟨16, 0⟩, .local_get 6, .local_get 13,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 6, .local_get 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 6,
  .local_get 2, .store .i32 .w32 ⟨4, 2⟩, .local_get 6, .i32_const 2#32, .binop .i32 .add,
  .local_get 1, .local_get 6, .i32_const 4#32, .binop .i32 .add, .call 272, .local_get 6,
  .load .i32 .w8 false ⟨2, 0⟩, .br_if 2, .local_get 6, .load .i32 .w8 false ⟨3, 0⟩,
  .local_set 16, .i32_const 1#32, .local_set 22, .i32_const 0#32, .local_set 18, .br 3]

@[expose] def wf_273_s9 : List WInstr := [.local_get 22, .eqz .i32, .br_if 0, .local_get 9,
  .local_get 23, .i32_const 8#32, .binop .i32 .shl, .local_get 20, .i32_const 255#32,
  .binop .i32 .and, .binop .i32 .or, .relop .i32 .lt_u, .br_if 0, .i32_const 0#32,
  .local_set 22, .i32_const 1#32, .local_set 21, .br 3]

@[expose] def wf_273_s10 : List WInstr := [.block (.empty) (wf_273_s5),
  .block (.empty) (wf_273_s6), .block (.empty) (wf_273_s8), .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 4, .local_get 4,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 21, .local_get 21, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 21,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967295#32, .local_get 21,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .select, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_273_s9), .local_get 9, .i32_const 8#32, .binop .i32 .shr_u, .local_set 23,
  .i32_const 0#32, .local_set 22, .i32_const 1#32, .local_set 21, .br 3]

@[expose] def wf_273_s11 : List WInstr := [.block (.empty) (wf_273_s10), .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 4, .local_get 4,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 4, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967295#32, .local_get 4,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .select, .store .i32 .w32 ⟨0, 2⟩, .br 3]

@[expose] def wf_273_s12 : List WInstr := [.block (.empty) (wf_273_s11), .i32_const 1#32,
  .local_set 19, .i32_const 2#32, .local_set 22]

@[expose] def wf_273_s13 : List WInstr := [.block (.empty) (wf_273_s12), .local_get 24,
  .local_set 4, .local_get 20, .local_set 9]

@[expose] def wf_273_s14 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 24, .eqz .i32, .br_if 0, .local_get 24, .call 292]

@[expose] def wf_273_s15 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 24, .eqz .i32, .br_if 0, .local_get 24, .call 292]

@[expose] def wf_273_s16 : List WInstr := [.block (.empty) (wf_273_s13),
  .block (.empty) (wf_273_s14), .block (.empty) (wf_273_s15), .local_get 22, .br_if 2,
  .local_get 4, .local_set 24, .local_get 9, .local_set 20]

@[expose] def wf_273_s17 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 4, .block (.empty) (wf_273_s0), .block (.empty) (wf_273_s1),
  .block (.empty) (wf_273_s4), .local_get 6, .local_get 5, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 6, .local_get 11, .store .i32 .w32 ⟨84, 2⟩, .local_get 6, .local_get 13,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 6, .local_get 4, .store .i32 .w32 ⟨76, 2⟩, .local_get 6,
  .local_get 7, .store .i32 .w32 ⟨92, 2⟩, .local_get 6, .local_get 2, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 6, .local_get 2, .load .i32 .w32 false ⟨292, 2⟩, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 6, .local_get 15, .i32_const 0#32, .local_get 2, .load .i32 .w8 false ⟨272, 0⟩,
  .select, .store .i32 .w32 ⟨72, 2⟩, .local_get 6, .i32_const 24#32, .binop .i32 .add,
  .local_get 1, .local_get 6, .i32_const 64#32, .binop .i32 .add, .call 274,
  .block (.empty) (wf_273_s16), .local_get 12, .i32_const 1#32, .binop .i32 .add, .local_set 12,
  .local_get 10, .i32_const 4#32, .binop .i32 .add, .local_set 10, .local_get 14,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_273_s18 : List WInstr := [.loop (.empty) (wf_273_s17), .local_get 19,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 1, .br 4]

@[expose] def wf_273_s19 : List WInstr := [.local_get 22, .i32_const 2#32, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 18, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 16,
  .store .i32 .w8 ⟨1, 0⟩, .br 5]

@[expose] def wf_273_s20 : List WInstr := [.block (.empty) (wf_273_s18),
  .block (.empty) (wf_273_s19), .local_get 4, .local_set 24, .local_get 19, .i32_const 1#32,
  .binop .i32 .and, .br_if 3]

@[expose] def wf_273_s21 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 9, .eqz .i32, .br_if 0, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4,
  .local_get 4, .local_get 2, .load .i32 .w32 false ⟨76, 2⟩, .local_tee 10, .i32_const 1#32,
  .local_get 10, .i32_const 1#32, .relop .i32 .gt_u, .select, .local_tee 11, .i32_const 5#32,
  .binop .i32 .mul, .local_tee 12, .i32_const 128#32, .local_get 12, .i32_const 128#32,
  .relop .i32 .gt_u, .select, .local_tee 12, .local_get 4, .local_get 12, .relop .i32 .lt_u,
  .select, .local_get 10, .i32_const 858993459#32, .relop .i32 .gt_u, .select, .local_set 13,
  .local_get 9, .i32_const 2#32, .binop .i32 .shl, .local_set 14, .local_get 2,
  .i32_const 248#32, .binop .i32 .add, .local_set 15, .local_get 0, .load .i32 .w8 false ⟨1, 0⟩,
  .local_set 16, .local_get 11, .extend_i32_u, .local_set 17, .local_get 0,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 18, .i32_const 0#32, .local_set 19, .i32_const 0#32,
  .local_set 12, .local_get 8, .local_set 10, .i32_const 0#32, .local_set 20, .i32_const 0#32,
  .local_set 21, .block (.empty) (wf_273_s20), .local_get 21, .i32_const 1#32, .binop .i32 .and,
  .br_if 1]

@[expose] def wf_273_s22 : List WInstr := [.block (.empty) (wf_273_s21), .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 24]

@[expose] def wf_273_s23 : List WInstr := [.block (.empty) (wf_273_s22), .local_get 6,
  .local_get 7, .store .i32 .w32 ⟨40, 2⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w8 ⟨36, 0⟩, .local_get 6, .i32_const 0#32, .store .i32 .w8 ⟨32, 0⟩, .local_get 6,
  .local_get 24, .store .i32 .w32 ⟨28, 2⟩, .local_get 6, .local_get 2, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 6, .i32_const 64#32, .binop .i32 .add, .local_get 1, .local_get 6,
  .i32_const 24#32, .binop .i32 .add, .call 272, .local_get 6, .load .i32 .w8 false ⟨64, 0⟩,
  .br_if 0, .local_get 0, .local_get 6, .load .i32 .w8 false ⟨65, 0⟩, .store .i32 .w8 ⟨1, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_273_s24 : List WInstr := [.block (.empty) (wf_273_s23), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩]

@[expose] def wf_273_s25 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 25, .local_get 25, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 25,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 96#32, .binop .i32 .sub, .local_tee 6, .local_set 25, .i32_const 1020#32,
  .local_get 25, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨296, 2⟩,
  .local_set 7, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8,
  .block (.empty) (wf_273_s24), .local_get 6, .i32_const 96#32, .binop .i32 .add, .local_set 25,
  .i32_const 1020#32, .local_get 25, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_273 : WFunc where
  name := "wasm_fn_272"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_273_s25

@[expose] def wf_274_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 3, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 4, .relop .i32 .ge_u, .br_if 2, .local_get 3,
  .i32_const 4294967295#32, .binop .i32 .xor, .local_set 5, .br 1]

@[expose] def wf_274_s1 : List WInstr := [.block (.empty) (wf_274_s0), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 5, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 4]

@[expose] def wf_274_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .local_get 5, .binop .i32 .add, .local_get 3, .local_get 3, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 3, .load .i32 .w8 false ⟨0, 0⟩, .br_table [0, 1, 2] 1]

@[expose] def wf_274_s3 : List WInstr := [.block (.empty) (wf_274_s2), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .return_]

@[expose] def wf_274_s4 : List WInstr := [.block (.empty) (wf_274_s3), .local_get 0,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 2, .call 250, .return_]

@[expose] def wf_274_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨12, 2⟩, .call 98, .eqz .i32, .br_if 0,
  .block (.empty) (wf_274_s1), .block (.empty) (wf_274_s4), .local_get 0, .local_get 1,
  .local_get 3, .local_get 2, .call 275, .return_]

@[expose] def wf_274_s6 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 3, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_274_s5), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_274 : WFunc where
  name := "wasm_fn_273"
  typeIdx := 5
  locals := [.i32, .i32, .i32]
  body := wf_274_s6

@[expose] def wf_275_s0 : List WInstr := [.local_get 2, .local_get 3, .local_get 4,
  .i32_const 452#32, .binop .i32 .add, .call 276, .br_if 0, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨32, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_275_s1 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 10,
  .local_get 9, .local_get 8, .memory_copy]

@[expose] def wf_275_s2 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 8, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .local_get 4, .local_get 8, .local_get 9, .binop .i32 .sub, .local_tee 8, .call 289,
  .local_tee 10, .store .i32 .w32 ⟨416, 2⟩, .local_get 4, .local_get 10, .local_get 8,
  .binop .i32 .add, .local_tee 11, .store .i32 .w32 ⟨424, 2⟩, .block (.empty) (wf_275_s1),
  .local_get 4, .local_get 11, .store .i32 .w32 ⟨420, 2⟩]

@[expose] def wf_275_s3 : List WInstr := [.local_get 8, .local_get 14, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_275_s4 : List WInstr := [.local_get 15, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .shr_u, .local_get 16, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_275_s5 : List WInstr := [.block (.empty) (wf_275_s3),
  .block (.empty) (wf_275_s4), .local_get 15, .i32_const 2#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_275_s6 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨444, 2⟩,
  .local_tee 8, .local_get 4, .load .i32 .w32 false ⟨448, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 8, .local_get 4, .load .i32 .w32 false ⟨440, 2⟩, .local_tee 14, .binop .i32 .sub,
  .local_tee 15, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 15,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 16, .i32_const 1#32, .binop .i32 .add,
  .local_set 17, .block (.empty) (wf_275_s5), .local_get 4, .local_get 14, .local_get 8,
  .local_get 17, .local_get 8, .local_get 17, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 17, .call 303, .local_tee 8, .store .i32 .w32 ⟨440, 2⟩,
  .local_get 4, .local_get 8, .local_get 17, .binop .i32 .add, .store .i32 .w32 ⟨448, 2⟩,
  .local_get 8, .local_get 15, .binop .i32 .add, .local_set 8]

@[expose] def wf_275_s7 : List WInstr := [.local_get 5, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 5, .br 1]

@[expose] def wf_275_s8 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 5, .br 1]

@[expose] def wf_275_s9 : List WInstr := [.block (.empty) (wf_275_s7),
  .block (.empty) (wf_275_s8), .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_set 5]

@[expose] def wf_275_s10 : List WInstr := [.local_get 5, .local_get 11, .relop .i32 .ne,
  .br_if 0, .local_get 5, .local_get 7, .binop .i32 .sub, .local_tee 8,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 15, .i32_const 1#32, .binop .i32 .add, .local_set 11,
  .block (.empty) (wf_275_s9), .local_get 7, .local_get 5, .local_get 11, .local_get 5,
  .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 5,
  .call 303, .local_tee 7, .local_get 5, .binop .i32 .add, .local_set 11, .local_get 7,
  .local_get 8, .binop .i32 .add, .local_set 5]

@[expose] def wf_275_s11 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl, .i64_const 1#64,
  .binop .i64 .or, .local_set 6, .block (.empty) (wf_275_s6), .local_get 8, .local_get 6,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .local_get 8, .i32_const 8#32, .binop .i32 .add,
  .store .i32 .w32 ⟨444, 2⟩, .block (.empty) (wf_275_s10), .local_get 5, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_set 5,
  .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_tee 9, .local_get 13, .relop .i32 .ne,
  .br_if 0, .br 2]

@[expose] def wf_275_s12 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .load .i64 .w64 false ⟨0, 2⟩, .local_set 6,
  .i32_const 0#32, .local_set 7, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨416, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨420, 2⟩, .local_get 4, .local_get 6,
  .store .i64 .w64 ⟨408, 3⟩, .block (.empty) (wf_275_s2), .local_get 4, .i32_const 1#32,
  .store .i32 .w8 ⟨432, 0⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨20, 2⟩,
  .store .i32 .w32 ⟨428, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨404, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨396, 2⟩, .local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨452, 2⟩, .local_tee 5, .store .i32 .w32 ⟨388, 2⟩, .local_get 4,
  .local_get 4, .load .i32 .w32 false ⟨456, 2⟩, .local_get 5, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨392, 2⟩, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 5, .local_get 4, .local_get 4, .load .i64 .w64 false ⟨388, 2⟩,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 4, .i32_const 176#32, .binop .i32 .add, .local_get 4,
  .i32_const 408#32, .binop .i32 .add, .local_get 5, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .call 249, .i32_const 0#32, .local_set 11, .i32_const 0#32, .local_set 5,
  .local_get 4, .load .i32 .w32 false ⟨176, 2⟩, .local_tee 12, .local_get 4,
  .load .i32 .w32 false ⟨180, 2⟩, .local_tee 13, .relop .i32 .eq, .br_if 1, .i32_const 0#32,
  .local_set 5, .local_get 12, .local_set 9]

@[expose] def wf_275_s13 : List WInstr := [.i32_const 0#32, .local_set 11, .i32_const 0#32,
  .local_set 7, .loop (.empty) (wf_275_s11)]

@[expose] def wf_275_s14 : List WInstr :=
  wf_275_s12 ++ wf_275_s13

@[expose] def wf_275_s15 : List WInstr := [.block (.empty) (wf_275_s14), .i32_const 0#32,
  .local_set 5, .local_get 4, .i32_const 0#32, .store .i32 .w8 ⟨432, 0⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w8 ⟨408, 0⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨404, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨396, 2⟩, .br 1]

@[expose] def wf_275_s16 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_275_s17 : List WInstr := [.block (.empty) (wf_275_s15), .local_get 4,
  .local_get 11, .store .i32 .w32 ⟨404, 2⟩, .local_get 4, .local_get 5,
  .store .i32 .w32 ⟨400, 2⟩, .local_get 4, .local_get 7, .store .i32 .w32 ⟨396, 2⟩,
  .block (.empty) (wf_275_s16), .local_get 4, .i32_const 408#32, .binop .i32 .add,
  .i32_const 0#32, .local_get 4, .load .i32 .w8 false ⟨432, 0⟩, .select, .local_set 5]

@[expose] def wf_275_s18 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨336, 0⟩,
  .br_if 0, .local_get 0, .local_get 4, .load .i32 .w8 false ⟨352, 0⟩, .store .i32 .w8 ⟨36, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_275_s19 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨320, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_275_s20 : List WInstr := [.block (.empty) (wf_275_s18), .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 4, .i32_const 176#32, .binop .i32 .add, .call 219,
  .drop, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨320, 2⟩, .local_tee 5,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨324, 2⟩,
  .local_get 5, .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 4, .local_get 4, .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_get 4, .i32_const 440#32,
  .binop .i32 .add, .local_get 4, .i32_const 396#32, .binop .i32 .add, .call 277, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨32, 0⟩, .local_get 0,
  .local_get 4, .load .i32 .w32 false ⟨404, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 0,
  .local_get 4, .load .i64 .w64 false ⟨396, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 0,
  .local_get 4, .load .i32 .w32 false ⟨448, 2⟩, .store .i32 .w32 ⟨16, 2⟩, .local_get 0,
  .local_get 4, .load .i64 .w64 false ⟨440, 2⟩, .store .i64 .w64 ⟨8, 2⟩, .local_get 0,
  .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨448, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨440, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨404, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨396, 2⟩,
  .local_get 4, .load .i32 .w8 false ⟨336, 0⟩, .i32_const 1#32]

@[expose] def wf_275_s21 : List WInstr := [.relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_275_s19), .local_get 4, .i32_const 176#32, .binop .i32 .add, .call 194,
  .drop]

@[expose] def wf_275_s22 : List WInstr :=
  wf_275_s20 ++ wf_275_s21

@[expose] def wf_275_s23 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨396, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_275_s24 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨416, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_275_s25 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨432, 0⟩,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .block (.empty) (wf_275_s24),
  .local_get 4, .i32_const 0#32, .store .i32 .w8 ⟨432, 0⟩]

@[expose] def wf_275_s26 : List WInstr := [.block (.empty) (wf_275_s0), .local_get 4,
  .i32_const 0#32, .i32_const 16#32, .call 303, .local_tee 5, .store .i32 .w32 ⟨440, 2⟩,
  .local_get 4, .local_get 5, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨448, 2⟩,
  .local_get 5, .local_get 3, .load .i64 .w32 false ⟨12, 2⟩, .i64_const 32#64, .binop .i64 .shl,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .store .i32 .w32 ⟨444, 2⟩, .block (.empty) (wf_275_s17), .local_get 4, .local_get 5,
  .store .i32 .w32 ⟨380, 2⟩, .local_get 4, .local_get 2, .i32_const 64#32, .binop .i32 .add,
  .store .i32 .w32 ⟨368, 2⟩, .local_get 4, .local_get 2, .load .i32 .w8 false ⟨1, 0⟩,
  .store .i32 .w8 ⟨372, 0⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨376, 2⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨28, 2⟩,
  .store .i32 .w32 ⟨384, 2⟩, .local_get 4, .i32_const 32#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 5,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .local_get 5, .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩]

@[expose] def wf_275_s27 : List WInstr := [.local_set 6, .local_get 5,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 18, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨40, 2⟩, .store .i32 .w32 ⟨72, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 4, .local_get 18, .store .i64 .w64 ⟨32, 3⟩, .local_get 4,
  .local_get 6, .store .i64 .w64 ⟨40, 3⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨44, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨48, 2⟩,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨56, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨60, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨60, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨72, 2⟩,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨80, 2⟩]

@[expose] def wf_275_s28 : List WInstr := [.store .i32 .w32 ⟨112, 2⟩, .local_get 5,
  .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨116, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨88, 2⟩,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨132, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨104, 2⟩,
  .store .i32 .w32 ⟨136, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨148, 2⟩, .local_get 5, .i32_const 0#32,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .local_get 5, .load .i32 .w32 false ⟨120, 2⟩,
  .store .i32 .w32 ⟨152, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨160, 2⟩, .local_get 5]

@[expose] def wf_275_s29 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 4, .local_get 5, .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨164, 2⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .i32_const 176#32,
  .binop .i32 .add, .local_get 1, .local_get 4, .i32_const 368#32, .binop .i32 .add,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .call 213, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .call 194, .drop, .block (.empty) (wf_275_s22),
  .block (.empty) (wf_275_s23), .block (.empty) (wf_275_s25), .local_get 4,
  .load .i32 .w32 false ⟨440, 2⟩, .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_275_s30 : List WInstr :=
  wf_275_s26 ++ wf_275_s27 ++ wf_275_s28 ++ wf_275_s29

@[expose] def wf_275_s31 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨452, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_275_s32 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 464#32, .binop .i32 .sub, .local_tee 4, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨460, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨452, 2⟩,
  .block (.empty) (wf_275_s30), .block (.empty) (wf_275_s31), .local_get 4, .i32_const 464#32,
  .binop .i32 .add, .local_set 19, .i32_const 1020#32, .local_get 19, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_275 : WFunc where
  name := "wasm_fn_274"
  typeIdx := 2
  locals := [.i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i64, .i32]
  body := wf_275_s32

@[expose] def wf_276_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_276_s1 : List WInstr := [.local_get 2, .local_get 3, .i32_const 128#32,
  .binop .i32 .add, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_276_s0), .local_get 2,
  .local_get 3, .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 3, .load .i64 .w64 false ⟨132, 2⟩, .store .i64 .w64 ⟨4, 2⟩, .br 1]

@[expose] def wf_276_s2 : List WInstr := [.block (.empty) (wf_276_s1), .local_get 3,
  .load .i32 .w32 false ⟨128, 2⟩, .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_276_s3 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_276_s4 : List WInstr := [.block (.empty) (wf_276_s3), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_276_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_276_s4), .local_get 3, .load .i32 .w32 false ⟨48, 2⟩,
  .local_set 2]

@[expose] def wf_276_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_276_s7 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨96, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_276_s5),
  .block (.empty) (wf_276_s6), .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨96, 0⟩]

@[expose] def wf_276_s8 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_276_s9 : List WInstr := [.block (.empty) (wf_276_s8), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_276_s10 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_276_s9), .local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_276_s11 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_276_s12 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 3, .local_get 0, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 3, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 0, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 3, .local_get 4, .local_get 3, .i32_const 112#32,
  .binop .i32 .add, .call 247, .local_get 3, .i32_const 48#32, .binop .i32 .add,
  .i32_const 24#32, .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 48#32,
  .binop .i32 .add, .i32_const 32#32, .binop .i32 .add, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 48#32, .binop .i32 .add, .i32_const 40#32, .binop .i32 .add, .local_get 3,
  .i32_const 40#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 3, .load .i64 .w64 false ⟨4, 2⟩, .local_set 8, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 8, .store .i64 .w64 ⟨52, 2⟩, .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨16, 3⟩]

@[expose] def wf_276_s13 : List WInstr := [.store .i64 .w64 ⟨64, 3⟩, .local_get 3,
  .i32_const 1#32, .store .i32 .w8 ⟨96, 0⟩, .local_get 3, .i32_const 128#32, .binop .i32 .add,
  .local_get 3, .i32_const 48#32, .binop .i32 .add, .call 248, .drop,
  .block (.empty) (wf_276_s7), .block (.empty) (wf_276_s10), .block (.empty) (wf_276_s11),
  .local_get 3, .i32_const 128#32, .binop .i32 .add, .local_set 0]

@[expose] def wf_276_s14 : List WInstr :=
  wf_276_s12 ++ wf_276_s13

@[expose] def wf_276_s15 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨28, 2⟩,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 0, .eqz .i32, .br_if 0, .local_get 3, .local_get 0,
  .store .i32 .w32 ⟨64, 2⟩, .br 1]

@[expose] def wf_276_s16 : List WInstr := [.block (.empty) (wf_276_s15), .i32_const 0#32,
  .local_set 2, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨64, 0⟩]

@[expose] def wf_276_s17 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_276_s18 : List WInstr := [.block (.empty) (wf_276_s17), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_276_s19 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨128, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨132, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_276_s18), .local_get 3, .load .i32 .w32 false ⟨128, 2⟩,
  .local_set 2]

@[expose] def wf_276_s20 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨176, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_276_s19), .local_get 2,
  .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_276_s21 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 192#32, .binop .i32 .sub, .local_tee 3, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 4, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .call 88, .local_get 3, .i32_const 128#32, .binop .i32 .add,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_tee 0, .call 76, .local_get 5,
  .local_get 4, .relop .i32 .lt_u, .local_set 6, .block (.empty) (wf_276_s2), .local_get 5,
  .local_get 4, .local_get 6, .select, .local_set 5, .local_get 3, .i32_const 0#32,
  .store .i32 .w8 ⟨176, 0⟩, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨128, 0⟩,
  .block (.empty) (wf_276_s14), .i32_const 1#32, .local_set 2, .local_get 3, .i32_const 1#32,
  .store .i32 .w8 ⟨60, 0⟩, .local_get 3, .local_get 5, .store .i32 .w32 ⟨56, 2⟩, .local_get 3,
  .local_get 0, .store .i32 .w32 ⟨52, 2⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨48, 2⟩, .block (.empty) (wf_276_s16),
  .local_get 3, .local_get 2, .store .i32 .w8 ⟨68, 0⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 3, .i32_const 48#32, .binop .i32 .add, .call 120,
  .local_get 3, .load .i32 .w8 false ⟨0, 0⟩, .local_set 1, .block (.empty) (wf_276_s20),
  .local_get 3, .i32_const 192#32, .binop .i32 .add, .local_set 9]

@[expose] def wf_276_s22 : List WInstr := [.i32_const 1020#32, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 1#32, .binop .i32 .and]

@[expose] def wf_276_s23 : List WInstr :=
  wf_276_s21 ++ wf_276_s22

@[expose] def wf_276 : WFunc where
  name := "wasm_fn_275"
  typeIdx := 7
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_276_s23

@[expose] def wf_277_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 3, .relop .i32 .eq, .br_if 1, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .local_get 0, .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_277_s1 : List WInstr := [.loop (.empty) (wf_277_s0)]

@[expose] def wf_277_s2 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 0, .relop .i32 .eq,
  .local_tee 7, .br_if 0, .local_get 6, .local_set 1, .block (.empty) (wf_277_s1), .local_get 1,
  .local_get 0, .relop .i32 .ne, .br_if 1]

@[expose] def wf_277_s3 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .i32_const 4#32,
  .local_set 7, .br 1]

@[expose] def wf_277_s4 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_277_s5 : List WInstr := [.block (.empty) (wf_277_s3),
  .block (.empty) (wf_277_s4), .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_277_s6 : List WInstr := [.local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 0, .local_get 6,
  .binop .i32 .sub, .local_tee 1, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0,
  .local_get 1, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 8, .i32_const 1#32,
  .binop .i32 .add, .local_set 0, .block (.empty) (wf_277_s5), .local_get 2, .local_get 6,
  .local_get 7, .local_get 0, .local_get 7, .local_get 0, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .call 303, .local_tee 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 0, .local_get 7, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .binop .i32 .add, .local_set 0]

@[expose] def wf_277_s7 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .block (.empty) (wf_277_s2), .block (.empty) (wf_277_s6), .local_get 0,
  .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 0, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_277_s8 : List WInstr := [.block (.empty) (wf_277_s7), .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .local_tee 4, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_277_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_277_s8)]

@[expose] def wf_277_s10 : List WInstr := [.local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .local_get 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .call 251, .drop, .block (.empty) (wf_277_s9)]

@[expose] def wf_277 : WFunc where
  name := "wasm_fn_276"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_277_s10

@[expose] def funcsS40 : List WFunc := [wf_272, wf_273, wf_274, wf_275, wf_276, wf_277]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS40
