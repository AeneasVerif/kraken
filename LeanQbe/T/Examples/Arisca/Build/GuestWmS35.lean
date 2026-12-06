/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S35 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS35

open LeanQbe.T.Wasm

@[expose] def wf_239_s0 : List WInstr := [.local_get 3, .i32_const 0#32, .relop .i32 .lt_s,
  .br_if 0, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 6,
  .relop .i32 .ge_u, .br_if 2, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 7, .br 1]

@[expose] def wf_239_s1 : List WInstr := [.block (.empty) (wf_239_s0), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 7, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 6]

@[expose] def wf_239_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 6, .local_get 7, .binop .i32 .add, .local_get 3, .local_get 3, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 6, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 0, .i32_const 1#32,
  .store .i32 .w16 ⟨0, 0⟩, .br 2]

@[expose] def wf_239_s3 : List WInstr := [.local_get 3, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 5, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_239_s4 : List WInstr := [.local_get 2, .local_get 3, .call 98, .eqz .i32,
  .br_if 0, .block (.empty) (wf_239_s1), .block (.empty) (wf_239_s2), .local_get 5,
  .i32_const 0#32, .store .i32 .w8 ⟨20, 0⟩, .local_get 5, .local_get 3,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 5, .local_get 2, .store .i32 .w32 ⟨12, 2⟩, .local_get 5,
  .local_get 4, .load .i32 .w8 false ⟨4, 0⟩, .local_tee 3, .store .i32 .w8 ⟨24, 0⟩,
  .block (.empty) (wf_239_s3), .local_get 5, .local_get 2, .load .i32 .w32 false ⟨296, 2⟩,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 1, .local_get 6, .i32_const 16#32,
  .binop .i32 .add, .local_get 5, .i32_const 12#32, .binop .i32 .add, .call 243, .br 1]

@[expose] def wf_239_s5 : List WInstr := [.block (.empty) (wf_239_s4), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩]

@[expose] def wf_239_s6 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 8, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 5, .local_set 8,
  .i32_const 1020#32, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨296, 2⟩, .local_tee 6, .local_get 6, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 1#32, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .i32_const 144#32,
  .binop .i32 .add, .local_get 3, .call 241, .block (.empty) (wf_239_s5), .local_get 5,
  .i32_const 32#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_239 : WFunc where
  name := "wasm_fn_238"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_239_s6

@[expose] def wf_240_s0 : List WInstr := [.local_get 20, .i32_const 1#32, .binop .i32 .and,
  .local_tee 21, .eqz .i32, .br_if 0, .local_get 12, .i32_const 24#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 18, .i32_const 1#32, .binop .i32 .and, .br_if 6, .br 5]

@[expose] def wf_240_s1 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 8, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0,
  .local_get 4, .local_get 8, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_240_s2 : List WInstr := [.local_get 8, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .le_u, .br_if 0, .i32_const 1#32, .local_set 4,
  .br 1]

@[expose] def wf_240_s3 : List WInstr := [.block (.empty) (wf_240_s2), .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_u,
  .br_if 1, .i32_const 2#32, .local_set 4]

@[expose] def wf_240_s4 : List WInstr := [.block (.empty) (wf_240_s3), .local_get 0,
  .local_get 4, .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .br 7]

@[expose] def wf_240_s5 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨56, 0⟩, .br_if 0,
  .local_get 6, .load .i32 .w8 false ⟨60, 0⟩, .local_tee 8, .i32_const 3#32, .relop .i32 .gt_u,
  .br_if 1, .local_get 8, .i32_const 1#32, .relop .i32 .eq, .br_if 1, .local_get 0,
  .local_get 8, .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .br 12]

@[expose] def wf_240_s6 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 8, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u, .br_if 0,
  .local_get 4, .local_get 8, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_240_s7 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨28, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 9, .local_get 5,
  .local_get 6, .i32_const 24#32, .binop .i32 .add, .call 245, .br 3]

@[expose] def wf_240_s8 : List WInstr := [.local_get 8, .extend_i32_u, .i64_const 1000#64,
  .binop .i64 .mul, .local_get 2, .load .i64 .w32 false ⟨292, 2⟩, .i64_const 1000#64,
  .binop .i64 .add, .local_get 16, .binop .i64 .mul, .relop .i64 .ge_u, .br_if 0,
  .block (.empty) (wf_240_s7), .local_get 6, .i32_const 1#32, .store .i32 .w8 ⟨16, 0⟩,
  .local_get 6, .local_get 13, .store .i32 .w32 ⟨12, 2⟩, .local_get 6, .i32_const 22#32,
  .binop .i32 .add, .local_get 1, .local_get 2, .local_get 9, .local_get 6, .i32_const 12#32,
  .binop .i32 .add, .local_set 25, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 24,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 24, .local_get 25, .store .i32 .w32 ⟨0, 2⟩, .call 239,
  .i32_const 1020#32, .local_get 24, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .load .i32 .w8 false ⟨22, 0⟩, .br_if 2, .local_get 6,
  .load .i32 .w8 false ⟨23, 0⟩, .local_set 15, .i32_const 1#32, .local_set 21, .i32_const 0#32,
  .local_set 17, .br 3]

@[expose] def wf_240_s9 : List WInstr := [.local_get 21, .eqz .i32, .br_if 0, .local_get 8,
  .local_get 22, .i32_const 8#32, .binop .i32 .shl, .local_get 19, .i32_const 255#32,
  .binop .i32 .and, .binop .i32 .or, .relop .i32 .lt_u, .br_if 0, .i32_const 0#32,
  .local_set 21, .i32_const 1#32, .local_set 20, .br 3]

@[expose] def wf_240_s10 : List WInstr := [.block (.empty) (wf_240_s5),
  .block (.empty) (wf_240_s6), .block (.empty) (wf_240_s8), .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 9,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 9, .local_get 9,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 20, .local_get 20, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967295#32, .local_get 20,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .select, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_240_s9), .local_get 8, .i32_const 8#32, .binop .i32 .shr_u, .local_set 22,
  .i32_const 0#32, .local_set 21, .i32_const 1#32, .local_set 20, .br 3]

@[expose] def wf_240_s11 : List WInstr := [.block (.empty) (wf_240_s10), .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 9,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 9, .local_get 9,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967295#32, .local_get 9,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .select, .store .i32 .w32 ⟨0, 2⟩, .br 3]

@[expose] def wf_240_s12 : List WInstr := [.block (.empty) (wf_240_s11), .i32_const 1#32,
  .local_set 18, .i32_const 2#32, .local_set 21]

@[expose] def wf_240_s13 : List WInstr := [.block (.empty) (wf_240_s12), .local_get 23,
  .local_set 9, .local_get 19, .local_set 8]

@[expose] def wf_240_s14 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 23, .eqz .i32, .br_if 0, .local_get 23, .call 292]

@[expose] def wf_240_s15 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 23, .eqz .i32, .br_if 0, .local_get 23, .call 292]

@[expose] def wf_240_s16 : List WInstr := [.block (.empty) (wf_240_s13),
  .block (.empty) (wf_240_s14), .block (.empty) (wf_240_s15), .local_get 21, .br_if 2,
  .local_get 9, .local_set 23, .local_get 8, .local_set 19]

@[expose] def wf_240_s17 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .block (.empty) (wf_240_s0), .block (.empty) (wf_240_s1),
  .block (.empty) (wf_240_s4), .local_get 6, .i32_const 24#32, .binop .i32 .add, .local_get 1,
  .local_get 2, .local_get 9, .local_get 13, .local_get 11, .local_get 5, .local_set 27,
  .local_set 26, .local_set 25, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 24,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 24, .local_get 25, .store .i32 .w32 ⟨0, 2⟩, .local_get 24,
  .local_get 26, .store .i32 .w32 ⟨8, 2⟩, .local_get 24, .local_get 27,
  .store .i32 .w32 ⟨16, 2⟩, .call 244, .i32_const 1020#32, .local_get 24, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_240_s16), .local_get 12,
  .i32_const 1#32, .binop .i32 .add, .local_set 12, .local_get 10, .i32_const 4#32,
  .binop .i32 .add, .local_set 10, .local_get 14, .i32_const 4294967292#32, .binop .i32 .add,
  .local_tee 14, .br_if 0]

@[expose] def wf_240_s18 : List WInstr := [.loop (.empty) (wf_240_s17), .local_get 18,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 1, .br 4]

@[expose] def wf_240_s19 : List WInstr := [.local_get 21, .i32_const 2#32, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_get 17, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 15,
  .store .i32 .w8 ⟨1, 0⟩, .br 5]

@[expose] def wf_240_s20 : List WInstr := [.block (.empty) (wf_240_s18),
  .block (.empty) (wf_240_s19), .local_get 9, .local_set 23, .local_get 18, .i32_const 1#32,
  .binop .i32 .and, .br_if 3]

@[expose] def wf_240_s21 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 8, .eqz .i32, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨296, 2⟩, .local_tee 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .local_get 9, .local_get 2,
  .load .i32 .w32 false ⟨76, 2⟩, .local_tee 10, .i32_const 1#32, .local_get 10, .i32_const 1#32,
  .relop .i32 .gt_u, .select, .local_tee 11, .i32_const 5#32, .binop .i32 .mul, .local_tee 12,
  .i32_const 128#32, .local_get 12, .i32_const 128#32, .relop .i32 .gt_u, .select,
  .local_tee 12, .local_get 9, .local_get 12, .relop .i32 .lt_u, .select, .local_get 10,
  .i32_const 858993459#32, .relop .i32 .gt_u, .select, .local_set 13, .local_get 8,
  .i32_const 2#32, .binop .i32 .shl, .local_set 14, .local_get 0, .load .i32 .w8 false ⟨1, 0⟩,
  .local_set 15, .local_get 11, .extend_i32_u, .local_set 16, .local_get 0,
  .load .i32 .w8 false ⟨0, 0⟩, .local_set 17, .i32_const 0#32, .local_set 18, .i32_const 0#32,
  .local_set 12, .local_get 7, .local_set 10, .i32_const 0#32, .local_set 19, .i32_const 0#32,
  .local_set 20, .block (.empty) (wf_240_s20), .local_get 20, .i32_const 1#32, .binop .i32 .and,
  .br_if 1]

@[expose] def wf_240_s22 : List WInstr := [.block (.empty) (wf_240_s21), .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 23]

@[expose] def wf_240_s23 : List WInstr := [.block (.empty) (wf_240_s22), .local_get 6,
  .i32_const 0#32, .store .i32 .w8 ⟨8, 0⟩, .local_get 6, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 6, .i32_const 24#32, .binop .i32 .add, .local_get 1,
  .local_get 2, .local_get 23, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 25,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 24, .store .i32 .w32 ⟨0, 2⟩, .local_get 24, .local_get 25,
  .store .i32 .w32 ⟨0, 2⟩, .call 239, .i32_const 1020#32, .local_get 24, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .load .i32 .w8 false ⟨24, 0⟩,
  .br_if 0, .local_get 0, .local_get 6, .load .i32 .w8 false ⟨25, 0⟩, .store .i32 .w8 ⟨1, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_240_s24 : List WInstr := [.block (.empty) (wf_240_s23), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩]

@[expose] def wf_240_s25 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 24, .local_get 24, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 24,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 6, .local_set 24, .i32_const 1020#32,
  .local_get 24, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7, .block (.empty) (wf_240_s24), .local_get 6, .i32_const 64#32, .binop .i32 .add,
  .local_set 24, .i32_const 1020#32, .local_get 24, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_240 : WFunc where
  name := "wasm_fn_239"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_240_s25

@[expose] def wf_241_s0 : List WInstr := [.local_get 4, .i32_const 1#32, .relop .i32 .eq,
  .br_if 0, .local_get 5, .local_get 2, .i32_const 4294967292#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_241_s1 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_241_s0), .local_get 0,
  .local_get 2, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 2,
  .store .i32 .w32 ⟨76, 2⟩, .br 2]

@[expose] def wf_241_s2 : List WInstr := [.block (.empty) (wf_241_s1), .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_set 5, .local_get 4, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 4, .br_if 0]

@[expose] def wf_241_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨72, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 3, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 4, .local_get 3, .local_set 5, .loop (.empty) (wf_241_s2)]

@[expose] def wf_241_s4 : List WInstr := [.local_get 1, .i32_const 0#32, .relop .i32 .lt_s,
  .br_if 0, .local_get 1, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4,
  .relop .i32 .ge_u, .br_if 5, .local_get 1, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 6, .br 1]

@[expose] def wf_241_s5 : List WInstr := [.block (.empty) (wf_241_s4), .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 1, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 6, .relop .i32 .le_u, .br_if 4, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 4]

@[expose] def wf_241_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 5, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_241_s5), .local_get 5, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_get 1, .local_get 1, .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .br 2]

@[expose] def wf_241_s7 : List WInstr := [.local_get 7, .local_get 4, .local_get 5,
  .binop .i32 .sub, .i32_const 1#32, .binop .i32 .shr_u, .local_get 5, .binop .i32 .add,
  .local_tee 6, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .local_get 1, .relop .i32 .ge_s, .br_if 0,
  .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_241_s8 : List WInstr := [.block (.empty) (wf_241_s7), .local_get 6,
  .local_set 4, .local_get 1, .local_get 8, .relop .i32 .ge_s, .br_if 3]

@[expose] def wf_241_s9 : List WInstr := [.block (.empty) (wf_241_s8), .local_get 5,
  .local_get 4, .relop .i32 .lt_u, .br_if 0, .br 3]

@[expose] def wf_241_s10 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_241_s3),
  .block (.empty) (wf_241_s6), .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5,
  .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 7, .relop .i32 .eq, .br_if 2,
  .local_get 5, .local_get 7, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 4, .i32_const 0#32, .local_set 5, .loop (.empty) (wf_241_s9)]

@[expose] def wf_241_s11 : List WInstr := [.block (.empty) (wf_241_s10), .local_get 0,
  .load .i32 .w32 false ⟨84, 2⟩, .local_get 0, .load .i32 .w32 false ⟨88, 2⟩, .local_tee 5,
  .relop .i32 .eq, .br_if 2, .local_get 0, .local_get 5, .i32_const 4294967292#32,
  .binop .i32 .add, .store .i32 .w32 ⟨88, 2⟩, .br 1]

@[expose] def wf_241_s12 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_241_s13 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_get 9, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_241_s14 : List WInstr := [.block (.empty) (wf_241_s12),
  .block (.empty) (wf_241_s13), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_241_s15 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨80, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 3,
  .binop .i32 .sub, .local_tee 6, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0,
  .local_get 6, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 9, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_241_s14), .local_get 0, .local_get 3,
  .local_get 2, .local_get 8, .local_get 2, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .call 303, .local_tee 3,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 3, .local_get 2, .binop .i32 .add,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 3, .local_get 6, .binop .i32 .add, .local_set 2,
  .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_set 8]

@[expose] def wf_241_s16 : List WInstr := [.local_get 4, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 6, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 4, .block (.empty) (wf_241_s15), .local_get 2, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .local_tee 2, .store .i32 .w32 ⟨76, 2⟩]

@[expose] def wf_241_s17 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨60, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_get 5, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .local_tee 6,
  .binop .i32 .add, .local_tee 4, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_241_s16), .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_set 5,
  .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_tee 1, .local_get 8, .local_get 7,
  .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_241_s18 : List WInstr := [.block (.empty) (wf_241_s11), .local_get 6,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 8, .local_get 6, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 7, .binop .i32 .add, .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ge_u, .br_if 0, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .local_set 5, .loop (.empty) (wf_241_s17)]

@[expose] def wf_241_s19 : List WInstr := [.block (.empty) (wf_241_s18), .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_241_s20 : List WInstr := [.block (.empty) (wf_241_s19)]

@[expose] def wf_241 : WFunc where
  name := "wasm_fn_240"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_241_s20

@[expose] def wf_242_s0 : List WInstr := [.local_get 5, .local_get 0, .local_get 4,
  .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .local_set 9, .local_get 8, .local_get 5, .relop .i32 .ge_u, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 7, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_s,
  .binop .i32 .and, .i32_const 1#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_242_s1 : List WInstr := [.block (.empty) (wf_242_s0), .local_get 4,
  .local_set 9]

@[expose] def wf_242_s2 : List WInstr := [.local_get 0, .local_get 9, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .local_get 0, .local_get 4, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .lt_u, .br_if 0, .local_get 8,
  .local_get 3, .relop .i32 .ge_u, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .lt_s, .binop .i32 .and, .i32_const 1#32,
  .relop .i32 .ne, .br_if 1]

@[expose] def wf_242_s3 : List WInstr := [.local_get 3, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_242_s2),
  .local_get 4, .local_set 9]

@[expose] def wf_242_s4 : List WInstr := [.local_get 0, .local_get 1, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 6, .block (.empty) (wf_242_s1),
  .block (.empty) (wf_242_s3), .local_get 9, .local_get 1, .relop .i32 .eq, .br_if 1,
  .local_get 6, .load .i64 .w64 false ⟨0, 2⟩, .local_set 10, .local_get 6, .local_get 0,
  .local_get 9, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .local_get 10,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 10, .wrap_i64, .local_set 5, .local_get 9, .local_set 1,
  .local_get 9, .i32_const 1#32, .binop .i32 .shl, .local_tee 3, .i32_const 1#32,
  .binop .i32 .or, .local_tee 4, .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_242_s5 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 3, .i32_const 1#32, .binop .i32 .or, .local_tee 4, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 0, .local_get 1, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .loop (.empty) (wf_242_s4)]

@[expose] def wf_242_s6 : List WInstr := [.block (.empty) (wf_242_s5)]

@[expose] def wf_242 : WFunc where
  name := "wasm_fn_241"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_242_s6

@[expose] def wf_243_s0 : List WInstr := [.local_get 5, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_243_s1 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 7, .br_if 0, .local_get 5,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 8, .relop .i32 .ge_u, .br_if 2,
  .local_get 5, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 9, .br 1]

@[expose] def wf_243_s2 : List WInstr := [.block (.empty) (wf_243_s1), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 5, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 9, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 8]

@[expose] def wf_243_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .local_get 9, .binop .i32 .add, .local_get 5, .local_get 7, .select,
  .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 7,
  .load .i32 .w8 false ⟨0, 0⟩, .br_table [1, 0, 1] 0]

@[expose] def wf_243_s4 : List WInstr := [.local_get 8, .local_get 14, .relop .i32 .ge_u,
  .br_if 0, .local_get 13, .local_get 8, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 3]

@[expose] def wf_243_s5 : List WInstr := [.i32_const 0#32, .local_set 9, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .i32_const 1#32, .relop .i32 .lt_s, .br_if 2,
  .block (.empty) (wf_243_s4), .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_tee 7,
  .local_get 12, .relop .i32 .ne, .br_if 0]

@[expose] def wf_243_s6 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 11, .local_get 4, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 12, .relop .i32 .eq,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 13, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 14, .local_get 11, .local_set 7,
  .loop (.empty) (wf_243_s5)]

@[expose] def wf_243_s7 : List WInstr := [.block (.empty) (wf_243_s6), .i32_const 1#32,
  .local_set 9]

@[expose] def wf_243_s8 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .call 292]

@[expose] def wf_243_s9 : List WInstr := [.local_get 5, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_243_s10 : List WInstr := [.block (.empty) (wf_243_s2),
  .block (.empty) (wf_243_s3), .local_get 7, .load .i32 .w32 false ⟨20, 2⟩, .local_get 7,
  .load .i32 .w32 false ⟨16, 2⟩, .binop .i32 .sub, .i32_const 256#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .call 98, .eqz .i32,
  .br_if 0, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .local_tee 10, .call 76, .block (.empty) (wf_243_s7),
  .block (.empty) (wf_243_s8), .local_get 9, .eqz .i32, .br_if 0, .local_get 4, .i32_const 0#32,
  .store .i32 .w8 ⟨16, 0⟩, .local_get 4, .local_get 10, .store .i32 .w32 ⟨12, 2⟩, .local_get 4,
  .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .local_get 3,
  .load .i32 .w8 false ⟨12, 0⟩, .local_tee 5, .store .i32 .w8 ⟨20, 0⟩,
  .block (.empty) (wf_243_s9), .local_get 4, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .call 246, .local_get 0, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .relop .i32 .ne,
  .br_if 4]

@[expose] def wf_243_s11 : List WInstr := [.block (.empty) (wf_243_s10), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_tee 2, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_243_s12 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 2, .local_get 4, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_243_s11), .local_get 4, .load .i32 .w32 false ⟨28, 2⟩,
  .local_set 2]

@[expose] def wf_243_s13 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .load .i32 .w8 false ⟨272, 0⟩, .br_if 0, .local_get 4, .i32_const 28#32, .binop .i32 .add,
  .local_get 2, .call 76, .block (.empty) (wf_243_s12), .local_get 2, .eqz .i32, .br_if 0,
  .local_get 2, .call 292]

@[expose] def wf_243_s14 : List WInstr := [.block (.empty) (wf_243_s13), .local_get 0,
  .i32_const 1#32, .store .i32 .w16 ⟨0, 0⟩, .br 1]

@[expose] def wf_243_s15 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_243_s14), .local_get 4,
  .load .i32 .w32 false ⟨28, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_243_s16 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 4, .local_set 15, .i32_const 1020#32,
  .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w8 ⟨52, 0⟩, .local_get 4, .local_get 2, .store .i32 .w32 ⟨48, 2⟩, .local_get 4,
  .local_get 3, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨40, 2⟩, .local_get 4,
  .local_get 3, .load .i32 .w8 false ⟨12, 0⟩, .local_tee 5, .store .i32 .w8 ⟨56, 0⟩,
  .block (.empty) (wf_243_s0), .local_get 4, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 4, .i32_const 40#32, .binop .i32 .add,
  .call 246, .block (.empty) (wf_243_s15), .local_get 4, .i32_const 64#32, .binop .i32 .add,
  .local_set 15, .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_243 : WFunc where
  name := "wasm_fn_242"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_243_s16

@[expose] def wf_244_s0 : List WInstr := [.local_get 3, .i32_const 0#32, .relop .i32 .lt_s,
  .br_if 0, .local_get 3, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 8,
  .relop .i32 .ge_u, .br_if 2, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 9, .br 1]

@[expose] def wf_244_s1 : List WInstr := [.block (.empty) (wf_244_s0), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 9, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 8]

@[expose] def wf_244_s2 : List WInstr := [.local_get 2, .local_get 3, .call 98, .eqz .i32,
  .br_if 0, .block (.empty) (wf_244_s1), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .local_get 9, .binop .i32 .add, .local_get 3, .local_get 3, .i32_const 0#32,
  .relop .i32 .lt_s, .select, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 8, .load .i32 .w8 false ⟨0, 0⟩, .br_if 1]

@[expose] def wf_244_s3 : List WInstr := [.block (.empty) (wf_244_s2), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨32, 0⟩, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_244_s4 : List WInstr := [.block (.empty) (wf_244_s3), .local_get 7,
  .local_get 6, .store .i32 .w32 ⟨4, 2⟩, .local_get 7, .local_get 5, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 7, .local_get 4, .store .i32 .w32 ⟨16, 2⟩, .local_get 7, .local_get 3,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 7, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .local_get 2, .load .i64 .w64 false ⟨292, 2⟩, .store .i64 .w64 ⟨24, 2⟩, .local_get 7,
  .local_get 2, .i32_const 248#32, .binop .i32 .add, .i32_const 0#32, .local_get 2,
  .load .i32 .w8 false ⟨272, 0⟩, .select, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 8,
  .i32_const 16#32, .binop .i32 .add, .local_get 7, .call 250]

@[expose] def wf_244_s5 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 10,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 10, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32,
  .binop .i32 .sub, .local_tee 7, .local_set 10, .i32_const 1020#32, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨296, 2⟩, .local_tee 8,
  .local_get 8, .load .i32 .w32 false ⟨8, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_244_s4), .local_get 7, .i32_const 32#32,
  .binop .i32 .add, .local_set 10, .i32_const 1020#32, .local_get 10, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_244 : WFunc where
  name := "wasm_fn_243"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_244_s5

@[expose] def wf_245_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 1, .br_if 0, .local_get 3,
  .local_get 0, .load .i32 .w32 false ⟨248, 2⟩, .local_tee 6, .relop .i32 .ge_u, .br_if 2,
  .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 8, .br 1]

@[expose] def wf_245_s1 : List WInstr := [.block (.empty) (wf_245_s0), .local_get 0,
  .load .i32 .w32 false ⟨252, 2⟩, .local_get 3, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 8, .relop .i32 .le_u, .br_if 1, .local_get 0, .load .i32 .w32 false ⟨248, 2⟩,
  .local_set 6]

@[expose] def wf_245_s2 : List WInstr := [.block (.empty) (wf_245_s1), .local_get 0,
  .load .i32 .w32 false ⟨256, 2⟩, .local_get 6, .local_get 8, .binop .i32 .add, .local_get 3,
  .local_get 1, .select, .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_245_s3 : List WInstr := [.block (.empty) (wf_245_s2), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_tee 2, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_245_s4 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨272, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_245_s3)]

@[expose] def wf_245_s5 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 144#32, .binop .i32 .sub, .local_tee 4, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 144#32, .binop .i32 .add,
  .local_get 1, .call 241, .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_get 0,
  .i32_const 32#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 24#32, .binop .i32 .add, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .load .i64 .w64 false ⟨44, 2⟩, .local_set 5,
  .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 6, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 0, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 0,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 4, .local_get 5, .store .i64 .w64 ⟨44, 2⟩, .local_get 4,
  .local_get 6, .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_set 1, .local_get 0, .load .i32 .w32 false ⟨60, 2⟩]

@[expose] def wf_245_s6 : List WInstr := [.local_set 6, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 3⟩, .local_get 0, .load .i64 .w64 false ⟨64, 3⟩, .local_set 5,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩, .local_get 0,
  .load .i64 .w64 false ⟨72, 3⟩, .local_set 7, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨68, 2⟩, .local_get 0, .load .i32 .w32 false ⟨88, 2⟩, .local_set 8,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩, .local_get 0,
  .load .i64 .w64 false ⟨80, 3⟩, .local_set 9, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨80, 3⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨56, 2⟩, .local_get 4,
  .local_get 6, .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .local_get 5, .store .i64 .w64 ⟨64, 3⟩,
  .local_get 4, .local_get 7, .store .i64 .w64 ⟨72, 3⟩, .local_get 4, .local_get 9,
  .store .i64 .w64 ⟨80, 3⟩, .local_get 4, .local_get 8, .store .i32 .w32 ⟨88, 2⟩, .local_get 4,
  .local_get 0, .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨92, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨96, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨96, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨100, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨104, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨104, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨108, 2⟩]

@[expose] def wf_245_s7 : List WInstr := [.store .i32 .w32 ⟨108, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨120, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨124, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨124, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨128, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨132, 2⟩, .local_set 1, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 0, .local_get 2, .call 219, .drop, .local_get 2, .local_get 4, .call 219, .drop,
  .local_get 4, .call 194, .drop, .local_get 0, .i32_const 276#32, .binop .i32 .add,
  .local_get 0, .load .i32 .w32 false ⟨280, 2⟩, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .call 251, .drop, .block (.empty) (wf_245_s4),
  .local_get 4, .i32_const 144#32]

@[expose] def wf_245_s8 : List WInstr := [.binop .i32 .add, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_245_s9 : List WInstr :=
  wf_245_s5 ++ wf_245_s6 ++ wf_245_s7 ++ wf_245_s8

@[expose] def wf_245 : WFunc where
  name := "wasm_fn_244"
  typeIdx := 2
  locals := [.i32, .i64, .i32, .i64, .i32, .i64, .i32, .i32]
  body := wf_245_s9

@[expose] def wf_246_s0 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_246_s1 : List WInstr := [.block (.empty) (wf_246_s0), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_246_s2 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 3, .local_get 2, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_246_s1), .local_get 2, .load .i32 .w32 false ⟨64, 2⟩,
  .local_set 3]

@[expose] def wf_246_s3 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_246_s4 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨112, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_246_s2),
  .block (.empty) (wf_246_s3), .local_get 2, .i32_const 0#32, .store .i32 .w8 ⟨112, 0⟩]

@[expose] def wf_246_s5 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_246_s6 : List WInstr := [.block (.empty) (wf_246_s5), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_246_s7 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 2, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_246_s6), .local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 3]

@[expose] def wf_246_s8 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_246_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .load .i32 .w8 false ⟨272, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨212, 2⟩, .local_tee 5,
  .store .i32 .w32 ⟨132, 2⟩, .local_get 2, .local_get 3, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 2, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨128, 2⟩,
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨216, 2⟩, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨136, 2⟩, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_get 4, .i32_const 248#32, .binop .i32 .add,
  .local_get 2, .i32_const 128#32, .binop .i32 .add, .call 247, .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 64#32, .binop .i32 .add, .i32_const 32#32,
  .binop .i32 .add, .local_get 2, .i32_const 16#32, .binop .i32 .add, .i32_const 32#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .i32_const 40#32, .binop .i32 .add, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .i32_const 40#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨16, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 2,
  .load .i64 .w64 false ⟨20, 2⟩, .local_set 6]

@[expose] def wf_246_s10 : List WInstr := [.local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 2, .local_get 6, .store .i64 .w64 ⟨68, 2⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨80, 3⟩, .local_get 2, .i32_const 1#32,
  .store .i32 .w8 ⟨112, 0⟩, .local_get 2, .i32_const 144#32, .binop .i32 .add, .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .call 248, .drop, .block (.empty) (wf_246_s4),
  .block (.empty) (wf_246_s7), .block (.empty) (wf_246_s8), .local_get 2, .i32_const 144#32,
  .binop .i32 .add, .local_set 3]

@[expose] def wf_246_s11 : List WInstr :=
  wf_246_s9 ++ wf_246_s10

@[expose] def wf_246_s12 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨16, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 7, .local_get 4, .local_get 7, .relop .i32 .lt_u,
  .select, .local_set 7, .br 1]

@[expose] def wf_246_s13 : List WInstr := [.block (.empty) (wf_246_s12), .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7]

@[expose] def wf_246_s14 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 2, .local_get 3, .store .i32 .w32 ⟨80, 2⟩,
  .br 1]

@[expose] def wf_246_s15 : List WInstr := [.block (.empty) (wf_246_s14), .i32_const 0#32,
  .local_set 4, .local_get 2, .i32_const 0#32, .store .i32 .w8 ⟨80, 0⟩]

@[expose] def wf_246_s16 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨76, 2⟩, .local_tee 4, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 5, .load .i32 .w32 false ⟨12, 2⟩, .relop .i32 .le_u,
  .br_if 0, .local_get 5, .local_get 4, .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_246_s17 : List WInstr := [.local_get 4, .local_get 7, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_246_s18 : List WInstr := [.local_get 5, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_246_s19 : List WInstr := [.block (.empty) (wf_246_s17),
  .block (.empty) (wf_246_s18), .local_get 5, .i32_const 2#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_246_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨280, 2⟩,
  .local_tee 4, .local_get 3, .load .i32 .w32 false ⟨284, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 3, .load .i32 .w32 false ⟨276, 2⟩, .local_tee 7, .binop .i32 .sub,
  .local_tee 5, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 5,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_246_s19), .local_get 3, .local_get 7, .local_get 4,
  .local_get 11, .local_get 4, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 4, .store .i32 .w32 ⟨276, 2⟩,
  .local_get 3, .local_get 4, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨284, 2⟩,
  .local_get 3, .local_get 4, .local_get 5, .binop .i32 .add, .local_tee 4,
  .store .i32 .w32 ⟨280, 2⟩]

@[expose] def wf_246_s21 : List WInstr := [.local_get 5, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 5, .br 1]

@[expose] def wf_246_s22 : List WInstr := [.local_get 11, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 13, .binop .i32 .add, .local_set 5, .br 1]

@[expose] def wf_246_s23 : List WInstr := [.block (.empty) (wf_246_s21),
  .block (.empty) (wf_246_s22), .local_get 11, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 5]

@[expose] def wf_246_s24 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨280, 2⟩, .local_tee 5, .local_get 3,
  .load .i32 .w32 false ⟨284, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 5, .local_get 3,
  .load .i32 .w32 false ⟨276, 2⟩, .local_tee 10, .binop .i32 .sub, .local_tee 11,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 13, .i32_const 1#32, .binop .i32 .add, .local_set 14,
  .block (.empty) (wf_246_s23), .local_get 3, .local_get 10, .local_get 5, .local_get 14,
  .local_get 5, .local_get 14, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 14, .call 303, .local_tee 5, .store .i32 .w32 ⟨276, 2⟩, .local_get 3, .local_get 5,
  .local_get 14, .binop .i32 .add, .store .i32 .w32 ⟨284, 2⟩, .local_get 3, .local_get 5,
  .local_get 11, .binop .i32 .add, .local_tee 5, .store .i32 .w32 ⟨280, 2⟩]

@[expose] def wf_246_s25 : List WInstr := [.local_get 4, .load .i64 .w32 false ⟨0, 2⟩,
  .i64_const 32#64, .binop .i64 .shl, .i64_const 1#64, .binop .i64 .or, .local_set 6,
  .block (.empty) (wf_246_s24), .local_get 5, .local_get 6, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨280, 2⟩, .i32_const 8#32, .binop .i32 .add,
  .store .i32 .w32 ⟨280, 2⟩, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_tee 4,
  .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_246_s26 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 12, .local_get 2, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .local_get 12, .local_set 4, .loop (.empty) (wf_246_s25)]

@[expose] def wf_246_s27 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨16, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_246_s16), .local_get 1,
  .load .i64 .w32 false ⟨4, 2⟩, .i64_const 32#64, .binop .i64 .shl, .local_set 6,
  .block (.empty) (wf_246_s20), .local_get 4, .local_get 6, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨280, 2⟩, .i32_const 8#32, .binop .i32 .add,
  .store .i32 .w32 ⟨280, 2⟩, .i32_const 1#32, .local_set 8, .i32_const 0#32, .local_set 9,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .load .i32 .w8 false ⟨272, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨212, 2⟩, .local_tee 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨216, 2⟩, .local_get 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨12, 2⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_get 3, .i32_const 248#32, .binop .i32 .add, .local_get 3,
  .local_get 2, .call 249, .block (.empty) (wf_246_s26), .local_get 12, .eqz .i32, .br_if 0,
  .local_get 12, .call 292]

@[expose] def wf_246_s28 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_246_s29 : List WInstr := [.block (.empty) (wf_246_s28), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_246_s30 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨144, 2⟩,
  .local_tee 3, .local_get 2, .load .i32 .w32 false ⟨148, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_246_s29), .local_get 2, .load .i32 .w32 false ⟨144, 2⟩,
  .local_set 3]

@[expose] def wf_246_s31 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨192, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_246_s30), .local_get 3,
  .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_246_s32 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨212, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_246_s33 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 224#32, .binop .i32 .sub, .local_tee 2, .local_set 15, .i32_const 1020#32,
  .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 212#32, .binop .i32 .add,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .call 76, .local_get 2, .i32_const 0#32,
  .store .i32 .w8 ⟨192, 0⟩, .local_get 2, .i32_const 0#32, .store .i32 .w8 ⟨144, 0⟩,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 3, .block (.empty) (wf_246_s11),
  .block (.empty) (wf_246_s13), .i32_const 1#32, .local_set 4, .local_get 2, .i32_const 1#32,
  .store .i32 .w8 ⟨76, 0⟩, .local_get 2, .local_get 7, .store .i32 .w32 ⟨72, 2⟩, .local_get 2,
  .local_get 3, .store .i32 .w32 ⟨68, 2⟩, .local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .block (.empty) (wf_246_s15),
  .local_get 2, .local_get 4, .store .i32 .w8 ⟨84, 0⟩, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .call 120, .i32_const 0#32, .local_set 8, .i32_const 1#32, .local_set 9,
  .block (.empty) (wf_246_s27), .local_get 0, .local_get 9, .store .i32 .w8 ⟨1, 0⟩,
  .local_get 0, .local_get 8, .store .i32 .w8 ⟨0, 0⟩, .block (.empty) (wf_246_s31),
  .block (.empty) (wf_246_s32), .local_get 2, .i32_const 224#32, .binop .i32 .add,
  .local_set 15, .i32_const 1020#32, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_246 : WFunc where
  name := "wasm_fn_245"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_246_s33

@[expose] def funcsS35 : List WFunc := [wf_239, wf_240, wf_241, wf_242, wf_243, wf_244, wf_245,
  wf_246]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS35
