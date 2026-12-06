/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S16 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS16

open LeanQbe.T.Wasm

@[expose] def wf_115_s0 : List WInstr := [.local_get 1, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_115_s1 : List WInstr := [.block (.empty) (wf_115_s0), .local_get 1,
  .i32_const 40#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_115_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_115_s1), .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 1]

@[expose] def wf_115_s3 : List WInstr := [.local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 1, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_115_s4 : List WInstr := [.block (.empty) (wf_115_s3), .local_get 1,
  .i32_const 28#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_115_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_115_s4), .local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_set 1]

@[expose] def wf_115_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 1, .br_if 0, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .store .i32 .w32 ⟨44, 2⟩, .block (.empty) (wf_115_s2), .local_get 0, .local_get 1,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨84, 2⟩,
  .block (.empty) (wf_115_s5), .local_get 0, .local_get 1, .store .i32 .w32 ⟨116, 2⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨108, 2⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .return_]

@[expose] def wf_115_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨84, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨80, 2⟩, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 2, .i32_const 1025#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 1, .i32_const 3#32, .binop .i32 .shl, .local_get 2, .relop .i32 .ge_u, .br_if 0,
  .local_get 0, .local_get 1, .i32_const 1#32, .binop .i32 .shl, .local_tee 1,
  .i32_const 256#32, .local_get 1, .i32_const 256#32, .relop .i32 .gt_u, .select, .call 100]

@[expose] def wf_115_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 1, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 1, .i32_const 1025#32, .relop .i32 .lt_u, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨116, 2⟩, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_tee 2, .i32_const 3#32,
  .binop .i32 .shl, .local_get 1, .relop .i32 .ge_u, .br_if 0, .local_get 0, .local_get 2,
  .i32_const 1#32, .binop .i32 .shl, .local_tee 1, .i32_const 64#32, .local_get 1,
  .i32_const 64#32, .relop .i32 .gt_u, .select, .call 91]

@[expose] def wf_115_s9 : List WInstr := [.block (.empty) (wf_115_s6),
  .block (.empty) (wf_115_s7), .block (.empty) (wf_115_s8)]

@[expose] def wf_115 : WFunc where
  name := "wasm_fn_114"
  typeIdx := 8
  locals := [.i32, .i32, .i32]
  body := wf_115_s9

@[expose] def wf_116_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 7, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .mul, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .binop .i64 .and, .local_set 16, .i64_const 0#64,
  .local_set 17, .br 1]

@[expose] def wf_116_s1 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 16, .i64_const 1#64, .binop .i64 .xor, .local_get 3, .load .i64 .w64 false ⟨8, 3⟩,
  .local_tee 17, .binop .i64 .or, .i64_const 0#64, .relop .i64 .ne, .br_if 0, .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 7, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and,
  .local_set 17, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .local_get 7,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .and, .local_set 16, .br 1]

@[expose] def wf_116_s2 : List WInstr := [.local_get 16, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 20, .binop .i64 .xor, .local_get 17, .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .local_tee 21, .binop .i64 .xor, .binop .i64 .or,
  .i64_const 0#64, .relop .i64 .ne, .br_if 0, .local_get 16, .i64_const 0#64, .local_get 19,
  .binop .i64 .sub, .binop .i64 .and, .local_set 16, .local_get 17, .i64_const 0#64,
  .local_get 18, .local_get 19, .i64_const 0#64, .relop .i64 .ne, .extend_i32_u,
  .binop .i64 .add, .binop .i64 .sub, .binop .i64 .and, .local_set 17, .br 1]

@[expose] def wf_116_s3 : List WInstr := [.block (.empty) (wf_116_s0),
  .block (.empty) (wf_116_s1), .local_get 7, .load .i64 .w64 false ⟨8, 3⟩, .local_set 18,
  .local_get 7, .load .i64 .w64 false ⟨0, 3⟩, .local_set 19, .block (.empty) (wf_116_s2),
  .local_get 18, .local_get 16, .binop .i64 .mul, .local_get 19, .local_get 17,
  .binop .i64 .mul, .binop .i64 .add, .local_get 19, .i64_const 32#64, .binop .i64 .shr_u,
  .local_tee 17, .local_get 16, .i64_const 32#64, .binop .i64 .shr_u, .local_tee 18,
  .binop .i64 .mul, .binop .i64 .add, .local_get 19, .i64_const 4294967295#64, .binop .i64 .and,
  .local_tee 19, .local_get 18, .binop .i64 .mul, .local_tee 18, .i64_const 32#64,
  .binop .i64 .shr_u, .binop .i64 .add, .local_get 17, .local_get 16, .i64_const 4294967295#64,
  .binop .i64 .and, .local_tee 16, .binop .i64 .mul, .local_tee 17, .i64_const 32#64,
  .binop .i64 .shr_u, .binop .i64 .add, .local_get 19, .local_get 16, .binop .i64 .mul,
  .local_tee 16, .i64_const 32#64, .binop .i64 .shr_u, .local_get 18, .i64_const 4294967295#64,
  .binop .i64 .and, .binop .i64 .add, .local_get 17, .i64_const 4294967295#64, .binop .i64 .and,
  .binop .i64 .add, .local_tee 19, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add,
  .local_get 21, .binop .i64 .and, .local_set 17, .local_get 19, .i64_const 32#64,
  .binop .i64 .shl, .local_get 16, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or,
  .local_get 20, .binop .i64 .and, .local_set 16]

@[expose] def wf_116_s4 : List WInstr := [.local_get 22, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 12, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 12, .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 12,
  .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_116_s5 : List WInstr := [.block (.empty) (wf_116_s4), .local_get 5,
  .local_get 5, .load .i32 .w32 false ⟨36, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 5,
  .local_get 5, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨12, 2⟩]

@[expose] def wf_116_s6 : List WInstr := [.local_get 16, .local_get 17, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_get 6,
  .local_get 2, .local_get 3, .i32_const 16#32, .binop .i32 .add, .call 71, .local_get 5,
  .load .i32 .w8 false ⟨72, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 14,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 15, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 22, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_116_s5), .local_get 0,
  .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_get 16, .local_get 5,
  .i32_const 80#32, .binop .i32 .add, .call 84, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 22, .eqz .i32, .br_if 0, .local_get 22, .call 292]

@[expose] def wf_116_s7 : List WInstr := [.block (.empty) (wf_116_s3), .local_get 5,
  .local_get 16, .store .i64 .w64 ⟨80, 3⟩, .local_get 5, .local_get 17,
  .store .i64 .w64 ⟨88, 3⟩, .block (.empty) (wf_116_s6), .local_get 3, .i32_const 64#32,
  .binop .i32 .add, .local_set 3, .local_get 4, .i32_const 4294967232#32, .binop .i32 .add,
  .local_tee 4, .br_if 0]

@[expose] def wf_116_s8 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .local_set 6, .local_get 10, .local_set 4, .local_get 13,
  .local_set 3, .loop (.empty) (wf_116_s7)]

@[expose] def wf_116_s9 : List WInstr := [.block (.empty) (wf_116_s8), .local_get 7,
  .i32_const 48#32, .binop .i32 .add, .local_tee 7, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_116_s10 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7,
  .local_get 6, .i32_const 48#32, .binop .i32 .mul, .binop .i32 .add, .local_set 8,
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .i32_const 6#32, .binop .i32 .shl,
  .local_set 10, .local_get 5, .i32_const 32#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .or, .local_set 11, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .i32_const 4#32, .binop .i32 .add, .local_set 12, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 13, .local_get 5, .i32_const 4#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_tee 14, .i32_const 8#32, .binop .i32 .add, .local_set 15,
  .loop (.empty) (wf_116_s9)]

@[expose] def wf_116_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 23, .local_get 23, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 96#32, .binop .i32 .sub, .local_tee 5, .local_set 23,
  .i32_const 1020#32, .local_get 23, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_116_s10),
  .local_get 5, .i32_const 96#32, .binop .i32 .add, .local_set 23, .i32_const 1020#32,
  .local_get 23, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_116 : WFunc where
  name := "wasm_fn_115"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64,
    .i64, .i64, .i64, .i64, .i32, .i32]
  body := wf_116_s11

@[expose] def wf_117_s0 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 0, .local_get 5, .call 118]

@[expose] def wf_117_s1 : List WInstr := [.local_get 14, .i32_const 6#32, .relop .i32 .gt_u,
  .local_tee 15, .br_if 0, .local_get 11, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .local_tee 6, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 11,
  .i32_const 16#32, .binop .i32 .add, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .i32_const 8#32,
  .binop .i32 .add, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_117_s2 : List WInstr := [.block (.empty) (wf_117_s1), .local_get 3,
  .load .i64 .w64 false ⟨20, 2⟩, .local_set 16, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 5, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .local_get 6, .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .local_get 16, .store .i64 .w64 ⟨60, 2⟩]

@[expose] def wf_117_s3 : List WInstr := [.local_get 3, .local_get 18, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_117_s4 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 19, .i32_const 1#32, .binop .i32 .shr_u, .local_get 19, .binop .i32 .add,
  .local_set 3, .br 1]

@[expose] def wf_117_s5 : List WInstr := [.block (.empty) (wf_117_s3),
  .block (.empty) (wf_117_s4), .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 3]

@[expose] def wf_117_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 3, .local_get 1, .load .i32 .w32 false ⟨64, 2⟩, .local_tee 18, .binop .i32 .sub,
  .local_tee 6, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 19, .i32_const 1#32, .binop .i32 .add,
  .local_set 20, .block (.empty) (wf_117_s5), .local_get 1, .local_get 18, .local_get 3,
  .local_get 20, .local_get 3, .local_get 20, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 20, .call 303, .local_tee 3, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 1, .local_get 3, .local_get 20, .binop .i32 .add, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 3, .local_get 6, .binop .i32 .add, .local_set 3]

@[expose] def wf_117_s7 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 2, .relop .i32 .eq, .br_if 0, .local_get 1, .local_get 6, .call 102]

@[expose] def wf_117_s8 : List WInstr := [.block (.empty) (wf_117_s7), .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 5, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_117_s9 : List WInstr := [.local_get 14, .i32_const 2#32, .binop .i32 .shl,
  .local_get 4, .load .i32 .w32 false ⟨60, 2⟩, .local_tee 20, .local_get 4,
  .load .i32 .w32 false ⟨56, 2⟩, .local_tee 18, .binop .i32 .sub, .local_get 14,
  .i32_const 7#32, .relop .i32 .lt_u, .local_tee 3, .select, .local_tee 5, .eqz .i32, .br_if 0,
  .local_get 11, .local_get 18, .local_get 3, .select, .local_set 3, .loop (.empty) (wf_117_s8)]

@[expose] def wf_117_s10 : List WInstr := [.local_get 15, .br_if 0, .local_get 10,
  .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10, .i32_const 8#32,
  .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_117_s11 : List WInstr := [.block (.empty) (wf_117_s10), .local_get 4,
  .local_get 20, .store .i32 .w32 ⟨24, 2⟩, .local_get 4, .local_get 18,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨64, 2⟩,
  .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_117_s12 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 5,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 5, .i32_const 2147483647#32,
  .binop .i32 .and, .local_get 8, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 3, .i32_const 12#32, .binop .i32 .add, .local_tee 5, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .call 101, .local_get 12, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 13, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 14,
  .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_117_s2), .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨8, 3⟩, .local_set 16,
  .local_get 6, .load .i64 .w64 false ⟨0, 3⟩, .local_set 17, .local_get 5, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 1#32, .binop .i32 .add, .i32_const 2147483647#32, .binop .i32 .and,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 3]

@[expose] def wf_117_s13 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 1, .load .i32 .w32 false ⟨40, 2⟩, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 3, .i64_const 0#64,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .block (.empty) (wf_117_s6), .local_get 3,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨76, 2⟩, .i32_const 4294967295#32, .binop .i32 .add,
  .store .i32 .w32 ⟨76, 2⟩, .block (.empty) (wf_117_s9), .local_get 9, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 9, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 17, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .local_get 16, .store .i64 .w64 ⟨8, 3⟩, .local_get 4, .local_get 14, .store .i32 .w32 ⟨16, 2⟩,
  .block (.empty) (wf_117_s11), .local_get 0, .local_get 4, .call 119, .local_get 4,
  .load .i32 .w32 false ⟨16, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 4,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_117_s14 : List WInstr :=
  wf_117_s12 ++ wf_117_s13

@[expose] def wf_117_s15 : List WInstr := [.block (.empty) (wf_117_s14), .local_get 8,
  .i32_const 8#32, .binop .i32 .add, .local_tee 8, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_117_s16 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 5, .i32_const 3#32, .binop .i32 .shl, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 6, .binop .i32 .sub, .local_get 5,
  .i32_const 3#32, .relop .i32 .lt_u, .local_tee 5, .select, .local_tee 7, .eqz .i32, .br_if 0,
  .local_get 3, .i32_const 12#32, .binop .i32 .add, .local_get 6, .local_get 5, .select,
  .local_tee 8, .local_get 7, .binop .i32 .add, .local_set 7, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .local_set 9, .local_get 4, .i32_const 20#32, .binop .i32 .add,
  .local_set 10, .local_get 4, .i32_const 52#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .add, .local_set 11, .local_get 4, .i32_const 52#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .local_tee 12, .i32_const 8#32, .binop .i32 .add,
  .local_set 13, .loop (.empty) (wf_117_s15)]

@[expose] def wf_117_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 4, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .block (.empty) (wf_117_s0), .block (.empty) (wf_117_s16), .local_get 4, .i32_const 80#32,
  .binop .i32 .add, .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_117 : WFunc where
  name := "wasm_fn_116"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64,
    .i32, .i32, .i32, .i32]
  body := wf_117_s17

@[expose] def wf_118_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 6,
  .br 1]

@[expose] def wf_118_s1 : List WInstr := [.block (.empty) (wf_118_s0), .local_get 1,
  .i32_const 48#32, .binop .i32 .mul, .call 289, .local_set 6]

@[expose] def wf_118_s2 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 10, .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_118_s3 : List WInstr := [.block (.empty) (wf_118_s2), .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_118_s4 : List WInstr := [.local_get 6, .local_get 7, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add,
  .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9,
  .local_get 2, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_set 10, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_set 11, .block (.empty) (wf_118_s3), .local_get 7,
  .i32_const 48#32, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_118_s5 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 7, .loop (.empty) (wf_118_s4)]

@[expose] def wf_118_s6 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_118_s7 : List WInstr := [.block (.empty) (wf_118_s6), .local_get 2,
  .i32_const 48#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_118_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_118_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2]

@[expose] def wf_118_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_118_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_tee 4, .i32_const 48#32, .binop .i32 .div_s, .local_set 5, .block (.empty) (wf_118_s1),
  .block (.empty) (wf_118_s5), .block (.empty) (wf_118_s8), .block (.empty) (wf_118_s9),
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .local_get 4,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .i32_const 48#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_118 : WFunc where
  name := "wasm_fn_117"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_118_s10

@[expose] def wf_119_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 7, .i32_const 6#32, .relop .i32 .gt_u, .br_if 0, .local_get 2, .local_get 1,
  .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 1,
  .i32_const 40#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 3, .local_set 8, .br 1]

@[expose] def wf_119_s1 : List WInstr := [.block (.empty) (wf_119_s0), .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_tee 3, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_set 3, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 8]

@[expose] def wf_119_s2 : List WInstr := [.local_get 3, .local_get 1, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_119_s3 : List WInstr := [.local_get 12, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_119_s4 : List WInstr := [.block (.empty) (wf_119_s2),
  .block (.empty) (wf_119_s3), .local_get 13, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_119_s5 : List WInstr := [.local_get 8, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .binop .i32 .sub, .i32_const 48#32,
  .binop .i32 .div_s, .i32_const 1#32, .binop .i32 .add, .local_tee 11, .local_get 3,
  .local_get 1, .binop .i32 .sub, .local_tee 12, .i32_const 48#32, .binop .i32 .div_s,
  .local_tee 13, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_119_s4), .local_get 0,
  .local_get 1, .local_get 11, .local_get 1, .local_get 11, .relop .i32 .gt_u, .select,
  .call 118, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 8]

@[expose] def wf_119_s6 : List WInstr := [.local_get 7, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨32, 2⟩,
  .local_get 1, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_119_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_set 4,
  .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_set 5, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 6, .block (.empty) (wf_119_s1), .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 9, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 10, .block (.empty) (wf_119_s5), .local_get 8, .local_get 10,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨32, 2⟩,
  .local_get 8, .local_get 7, .store .i32 .w32 ⟨16, 2⟩, .local_get 8, .local_get 9,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 8, .i32_const 40#32, .binop .i32 .add, .local_tee 1,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_119_s6), .local_get 8,
  .local_get 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 8, .local_get 5, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 8, .local_get 6, .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 48#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩,
  .br 1]

@[expose] def wf_119_s8 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 20#32, .binop .i32 .add, .local_tee 3, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 1, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_119_s9 : List WInstr := [.block (.empty) (wf_119_s8), .local_get 3,
  .local_get 1, .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 3,
  .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_tee 1, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_119_s10 : List WInstr := [.block (.empty) (wf_119_s7), .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 8, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩,
  .local_set 9, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .local_set 10, .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .i32_const 36#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .local_get 10, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 9, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 3, .local_get 8, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .block (.empty) (wf_119_s9), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 48#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_119_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_119_s10), .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 14, .i32_const 1020#32, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_119 : WFunc where
  name := "wasm_fn_118"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i32, .i32]
  body := wf_119_s11

@[expose] def wf_120_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨156, 0⟩,
  .local_tee 8, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨132, 2⟩, .local_tee 9, .br_if 1]

@[expose] def wf_120_s1 : List WInstr := [.block (.empty) (wf_120_s0), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_120_s2 : List WInstr := [.local_get 11, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 12, .local_get 3, .i32_const 128#32, .binop .i32 .add, .i32_const 12#32,
  .binop .i32 .add, .local_tee 13, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 12, .i32_const 8#32, .binop .i32 .add, .local_get 13, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_120_s3 : List WInstr := [.block (.empty) (wf_120_s2), .local_get 3,
  .load .i32 .w32 false ⟨140, 2⟩, .local_set 14, .local_get 3, .i32_const 128#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .local_tee 13, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .load .i64 .w64 false ⟨144, 2⟩, .local_set 15,
  .local_get 13, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 13, .i32_const 16#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 14, .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .local_get 15,
  .store .i64 .w64 ⟨116, 2⟩]

@[expose] def wf_120_s4 : List WInstr := [.local_get 11, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 84#32, .binop .i32 .add, .local_tee 6, .local_get 12,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 8#32,
  .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_120_s5 : List WInstr := [.block (.empty) (wf_120_s4), .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨84, 2⟩, .local_get 3,
  .local_get 3, .load .i64 .w64 false ⟨116, 2⟩, .store .i64 .w64 ⟨88, 2⟩]

@[expose] def wf_120_s6 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨80, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨84, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_120_s7 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨20, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 13, .local_get 2,
  .load .i32 .w32 false ⟨16, 2⟩, .relop .i32 .le_u, .br_if 0, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .local_get 9, .store .i32 .w32 ⟨76, 2⟩, .local_get 3,
  .local_get 10, .store .i32 .w32 ⟨72, 2⟩, .local_get 3, .local_get 11,
  .store .i32 .w32 ⟨80, 2⟩, .block (.empty) (wf_120_s5), .local_get 1, .local_get 3,
  .i32_const 72#32, .binop .i32 .add, .call 96, .block (.empty) (wf_120_s6), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 2,
  .load .i64 .w32 false ⟨16, 2⟩, .i64_const 32#64, .binop .i64 .shl, .local_get 13,
  .extend_i32_u, .binop .i64 .or, .store .i64 .w64 ⟨4, 2⟩, .br 1]

@[expose] def wf_120_s8 : List WInstr := [.local_get 11, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 56#32, .binop .i32 .add, .local_tee 2, .local_get 12,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_120_s9 : List WInstr := [.block (.empty) (wf_120_s8), .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨56, 2⟩, .local_get 3,
  .local_get 3, .load .i64 .w64 false ⟨116, 2⟩, .store .i64 .w64 ⟨60, 2⟩]

@[expose] def wf_120_s10 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨52, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨56, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_120_s11 : List WInstr := [.local_get 5, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 4, .i32_const 536870911#32, .relop .i32 .gt_u, .br_if 0,
  .local_get 4, .i32_const 3#32, .binop .i32 .shl, .local_tee 2, .i32_const 65536#32,
  .local_get 2, .i32_const 65536#32, .relop .i32 .gt_u, .select, .local_get 13,
  .relop .i32 .ge_u, .br_if 0, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩,
  .local_get 3, .local_get 9, .store .i32 .w32 ⟨48, 2⟩, .local_get 3, .local_get 10,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 3, .local_get 11, .store .i32 .w32 ⟨52, 2⟩,
  .block (.empty) (wf_120_s9), .local_get 1, .local_get 3, .i32_const 44#32, .binop .i32 .add,
  .call 96, .block (.empty) (wf_120_s10), .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .local_get 4, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl, .local_get 13,
  .extend_i32_u, .binop .i64 .or, .store .i64 .w64 ⟨4, 2⟩, .br 1]

@[expose] def wf_120_s12 : List WInstr := [.local_get 5, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩, .local_tee 2, .local_get 4,
  .relop .i32 .le_u, .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .local_get 4, .extend_i32_u, .i64_const 32#64, .binop .i64 .shl, .local_get 2,
  .extend_i32_u, .binop .i64 .or, .store .i64 .w64 ⟨4, 2⟩, .br 1]

@[expose] def wf_120_s13 : List WInstr := [.block (.empty) (wf_120_s12), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_120_s14 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32,
  .br_if 0, .local_get 1, .call 292]

@[expose] def wf_120_s15 : List WInstr := [.block (.empty) (wf_120_s14), .local_get 2,
  .i32_const 48#32, .binop .i32 .add, .local_tee 2, .local_get 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_120_s16 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 2, .local_get 3, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_120_s15), .local_get 3, .load .i32 .w32 false ⟨32, 2⟩,
  .local_set 2]

@[expose] def wf_120_s17 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_120_s18 : List WInstr := [.block (.empty) (wf_120_s1), .local_get 3,
  .local_get 9, .store .i32 .w32 ⟨104, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨128, 2⟩, .local_tee 10, .store .i32 .w32 ⟨100, 2⟩, .local_get 3,
  .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨136, 2⟩, .local_tee 11, .store .i32 .w32 ⟨108, 2⟩, .local_get 3,
  .i32_const 100#32, .binop .i32 .add, .i32_const 12#32, .binop .i32 .add, .local_set 12,
  .block (.empty) (wf_120_s3), .i32_const 0#32, .i32_const 4294967295#32, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 13, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 14, .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s, .local_tee 16,
  .local_get 9, .binop .i32 .mul, .local_get 16, .extend_i32_u, .local_get 9, .extend_i32_u,
  .binop .i64 .mul, .i64_const 32#64, .binop .i64 .shr_u, .wrap_i64, .select, .local_get 13,
  .local_get 14, .relop .i32 .eq, .select, .local_set 13, .block (.empty) (wf_120_s7),
  .block (.empty) (wf_120_s11), .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_get 1,
  .local_get 7, .local_get 3, .i32_const 100#32, .binop .i32 .add, .call 117, .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨32, 2⟩, .local_tee 2, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨36, 2⟩, .local_get 2, .binop .i32 .sub,
  .i32_const 48#32, .binop .i32 .div_s, .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2]

@[expose] def wf_120_s19 : List WInstr := [.store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 2, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨20, 2⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .local_get 1,
  .local_get 7, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 3, .local_set 18,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 17, .local_get 18,
  .store .i32 .w32 ⟨0, 2⟩, .call 116, .i32_const 1020#32, .local_get 17, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .call 115,
  .block (.empty) (wf_120_s13), .block (.empty) (wf_120_s16), .block (.empty) (wf_120_s17),
  .local_get 11, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_120_s20 : List WInstr :=
  wf_120_s18 ++ wf_120_s19

@[expose] def wf_120_s21 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨136, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 3, .load .i32 .w32 false ⟨140, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_120_s22 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 160#32, .binop .i32 .sub, .local_tee 3, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 4, .local_get 2, .load .i32 .w8 false ⟨12, 0⟩, .local_set 5, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 6, .local_get 3, .i32_const 128#32, .binop .i32 .add,
  .local_get 1, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .call 95,
  .block (.empty) (wf_120_s20), .block (.empty) (wf_120_s21), .local_get 3, .i32_const 160#32,
  .binop .i32 .add, .local_set 17, .i32_const 1020#32, .local_get 17, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_120 : WFunc where
  name := "wasm_fn_119"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32,
    .i32, .i32]
  body := wf_120_s22

@[expose] def wf_121_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 2, .i32_const 68#32, .binop .i32 .add,
  .local_get 3, .call 79]

@[expose] def wf_121_s1 : List WInstr := [.local_get 5, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 7, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 11, .local_get 4, .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_121_s2 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 11,
  .local_get 12, .local_get 5, .memory_copy]

@[expose] def wf_121_s3 : List WInstr := [.block (.empty) (wf_121_s1), .local_get 3,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 5, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 12, .relop .i32 .eq, .br_if 0, .local_get 2, .local_get 5, .local_get 12,
  .binop .i32 .sub, .local_tee 5, .call 289, .local_tee 11, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 2, .local_get 11, .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .local_get 11,
  .local_get 5, .binop .i32 .add, .local_tee 13, .store .i32 .w32 ⟨28, 2⟩,
  .block (.empty) (wf_121_s2), .local_get 2, .local_get 13, .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_121_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .i32_const 2#32, .binop .i32 .shl, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 3, .binop .i32 .sub, .local_get 5,
  .i32_const 7#32, .relop .i32 .lt_u, .local_tee 11, .select, .local_tee 5, .br_if 0,
  .i64_const 0#64, .local_set 9, .br 1]

@[expose] def wf_121_s5 : List WInstr := [.i64_const 1#64, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32,
  .binop .i32 .shr_u, .extend_i32_u, .binop .i64 .shl, .local_get 9, .binop .i64 .or,
  .local_set 9, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 5,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_121_s6 : List WInstr := [.block (.empty) (wf_121_s4), .local_get 4,
  .local_get 3, .local_get 11, .select, .local_set 3, .i64_const 0#64, .local_set 9,
  .loop (.empty) (wf_121_s5)]

@[expose] def wf_121_s7 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_121_s8 : List WInstr := [.local_get 5, .local_get 6, .i32_const 40#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .gt_s, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .local_get 6, .i32_const 4#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 5, .load .i64 .w64 false ⟨8, 3⟩, .local_set 9, .local_get 5,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 10, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 5, .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .local_tee 11, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .local_get 5,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 2, .local_get 10, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .local_get 9, .store .i64 .w64 ⟨8, 3⟩, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .local_set 4, .block (.empty) (wf_121_s3), .block (.empty) (wf_121_s6), .local_get 2,
  .local_get 9, .store .i64 .w64 ⟨48, 3⟩, .local_get 2, .i32_const 68#32, .binop .i32 .add,
  .local_get 2, .call 78, .block (.empty) (wf_121_s7), .local_get 1,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 5, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩,
  .local_set 4]

@[expose] def wf_121_s9 : List WInstr := [.block (.empty) (wf_121_s8), .local_get 6,
  .i32_const 1#32, .binop .i32 .add, .local_tee 6, .local_get 4, .local_get 5, .binop .i32 .sub,
  .i32_const 40#32, .binop .i32 .div_s, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_121_s10 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 6, .local_get 2, .i32_const 20#32, .binop .i32 .add,
  .local_tee 7, .i32_const 8#32, .binop .i32 .add, .local_set 8, .loop (.empty) (wf_121_s9)]

@[expose] def wf_121_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 2, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨68, 2⟩,
  .block (.empty) (wf_121_s0), .block (.empty) (wf_121_s10), .local_get 2, .i32_const 68#32,
  .binop .i32 .add, .local_get 1, .call 74, .local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨68, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨72, 2⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 32#32,
  .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 40#32,
  .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .i32_const 80#32,
  .binop .i32 .add, .local_set 14, .i32_const 1020#32, .local_get 14, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_121 : WFunc where
  name := "wasm_fn_120"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i32, .i32]
  body := wf_121_s11

@[expose] def funcsS16 : List WFunc := [wf_115, wf_116, wf_117, wf_118, wf_119, wf_120, wf_121]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS16
