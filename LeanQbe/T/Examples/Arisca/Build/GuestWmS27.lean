/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S27 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS27

open LeanQbe.T.Wasm

@[expose] def wf_183_s0 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 9, .br_if 0, .local_get 6, .i32_const 0#32, .store .i32 .w32 ⟨12, 2⟩, .br 1]

@[expose] def wf_183_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 15, .relop .i32 .eq, .br_if 2, .local_get 0, .i32_const 4#32, .binop .i32 .add,
  .local_set 0, .local_get 16, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 16,
  .br_if 0]

@[expose] def wf_183_s2 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0,
  .loop (.empty) (wf_183_s1)]

@[expose] def wf_183_s3 : List WInstr := [.local_get 0, .local_tee 14,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 11, .local_get 0, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 15, .local_get 6,
  .local_set 0, .local_get 12, .local_set 16, .block (.empty) (wf_183_s2), .local_get 6,
  .local_get 12, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .i32_const 1#32, .binop .i32 .add, .local_set 12]

@[expose] def wf_183_s4 : List WInstr := [.block (.empty) (wf_183_s3), .local_get 14,
  .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 14, .local_get 10,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_183_s5 : List WInstr := [.local_get 6, .local_get 0, .local_get 12,
  .local_get 8, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 0,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 0, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_183_s6 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 16, .local_get 6, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i32_const 0#32, .local_get 12, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 12,
  .local_get 8, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 0,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 0, .local_get 12, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_183_s7 : List WInstr := [.local_get 12, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 0, .loop (.empty) (wf_183_s5), .local_get 6, .local_get 12,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .i32_const 4294967292#32,
  .binop .i32 .add, .local_set 0, .loop (.empty) (wf_183_s6)]

@[expose] def wf_183_s8 : List WInstr := [.local_get 13, .local_get 14, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0, .local_get 10, .eqz .i32, .br_if 1,
  .local_get 7, .local_get 14, .i32_const 7#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 0, .local_get 3, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 2,
  .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_183_s9 : List WInstr := [.local_get 16, .i32_const 1#32, .binop .i32 .add,
  .local_set 16, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 15, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 15, .local_get 12,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_183_s10 : List WInstr := [.local_get 10, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .local_get 2, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .local_get 3, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 16, .i32_const 4#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 0, .local_get 5, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 0, .local_get 4, .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_183_s11 : List WInstr := [.block (.empty) (wf_183_s8), .local_get 11,
  .local_get 10, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 12, .i32_const 4294967295#32,
  .local_set 16, .local_get 6, .local_set 0, .loop (.empty) (wf_183_s9), .i32_const 1#32,
  .local_get 16, .binop .i32 .shl, .local_set 16, .local_get 7, .local_get 14, .i32_const 7#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 0, .block (.empty) (wf_183_s10), .local_get 0,
  .local_get 16, .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 0,
  .local_get 3, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 2, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_183_s12 : List WInstr := [.block (.empty) (wf_183_s11), .local_get 14,
  .i32_const 1#32, .binop .i32 .add, .local_tee 14, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_183_s13 : List WInstr := [.block (.empty) (wf_183_s0), .local_get 0,
  .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 10,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11, .i32_const 0#32, .local_set 12,
  .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 13, .local_set 0,
  .loop (.empty) (wf_183_s4), .local_get 6, .local_get 12, .store .i32 .w32 ⟨12, 2⟩,
  .block (.empty) (wf_183_s7), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11,
  .i32_const 0#32, .local_set 14, .loop (.empty) (wf_183_s12)]

@[expose] def wf_183_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 17, .local_get 17, .load .i64 .w64 false ⟨0, 3⟩, .local_set 4, .local_get 17,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 5, .local_get 17, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 17, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 8, .local_set 17,
  .i32_const 1020#32, .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_183_s13),
  .local_get 8, .i32_const 16#32, .binop .i32 .add, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_183 : WFunc where
  name := "wasm_fn_182"
  typeIdx := 12
  locals := [.i64, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_183_s14

@[expose] def wf_184_s0 : List WInstr := [.i32_const 128#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 0#32, .i32_const 128#32, .memory_fill]

@[expose] def wf_184_s1 : List WInstr := [.local_get 17, .i64_const 1#64, .binop .i64 .xor,
  .local_get 18, .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 12, .local_set 20,
  .local_get 15, .local_set 21, .local_get 17, .local_get 6, .binop .i64 .xor, .local_get 18,
  .local_get 5, .binop .i64 .xor, .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 18,
  .local_get 10, .binop .i64 .mul, .local_get 17, .local_get 11, .binop .i64 .mul,
  .binop .i64 .add, .local_get 17, .i64_const 32#64, .binop .i64 .shr_u, .local_tee 18,
  .local_get 13, .binop .i64 .mul, .binop .i64 .add, .local_get 18, .local_get 14,
  .binop .i64 .mul, .local_tee 18, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add,
  .local_get 17, .i64_const 4294967295#64, .binop .i64 .and, .local_tee 17, .local_get 13,
  .binop .i64 .mul, .local_tee 20, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add,
  .local_get 17, .local_get 14, .binop .i64 .mul, .local_tee 17, .i64_const 32#64,
  .binop .i64 .shr_u, .local_get 18, .i64_const 4294967295#64, .binop .i64 .and,
  .binop .i64 .add, .local_get 20, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .add,
  .local_tee 18, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add, .local_set 21,
  .local_get 18, .i64_const 32#64, .binop .i64 .shl, .local_get 17, .i64_const 4294967295#64,
  .binop .i64 .and, .binop .i64 .or, .local_set 20]

@[expose] def wf_184_s2 : List WInstr := [.local_get 9, .br_if 0, .local_get 10, .local_set 20,
  .local_get 11, .local_set 21, .block (.empty) (wf_184_s1), .local_get 19,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 5, .local_get 21, .binop .i64 .and, .binop .i64 .add,
  .local_get 19, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 17, .local_get 6, .local_get 20,
  .binop .i64 .and, .binop .i64 .add, .local_tee 18, .local_get 17, .relop .i64 .lt_u,
  .extend_i32_u, .binop .i64 .add, .local_get 5, .binop .i64 .and, .local_set 17, .local_get 18,
  .local_get 6, .binop .i64 .and, .local_set 18, .br 1]

@[expose] def wf_184_s3 : List WInstr := [.block (.empty) (wf_184_s2), .local_get 7,
  .local_get 17, .local_get 10, .binop .i64 .mul, .binop .i64 .and, .local_get 19,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add, .local_get 7, .binop .i64 .and, .local_set 18,
  .i64_const 0#64, .local_set 17]

@[expose] def wf_184_s4 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 17, .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 18, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 0, .local_get 16, .local_get 8, .binop .i32 .or,
  .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .local_set 19,
  .block (.empty) (wf_184_s3), .local_get 19, .local_get 18, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 19, .local_get 17, .store .i64 .w64 ⟨8, 3⟩]

@[expose] def wf_184_s5 : List WInstr := [.block (.empty) (wf_184_s4), .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_set 3, .local_get 4, .local_get 16,
  .i32_const 1#32, .binop .i32 .add, .local_tee 16, .relop .i32 .ne, .br_if 0]

@[expose] def wf_184_s6 : List WInstr := [.local_get 1, .local_get 8, .i32_const 4#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 10,
  .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 11, .binop .i64 .or, .eqz .i64,
  .br_if 0, .i64_const 0#64, .local_get 10, .binop .i64 .sub, .local_set 12, .local_get 10,
  .i64_const 32#64, .binop .i64 .shr_u, .local_set 13, .local_get 10, .i64_const 4294967295#64,
  .binop .i64 .and, .local_set 14, .i64_const 0#64, .local_get 11, .local_get 10,
  .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub,
  .local_set 15, .i32_const 0#32, .local_set 16, .local_get 2, .local_set 3,
  .loop (.empty) (wf_184_s5)]

@[expose] def wf_184_s7 : List WInstr := [.block (.empty) (wf_184_s6), .local_get 8,
  .i32_const 1#32, .binop .i32 .add, .local_tee 8, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_184_s8 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 5, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 6, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩, .local_set 7, .i32_const 0#32,
  .local_set 8, .local_get 3, .load .i32 .w8 false ⟨24, 0⟩, .i32_const 1#32, .binop .i32 .and,
  .local_set 9, .loop (.empty) (wf_184_s7)]

@[expose] def wf_184_s9 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 22, .local_get 22, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4,
  .block (.empty) (wf_184_s0), .block (.empty) (wf_184_s8)]

@[expose] def wf_184 : WFunc where
  name := "wasm_fn_183"
  typeIdx := 2
  locals := [.i32, .i64, .i64, .i64, .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i64,
    .i64, .i32, .i64, .i64, .i32]
  body := wf_184_s9

@[expose] def wf_185_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 8, .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i64 .w64 false ⟨16, 3⟩, .local_tee 9, .i64_const 4#64, .binop .i64 .and, .local_set 10,
  .local_get 9, .i64_const 2#64, .binop .i64 .and, .local_set 11, .br 1]

@[expose] def wf_185_s1 : List WInstr := [.block (.empty) (wf_185_s0), .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 9, .i64_const 4#64, .binop .i64 .and, .local_set 10,
  .local_get 9, .i64_const 2#64, .binop .i64 .and, .local_set 11]

@[expose] def wf_185_s2 : List WInstr := [.local_get 16, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 24, .i64_const 1#64, .binop .i64 .xor, .local_get 16, .load .i64 .w64 false ⟨8, 3⟩,
  .local_tee 25, .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 13, .local_set 21,
  .local_get 14, .local_set 23, .local_get 24, .local_get 20, .binop .i64 .xor, .local_get 25,
  .local_get 9, .binop .i64 .xor, .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 25,
  .local_get 11, .binop .i64 .mul, .local_get 24, .i64_const 32#64, .binop .i64 .shr_u,
  .local_get 11, .binop .i64 .mul, .local_tee 21, .i64_const 32#64, .binop .i64 .shr_u,
  .binop .i64 .add, .local_get 24, .i64_const 4294967295#64, .binop .i64 .and, .local_get 11,
  .binop .i64 .mul, .local_tee 24, .i64_const 32#64, .binop .i64 .shr_u, .local_get 21,
  .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .add, .local_tee 21, .i64_const 32#64,
  .binop .i64 .shr_u, .binop .i64 .add, .local_set 23, .local_get 21, .i64_const 32#64,
  .binop .i64 .shl, .local_get 24, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or,
  .local_set 21]

@[expose] def wf_185_s3 : List WInstr := [.local_get 8, .br_if 0, .local_get 17,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 18, .load .i64 .w64 false ⟨8, 3⟩, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 18, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 20, .local_get 9, .binop .i64 .add, .local_tee 10, .local_get 20,
  .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .local_tee 9, .binop .i64 .and, .binop .i64 .add, .local_get 17,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 21, .local_get 10, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 20, .binop .i64 .and, .binop .i64 .add,
  .local_tee 10, .local_get 21, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add,
  .local_get 9, .binop .i64 .and, .local_set 22, .local_get 10, .local_get 20, .binop .i64 .and,
  .local_set 10, .local_get 11, .local_set 21, .i64_const 0#64, .local_set 23,
  .block (.empty) (wf_185_s2), .local_get 22, .local_get 9, .local_get 23, .binop .i64 .and,
  .binop .i64 .sub, .local_get 10, .local_get 20, .local_get 21, .binop .i64 .and,
  .local_tee 21, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .sub, .local_get 9,
  .binop .i64 .and, .local_set 9, .local_get 10, .local_get 21, .binop .i64 .sub, .local_get 20,
  .binop .i64 .and, .local_set 20, .br 1]

@[expose] def wf_185_s4 : List WInstr := [.block (.empty) (wf_185_s3), .local_get 18,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 9, .binop .i64 .add, .local_get 15, .binop .i64 .and,
  .local_get 17, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add, .local_get 15,
  .binop .i64 .and, .local_get 16, .load .i64 .w64 false ⟨0, 3⟩, .local_get 11,
  .binop .i64 .mul, .local_get 15, .binop .i64 .and, .binop .i64 .sub, .local_get 15,
  .binop .i64 .and, .local_set 20, .i64_const 0#64, .local_set 9]

@[expose] def wf_185_s5 : List WInstr := [.local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 9, .block (.empty) (wf_185_s4), .local_get 12, .local_get 20,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 12, .local_get 9, .store .i64 .w64 ⟨8, 3⟩, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 2, .local_get 18, .i32_const 16#32,
  .binop .i32 .add, .local_set 18, .local_get 17, .i32_const 16#32, .binop .i32 .add,
  .local_set 17, .local_get 16, .i32_const 16#32, .binop .i32 .add, .local_set 16,
  .local_get 12, .i32_const 16#32, .binop .i32 .add, .local_set 12, .local_get 19,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 19, .br_if 0]

@[expose] def wf_185_s6 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .i64_const 0#64,
  .local_get 11, .binop .i64 .sub, .local_set 13, .local_get 6, .i32_const 16#32,
  .binop .i32 .add, .local_set 12, .i64_const 0#64, .i64_const 0#64, .local_get 11,
  .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub,
  .local_set 14, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩, .local_set 15, .local_get 7,
  .local_set 16, .local_get 7, .i32_const 128#32, .binop .i32 .add, .local_set 17, .local_get 7,
  .i32_const 256#32, .binop .i32 .add, .local_set 18, .local_get 4, .local_set 19,
  .loop (.empty) (wf_185_s5)]

@[expose] def wf_185_s7 : List WInstr := [.local_get 6, .load .i32 .w8 false ⟨276, 0⟩, .br_if 0,
  .local_get 6, .i32_const 1#32, .store .i32 .w8 ⟨276, 0⟩]

@[expose] def wf_185_s8 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 128#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 9,
  .binop .i64 .add, .local_get 15, .binop .i64 .and, .local_get 1, .i32_const 256#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add, .local_get 15,
  .binop .i64 .and, .local_set 9, .i64_const 0#64, .local_set 20, .br 1]

@[expose] def wf_185_s9 : List WInstr := [.block (.empty) (wf_185_s8), .local_get 1,
  .i32_const 264#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 1,
  .i32_const 136#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 1, .i32_const 128#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 20, .local_get 9, .binop .i64 .add,
  .local_tee 9, .local_get 20, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .local_tee 20, .binop .i64 .and, .binop .i64 .add, .local_get 1,
  .i32_const 256#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 11,
  .local_get 9, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 10, .binop .i64 .and,
  .binop .i64 .add, .local_tee 9, .local_get 11, .relop .i64 .lt_u, .extend_i32_u,
  .binop .i64 .add, .local_get 20, .binop .i64 .and, .local_set 20, .local_get 9, .local_get 10,
  .binop .i64 .and, .local_set 9]

@[expose] def wf_185_s10 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 9, .block (.empty) (wf_185_s9), .local_get 12, .local_get 9,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 12, .local_get 20, .store .i64 .w64 ⟨8, 3⟩, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_set 1, .local_get 12, .i32_const 16#32,
  .binop .i32 .add, .local_set 12, .local_get 4, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 4, .br_if 0, .br 2]

@[expose] def wf_185_s11 : List WInstr := [.local_get 0, .i32_const 3#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_185_s6), .local_get 0, .i32_const 6#32, .relop .i32 .ne,
  .br_if 1, .local_get 6, .local_get 5, .store .i32 .w32 ⟨272, 2⟩, .block (.empty) (wf_185_s7),
  .local_get 4, .eqz .i32, .br_if 1, .local_get 6, .i32_const 144#32, .binop .i32 .add,
  .local_set 12, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩, .local_set 15, .local_get 3,
  .load .i32 .w8 false ⟨24, 0⟩, .i32_const 1#32, .binop .i32 .and, .local_set 2,
  .loop (.empty) (wf_185_s10)]

@[expose] def wf_185_s12 : List WInstr := [.local_get 7, .i32_const 128#32, .binop .i32 .add,
  .local_get 12, .binop .i32 .add, .local_tee 16, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 25,
  .local_get 7, .i32_const 256#32, .binop .i32 .add, .local_get 12, .binop .i32 .add,
  .local_tee 18, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 13, .local_get 2, .local_get 12,
  .binop .i32 .add, .local_tee 19, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add,
  .local_tee 14, .local_get 20, .binop .i64 .and, .binop .i64 .add, .local_tee 30,
  .local_get 20, .binop .i64 .and, .local_tee 31, .i64_const 1#64, .binop .i64 .xor,
  .local_get 16, .load .i64 .w64 false ⟨8, 3⟩, .local_get 18, .load .i64 .w64 false ⟨8, 3⟩,
  .local_get 19, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 14, .local_get 13,
  .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 9, .binop .i64 .and,
  .binop .i64 .add, .local_get 30, .local_get 25, .relop .i64 .lt_u, .extend_i32_u,
  .binop .i64 .add, .local_get 9, .binop .i64 .and, .local_tee 25, .binop .i64 .or, .eqz .i64,
  .br_if 0, .local_get 27, .local_set 23, .local_get 29, .local_set 22, .local_get 31,
  .local_get 20, .binop .i64 .xor, .local_get 25, .local_get 9, .binop .i64 .xor,
  .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 25, .local_get 11, .binop .i64 .mul,
  .local_get 31, .i64_const 32#64, .binop .i64 .shr_u, .local_get 11, .binop .i64 .mul,
  .local_tee 23]

@[expose] def wf_185_s13 : List WInstr := [.i64_const 32#64, .binop .i64 .shr_u,
  .binop .i64 .add, .local_get 31, .i64_const 4294967295#64, .binop .i64 .and, .local_get 11,
  .binop .i64 .mul, .local_tee 25, .i64_const 32#64, .binop .i64 .shr_u, .local_get 23,
  .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .add, .local_tee 23, .i64_const 32#64,
  .binop .i64 .shr_u, .binop .i64 .add, .local_set 22, .local_get 23, .i64_const 32#64,
  .binop .i64 .shl, .local_get 25, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or,
  .local_set 23]

@[expose] def wf_185_s14 : List WInstr :=
  wf_185_s12 ++ wf_185_s13

@[expose] def wf_185_s15 : List WInstr := [.local_get 7, .local_get 12, .binop .i32 .add,
  .local_tee 16, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 14, .i64_const 1#64, .binop .i64 .xor,
  .local_get 16, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 30, .binop .i64 .or, .eqz .i64,
  .br_if 0, .local_get 26, .local_set 22, .local_get 28, .local_set 24, .local_get 14,
  .local_get 20, .binop .i64 .xor, .local_get 30, .local_get 9, .binop .i64 .xor,
  .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 30, .local_get 10, .binop .i64 .mul,
  .local_get 14, .i64_const 32#64, .binop .i64 .shr_u, .local_get 10, .binop .i64 .mul,
  .local_tee 22, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 14,
  .i64_const 4294967295#64, .binop .i64 .and, .local_get 10, .binop .i64 .mul, .local_tee 14,
  .i64_const 32#64, .binop .i64 .shr_u, .local_get 22, .i64_const 4294967295#64,
  .binop .i64 .and, .binop .i64 .add, .local_tee 22, .i64_const 32#64, .binop .i64 .shr_u,
  .binop .i64 .add, .local_set 24, .local_get 22, .i64_const 32#64, .binop .i64 .shl,
  .local_get 14, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or, .local_set 22]

@[expose] def wf_185_s16 : List WInstr := [.local_get 8, .br_if 0, .local_get 16,
  .i32_const 264#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 16,
  .i32_const 136#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 16,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 16, .i32_const 128#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 20, .local_get 9, .binop .i64 .add,
  .local_tee 21, .local_get 20, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add,
  .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_tee 9, .binop .i64 .and, .binop .i64 .add,
  .local_get 16, .i32_const 256#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 23, .local_get 21, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 20,
  .binop .i64 .and, .binop .i64 .add, .local_tee 21, .local_get 23, .relop .i64 .lt_u,
  .extend_i32_u, .binop .i64 .add, .local_set 24, .local_get 11, .local_set 23, .i64_const 0#64,
  .local_set 22, .block (.empty) (wf_185_s14), .local_get 24, .local_get 9, .binop .i64 .and,
  .local_set 25, .local_get 21, .local_get 20, .binop .i64 .and, .local_set 21, .local_get 20,
  .local_get 23, .binop .i64 .and, .local_set 23, .local_get 9, .local_get 22, .binop .i64 .and,
  .local_set 13, .local_get 10, .local_set 22, .i64_const 0#64, .local_set 24,
  .block (.empty) (wf_185_s15), .local_get 9, .local_get 25, .local_get 13, .binop .i64 .sub,
  .local_get 21, .local_get 23, .relop .i64 .lt_u]

@[expose] def wf_185_s17 : List WInstr := [.extend_i32_u, .binop .i64 .sub, .binop .i64 .and,
  .local_get 9, .local_get 24, .binop .i64 .and, .binop .i64 .add, .local_get 20, .local_get 21,
  .local_get 23, .binop .i64 .sub, .binop .i64 .and, .local_tee 21, .local_get 20,
  .local_get 22, .binop .i64 .and, .binop .i64 .add, .local_tee 23, .local_get 21,
  .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 9, .binop .i64 .and,
  .local_set 9, .local_get 23, .local_get 20, .binop .i64 .and, .local_set 20, .br 1]

@[expose] def wf_185_s18 : List WInstr :=
  wf_185_s16 ++ wf_185_s17

@[expose] def wf_185_s19 : List WInstr := [.block (.empty) (wf_185_s18), .local_get 16,
  .i32_const 128#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 9,
  .binop .i64 .add, .local_get 15, .binop .i64 .and, .local_get 16, .i32_const 256#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add, .local_get 15,
  .binop .i64 .and, .local_get 7, .i32_const 256#32, .binop .i32 .add, .local_get 12,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 2, .local_get 12, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add, .local_get 15, .binop .i64 .and, .local_get 7,
  .i32_const 128#32, .binop .i32 .add, .local_get 12, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .add, .local_get 15, .binop .i64 .and,
  .local_get 11, .binop .i64 .mul, .local_get 15, .binop .i64 .and, .binop .i64 .sub,
  .local_get 15, .binop .i64 .and, .local_get 7, .local_get 12, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 10, .binop .i64 .mul, .local_get 15,
  .binop .i64 .and, .binop .i64 .add, .local_get 15, .binop .i64 .and, .local_set 20,
  .i64_const 0#64, .local_set 9]

@[expose] def wf_185_s20 : List WInstr := [.local_get 1, .local_get 12, .binop .i32 .add,
  .local_tee 16, .load .i64 .w64 false ⟨0, 3⟩, .local_set 9, .block (.empty) (wf_185_s19),
  .local_get 17, .local_get 12, .binop .i32 .add, .local_tee 16, .local_get 9,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 16, .local_get 20, .store .i64 .w64 ⟨0, 3⟩, .local_get 12,
  .i32_const 16#32, .binop .i32 .add, .local_set 12, .local_get 4, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 4, .br_if 0]

@[expose] def wf_185_s21 : List WInstr := [.block (.empty) (wf_185_s11), .local_get 4,
  .eqz .i32, .br_if 0, .i64_const 0#64, .local_get 10, .binop .i64 .sub, .local_set 26,
  .i64_const 0#64, .local_get 11, .binop .i64 .sub, .local_set 27, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .local_set 17, .i64_const 0#64, .i64_const 0#64,
  .local_get 10, .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add,
  .binop .i64 .sub, .local_set 28, .i64_const 0#64, .i64_const 0#64, .local_get 11,
  .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub,
  .local_set 29, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩, .local_set 15, .i32_const 0#32,
  .local_set 12, .loop (.empty) (wf_185_s20)]

@[expose] def wf_185_s22 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 32, .local_get 32, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 32,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 32, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 384#32,
  .binop .i32 .sub, .local_tee 7, .local_set 32, .i32_const 1020#32, .local_get 32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_185_s1), .local_get 7, .i32_const 256#32,
  .binop .i32 .add, .local_get 1, .local_get 1, .i32_const 256#32, .binop .i32 .add,
  .local_tee 12, .local_get 3, .local_get 4, .local_set 33, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 32, .store .i32 .w32 ⟨0, 2⟩, .local_get 32, .local_get 33, .store .i32 .w32 ⟨0, 2⟩,
  .call 184, .i32_const 1020#32, .local_get 32, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 128#32, .binop .i32 .add, .local_get 1,
  .i32_const 128#32, .binop .i32 .add, .local_get 12, .local_get 3, .local_get 4, .local_set 33,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 32, .store .i32 .w32 ⟨0, 2⟩, .local_get 32, .local_get 33,
  .store .i32 .w32 ⟨0, 2⟩, .call 184, .i32_const 1020#32, .local_get 32, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 2, .local_get 12,
  .local_get 3, .local_get 4]

@[expose] def wf_185_s23 : List WInstr := [.local_set 33, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub,
  .local_tee 32, .store .i32 .w32 ⟨0, 2⟩, .local_get 32, .local_get 33, .store .i32 .w32 ⟨0, 2⟩,
  .call 184, .i32_const 1020#32, .local_get 32, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_185_s21), .local_get 7, .i32_const 384#32,
  .binop .i32 .add, .local_set 32, .i32_const 1020#32, .local_get 32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_185_s24 : List WInstr :=
  wf_185_s22 ++ wf_185_s23

@[expose] def wf_185 : WFunc where
  name := "wasm_fn_184"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i32, .i32,
    .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32,
    .i32]
  body := wf_185_s24

@[expose] def wf_186_s0 : List WInstr := [.local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_186_s1 : List WInstr := [.block (.empty) (wf_186_s0), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_186_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_186_s1), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3]

@[expose] def wf_186_s3 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .call 292]

@[expose] def wf_186_s4 : List WInstr := [.local_get 2, .local_get 1, .binop .i32 .sub,
  .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .binop .i32 .sub,
  .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_186_s3), .local_get 0, .local_get 6,
  .call 289, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 3,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .local_get 6, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_186_s5 : List WInstr := [.local_get 2, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 9, .local_get 10, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 9, .i32_const 16#32, .binop .i32 .add, .local_get 10, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 9,
  .i32_const 8#32, .binop .i32 .add, .local_get 10, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_186_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 10,
  .local_get 11, .local_get 2, .memory_copy]

@[expose] def wf_186_s7 : List WInstr := [.block (.empty) (wf_186_s5), .local_get 4,
  .i32_const 24#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_tee 12, .local_get 2, .local_get 11,
  .binop .i32 .sub, .local_tee 2, .call 289, .local_tee 10, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 9, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 10,
  .local_get 2, .binop .i32 .add, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_186_s6), .local_get 12, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_186_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .binop .i32 .add, .local_tee 3, .local_get 1, .local_get 5, .binop .i32 .add,
  .local_tee 4, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .local_get 4, .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2, .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .local_tee 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .i32_const 36#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 20#32, .binop .i32 .add, .local_tee 9, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 20#32, .binop .i32 .add, .local_set 10,
  .block (.empty) (wf_186_s7), .local_get 3, .i32_const 48#32, .binop .i32 .add, .local_get 4,
  .i32_const 48#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 64#32, .binop .i32 .add, .local_set 5, .local_get 7,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_186_s9 : List WInstr := [.local_get 2, .local_get 1, .relop .i32 .eq, .br_if 0,
  .local_get 6, .i32_const 6#32, .binop .i32 .shr_s, .local_set 7, .i32_const 0#32,
  .local_set 5, .loop (.empty) (wf_186_s8), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_186_s10 : List WInstr := [.block (.empty) (wf_186_s2), .local_get 0,
  .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_186_s4),
  .block (.empty) (wf_186_s9)]

@[expose] def wf_186 : WFunc where
  name := "wasm_fn_185"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_186_s10

@[expose] def wf_187_s0 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨452, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_187_s1 : List WInstr := [.local_get 10, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_187_s2 : List WInstr := [.local_get 10, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_187_s3 : List WInstr := [.local_get 10, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_187_s4 : List WInstr := [.block (.empty) (wf_187_s1),
  .block (.empty) (wf_187_s2), .block (.empty) (wf_187_s3), .local_get 10, .i32_const 40#32,
  .binop .i32 .add, .local_tee 10, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_187_s5 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨440, 2⟩,
  .local_tee 10, .local_get 8, .load .i32 .w32 false ⟨444, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_187_s4), .local_get 8, .load .i32 .w32 false ⟨440, 2⟩,
  .local_set 10]

@[expose] def wf_187_s6 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 10,
  .call 292]

@[expose] def wf_187_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14, .local_get 14, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 14,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 14, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 14, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 464#32, .binop .i32 .sub, .local_tee 8,
  .local_set 14, .i32_const 1020#32, .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .i32_const 440#32, .binop .i32 .add, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .call 191, .local_get 2, .load .i32 .w8 false ⟨0, 0⟩,
  .local_set 9, .local_get 8, .i32_const 296#32, .binop .i32 .add, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 10, .load .i32 .w32 false ⟨16, 2⟩, .local_get 10,
  .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_get 8, .load .i32 .w32 false ⟨444, 2⟩, .local_get 8, .load .i32 .w32 false ⟨440, 2⟩,
  .binop .i32 .sub, .i32_const 40#32, .binop .i32 .div_s, .local_get 1,
  .load .i32 .w32 false ⟨96, 2⟩, .local_get 1, .load .i32 .w32 false ⟨92, 2⟩, .binop .i32 .add,
  .call 192, .local_set 10, .local_get 8, .local_get 1, .store .i32 .w32 ⟨216, 2⟩, .local_get 8,
  .i32_const 329994#32, .local_get 9, .i32_const 3#32, .binop .i32 .shl, .binop .i32 .shr_u,
  .i32_const 10#32, .local_get 9, .i32_const 4#32, .relop .i32 .lt_u, .select,
  .store .i32 .w8 ⟨225, 0⟩, .local_get 8, .local_get 10, .i32_const 84#32]

@[expose] def wf_187_s8 : List WInstr := [.binop .i32 .add, .store .i32 .w32 ⟨292, 2⟩,
  .local_get 8, .local_get 10, .i32_const 72#32, .binop .i32 .add, .store .i32 .w32 ⟨288, 2⟩,
  .local_get 8, .local_get 10, .i32_const 60#32, .binop .i32 .add, .store .i32 .w32 ⟨284, 2⟩,
  .local_get 8, .i32_const 0#32, .store .i32 .w32 ⟨280, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨272, 2⟩, .local_get 8, .local_get 10, .i32_const 48#32, .binop .i32 .add,
  .store .i32 .w32 ⟨268, 2⟩, .local_get 8, .local_get 10, .i32_const 36#32, .binop .i32 .add,
  .store .i32 .w32 ⟨264, 2⟩, .local_get 8, .local_get 10, .i32_const 24#32, .binop .i32 .add,
  .store .i32 .w32 ⟨260, 2⟩, .local_get 8, .local_get 10, .i32_const 12#32, .binop .i32 .add,
  .store .i32 .w32 ⟨256, 2⟩, .local_get 8, .local_get 10, .store .i32 .w32 ⟨252, 2⟩,
  .local_get 8, .local_get 2, .load .i32 .w8 false ⟨1, 0⟩, .store .i32 .w8 ⟨224, 0⟩,
  .local_get 8, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .store .i32 .w32 ⟨228, 2⟩, .local_get 8, .local_get 10, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 11, .store .i32 .w32 ⟨236, 2⟩, .local_get 8, .local_get 10,
  .load .i32 .w32 false ⟨108, 2⟩, .local_tee 12, .store .i32 .w32 ⟨244, 2⟩, .local_get 8,
  .local_get 10, .load .i32 .w32 false ⟨100, 2⟩, .local_get 11, .binop .i32 .sub,
  .store .i32 .w32 ⟨240, 2⟩, .local_get 8, .local_get 10, .load .i32 .w32 false ⟨112, 2⟩,
  .local_get 12, .binop .i32 .sub, .store .i32 .w32 ⟨248, 2⟩, .local_get 8, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 9, .binop .i32 .sub, .i32_const 112#32,
  .binop .i32 .div_s, .store .i32 .w32 ⟨232, 2⟩]

@[expose] def wf_187_s9 : List WInstr := [.local_get 8, .local_get 8, .i32_const 440#32,
  .binop .i32 .add, .store .i32 .w32 ⟨220, 2⟩, .local_get 8, .local_get 1,
  .load .i64 .w64 false ⟨92, 2⟩, .local_tee 13, .store .i64 .w64 ⟨56, 3⟩, .local_get 8,
  .local_get 13, .store .i64 .w64 ⟨8, 3⟩, .local_get 8, .i32_const 64#32, .binop .i32 .add,
  .local_get 1, .i32_const 48#32, .binop .i32 .add, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .call 81, .local_get 8, .local_get 10, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 8, .local_get 7, .store .i32 .w32 ⟨40, 2⟩, .local_get 8, .local_get 6,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 8, .local_get 5, .store .i32 .w32 ⟨32, 2⟩, .local_get 8,
  .local_get 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 8, .local_get 3, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 8, .local_get 2, .store .i32 .w32 ⟨20, 2⟩, .local_get 8, .local_get 1,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 8, .load .i32 .w32 false ⟨440, 2⟩, .local_set 1,
  .local_get 8, .load .i32 .w32 false ⟨444, 2⟩, .local_set 2, .local_get 8, .local_get 8,
  .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩, .local_get 8, .local_get 8,
  .i32_const 216#32, .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 8,
  .i32_const 16#32, .binop .i32 .add, .local_get 2, .local_get 1, .binop .i32 .sub,
  .i32_const 40#32, .binop .i32 .div_s, .call 193, .local_get 8, .i32_const 64#32,
  .binop .i32 .add, .call 194, .drop, .local_get 10, .call 195]

@[expose] def wf_187_s10 : List WInstr := [.drop, .block (.empty) (wf_187_s0),
  .block (.empty) (wf_187_s5), .block (.empty) (wf_187_s6), .local_get 8, .i32_const 464#32,
  .binop .i32 .add, .local_set 14, .i32_const 1020#32, .local_get 14, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_187_s11 : List WInstr :=
  wf_187_s7 ++ wf_187_s8 ++ wf_187_s9 ++ wf_187_s10

@[expose] def wf_187 : WFunc where
  name := "wasm_fn_186"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_187_s11

@[expose] def wf_188_s0 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 9, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 112#32, .binop .i32 .sub, .local_tee 6, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 3, .call 196, .local_get 6,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 6, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_get 7, .binop .i32 .sub,
  .i32_const 112#32, .binop .i32 .div_s, .store .i32 .w32 ⟨44, 2⟩, .local_get 6, .local_get 1,
  .load .i64 .w64 false ⟨92, 2⟩, .local_tee 8, .store .i64 .w64 ⟨48, 3⟩, .local_get 6,
  .local_get 8, .store .i64 .w64 ⟨24, 3⟩, .local_get 6, .local_get 6,
  .load .i64 .w64 false ⟨40, 2⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 6, .i32_const 60#32,
  .binop .i32 .add, .local_get 6, .i32_const 24#32, .binop .i32 .add, .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .call 197, .local_get 2, .load .i64 .w64 false ⟨4, 2⟩,
  .local_set 8, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 8, .store .i64 .w64 ⟨4, 2⟩, .local_get 6, .local_get 1,
  .load .i64 .w64 false ⟨92, 2⟩, .local_tee 8, .store .i64 .w64 ⟨32, 3⟩, .local_get 6]

@[expose] def wf_188_s1 : List WInstr := [.local_get 8, .store .i64 .w64 ⟨8, 3⟩, .local_get 0,
  .i32_const 12#32, .binop .i32 .add, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .local_get 3, .call 198, .local_get 0, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 4, .load .i64 .w64 false ⟨4, 2⟩, .local_set 8,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 8,
  .store .i64 .w64 ⟨96, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .local_get 6, .load .i32 .w32 false ⟨60, 2⟩, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 0, .local_get 6, .load .i64 .w64 false ⟨64, 2⟩, .store .i64 .w64 ⟨108, 2⟩,
  .local_get 0, .local_get 6, .load .i64 .w64 false ⟨72, 2⟩, .store .i64 .w64 ⟨116, 2⟩,
  .local_get 0, .local_get 6, .load .i64 .w64 false ⟨80, 2⟩, .store .i64 .w64 ⟨124, 2⟩,
  .local_get 0, .local_get 6, .load .i64 .w64 false ⟨88, 2⟩, .store .i64 .w64 ⟨132, 2⟩,
  .local_get 0, .local_get 6, .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨140, 2⟩,
  .local_get 0, .local_get 6, .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 0, .local_get 6, .load .i32 .w32 false ⟨104, 2⟩, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 0, .local_get 6, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨152, 2⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 0, .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .store .i32 .w32 ⟨160, 2⟩,
  .local_get 6, .i32_const 112#32, .binop .i32 .add, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_188_s2 : List WInstr :=
  wf_188_s0 ++ wf_188_s1

@[expose] def wf_188 : WFunc where
  name := "wasm_fn_187"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_188_s2

@[expose] def wf_189_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_189_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_189_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_189_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_189_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_189_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_189_s6 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_189_s0), .local_get 0, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨8, 2⟩,
  .store .i64 .w64 ⟨8, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .block (.empty) (wf_189_s1),
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨28, 2⟩, .block (.empty) (wf_189_s2), .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨32, 2⟩, .store .i64 .w64 ⟨32, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .store .i32 .w32 ⟨40, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨32, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩,
  .block (.empty) (wf_189_s3), .local_get 0, .local_get 1, .load .i64 .w64 false ⟨44, 2⟩,
  .store .i64 .w64 ⟨44, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩, .block (.empty) (wf_189_s4),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨64, 2⟩,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨56, 2⟩, .store .i64 .w64 ⟨56, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨64, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 2⟩, .block (.empty) (wf_189_s5)]

@[expose] def wf_189_s7 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨76, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨68, 2⟩, .store .i64 .w64 ⟨68, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨68, 2⟩]

@[expose] def wf_189_s8 : List WInstr :=
  wf_189_s6 ++ wf_189_s7

@[expose] def wf_189_s9 : List WInstr := [.local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_189_s8),
  .local_get 0]

@[expose] def wf_189 : WFunc where
  name := "wasm_fn_188"
  typeIdx := 6
  locals := [.i32]
  body := wf_189_s9

@[expose] def wf_190_s0 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨28, 2⟩, .store .i64 .w64 ⟨28, 2⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨36, 2⟩, .store .i64 .w64 ⟨36, 2⟩, .local_get 1,
  .i64_const 0#64, .store .i64 .w64 ⟨28, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨36, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨44, 2⟩,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨48, 2⟩,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨48, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨60, 2⟩,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨64, 2⟩,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨60, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .local_get 1, .load .i64 .w64 false ⟨20, 2⟩,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 0, .local_get 1]

@[expose] def wf_190_s1 : List WInstr := [.load .i32 .w32 false ⟨68, 2⟩,
  .store .i32 .w32 ⟨68, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨72, 2⟩,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨68, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨80, 2⟩, .store .i32 .w32 ⟨80, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨84, 2⟩, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨80, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨92, 2⟩, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨96, 2⟩, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨92, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨104, 2⟩, .store .i32 .w32 ⟨104, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨108, 2⟩, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨104, 2⟩, .local_get 1]

@[expose] def wf_190_s2 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨112, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨116, 2⟩, .store .i32 .w32 ⟨116, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨120, 2⟩, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨124, 2⟩, .store .i32 .w32 ⟨124, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨116, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨124, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨128, 2⟩, .store .i32 .w32 ⟨128, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨132, 2⟩, .store .i32 .w32 ⟨132, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨136, 2⟩, .store .i32 .w32 ⟨136, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨128, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨136, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨140, 2⟩, .store .i32 .w32 ⟨140, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨144, 2⟩, .store .i32 .w32 ⟨144, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨148, 2⟩, .store .i32 .w32 ⟨148, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨148, 2⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨152, 2⟩, .store .i32 .w32 ⟨152, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨156, 2⟩, .store .i64 .w64 ⟨156, 2⟩, .local_get 0]

@[expose] def wf_190_s3 : List WInstr :=
  wf_190_s0 ++ wf_190_s1 ++ wf_190_s2

@[expose] def wf_190 : WFunc where
  name := "wasm_fn_189"
  typeIdx := 6
  locals := []
  body := wf_190_s3

@[expose] def funcsS27 : List WFunc := [wf_183, wf_184, wf_185, wf_186, wf_187, wf_188, wf_189,
  wf_190]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS27
