/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S26 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS26

open LeanQbe.T.Wasm

@[expose] def wf_177_s0 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 3, .binop .i64 .and, .local_set 3, .i64_const 0#64, .local_set 4, .br 1]

@[expose] def wf_177_s1 : List WInstr := [.block (.empty) (wf_177_s0), .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 4, .binop .i64 .and, .local_set 4, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 3, .binop .i64 .and, .local_set 3]

@[expose] def wf_177_s2 : List WInstr := [.local_get 2, .i32_const 1#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 2, .eqz .i32, .br_if 1, .local_get 6, .i32_const 24#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 32#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 40#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 3, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨48, 3⟩, .local_get 6, .local_get 4, .store .i64 .w64 ⟨8, 3⟩, .local_get 5,
  .local_get 6, .call 78, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 7#32,
  .relop .i32 .lt_u, .br_if 1, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 1,
  .eqz .i32, .br_if 1, .local_get 1, .call 292, .br 1]

@[expose] def wf_177_s3 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_177_s4 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .i64_const 0#64, .local_set 4, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .i64_const 0#64, .local_get 3, .binop .i64 .sub,
  .binop .i64 .and, .local_set 7, .br 1]

@[expose] def wf_177_s5 : List WInstr := [.block (.empty) (wf_177_s4), .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .i64_const 0#64, .local_get 3, .binop .i64 .sub,
  .binop .i64 .and, .local_set 7, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .i64_const 0#64,
  .local_get 4, .local_get 3, .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add,
  .binop .i64 .sub, .binop .i64 .and, .local_set 4]

@[expose] def wf_177_s6 : List WInstr := [.local_get 2, .i32_const 1#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 6, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 3, .store .i64 .w64 ⟨0, 3⟩, .local_get 6,
  .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨48, 3⟩, .local_get 6, .local_get 4, .store .i64 .w64 ⟨8, 3⟩, .local_get 5,
  .local_get 6, .call 78, .block (.empty) (wf_177_s3), .block (.empty) (wf_177_s5),
  .local_get 6, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 6, .local_get 7, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨24, 3⟩, .local_get 6, .i32_const 1#32, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 6, .local_get 4, .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .local_get 0,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .i64_const 1#64, .local_get 0,
  .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32, .binop .i32 .shr_u,
  .extend_i32_u, .binop .i64 .shl, .store .i64 .w64 ⟨48, 3⟩, .local_get 5, .local_get 6,
  .call 78, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 7#32, .relop .i32 .lt_u,
  .br_if 1]

@[expose] def wf_177_s7 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 1, .local_get 1, .call 292, .br 1]

@[expose] def wf_177_s8 : List WInstr :=
  wf_177_s6 ++ wf_177_s7

@[expose] def wf_177_s9 : List WInstr := [.local_get 3, .local_get 4, .binop .i64 .or,
  .eqz .i64, .br_if 0, .block (.empty) (wf_177_s2), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 0, .block (.empty) (wf_177_s8),
  .local_get 6, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 6, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 6, .local_get 3, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨24, 3⟩, .local_get 6, .i32_const 1#32, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 6, .local_get 4, .store .i64 .w64 ⟨8, 3⟩, .local_get 6, .local_get 0,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .i64_const 1#64, .local_get 0,
  .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32, .binop .i32 .shr_u,
  .extend_i32_u, .binop .i64 .shl, .store .i64 .w64 ⟨48, 3⟩, .local_get 5, .local_get 6,
  .call 78, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 7#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 1, .eqz .i32, .br_if 0,
  .local_get 1, .call 292]

@[expose] def wf_177_s10 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 8, .local_get 8, .load .i64 .w64 false ⟨0, 3⟩, .local_set 4, .local_get 8,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 6, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_177_s1),
  .block (.empty) (wf_177_s9), .local_get 6, .i32_const 64#32, .binop .i32 .add, .local_set 8,
  .i32_const 1020#32, .local_get 8, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_177 : WFunc where
  name := "wasm_fn_176"
  typeIdx := 11
  locals := [.i64, .i32, .i32, .i64, .i32]
  body := wf_177_s10

@[expose] def wf_178_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 5, .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_178_s1 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 0#32, .local_get 3, .memory_fill]

@[expose] def wf_178_s2 : List WInstr := [.block (.empty) (wf_178_s0), .local_get 3,
  .local_get 4, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 3, .call 289,
  .local_set 6, .block (.empty) (wf_178_s1), .local_get 6, .local_get 3, .binop .i32 .add,
  .local_set 5]

@[expose] def wf_178_s3 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w32 ⟨12, 2⟩, .local_get 0,
  .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_178_s4 : List WInstr := [.local_get 4, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_178_s5 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_178_s6 : List WInstr := [.block (.empty) (wf_178_s4),
  .block (.empty) (wf_178_s5), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_178_s7 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 8, .binop .i32 .sub, .local_tee 10, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 11,
  .i32_const 1#32, .binop .i32 .add, .local_set 3, .block (.empty) (wf_178_s6), .local_get 8,
  .local_get 4, .local_get 3, .local_get 4, .local_get 3, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 3, .call 303, .local_tee 8, .local_get 3,
  .binop .i32 .add, .local_set 4, .local_get 8, .local_get 10, .binop .i32 .add, .local_set 3]

@[expose] def wf_178_s8 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 1#32, .binop .i32 .shr_u, .local_set 9, .block (.empty) (wf_178_s7), .local_get 3,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .local_set 2, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 7,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_178_s9 : List WInstr := [.local_get 4, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_178_s10 : List WInstr := [.local_get 10, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 11, .binop .i32 .add, .local_set 4, .br 1]

@[expose] def wf_178_s11 : List WInstr := [.block (.empty) (wf_178_s9),
  .block (.empty) (wf_178_s10), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 4]

@[expose] def wf_178_s12 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne,
  .br_if 0, .local_get 4, .local_get 8, .binop .i32 .sub, .local_tee 10,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 11, .i32_const 1#32, .binop .i32 .add, .local_set 3,
  .block (.empty) (wf_178_s11), .local_get 8, .local_get 4, .local_get 3, .local_get 4,
  .local_get 3, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 3,
  .call 303, .local_tee 8, .local_get 3, .binop .i32 .add, .local_set 4, .local_get 8,
  .local_get 10, .binop .i32 .add, .local_set 3]

@[expose] def wf_178_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 1#32, .binop .i32 .shr_u, .local_set 9, .block (.empty) (wf_178_s12), .local_get 3,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .local_set 2, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 7,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_178_s14 : List WInstr := [.local_get 3, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .eqz .i32,
  .br_if 0, .local_get 6, .local_get 2, .binop .i32 .add, .local_tee 7,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .local_get 7, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_get 2, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .add, .local_set 12,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 2, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_set 7, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 2, .loop (.empty) (wf_178_s13)]

@[expose] def wf_178_s15 : List WInstr := [.block (.empty) (wf_178_s14), .local_get 8,
  .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_178_s16 : List WInstr := [.local_get 8, .local_get 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_178_s15)]

@[expose] def wf_178_s17 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_178_s18 : List WInstr := [.block (.empty) (wf_178_s2),
  .block (.empty) (wf_178_s3), .i32_const 0#32, .local_get 3, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 7, .call 303, .local_tee 3, .local_get 7, .binop .i32 .add, .local_set 4,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2, .local_get 3, .local_set 8,
  .loop (.empty) (wf_178_s8), .i32_const 0#32, .local_set 12, .block (.empty) (wf_178_s16),
  .local_get 0, .local_get 12, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 5, .store .i32 .w32 ⟨4, 2⟩, .local_get 0,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_178_s17)]

@[expose] def wf_178 : WFunc where
  name := "wasm_fn_177"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_178_s18

@[expose] def wf_179_s0 : List WInstr := [.i32_const 273#32, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 272#32, .binop .i32 .add, .i32_const 0#32, .i32_const 273#32, .memory_fill]

@[expose] def wf_179_s1 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨236, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_179_s2 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨224, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_179_s3 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨212, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_179_s4 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .eqz .i32,
  .br_if 0, .local_get 13, .call 292]

@[expose] def wf_179_s5 : List WInstr := [.block (.empty) (wf_179_s4), .local_get 1,
  .i32_const 64#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_179_s6 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨160, 2⟩,
  .local_tee 12, .local_get 5, .load .i32 .w32 false ⟨164, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .local_get 12, .local_set 1, .loop (.empty) (wf_179_s5)]

@[expose] def wf_179_s7 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_179_s8 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .eqz .i32,
  .br_if 0, .local_get 13, .call 292]

@[expose] def wf_179_s9 : List WInstr := [.block (.empty) (wf_179_s8), .local_get 1,
  .i32_const 64#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_179_s10 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 1, .local_get 5, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_179_s9), .local_get 5, .load .i32 .w32 false ⟨96, 2⟩,
  .local_set 1]

@[expose] def wf_179_s11 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_179_s12 : List WInstr := [.local_get 1, .i32_const 1#32, .relop .i32 .ne,
  .br_if 0, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨544, 2⟩,
  .store .i32 .w32 ⟨84, 2⟩]

@[expose] def wf_179_s13 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨236, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_179_s14 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨224, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_179_s15 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨212, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_179_s16 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .eqz .i32,
  .br_if 0, .local_get 13, .call 292]

@[expose] def wf_179_s17 : List WInstr := [.block (.empty) (wf_179_s16), .local_get 1,
  .i32_const 64#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_179_s18 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨160, 2⟩,
  .local_tee 0, .local_get 5, .load .i32 .w32 false ⟨164, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .local_get 0, .local_set 1, .loop (.empty) (wf_179_s17)]

@[expose] def wf_179_s19 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_179_s20 : List WInstr := [.local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 13, .eqz .i32,
  .br_if 0, .local_get 13, .call 292]

@[expose] def wf_179_s21 : List WInstr := [.block (.empty) (wf_179_s20), .local_get 1,
  .i32_const 64#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_179_s22 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 1, .local_get 5, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_179_s21), .local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 1]

@[expose] def wf_179_s23 : List WInstr := [.local_get 7, .i32_const 255#32, .binop .i32 .and,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 5, .i32_const 0#32,
  .store .i32 .w8 ⟨84, 0⟩, .local_get 5, .local_get 8, .store .i32 .w32 ⟨80, 2⟩, .local_get 5,
  .local_get 5, .i32_const 416#32, .binop .i32 .add, .store .i32 .w32 ⟨72, 2⟩, .local_get 5,
  .local_get 5, .load .i32 .w8 false ⟨548, 0⟩, .local_tee 1, .store .i32 .w8 ⟨88, 0⟩,
  .local_get 5, .local_get 5, .i32_const 272#32, .binop .i32 .add, .store .i32 .w32 ⟨76, 2⟩,
  .block (.empty) (wf_179_s12), .local_get 5, .local_get 3, .store .i32 .w32 ⟨92, 2⟩,
  .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_get 5, .i32_const 72#32,
  .binop .i32 .add, .call 181, .local_get 5, .i32_const 216#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 224#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 232#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 240#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 144#32, .binop .i32 .add,
  .i32_const 40#32, .binop .i32 .add, .local_get 5, .i32_const 40#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 192#32,
  .binop .i32 .add, .local_get 5, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 200#32,
  .binop .i32 .add, .local_get 5]

@[expose] def wf_179_s24 : List WInstr := [.i32_const 16#32, .binop .i32 .add, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 1#32, .store .i32 .w16 ⟨144, 1⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨208, 3⟩, .local_get 5, .local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 5, .load .i64 .w64 false ⟨20, 2⟩, .local_set 6,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩, .local_get 5, .local_get 6,
  .store .i64 .w64 ⟨164, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨32, 3⟩,
  .store .i64 .w64 ⟨176, 3⟩, .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_get 10, .local_get 11, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 4294967295#32, .binop .i32 .xor,
  .binop .i32 .add, .local_get 1, .local_get 1, .i32_const 0#32, .relop .i32 .lt_s, .select,
  .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add, .local_get 5, .i32_const 144#32,
  .binop .i32 .add, .call 182, .drop, .block (.empty) (wf_179_s13),
  .block (.empty) (wf_179_s14), .block (.empty) (wf_179_s15), .block (.empty) (wf_179_s18),
  .block (.empty) (wf_179_s19), .block (.empty) (wf_179_s22), .local_get 1, .eqz .i32, .br_if 0,
  .local_get 1, .call 292]

@[expose] def wf_179_s25 : List WInstr :=
  wf_179_s23 ++ wf_179_s24

@[expose] def wf_179_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14, .local_get 14, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 560#32, .binop .i32 .sub, .local_tee 5,
  .local_set 14, .i32_const 1020#32, .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .i32_const 0#32, .store .i32 .w8 ⟨548, 0⟩, .block (.empty) (wf_179_s0), .local_get 5,
  .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 6, .store .i64 .w64 ⟨264, 3⟩,
  .local_get 5, .local_get 6, .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 5,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .local_get 5, .i32_const 272#32,
  .binop .i32 .add, .call 180, .local_get 0, .load .i32 .w8 false ⟨2, 0⟩, .local_set 7,
  .local_get 5, .load .i32 .w32 false ⟨284, 2⟩, .local_set 8, .local_get 5, .local_get 3,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 5, .i32_const 0#32, .store .i32 .w8 ⟨88, 0⟩,
  .local_get 5, .i32_const 0#32, .store .i32 .w8 ⟨84, 0⟩, .local_get 5, .local_get 8,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 5, .local_get 5, .i32_const 288#32, .binop .i32 .add,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 5, .local_get 5, .i32_const 272#32, .binop .i32 .add,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 5, .i32_const 96#32, .binop .i32 .add, .local_get 5,
  .i32_const 72#32, .binop .i32 .add, .call 181, .local_get 5, .i32_const 216#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 224#32,
  .binop .i32 .add, .i64_const 0#64]

@[expose] def wf_179_s27 : List WInstr := [.store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 232#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 240#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 144#32, .binop .i32 .add, .i32_const 40#32, .binop .i32 .add, .local_get 5,
  .i32_const 120#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 192#32, .binop .i32 .add, .local_get 5, .i32_const 128#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 5,
  .i32_const 200#32, .binop .i32 .add, .local_get 5, .i32_const 96#32, .binop .i32 .add,
  .i32_const 40#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 5, .i32_const 1#32, .store .i32 .w16 ⟨144, 1⟩, .local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨208, 3⟩, .local_get 5, .load .i32 .w32 false ⟨96, 2⟩, .local_set 1,
  .local_get 5, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩, .local_get 5, .local_get 1,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 5, .load .i64 .w64 false ⟨100, 2⟩, .local_set 9,
  .local_get 5, .i64_const 0#64, .store .i64 .w64 ⟨100, 2⟩, .local_get 5, .local_get 9,
  .store .i64 .w64 ⟨164, 2⟩, .local_get 5, .local_get 5, .load .i64 .w64 false ⟨112, 3⟩,
  .store .i64 .w64 ⟨176, 3⟩, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .local_get 6, .wrap_i64, .local_tee 11,
  .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add]

@[expose] def wf_179_s28 : List WInstr := [.load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .i32_const 4294967295#32, .binop .i32 .xor, .binop .i32 .add, .local_get 1, .local_get 1,
  .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 112#32, .binop .i32 .mul,
  .binop .i32 .add, .local_get 5, .i32_const 144#32, .binop .i32 .add, .call 182, .drop,
  .block (.empty) (wf_179_s1), .block (.empty) (wf_179_s2), .block (.empty) (wf_179_s3),
  .block (.empty) (wf_179_s6), .block (.empty) (wf_179_s7), .block (.empty) (wf_179_s10),
  .block (.empty) (wf_179_s11), .block (.empty) (wf_179_s25), .local_get 5, .i32_const 560#32,
  .binop .i32 .add, .local_set 14, .i32_const 1020#32, .local_get 14, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_179_s29 : List WInstr :=
  wf_179_s26 ++ wf_179_s27 ++ wf_179_s28

@[expose] def wf_179 : WFunc where
  name := "wasm_fn_178"
  typeIdx := 2
  locals := [.i32, .i32, .i64, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32]
  body := wf_179_s29

@[expose] def wf_180_s0 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩,
  .local_tee 5, .i64_const 2#64, .binop .i64 .and, .local_set 6, .i64_const 0#64, .local_set 7,
  .i64_const 0#64, .local_get 5, .i64_const 1#64, .binop .i64 .and, .local_tee 8,
  .binop .i64 .sub, .local_get 5, .binop .i64 .and, .local_set 9, .i64_const 0#64,
  .local_set 10, .br 1]

@[expose] def wf_180_s1 : List WInstr := [.block (.empty) (wf_180_s0), .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 5, .i64_const 2#64, .binop .i64 .and, .local_set 6,
  .i64_const 0#64, .local_set 10, .i64_const 0#64, .local_get 5, .i64_const 1#64,
  .binop .i64 .and, .local_tee 8, .binop .i64 .sub, .local_tee 9, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and, .local_set 7, .local_get 9, .local_get 5,
  .binop .i64 .and, .local_set 9]

@[expose] def wf_180_s2 : List WInstr := [.i32_const 384#32, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 160#32, .binop .i32 .add, .i32_const 0#32, .i32_const 384#32, .memory_fill]

@[expose] def wf_180_s3 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨0, 0⟩,
  .local_tee 12, .br_table [0, 1, 2, 3, 3, 0] 3]

@[expose] def wf_180_s4 : List WInstr := [.i32_const 128#32, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .i32_const 128#32, .memory_copy]

@[expose] def wf_180_s5 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨276, 0⟩, .br_if 0,
  .local_get 3, .i32_const 1#32, .store .i32 .w8 ⟨276, 0⟩]

@[expose] def wf_180_s6 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 128#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 5,
  .binop .i64 .add, .local_get 6, .binop .i64 .and, .local_set 5, .i64_const 0#64, .local_set 7,
  .br 1]

@[expose] def wf_180_s7 : List WInstr := [.block (.empty) (wf_180_s6), .local_get 3,
  .i32_const 136#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 3, .i32_const 128#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 7, .local_get 5, .binop .i64 .add,
  .local_tee 5, .local_get 7, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and, .local_set 7, .local_get 5, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .and, .local_set 5]

@[expose] def wf_180_s8 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 5, .block (.empty) (wf_180_s7), .local_get 0, .local_get 5,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 7, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_set 3, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_set 0, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 1, .br_if 0, .br 4]

@[expose] def wf_180_s9 : List WInstr := [.block (.empty) (wf_180_s3),
  .block (.empty) (wf_180_s4), .local_get 12, .i32_const 5#32, .relop .i32 .ne, .br_if 3,
  .local_get 3, .local_get 11, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨272, 2⟩,
  .block (.empty) (wf_180_s5), .local_get 3, .i32_const 144#32, .binop .i32 .add, .local_set 0,
  .local_get 2, .load .i64 .w64 false ⟨16, 3⟩, .local_set 6, .local_get 4, .i32_const 160#32,
  .binop .i32 .add, .local_set 3, .local_get 2, .load .i32 .w8 false ⟨24, 0⟩, .i32_const 1#32,
  .binop .i32 .and, .local_set 12, .loop (.empty) (wf_180_s8)]

@[expose] def wf_180_s10 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 128#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 5,
  .binop .i64 .add, .local_get 6, .binop .i64 .and, .local_get 12, .load .i64 .w64 false ⟨0, 3⟩,
  .binop .i64 .sub, .local_get 6, .binop .i64 .and, .local_set 5, .i64_const 0#64, .local_set 7,
  .br 1]

@[expose] def wf_180_s11 : List WInstr := [.block (.empty) (wf_180_s10), .local_get 3,
  .i32_const 136#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 3, .i32_const 128#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 7, .local_get 5, .binop .i64 .add,
  .local_tee 5, .local_get 7, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .local_tee 7, .binop .i64 .and, .local_get 12,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .sub, .local_get 5, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 8, .binop .i64 .and, .local_tee 5, .local_get 12,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 9, .relop .i64 .lt_u, .extend_i32_u,
  .binop .i64 .sub, .local_get 7, .binop .i64 .and, .local_set 7, .local_get 5, .local_get 9,
  .binop .i64 .sub, .local_get 8, .binop .i64 .and, .local_set 5]

@[expose] def wf_180_s12 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 5, .block (.empty) (wf_180_s11), .local_get 0, .local_get 5,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 7, .store .i64 .w64 ⟨8, 3⟩, .local_get 12,
  .i32_const 16#32, .binop .i32 .add, .local_set 12, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_set 3, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .local_set 0, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1,
  .br_if 0, .br 3]

@[expose] def wf_180_s13 : List WInstr := [.block (.empty) (wf_180_s9), .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_set 0, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 6, .local_get 4, .i32_const 160#32, .binop .i32 .add, .local_set 3, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_set 12, .local_get 2, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .binop .i32 .and, .local_set 11, .loop (.empty) (wf_180_s12)]

@[expose] def wf_180_s14 : List WInstr := [.local_get 12, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 17, .i64_const 1#64, .binop .i64 .xor, .local_get 12, .load .i64 .w64 false ⟨8, 3⟩,
  .local_tee 18, .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 13, .local_set 10,
  .local_get 14, .local_set 16, .local_get 17, .local_get 7, .binop .i64 .xor, .local_get 18,
  .local_get 5, .binop .i64 .xor, .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 18,
  .local_get 6, .binop .i64 .mul, .local_get 17, .i64_const 32#64, .binop .i64 .shr_u,
  .local_get 6, .binop .i64 .mul, .local_tee 10, .i64_const 32#64, .binop .i64 .shr_u,
  .binop .i64 .add, .local_get 17, .i64_const 4294967295#64, .binop .i64 .and, .local_get 6,
  .binop .i64 .mul, .local_tee 17, .i64_const 32#64, .binop .i64 .shr_u, .local_get 10,
  .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .add, .local_tee 10, .i64_const 32#64,
  .binop .i64 .shr_u, .binop .i64 .add, .local_set 16, .local_get 10, .i64_const 32#64,
  .binop .i64 .shl, .local_get 17, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or,
  .local_set 10]

@[expose] def wf_180_s15 : List WInstr := [.local_get 11, .br_if 0, .local_get 3,
  .i32_const 136#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .add, .local_get 3, .i32_const 128#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 7, .local_get 5, .binop .i64 .add,
  .local_tee 9, .local_get 7, .relop .i64 .lt_u, .extend_i32_u, .binop .i64 .add, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .local_tee 5, .binop .i64 .and, .local_set 15, .local_get 9,
  .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .local_tee 7, .binop .i64 .and, .local_set 9,
  .local_get 6, .local_set 10, .i64_const 0#64, .local_set 16, .block (.empty) (wf_180_s14),
  .local_get 15, .local_get 5, .local_get 16, .binop .i64 .and, .binop .i64 .sub, .local_get 9,
  .local_get 7, .local_get 10, .binop .i64 .and, .local_tee 10, .relop .i64 .lt_u,
  .extend_i32_u, .binop .i64 .sub, .local_get 5, .binop .i64 .and, .local_set 5, .local_get 9,
  .local_get 10, .binop .i64 .sub, .local_get 7, .binop .i64 .and, .local_set 7, .br 1]

@[expose] def wf_180_s16 : List WInstr := [.block (.empty) (wf_180_s15), .local_get 3,
  .i32_const 128#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .local_get 5,
  .binop .i64 .add, .local_get 8, .binop .i64 .and, .local_get 12, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 6, .binop .i64 .mul, .local_get 8, .binop .i64 .and, .binop .i64 .sub,
  .local_get 8, .binop .i64 .and, .local_set 7, .i64_const 0#64, .local_set 5]

@[expose] def wf_180_s17 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 5, .block (.empty) (wf_180_s16), .local_get 0, .local_get 7,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 5, .store .i64 .w64 ⟨8, 3⟩, .local_get 12,
  .i32_const 16#32, .binop .i32 .add, .local_set 12, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_set 3, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .local_set 0, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1,
  .br_if 0, .br 2]

@[expose] def wf_180_s18 : List WInstr := [.block (.empty) (wf_180_s13), .i64_const 0#64,
  .local_get 6, .binop .i64 .sub, .local_set 13, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_set 0, .i64_const 0#64, .i64_const 0#64, .local_get 6,
  .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub,
  .local_set 14, .local_get 2, .load .i64 .w64 false ⟨16, 3⟩, .local_set 8, .local_get 4,
  .i32_const 160#32, .binop .i32 .add, .local_set 3, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .local_set 12, .local_get 2, .load .i32 .w8 false ⟨24, 0⟩, .i32_const 1#32,
  .binop .i32 .and, .local_set 11, .loop (.empty) (wf_180_s17)]

@[expose] def wf_180_s19 : List WInstr := [.block (.empty) (wf_180_s18), .local_get 12,
  .local_get 4, .i32_const 160#32, .binop .i32 .add, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .local_get 2, .local_get 1, .local_get 11, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .local_set 22, .local_set 21, .local_set 20,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32,
  .binop .i32 .sub, .local_tee 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 20,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 21, .store .i32 .w32 ⟨8, 2⟩, .local_get 19,
  .local_get 22, .store .i32 .w32 ⟨16, 2⟩, .call 185, .i32_const 1020#32, .local_get 19,
  .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_180_s20 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 544#32, .binop .i32 .sub, .local_tee 4, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_180_s1),
  .block (.empty) (wf_180_s2), .local_get 4, .local_get 1, .load .i64 .w64 false ⟨0, 2⟩,
  .local_tee 5, .store .i64 .w64 ⟨152, 3⟩, .local_get 4, .local_get 5, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 0, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_get 8, .local_get 10,
  .local_get 9, .local_get 7, .local_get 3, .local_get 4, .i32_const 160#32, .binop .i32 .add,
  .local_set 21, .local_set 20, .local_set 24, .local_set 23, .i32_const 1020#32,
  .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub,
  .local_tee 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 23, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 19, .local_get 24, .store .i64 .w64 ⟨8, 3⟩, .local_get 19, .local_get 20,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 19, .local_get 21, .store .i32 .w32 ⟨24, 2⟩, .call 183,
  .i32_const 1020#32, .local_get 19, .i32_const 32#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_get 4,
  .i32_const 160#32, .binop .i32 .add, .local_get 4, .i32_const 160#32, .binop .i32 .add,
  .i32_const 128#32, .binop .i32 .add, .local_get 2, .i32_const 1#32, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .shl, .local_tee 1, .local_set 20,
  .i32_const 1020#32, .i32_const 1020#32]

@[expose] def wf_180_s21 : List WInstr := [.load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 20,
  .store .i32 .w32 ⟨0, 2⟩, .call 184, .i32_const 1020#32, .local_get 19, .i32_const 16#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .wrap_i64, .local_set 11,
  .block (.empty) (wf_180_s19), .local_get 4, .i32_const 544#32, .binop .i32 .add,
  .local_set 19, .i32_const 1020#32, .local_get 19, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_180_s22 : List WInstr :=
  wf_180_s20 ++ wf_180_s21

@[expose] def wf_180 : WFunc where
  name := "wasm_fn_179"
  typeIdx := 2
  locals := [.i32, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i32, .i64, .i64, .i64, .i64, .i64,
    .i64, .i32, .i32, .i32, .i32, .i64, .i64]
  body := wf_180_s22

@[expose] def wf_181_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 3, .load .i64 .w64 false ⟨16, 3⟩,
  .local_get 16, .binop .i64 .and, .local_set 17, .i64_const 0#64, .local_set 18, .br 1]

@[expose] def wf_181_s1 : List WInstr := [.block (.empty) (wf_181_s0), .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .local_get 15, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .and,
  .local_set 18, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_get 16, .binop .i64 .and,
  .local_set 17]

@[expose] def wf_181_s2 : List WInstr := [.local_get 14, .local_get 15, .binop .i32 .shr_u,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 2, .i32_const 136#32,
  .binop .i32 .add, .local_get 20, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 19, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 20,
  .i32_const 1#32, .binop .i32 .add, .local_set 20]

@[expose] def wf_181_s3 : List WInstr := [.block (.empty) (wf_181_s2), .local_get 19,
  .i32_const 4#32, .binop .i32 .add, .local_set 19, .local_get 6, .local_get 15,
  .i32_const 1#32, .binop .i32 .add, .local_tee 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_181_s4 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 15, .local_get 4, .local_set 19, .i32_const 0#32, .local_set 20,
  .loop (.empty) (wf_181_s3), .local_get 20, .br_table [0, 1] 2]

@[expose] def wf_181_s5 : List WInstr := [.block (.empty) (wf_181_s4), .i32_const 0#32,
  .local_set 21, .local_get 12, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 13,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 11, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨104, 3⟩,
  .i32_const 0#32, .local_set 22, .i32_const 0#32, .local_set 20, .br 2]

@[expose] def wf_181_s6 : List WInstr := [.block (.empty) (wf_181_s5), .local_get 11,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 21, .local_get 11,
  .i32_const 16#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨136, 2⟩, .local_tee 22, .store .i32 .w32 ⟨108, 2⟩,
  .i32_const 1#32, .local_set 20, .local_get 2, .i32_const 1#32, .store .i32 .w32 ⟨104, 2⟩,
  .br 1]

@[expose] def wf_181_s7 : List WInstr := [.block (.empty) (wf_181_s6), .local_get 2,
  .local_get 20, .store .i32 .w32 ⟨100, 2⟩, .local_get 2, .local_get 2, .i32_const 136#32,
  .binop .i32 .add, .store .i32 .w32 ⟨96, 2⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨96, 2⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .i32_const 104#32,
  .binop .i32 .add, .local_get 2, .i32_const 8#32, .binop .i32 .add, .call 67, .local_get 2,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 21, .local_get 2, .load .i32 .w32 false ⟨108, 2⟩,
  .local_set 22, .local_get 2, .load .i32 .w32 false ⟨104, 2⟩, .local_set 20]

@[expose] def wf_181_s8 : List WInstr := [.local_get 20, .i32_const 2#32, .binop .i32 .shl,
  .local_get 21, .local_get 22, .binop .i32 .sub, .local_get 20, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 15, .select, .local_tee 19, .br_if 0, .i64_const 0#64,
  .local_set 16, .br 1]

@[expose] def wf_181_s9 : List WInstr := [.i64_const 1#64, .local_get 15,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32,
  .binop .i32 .shr_u, .extend_i32_u, .binop .i64 .shl, .local_get 16, .binop .i64 .or,
  .local_set 16, .local_get 15, .i32_const 4#32, .binop .i32 .add, .local_set 15, .local_get 19,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 19, .br_if 0]

@[expose] def wf_181_s10 : List WInstr := [.block (.empty) (wf_181_s8), .local_get 10,
  .local_get 22, .local_get 15, .select, .local_set 15, .i64_const 0#64, .local_set 16,
  .loop (.empty) (wf_181_s9)]

@[expose] def wf_181_s11 : List WInstr := [.local_get 20, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 9, .local_get 10, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 9, .i32_const 16#32, .binop .i32 .add, .local_get 10, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 9,
  .i32_const 8#32, .binop .i32 .add, .local_get 10, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_181_s12 : List WInstr := [.block (.empty) (wf_181_s11), .local_get 2,
  .load .i32 .w32 false ⟨116, 2⟩, .local_set 15, .local_get 11, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 13, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 12, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 21,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 2, .local_get 22, .store .i32 .w32 ⟨52, 2⟩, .local_get 2,
  .local_get 15, .store .i32 .w32 ⟨60, 2⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨104, 3⟩]

@[expose] def wf_181_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨48, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 15, .eqz .i32, .br_if 0, .local_get 15, .call 292]

@[expose] def wf_181_s14 : List WInstr := [.local_get 17, .local_get 18, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 2, .i32_const 136#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨136, 3⟩, .block (.empty) (wf_181_s7), .block (.empty) (wf_181_s10),
  .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 17,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 2, .local_get 18, .store .i64 .w64 ⟨40, 3⟩, .local_get 2,
  .local_get 20, .store .i32 .w32 ⟨48, 2⟩, .block (.empty) (wf_181_s12), .local_get 2,
  .local_get 16, .store .i64 .w64 ⟨80, 3⟩, .local_get 2, .i32_const 148#32, .binop .i32 .add,
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .call 78, .block (.empty) (wf_181_s13),
  .local_get 2, .load .i32 .w32 false ⟨104, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 2, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 15, .eqz .i32, .br_if 0,
  .local_get 15, .call 292]

@[expose] def wf_181_s15 : List WInstr := [.local_get 5, .local_get 14, .i32_const 4#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 15, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 16, .block (.empty) (wf_181_s1), .block (.empty) (wf_181_s14), .local_get 14,
  .i32_const 1#32, .binop .i32 .add, .local_tee 14, .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_181_s16 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .i64_const 0#64, .local_set 16, .local_get 3,
  .load .i64 .w64 false ⟨16, 3⟩, .local_tee 17, .i64_const 0#64, .local_get 17, .i64_const 2#64,
  .binop .i64 .and, .binop .i64 .sub, .binop .i64 .and, .local_set 17, .br 1]

@[expose] def wf_181_s17 : List WInstr := [.block (.empty) (wf_181_s16), .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .local_tee 16, .i64_const 0#64, .local_get 16, .i64_const 2#64,
  .binop .i64 .and, .local_tee 16, .binop .i64 .sub, .binop .i64 .and, .local_set 17,
  .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .i64_const 0#64, .local_get 16, .i64_const 1#64,
  .binop .i64 .shr_u, .binop .i64 .sub, .binop .i64 .and, .local_set 16]

@[expose] def wf_181_s18 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨16, 0⟩,
  .eqz .i32, .br_if 0, .block (.empty) (wf_181_s17), .local_get 17, .local_get 16,
  .binop .i64 .or, .eqz .i64, .br_if 0, .local_get 2, .i32_const 64#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 72#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 17,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩,
  .local_get 2, .i32_const 1#32, .store .i32 .w32 ⟨48, 2⟩, .local_get 2, .local_get 16,
  .store .i64 .w64 ⟨40, 3⟩, .local_get 2, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 15, .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .i64_const 1#64, .local_get 15,
  .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32, .binop .i32 .shr_u,
  .extend_i32_u, .binop .i64 .shl, .store .i64 .w64 ⟨80, 3⟩, .local_get 2, .i32_const 148#32,
  .binop .i32 .add, .local_get 2, .i32_const 32#32, .binop .i32 .add, .call 78, .local_get 2,
  .load .i32 .w32 false ⟨48, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨52, 2⟩, .local_tee 15, .eqz .i32, .br_if 0, .local_get 15, .call 292]

@[expose] def wf_181_s19 : List WInstr := [.local_get 15, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 15,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20, .eqz .i32,
  .br_if 0, .local_get 20, .call 292]

@[expose] def wf_181_s20 : List WInstr := [.block (.empty) (wf_181_s19), .local_get 15,
  .i32_const 64#32, .binop .i32 .add, .local_tee 15, .local_get 19, .relop .i32 .ne, .br_if 0]

@[expose] def wf_181_s21 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 15, .local_get 2, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 19, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_181_s20), .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 15]

@[expose] def wf_181_s22 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .local_get 15,
  .call 292]

@[expose] def wf_181_s23 : List WInstr := [.local_get 15, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 15,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 20, .eqz .i32,
  .br_if 0, .local_get 20, .call 292]

@[expose] def wf_181_s24 : List WInstr := [.block (.empty) (wf_181_s23), .local_get 15,
  .i32_const 64#32, .binop .i32 .add, .local_tee 15, .local_get 19, .relop .i32 .ne, .br_if 0]

@[expose] def wf_181_s25 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨148, 2⟩,
  .local_tee 15, .local_get 2, .load .i32 .w32 false ⟨152, 2⟩, .local_tee 19, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_181_s24), .local_get 2, .load .i32 .w32 false ⟨148, 2⟩,
  .local_set 15]

@[expose] def wf_181_s26 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .local_get 15,
  .call 292]

@[expose] def wf_181_s27 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 160#32, .binop .i32 .sub, .local_tee 2, .local_set 23, .i32_const 1020#32,
  .local_get 23, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 3, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 6, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨156, 2⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨148, 2⟩, .local_get 2, .i32_const 148#32, .binop .i32 .add,
  .i32_const 1#32, .local_get 6, .binop .i32 .shl, .local_tee 7, .local_get 1,
  .load .i32 .w8 false ⟨16, 0⟩, .binop .i32 .add, .call 79, .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .local_set 8, .local_get 2, .i32_const 52#32, .binop .i32 .add,
  .local_set 9, .local_get 2, .i32_const 104#32, .binop .i32 .add, .i32_const 4#32,
  .binop .i32 .add, .local_set 10, .local_get 2, .i32_const 104#32, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .local_set 11, .local_get 2, .i32_const 128#32,
  .binop .i32 .add, .local_set 12, .local_get 2, .i32_const 104#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .local_set 13, .i32_const 0#32, .local_set 14,
  .loop (.empty) (wf_181_s15), .block (.empty) (wf_181_s18), .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨148, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 2,
  .load .i64 .w64 false ⟨152, 2⟩, .local_set 16, .local_get 2]

@[expose] def wf_181_s28 : List WInstr := [.i32_const 0#32, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 2, .local_get 16, .store .i64 .w64 ⟨24, 2⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨148, 2⟩, .local_get 0, .local_get 2, .i32_const 20#32, .binop .i32 .add,
  .local_get 3, .call 72, .block (.empty) (wf_181_s21), .block (.empty) (wf_181_s22),
  .block (.empty) (wf_181_s25), .block (.empty) (wf_181_s26), .local_get 2, .i32_const 160#32,
  .binop .i32 .add, .local_set 23, .i32_const 1020#32, .local_get 23, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_181_s29 : List WInstr :=
  wf_181_s27 ++ wf_181_s28

@[expose] def wf_181 : WFunc where
  name := "wasm_fn_180"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i64, .i64, .i64, .i32, .i32, .i32, .i32, .i32]
  body := wf_181_s29

@[expose] def wf_182_s0 : List WInstr := [.local_get 0, .local_get 1, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨32, 3⟩,
  .local_get 0, .i32_const 56#32, .binop .i32 .add, .local_get 1, .i32_const 56#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .i32_const 48#32, .binop .i32 .add, .local_get 1, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 40#32,
  .binop .i32 .add, .local_get 1, .i32_const 40#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .local_get 0, .return_]

@[expose] def wf_182_s1 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32,
  .br_if 0, .local_get 4, .call 292]

@[expose] def wf_182_s2 : List WInstr := [.block (.empty) (wf_182_s1), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_182_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_182_s2), .local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 2]

@[expose] def wf_182_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_182_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨68, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_182_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_182_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨92, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_182_s8 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w16 false ⟨0, 1⟩, .store .i32 .w16 ⟨0, 1⟩, .block (.empty) (wf_182_s0),
  .block (.empty) (wf_182_s3), .block (.empty) (wf_182_s4), .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨16, 3⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩,
  .local_get 0, .i32_const 40#32, .binop .i32 .add, .local_get 1, .i32_const 40#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨32, 3⟩, .local_get 0,
  .i32_const 48#32, .binop .i32 .add, .local_get 1, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 56#32,
  .binop .i32 .add, .local_get 1, .i32_const 56#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨64, 2⟩, .block (.empty) (wf_182_s5),
  .local_get 0, .local_get 1, .load .i64 .w64 false ⟨68, 2⟩, .store .i64 .w64 ⟨68, 2⟩,
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨76, 2⟩, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨68, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨76, 2⟩, .block (.empty) (wf_182_s6), .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨80, 3⟩, .store .i64 .w64 ⟨80, 3⟩, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨88, 2⟩, .store .i32 .w32 ⟨88, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨80, 3⟩]

@[expose] def wf_182_s9 : List WInstr := [.local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨88, 2⟩, .block (.empty) (wf_182_s7), .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨100, 2⟩, .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨92, 2⟩, .store .i64 .w64 ⟨92, 2⟩, .local_get 1, .i32_const 0#32,
  .store .i32 .w32 ⟨100, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨92, 2⟩,
  .local_get 0]

@[expose] def wf_182_s10 : List WInstr :=
  wf_182_s8 ++ wf_182_s9

@[expose] def wf_182 : WFunc where
  name := "wasm_fn_181"
  typeIdx := 6
  locals := [.i32, .i32, .i32]
  body := wf_182_s10

@[expose] def funcsS26 : List WFunc := [wf_177, wf_178, wf_179, wf_180, wf_181, wf_182]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS26
