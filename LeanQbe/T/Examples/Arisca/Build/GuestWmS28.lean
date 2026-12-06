/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S28 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS28

open LeanQbe.T.Wasm

@[expose] def wf_191_s0 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .eq,
  .local_tee 8, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 4, .i32_const 0#32,
  .local_set 9, .br 1]

@[expose] def wf_191_s1 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 9,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_191_s2 : List WInstr := [.block (.empty) (wf_191_s0), .local_get 3,
  .local_get 7, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 5, .call 289, .local_tee 9,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 3, .local_get 9, .local_get 5, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨120, 2⟩, .block (.empty) (wf_191_s1), .local_get 3,
  .local_get 4, .store .i32 .w32 ⟨116, 2⟩]

@[expose] def wf_191_s3 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 255#32, .local_get 7, .memory_fill]

@[expose] def wf_191_s4 : List WInstr := [.local_get 8, .br_if 0, .local_get 7, .call 289,
  .local_set 6, .block (.empty) (wf_191_s3), .local_get 6, .local_get 7, .binop .i32 .add,
  .local_set 10]

@[expose] def wf_191_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨104, 2⟩,
  .local_tee 11, .local_get 3, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 12, .relop .i32 .ne,
  .br_if 0, .local_get 3, .i32_const 80#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 72#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 64#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨56, 3⟩,
  .local_get 3, .load .i32 .w32 false ⟨92, 2⟩, .local_set 4, .br 1]

@[expose] def wf_191_s6 : List WInstr := [.local_get 7, .local_get 14, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_191_s7 : List WInstr := [.local_get 2, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_191_s8 : List WInstr := [.block (.empty) (wf_191_s6),
  .block (.empty) (wf_191_s7), .local_get 8, .i32_const 1#32, .binop .i32 .shl, .local_set 7]

@[expose] def wf_191_s9 : List WInstr := [.local_get 2, .i32_const 4294967256#32,
  .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 24,
  .block (.empty) (wf_191_s8), .local_get 3, .i32_const 88#32, .binop .i32 .add, .local_get 7,
  .local_get 24, .local_get 7, .local_get 24, .relop .i32 .gt_u, .select, .call 57,
  .local_get 3, .load .i32 .w32 false ⟨92, 2⟩, .local_set 7]

@[expose] def wf_191_s10 : List WInstr := [.local_get 7, .local_get 3,
  .load .i32 .w32 false ⟨96, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨28, 2⟩, .local_set 15, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .load .i32 .w32 false ⟨24, 2⟩, .local_set 16,
  .local_get 3, .load .i32 .w32 false ⟨20, 2⟩, .local_set 17, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 3, .load .i32 .w32 false ⟨32, 2⟩, .local_set 18,
  .local_get 3, .load .i32 .w32 false ⟨36, 2⟩, .local_set 19, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨32, 2⟩, .local_get 3, .load .i32 .w32 false ⟨40, 2⟩, .local_set 20,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨52, 2⟩, .local_set 21, .local_get 3, .load .i32 .w32 false ⟨48, 2⟩,
  .local_set 22, .local_get 3, .load .i32 .w32 false ⟨44, 2⟩, .local_set 23,
  .block (.empty) (wf_191_s9), .local_get 7, .local_get 21, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 7, .local_get 22, .store .i32 .w32 ⟨32, 2⟩, .local_get 7, .local_get 23,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 7, .local_get 20, .store .i32 .w32 ⟨24, 2⟩, .local_get 7,
  .local_get 19, .store .i32 .w32 ⟨20, 2⟩, .local_get 7, .local_get 18,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 7, .local_get 15, .store .i32 .w32 ⟨12, 2⟩, .local_get 7,
  .local_get 16, .store .i32 .w32 ⟨8, 2⟩, .local_get 7, .local_get 17, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 7, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_191_s11 : List WInstr := [.block (.empty) (wf_191_s10), .local_get 7,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 3,
  .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 7, .local_get 3,
  .load .i64 .w64 false ⟨28, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 7, .local_get 3,
  .load .i64 .w64 false ⟨36, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 7, .local_get 3,
  .load .i64 .w64 false ⟨44, 2⟩, .store .i64 .w64 ⟨28, 2⟩, .local_get 7, .local_get 3,
  .load .i32 .w32 false ⟨52, 2⟩, .store .i32 .w32 ⟨36, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨28, 2⟩,
  .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨36, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_191_s12 : List WInstr := [.local_get 3, .local_get 13,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 9, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .local_get 7, .local_get 3, .local_get 3, .i32_const 56#32,
  .binop .i32 .add, .local_set 26, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 25,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 25, .local_get 26, .store .i32 .w32 ⟨0, 2⟩, .call 200,
  .i32_const 1020#32, .local_get 25, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 3, .load .i32 .w32 false ⟨92, 2⟩, .local_tee 7, .local_get 3,
  .load .i32 .w32 false ⟨88, 2⟩, .local_tee 14, .binop .i32 .sub, .local_tee 2,
  .i32_const 40#32, .binop .i32 .div_s, .local_tee 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 5, .block (.empty) (wf_191_s11), .local_get 3,
  .local_get 7, .i32_const 40#32, .binop .i32 .add, .store .i32 .w32 ⟨92, 2⟩, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_tee 4, .local_get 11, .relop .i32 .ne, .br_if 0]

@[expose] def wf_191_s13 : List WInstr := [.block (.empty) (wf_191_s5), .local_get 3,
  .i32_const 88#32, .binop .i32 .add, .local_get 11, .local_get 12, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .call 57, .local_get 3, .i32_const 80#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 72#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 64#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 3⟩, .local_get 4, .local_get 9, .binop .i32 .sub, .local_set 13,
  .local_get 12, .local_set 4, .loop (.empty) (wf_191_s12), .local_get 7, .i32_const 40#32,
  .binop .i32 .add, .local_set 4, .local_get 3, .load .i32 .w32 false ⟨68, 2⟩, .local_set 7]

@[expose] def wf_191_s14 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_191_s15 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_191_s16 : List WInstr := [.local_get 7, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_191_s17 : List WInstr := [.local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_191_s18 : List WInstr := [.local_get 7, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_191_s19 : List WInstr := [.block (.empty) (wf_191_s16),
  .block (.empty) (wf_191_s17), .block (.empty) (wf_191_s18), .local_get 7, .i32_const 40#32,
  .binop .i32 .add, .local_tee 7, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_191_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨88, 2⟩,
  .local_tee 7, .local_get 3, .load .i32 .w32 false ⟨92, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_191_s19), .local_get 3, .load .i32 .w32 false ⟨88, 2⟩,
  .local_set 7]

@[expose] def wf_191_s21 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_191_s22 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 12,
  .call 292]

@[expose] def wf_191_s23 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 9,
  .call 292]

@[expose] def wf_191_s24 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 128#32, .binop .i32 .sub, .local_tee 3, .local_set 25, .i32_const 1020#32,
  .local_get 25, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 4, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_set 5, .i32_const 0#32,
  .local_set 6, .local_get 3, .i32_const 120#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨112, 3⟩,
  .local_get 4, .local_get 5, .binop .i32 .sub, .local_set 7, .block (.empty) (wf_191_s2),
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨108, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨100, 2⟩, .local_get 1, .local_get 2, .local_get 3, .i32_const 112#32,
  .binop .i32 .add, .local_get 3, .i32_const 100#32, .binop .i32 .add, .call 199,
  .i32_const 0#32, .local_set 10, .block (.empty) (wf_191_s4), .i32_const 0#32, .local_set 7,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨88, 2⟩, .block (.empty) (wf_191_s13), .local_get 0, .local_get 4,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨88, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 3, .load .i32 .w32 false ⟨96, 2⟩,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 10, .store .i32 .w32 ⟨20, 2⟩, .local_get 0,
  .local_get 10, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 6, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨96, 2⟩]

@[expose] def wf_191_s25 : List WInstr := [.local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨88, 2⟩, .block (.empty) (wf_191_s14), .block (.empty) (wf_191_s15),
  .block (.empty) (wf_191_s20), .block (.empty) (wf_191_s21), .block (.empty) (wf_191_s22),
  .block (.empty) (wf_191_s23), .local_get 3, .i32_const 128#32, .binop .i32 .add,
  .local_set 25, .i32_const 1020#32, .local_get 25, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_191_s26 : List WInstr :=
  wf_191_s24 ++ wf_191_s25

@[expose] def wf_191 : WFunc where
  name := "wasm_fn_190"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_191_s26

@[expose] def wf_192_s0 : List WInstr := [.local_get 1, .br_if 0, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨12, 2⟩, .local_get 0, .i32_const 52#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 44#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 36#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 28#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_192_s1 : List WInstr := [.local_get 1, .eqz .i32, .local_tee 6, .br_if 0,
  .local_get 4, .i32_const 0#32, .local_get 1, .memory_fill]

@[expose] def wf_192_s2 : List WInstr := [.local_get 6, .br_if 0, .local_get 4, .i32_const 0#32,
  .local_get 1, .memory_fill]

@[expose] def wf_192_s3 : List WInstr := [.local_get 6, .br_if 0, .local_get 4, .i32_const 0#32,
  .local_get 1, .memory_fill]

@[expose] def wf_192_s4 : List WInstr := [.local_get 6, .br_if 0, .local_get 4, .i32_const 0#32,
  .local_get 1, .memory_fill]

@[expose] def wf_192_s5 : List WInstr := [.local_get 6, .br_if 0, .local_get 4, .i32_const 0#32,
  .local_get 1, .memory_fill]

@[expose] def wf_192_s6 : List WInstr := [.block (.empty) (wf_192_s0), .local_get 0,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 289, .local_tee 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 1, .binop .i32 .add,
  .local_tee 5, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_192_s1), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨12, 2⟩, .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add, .local_tee 5,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .call 289, .local_tee 4,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .local_get 4, .local_get 1, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_192_s2), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨24, 2⟩, .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_tee 5,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .call 289, .local_tee 4,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 5, .local_get 4, .local_get 1, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_192_s3), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨36, 2⟩, .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .i32_const 44#32, .binop .i32 .add, .local_tee 5,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .call 289, .local_tee 4]

@[expose] def wf_192_s7 : List WInstr := [.store .i32 .w32 ⟨36, 2⟩, .local_get 5, .local_get 4,
  .local_get 1, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_192_s4), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨48, 2⟩,
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨40, 2⟩, .local_get 0, .i32_const 56#32,
  .binop .i32 .add, .local_tee 5, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 1, .call 289, .local_tee 4, .store .i32 .w32 ⟨48, 2⟩, .local_get 5, .local_get 4,
  .local_get 1, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_192_s5), .local_get 0, .local_get 7, .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_192_s8 : List WInstr :=
  wf_192_s6 ++ wf_192_s7

@[expose] def wf_192_s9 : List WInstr := [.local_get 2, .br_if 0, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨108, 2⟩, .local_get 0, .i32_const 116#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_192_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_get 1, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 2,
  .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_tee 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_192_s11 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 2,
  .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_tee 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_192_s12 : List WInstr := [.block (.empty) (wf_192_s9), .local_get 0,
  .local_get 2, .call 289, .local_tee 1, .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 1,
  .local_get 2, .binop .i32 .add, .store .i32 .w32 ⟨104, 2⟩, .i32_const 0#32, .local_set 1,
  .loop (.empty) (wf_192_s10), .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨108, 2⟩,
  .local_get 0, .i32_const 116#32, .binop .i32 .add, .local_tee 1, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_get 2, .binop .i32 .add, .store .i32 .w32 ⟨100, 2⟩, .local_get 0, .local_get 2,
  .call 289, .local_tee 6, .store .i32 .w32 ⟨108, 2⟩, .local_get 1, .local_get 6, .local_get 2,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 108#32, .binop .i32 .add,
  .local_set 6, .i32_const 0#32, .local_set 1, .loop (.empty) (wf_192_s11), .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_get 2, .binop .i32 .add,
  .store .i32 .w32 ⟨112, 2⟩]

@[expose] def wf_192_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 3,
  .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_tee 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_192_s14 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 120#32, .binop .i32 .add, .local_set 2, .local_get 0, .local_get 3, .call 289,
  .local_tee 1, .store .i32 .w32 ⟨120, 2⟩, .local_get 0, .local_get 1, .local_get 3,
  .binop .i32 .add, .store .i32 .w32 ⟨128, 2⟩, .i32_const 0#32, .local_set 1,
  .loop (.empty) (wf_192_s13), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨120, 2⟩,
  .local_get 3, .binop .i32 .add, .store .i32 .w32 ⟨124, 2⟩]

@[expose] def wf_192_s15 : List WInstr := [.local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_192_s8), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨60, 2⟩, .local_get 0, .i32_const 100#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 92#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 84#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 76#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 68#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_192_s12), .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨120, 2⟩, .local_get 0, .i32_const 128#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_192_s14), .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨140, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨132, 2⟩,
  .local_get 0]

@[expose] def wf_192 : WFunc where
  name := "wasm_fn_191"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32]
  body := wf_192_s15

@[expose] def wf_193_s0 : List WInstr := [.local_get 3, .local_get 1, .local_get 4, .call 201,
  .local_get 3, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 2,
  .local_get 2, .local_get 4, .i32_const 1#32, .binop .i32 .add, .local_tee 4, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_193_s1 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 4, .loop (.empty) (wf_193_s0)]

@[expose] def wf_193_s2 : List WInstr := [.block (.empty) (wf_193_s1), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .i32_const 1#32,
  .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_193_s3 : List WInstr := [.block (.empty) (wf_193_s2), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .local_get 3,
  .load .i64 .w64 false ⟨4, 2⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 12#32,
  .binop .i32 .add, .local_get 3, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_193_s4 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 5, .i32_const 1020#32,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_193_s3), .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_set 5, .i32_const 1020#32, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_193 : WFunc where
  name := "wasm_fn_192"
  typeIdx := 5
  locals := [.i32, .i32, .i32]
  body := wf_193_s4

@[expose] def wf_194_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_194_s1 : List WInstr := [.local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 1, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_194_s2 : List WInstr := [.block (.empty) (wf_194_s1), .local_get 1,
  .i32_const 28#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_194_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_194_s2), .local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .local_set 1]

@[expose] def wf_194_s4 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_194_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_194_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_194_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_194_s8 : List WInstr := [.local_get 1, .i32_const 12#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_194_s9 : List WInstr := [.block (.empty) (wf_194_s8), .local_get 1,
  .i32_const 40#32, .binop .i32 .add, .local_tee 1, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_194_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_194_s9), .local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_set 1]

@[expose] def wf_194_s11 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_194_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_194_s13 : List WInstr := [.block (.empty) (wf_194_s0),
  .block (.empty) (wf_194_s3), .block (.empty) (wf_194_s4), .block (.empty) (wf_194_s5),
  .block (.empty) (wf_194_s6), .block (.empty) (wf_194_s7), .block (.empty) (wf_194_s10),
  .block (.empty) (wf_194_s11), .block (.empty) (wf_194_s12), .local_get 0]

@[expose] def wf_194 : WFunc where
  name := "wasm_fn_193"
  typeIdx := 1
  locals := [.i32, .i32, .i32]
  body := wf_194_s13

@[expose] def wf_195_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨132, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨120, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨108, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨60, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_195_s12 : List WInstr := [.block (.empty) (wf_195_s0),
  .block (.empty) (wf_195_s1), .block (.empty) (wf_195_s2), .block (.empty) (wf_195_s3),
  .block (.empty) (wf_195_s4), .block (.empty) (wf_195_s5), .block (.empty) (wf_195_s6),
  .block (.empty) (wf_195_s7), .block (.empty) (wf_195_s8), .block (.empty) (wf_195_s9),
  .block (.empty) (wf_195_s10), .block (.empty) (wf_195_s11), .local_get 0]

@[expose] def wf_195 : WFunc where
  name := "wasm_fn_194"
  typeIdx := 1
  locals := [.i32]
  body := wf_195_s12

@[expose] def wf_196_s0 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 3, .br_if 0, .i32_const 0#32, .local_set 6, .br 1]

@[expose] def wf_196_s1 : List WInstr := [.local_get 2, .i32_const 24#32, .binop .i32 .add,
  .local_get 3, .binop .i32 .add, .local_get 8, .local_get 4, .local_get 3, .binop .i32 .add,
  .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32,
  .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_tee 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_196_s2 : List WInstr := [.block (.empty) (wf_196_s0), .local_get 3,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .i32_const 4294967292#32, .binop .i32 .add,
  .i32_const 2#32, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .local_get 0, .load .i32 .w32 false ⟨80, 2⟩, .local_set 8, .i32_const 0#32, .local_set 3,
  .loop (.empty) (wf_196_s1)]

@[expose] def wf_196_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨80, 2⟩,
  .local_get 4, .local_get 3, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 2, .local_get 2, .i32_const 24#32,
  .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 2, .local_get 6,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .local_get 2, .load .i64 .w64 false ⟨16, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 1, .local_get 7, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .call 203, .local_get 9, .local_get 3, .binop .i32 .add, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .local_get 8, .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_tee 3, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_196_s4 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32,
  .br_if 0, .block (.empty) (wf_196_s2), .local_get 4, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .i32_const 2#32, .binop .i32 .shl,
  .local_set 8, .local_get 2, .i32_const 24#32, .binop .i32 .add, .local_get 6, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 9, .i32_const 0#32, .local_set 3,
  .loop (.empty) (wf_196_s3)]

@[expose] def wf_196_s5 : List WInstr := [.block (.empty) (wf_196_s4), .local_get 4,
  .i32_const 24#32, .binop .i32 .add, .local_tee 4, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_196_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_196_s5)]

@[expose] def wf_196_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 2, .local_set 10, .i32_const 1020#32,
  .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .i32_const 16#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨24, 3⟩, .block (.empty) (wf_196_s6), .local_get 2,
  .i32_const 48#32, .binop .i32 .add, .local_set 10, .i32_const 1020#32, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_196 : WFunc where
  name := "wasm_fn_195"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_196_s7

@[expose] def wf_197_s0 : List WInstr := [.local_get 4, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_197_s1 : List WInstr := [.local_get 14, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_197_s2 : List WInstr := [.block (.empty) (wf_197_s0),
  .block (.empty) (wf_197_s1), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_197_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 13, .binop .i32 .sub,
  .local_tee 14, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 14,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add,
  .local_set 11, .block (.empty) (wf_197_s2), .local_get 0, .local_get 13, .local_get 4,
  .local_get 11, .local_get 4, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 11, .call 303, .local_tee 4, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 4, .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 4, .local_get 14, .binop .i32 .add, .local_set 4, .local_get 3,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 10, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 11]

@[expose] def wf_197_s4 : List WInstr := [.local_get 9, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_197_s5 : List WInstr := [.local_get 14, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_197_s6 : List WInstr := [.block (.empty) (wf_197_s4),
  .block (.empty) (wf_197_s5), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_197_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 9, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 9, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 13, .binop .i32 .sub,
  .local_tee 14, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 14,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 15, .i32_const 1#32, .binop .i32 .add,
  .local_set 16, .block (.empty) (wf_197_s6), .local_get 0, .local_get 13, .local_get 9,
  .local_get 16, .local_get 9, .local_get 16, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 16, .call 303, .local_tee 9, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 9, .local_get 16, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 9, .local_get 14, .binop .i32 .add, .local_set 9]

@[expose] def wf_197_s8 : List WInstr := [.local_get 4, .i32_const 0#32, .relop .i32 .lt_s,
  .local_tee 9, .br_if 0, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 14, .relop .i32 .ge_u, .br_if 2, .local_get 4, .i32_const 4294967295#32,
  .binop .i32 .xor, .local_set 13, .br 1]

@[expose] def wf_197_s9 : List WInstr := [.block (.empty) (wf_197_s8), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 4, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 13, .relop .i32 .le_u, .br_if 1, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14]

@[expose] def wf_197_s10 : List WInstr := [.local_get 6, .local_get 8, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_197_s11 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_197_s12 : List WInstr := [.block (.empty) (wf_197_s10),
  .block (.empty) (wf_197_s11), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 6]

@[expose] def wf_197_s13 : List WInstr := [.local_get 7, .local_get 6, .relop .i32 .ne,
  .br_if 0, .local_get 6, .local_get 8, .binop .i32 .sub, .local_tee 9,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 14, .i32_const 1#32, .binop .i32 .add, .local_set 7,
  .block (.empty) (wf_197_s12), .local_get 8, .local_get 6, .local_get 7, .local_get 6,
  .local_get 7, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 7,
  .call 303, .local_tee 8, .local_get 7, .binop .i32 .add, .local_set 6, .local_get 8,
  .local_get 9, .binop .i32 .add, .local_set 7]

@[expose] def wf_197_s14 : List WInstr := [.local_get 6, .local_get 8, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_197_s15 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_197_s16 : List WInstr := [.block (.empty) (wf_197_s14),
  .block (.empty) (wf_197_s15), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 7]

@[expose] def wf_197_s17 : List WInstr := [.local_get 7, .i32_const 4#32, .binop .i32 .add,
  .local_tee 4, .local_get 6, .relop .i32 .ne, .br_if 0, .local_get 6, .local_get 8,
  .binop .i32 .sub, .local_tee 9, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0,
  .local_get 9, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 4, .block (.empty) (wf_197_s16), .local_get 8, .local_get 7,
  .local_get 4, .local_get 7, .local_get 4, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 4, .call 303, .local_tee 8, .local_get 4, .binop .i32 .add,
  .local_set 6, .local_get 8, .local_get 9, .binop .i32 .add, .local_set 4]

@[expose] def wf_197_s18 : List WInstr := [.block (.empty) (wf_197_s9), .local_get 14,
  .local_get 13, .binop .i32 .add, .local_get 4, .local_get 9, .select, .local_set 4,
  .block (.empty) (wf_197_s13), .local_get 7, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_197_s17), .local_get 4, .local_get 12, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 7]

@[expose] def wf_197_s19 : List WInstr := [.local_get 11, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 4, .block (.empty) (wf_197_s7), .local_get 9, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 9, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_197_s18), .local_get 11, .i32_const 4#32,
  .binop .i32 .add, .local_tee 11, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_197_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 10, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 11, .binop .i32 .sub,
  .i32_const 28#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 12, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 9, .block (.empty) (wf_197_s3), .local_get 4, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 11, .local_get 10, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_197_s19), .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_set 11]

@[expose] def wf_197_s21 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .call 292]

@[expose] def wf_197_s22 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .i32_const 112#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 9,
  .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .local_get 9, .i32_const 16#32, .binop .i32 .add, .call 76,
  .block (.empty) (wf_197_s20), .block (.empty) (wf_197_s21), .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 4]

@[expose] def wf_197_s23 : List WInstr := [.block (.empty) (wf_197_s22), .local_get 5,
  .i32_const 1#32, .binop .i32 .add, .local_tee 5, .local_get 4, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_197_s24 : List WInstr := [.local_get 4, .local_get 6, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_197_s25 : List WInstr := [.local_get 11, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 13, .binop .i32 .add, .local_set 4, .br 1]

@[expose] def wf_197_s26 : List WInstr := [.block (.empty) (wf_197_s24),
  .block (.empty) (wf_197_s25), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 4]

@[expose] def wf_197_s27 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 6, .binop .i32 .sub,
  .local_tee 11, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 11,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13, .i32_const 1#32, .binop .i32 .add,
  .local_set 14, .block (.empty) (wf_197_s26), .local_get 0, .local_get 6, .local_get 4,
  .local_get 14, .local_get 4, .local_get 14, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 14, .call 303, .local_tee 4, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 4, .local_get 14, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 4, .local_get 11, .binop .i32 .add, .local_set 4]

@[expose] def wf_197_s28 : List WInstr := [.local_get 13, .eqz .i32, .br_if 0, .local_get 13,
  .call 292]

@[expose] def wf_197_s29 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .local_tee 9, .i32_const 1#32,
  .binop .i32 .add, .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_get 13,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_197_s28), .local_get 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 11, .call 289, .local_tee 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 13,
  .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .br 1]

@[expose] def wf_197_s30 : List WInstr := [.local_get 4, .br_if 0, .local_get 13, .local_set 1,
  .br 2]

@[expose] def wf_197_s31 : List WInstr := [.block (.empty) (wf_197_s29),
  .block (.empty) (wf_197_s30), .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_set 11]

@[expose] def wf_197_s32 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 13,
  .i32_const 0#32, .local_get 11, .memory_fill]

@[expose] def wf_197_s33 : List WInstr := [.block (.empty) (wf_197_s31),
  .block (.empty) (wf_197_s32), .local_get 0, .local_get 13, .local_get 4, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 1, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_197_s34 : List WInstr := [.local_get 14, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 6, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_set 4,
  .local_get 7, .i32_const 2#32, .binop .i32 .add, .local_tee 7, .local_get 11,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_197_s35 : List WInstr := [.local_get 7, .local_get 8, .relop .i32 .eq,
  .local_tee 10, .br_if 0, .local_get 13, .i32_const 4#32, .binop .i32 .add, .local_set 14,
  .i32_const 0#32, .local_set 7, .local_get 8, .local_set 4, .loop (.empty) (wf_197_s34)]

@[expose] def wf_197_s36 : List WInstr := [.local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add, .local_tee 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4,
  .local_get 9, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_197_s37 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 13,
  .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 13, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 7, .loop (.empty) (wf_197_s36)]

@[expose] def wf_197_s38 : List WInstr := [.local_get 11, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 9, .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 6, .binop .i32 .sub, .local_tee 14, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 7, .relop .i32 .ge_u, .br_if 0, .local_get 6, .local_get 4,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_197_s39 : List WInstr := [.local_get 7, .local_get 6, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_197_s40 : List WInstr := [.local_get 16, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 12, .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_197_s41 : List WInstr := [.block (.empty) (wf_197_s39),
  .block (.empty) (wf_197_s40), .local_get 16, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 9]

@[expose] def wf_197_s42 : List WInstr := [.local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 7, .local_get 6, .binop .i32 .sub, .local_tee 16,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_197_s41), .local_get 0, .local_get 6, .local_get 9, .local_get 4,
  .local_get 9, .local_get 4, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 9, .call 303, .local_tee 6, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 6,
  .local_get 9, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 14,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_197_s43 : List WInstr := [.block (.empty) (wf_197_s38), .local_get 4,
  .local_get 7, .relop .i32 .le_u, .br_if 1, .block (.empty) (wf_197_s42), .local_get 9,
  .local_get 6, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 7,
  .relop .i32 .eq, .br_if 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_get 9,
  .binop .i32 .sub, .local_get 6, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .i32_const 4294967292#32, .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 4,
  .eqz .i32, .br_if 0, .local_get 9, .i32_const 0#32, .local_get 4, .memory_fill]

@[expose] def wf_197_s44 : List WInstr := [.block (.empty) (wf_197_s43), .local_get 0,
  .local_get 7, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_197_s45 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 14,
  .local_get 13, .local_get 4, .memory_copy]

@[expose] def wf_197_s46 : List WInstr := [.local_get 1, .local_get 13, .relop .i32 .eq,
  .br_if 0, .local_get 1, .local_get 13, .binop .i32 .sub, .local_tee 4, .call 289,
  .local_set 14, .block (.empty) (wf_197_s45), .local_get 10, .eqz .i32, .br_if 1, .br 2]

@[expose] def wf_197_s47 : List WInstr := [.block (.empty) (wf_197_s46), .i32_const 0#32,
  .local_set 14, .local_get 10, .br_if 2]

@[expose] def wf_197_s48 : List WInstr := [.local_get 4, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 14, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_tee 7, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 1#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .local_get 7, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .local_set 4, .local_get 0, .i32_const 2#32,
  .binop .i32 .add, .local_tee 0, .local_get 11, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_197_s49 : List WInstr := [.block (.empty) (wf_197_s47), .i32_const 0#32,
  .local_set 0, .local_get 8, .local_set 4, .loop (.empty) (wf_197_s48)]

@[expose] def wf_197_s50 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .eqz .i32, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨40, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 9, .block (.empty) (wf_197_s27), .local_get 4, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 13, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_197_s33), .local_get 7,
  .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 11,
  .block (.empty) (wf_197_s35), .block (.empty) (wf_197_s37), .block (.empty) (wf_197_s44),
  .block (.empty) (wf_197_s49), .local_get 14, .call 292]

@[expose] def wf_197_s51 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .i32_const 0#32, .local_set 5, .i32_const 0#32,
  .local_set 6, .i32_const 0#32, .local_set 7, .i32_const 0#32, .local_set 8,
  .loop (.empty) (wf_197_s23), .block (.empty) (wf_197_s50), .local_get 8, .eqz .i32, .br_if 0,
  .local_get 8, .call 292]

@[expose] def wf_197_s52 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 17, .i32_const 1020#32,
  .local_get 17, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 48#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 40#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_197_s51), .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_set 17, .i32_const 1020#32, .local_get 17, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_197 : WFunc where
  name := "wasm_fn_196"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32]
  body := wf_197_s52

@[expose] def wf_198_s0 : List WInstr := [.i32_const 72#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .i32_const 72#32, .memory_fill]

@[expose] def wf_198_s1 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 3,
  .local_get 4, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 4, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 0, .local_get 3, .local_get 2, .call 257, .local_get 0, .local_get 2, .call 258]

@[expose] def wf_198_s2 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 5, .i32_const 1020#32,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_198_s0), .local_get 0,
  .local_get 1, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 4, .store .i64 .w64 ⟨0, 2⟩,
  .block (.empty) (wf_198_s1), .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_set 5,
  .i32_const 1020#32, .local_get 5, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_198 : WFunc where
  name := "wasm_fn_197"
  typeIdx := 5
  locals := [.i32, .i64, .i32]
  body := wf_198_s2

@[expose] def funcsS28 : List WFunc := [wf_191, wf_192, wf_193, wf_194, wf_195, wf_196, wf_197,
  wf_198]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS28
