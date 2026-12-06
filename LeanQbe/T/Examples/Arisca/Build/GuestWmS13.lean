/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S13 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS13

open LeanQbe.T.Wasm

@[expose] def wf_91_s0 : List WInstr := [.local_get 2, .local_tee 3, .i32_const 1#32,
  .binop .i32 .shl, .local_set 2, .local_get 3, .local_get 1, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_91_s1 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 1,
  .call 292]

@[expose] def wf_91_s2 : List WInstr := [.local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨104, 2⟩, .local_get 1, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_91_s1), .local_get 0,
  .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_tee 2, .call 289, .local_tee 1,
  .store .i32 .w32 ⟨96, 2⟩, .local_get 0, .local_get 1, .local_get 2, .binop .i32 .add,
  .store .i32 .w32 ⟨104, 2⟩, .br 1]

@[expose] def wf_91_s3 : List WInstr := [.block (.empty) (wf_91_s2), .local_get 3, .eqz .i32,
  .br_if 1, .local_get 3, .i32_const 2#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_91_s4 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 255#32, .local_get 2, .memory_fill]

@[expose] def wf_91_s5 : List WInstr := [.block (.empty) (wf_91_s3), .block (.empty) (wf_91_s4),
  .local_get 0, .local_get 1, .local_get 3, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_91_s6 : List WInstr := [.local_get 3, .local_get 4, .binop .i32 .and,
  .local_tee 2, .i32_const 1#32, .binop .i32 .add, .local_set 3, .local_get 1, .local_get 2,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 2,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_91_s7 : List WInstr := [.local_get 5, .local_get 0, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .i32_const 16#32, .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor,
  .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 3, .i32_const 13#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .i32_const 3266489909#32,
  .binop .i32 .mul, .local_tee 3, .i32_const 16#32, .binop .i32 .shr_u, .local_get 3,
  .binop .i32 .xor, .local_set 3, .loop (.empty) (wf_91_s6), .local_get 2, .local_get 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 1#32, .binop .i32 .add, .local_tee 0,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_91_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 3, .local_get 5, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s,
  .local_set 6, .i32_const 0#32, .local_set 0, .loop (.empty) (wf_91_s7)]

@[expose] def wf_91_s9 : List WInstr := [.i32_const 32#32, .local_set 2,
  .loop (.empty) (wf_91_s0), .local_get 0, .local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 1, .store .i32 .w32 ⟨100, 2⟩, .block (.empty) (wf_91_s5), .local_get 0,
  .local_get 3, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4,
  .store .i32 .w32 ⟨108, 2⟩, .block (.empty) (wf_91_s8)]

@[expose] def wf_91 : WFunc where
  name := "wasm_fn_90"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_91_s9

@[expose] def wf_92_s0 : List WInstr := [.local_get 5, .local_get 6, .local_get 3,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .i32_const 16#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .xor,
  .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 7, .i32_const 13#32,
  .binop .i32 .shr_u, .local_get 7, .binop .i32 .xor, .i32_const 3266489909#32,
  .binop .i32 .mul, .local_tee 7, .i32_const 16#32, .binop .i32 .shr_u, .local_get 7,
  .binop .i32 .xor, .local_get 4, .binop .i32 .and, .local_tee 7, .binop .i32 .sub,
  .local_get 4, .binop .i32 .and, .local_get 0, .local_get 7, .binop .i32 .sub, .local_get 4,
  .binop .i32 .and, .relop .i32 .ge_u, .br_if 0, .local_get 2, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_set 5]

@[expose] def wf_92_s1 : List WInstr := [.block (.empty) (wf_92_s0), .local_get 2, .local_get 0,
  .i32_const 1#32, .binop .i32 .add, .local_get 4, .binop .i32 .and, .local_tee 0,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_92_s2 : List WInstr := [.local_get 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 0, .loop (.empty) (wf_92_s1)]

@[expose] def wf_92_s3 : List WInstr := [.local_get 6, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_92_s2), .local_get 2, .local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .br 2]

@[expose] def wf_92_s4 : List WInstr := [.local_get 3, .i32_const 28#32, .binop .i32 .mul,
  .local_set 7, .local_get 2, .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_get 4,
  .binop .i32 .and, .local_tee 0, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .block (.empty) (wf_92_s3), .local_get 0,
  .local_set 5, .local_get 3, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_92_s5 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .eq, .br_if 0,
  .local_get 2, .local_get 1, .i32_const 16#32, .binop .i32 .shr_u, .local_get 1,
  .binop .i32 .xor, .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 3, .i32_const 13#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .i32_const 3266489909#32,
  .binop .i32 .mul, .local_tee 3, .i32_const 16#32, .binop .i32 .shr_u, .local_get 3,
  .binop .i32 .xor, .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 4,
  .binop .i32 .and, .local_tee 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_set 6,
  .loop (.empty) (wf_92_s4)]

@[expose] def wf_92_s6 : List WInstr := [.block (.empty) (wf_92_s5)]

@[expose] def wf_92 : WFunc where
  name := "wasm_fn_91"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_92_s6

@[expose] def wf_93_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 3, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 4, .relop .i32 .ne, .br_if 1, .local_get 3,
  .local_set 4, .br 2]

@[expose] def wf_93_s1 : List WInstr := [.local_get 4, .local_get 3, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .relop .i32 .eq, .br_if 3, .local_get 2, .local_get 6, .i32_const 1#32, .binop .i32 .add,
  .local_get 5, .binop .i32 .and, .local_tee 6, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_93_s2 : List WInstr := [.block (.empty) (wf_93_s0), .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 4, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨108, 2⟩, .local_tee 5, .local_get 1, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 3, .i32_const 13#32, .binop .i32 .shr_u, .local_get 3,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 3, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .binop .i32 .and, .local_tee 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .loop (.empty) (wf_93_s1)]

@[expose] def wf_93_s3 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 2, .local_get 6, .i32_const 28#32, .binop .i32 .add,
  .local_set 6, .local_get 2, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_tee 3,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_93_s4 : List WInstr := [.block (.empty) (wf_93_s2), .local_get 3, .local_get 4,
  .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 2, .i32_const 0#32,
  .local_set 3, .local_get 4, .local_set 6, .loop (.empty) (wf_93_s3)]

@[expose] def wf_93_s5 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 3, .br 1]

@[expose] def wf_93_s6 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_set 3, .br 1]

@[expose] def wf_93_s7 : List WInstr := [.block (.empty) (wf_93_s5), .block (.empty) (wf_93_s6),
  .local_get 2, .i32_const 1#32, .binop .i32 .shl, .local_set 3]

@[expose] def wf_93_s8 : List WInstr := [.local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨120, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6,
  .i32_const 4294967268#32, .relop .i32 .eq, .br_if 0, .local_get 0, .i32_const 112#32,
  .binop .i32 .add, .local_set 7, .local_get 2, .i32_const 1#32, .binop .i32 .add, .local_set 5,
  .block (.empty) (wf_93_s7), .local_get 7, .local_get 3, .local_get 5, .local_get 3,
  .local_get 5, .relop .i32 .gt_u, .select, .call 94, .local_get 0,
  .load .i32 .w32 false ⟨116, 2⟩, .local_set 3]

@[expose] def wf_93_s9 : List WInstr := [.local_get 3, .i32_const 10#32, .binop .i32 .mul,
  .i32_const 10#32, .binop .i32 .add, .local_get 4, .local_get 6, .binop .i32 .sub,
  .local_tee 3, .i32_const 2#32, .binop .i32 .shr_s, .i32_const 7#32, .binop .i32 .mul,
  .relop .i32 .lt_u, .br_if 0, .local_get 0, .local_get 3, .i32_const 1#32, .binop .i32 .shr_s,
  .call 91, .br 2]

@[expose] def wf_93_s10 : List WInstr := [.local_get 3, .local_get 4, .binop .i32 .and,
  .local_tee 1, .i32_const 1#32, .binop .i32 .add, .local_set 3, .local_get 6, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_93_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_93_s9), .local_get 1, .i32_const 16#32, .binop .i32 .shr_u,
  .local_get 1, .binop .i32 .xor, .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 3,
  .i32_const 13#32, .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor,
  .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 3, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .local_set 3, .local_get 0,
  .load .i32 .w32 false ⟨108, 2⟩, .local_set 4, .loop (.empty) (wf_93_s10), .local_get 1,
  .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_93_s12 : List WInstr := [.block (.empty) (wf_93_s11), .local_get 3,
  .i32_const 17#32, .relop .i32 .lt_u, .br_if 0, .local_get 0, .local_get 3, .i32_const 1#32,
  .binop .i32 .shl, .call 91]

@[expose] def wf_93_s13 : List WInstr := [.block (.empty) (wf_93_s4), .local_get 0,
  .load .i32 .w32 false ⟨116, 2⟩, .local_tee 3, .local_get 4, .binop .i32 .sub, .local_tee 6,
  .i32_const 28#32, .binop .i32 .div_s, .local_set 2, .block (.empty) (wf_93_s8), .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 3, .i32_const 12#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 20#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨116, 2⟩, .i32_const 28#32,
  .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨116, 2⟩, .local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨112, 2⟩, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s,
  .local_set 3, .block (.empty) (wf_93_s12), .local_get 0, .load .i32 .w32 false ⟨116, 2⟩,
  .i32_const 4294967268#32, .binop .i32 .add, .return_]

@[expose] def wf_93_s14 : List WInstr := [.block (.empty) (wf_93_s13), .local_get 4,
  .local_get 3, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add]

@[expose] def wf_93 : WFunc where
  name := "wasm_fn_92"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_93_s14

@[expose] def wf_94_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 6,
  .br 1]

@[expose] def wf_94_s1 : List WInstr := [.block (.empty) (wf_94_s0), .local_get 1,
  .i32_const 28#32, .binop .i32 .mul, .call 289, .local_set 6]

@[expose] def wf_94_s2 : List WInstr := [.local_get 9, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 10, .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_94_s3 : List WInstr := [.block (.empty) (wf_94_s2), .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_94_s4 : List WInstr := [.local_get 6, .local_get 3, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 3, .binop .i32 .add,
  .local_tee 7, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .i32_const 8#32, .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9,
  .local_get 2, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 12#32, .binop .i32 .add, .local_set 10, .local_get 7,
  .i32_const 12#32, .binop .i32 .add, .local_set 11, .block (.empty) (wf_94_s3), .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .local_set 3, .local_get 5, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_94_s5 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 3, .loop (.empty) (wf_94_s4)]

@[expose] def wf_94_s6 : List WInstr := [.local_get 2, .i32_const 8#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i32_const 12#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7,
  .eqz .i32, .br_if 0, .local_get 7, .call 292]

@[expose] def wf_94_s7 : List WInstr := [.block (.empty) (wf_94_s6), .local_get 2,
  .i32_const 28#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_94_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_94_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2]

@[expose] def wf_94_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_94_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_tee 4, .i32_const 28#32, .binop .i32 .div_s, .local_set 5, .block (.empty) (wf_94_s1),
  .block (.empty) (wf_94_s5), .block (.empty) (wf_94_s8), .block (.empty) (wf_94_s9),
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .local_get 4,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_94 : WFunc where
  name := "wasm_fn_93"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_94_s10

@[expose] def wf_95_s0 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 2, .relop .i32 .eq, .br_if 2, .local_get 8, .i32_const 28#32, .binop .i32 .add,
  .local_set 8, .local_get 7, .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_tee 5,
  .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_95_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .local_tee 5, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .local_tee 6, .relop .i32 .eq, .br_if 2, .local_get 5,
  .local_get 6, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 7,
  .i32_const 0#32, .local_set 5, .local_get 6, .local_set 8, .loop (.empty) (wf_95_s0)]

@[expose] def wf_95_s2 : List WInstr := [.local_get 6, .local_get 5, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 2,
  .relop .i32 .eq, .br_if 1, .local_get 3, .local_get 8, .i32_const 1#32, .binop .i32 .add,
  .local_get 7, .binop .i32 .and, .local_tee 8, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_95_s3 : List WInstr := [.block (.empty) (wf_95_s1), .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨108, 2⟩, .local_tee 7, .local_get 2, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 2, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 5, .i32_const 13#32, .binop .i32 .shr_u, .local_get 5,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 5, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 5, .binop .i32 .xor, .binop .i32 .and, .local_tee 8,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .local_get 1,
  .load .i32 .w32 false ⟨112, 2⟩, .local_set 6, .loop (.empty) (wf_95_s2)]

@[expose] def wf_95_s4 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .eq, .br_if 0,
  .local_get 1, .local_get 2, .call 92, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩,
  .local_set 6]

@[expose] def wf_95_s5 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 3, .i32_const 2#32, .relop .i32 .gt_u, .br_if 0, .local_get 8,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 12, .br 1]

@[expose] def wf_95_s6 : List WInstr := [.block (.empty) (wf_95_s5), .local_get 8,
  .i32_const 8#32, .binop .i32 .add, .local_tee 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .i32_const 0#32, .local_set 12, .local_get 2, .i32_const 16#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_95_s7 : List WInstr := [.local_get 8, .local_get 5, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨8, 2⟩,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .local_get 6, .local_set 7, .local_get 8,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7]

@[expose] def wf_95_s8 : List WInstr := [.local_get 7, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .local_get 2, .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨12, 2⟩,
  .local_get 8, .i32_const 20#32, .binop .i32 .add, .local_get 2, .i32_const 20#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_95_s9 : List WInstr := [.block (.empty) (wf_95_s8), .local_get 8, .local_get 2,
  .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 8, .local_get 2,
  .load .i32 .w32 false ⟨20, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_tee 8, .i32_const 16#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_95_s10 : List WInstr := [.local_get 7, .local_get 8, .i32_const 1#32,
  .binop .i32 .add, .local_get 15, .binop .i32 .and, .local_tee 8, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 2, .local_get 16, .local_get 2,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_95_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 16, .local_get 2, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_95_s10)]

@[expose] def wf_95_s12 : List WInstr := [.local_get 5, .local_get 1,
  .load .i32 .w32 false ⟨116, 2⟩, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩, .local_tee 8,
  .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 2, .relop .i32 .eq, .br_if 0, .local_get 8, .local_get 2,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .local_set 7, .block (.empty) (wf_95_s7),
  .local_get 8, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 8, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7, .store .i32 .w32 ⟨8, 2⟩,
  .block (.empty) (wf_95_s9), .local_get 1, .load .i32 .w32 false ⟨96, 2⟩, .local_tee 7,
  .local_get 1, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .eq, .br_if 0, .local_get 7,
  .local_get 1, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 15, .local_get 6, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 6, .binop .i32 .xor, .i32_const 2246822507#32,
  .binop .i32 .mul, .local_tee 8, .i32_const 13#32, .binop .i32 .shr_u, .local_get 8,
  .binop .i32 .xor, .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 8, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 8, .binop .i32 .xor, .binop .i32 .and, .local_tee 8,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_95_s11), .local_get 4]

@[expose] def wf_95_s13 : List WInstr := [.local_get 5, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_95_s14 : List WInstr :=
  wf_95_s12 ++ wf_95_s13

@[expose] def wf_95_s15 : List WInstr := [.local_get 5, .i32_const 4294967276#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0, .local_get 5, .i32_const 4294967280#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_95_s16 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .eq, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨116, 2⟩, .local_get 1, .load .i32 .w32 false ⟨112, 2⟩,
  .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .i32_const 8#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 1, .i32_const 0#32, .store .i32 .w32 ⟨108, 2⟩, .local_get 1,
  .local_get 5, .store .i32 .w32 ⟨100, 2⟩]

@[expose] def wf_95_s17 : List WInstr := [.local_get 3, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 0, .local_get 12, .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_95_s18 : List WInstr := [.block (.empty) (wf_95_s3),
  .block (.empty) (wf_95_s4), .local_get 6, .local_get 5, .i32_const 28#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨20, 2⟩, .local_set 9, .local_get 8,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 10, .local_get 8, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 11, .block (.empty) (wf_95_s6), .local_get 8, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 13, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 14,
  .block (.empty) (wf_95_s14), .local_get 1, .local_get 1, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 5, .i32_const 4294967268#32, .binop .i32 .add, .store .i32 .w32 ⟨116, 2⟩,
  .block (.empty) (wf_95_s15), .block (.empty) (wf_95_s16), .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 3, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 13, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 14, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_95_s17), .local_get 0, .local_get 9, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 0, .local_get 10, .store .i32 .w32 ⟨16, 2⟩, .local_get 0, .local_get 11,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨28, 0⟩, .return_]

@[expose] def wf_95_s19 : List WInstr := [.block (.empty) (wf_95_s18), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨28, 0⟩]

@[expose] def wf_95 : WFunc where
  name := "wasm_fn_94"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_95_s19

@[expose] def wf_96_s0 : List WInstr := [.local_get 1, .i32_const 10#32, .binop .i32 .mul,
  .i32_const 10#32, .binop .i32 .add, .local_get 4, .local_get 3, .binop .i32 .sub,
  .local_tee 1, .i32_const 2#32, .binop .i32 .shr_s, .i32_const 7#32, .binop .i32 .mul,
  .relop .i32 .lt_u, .br_if 0, .local_get 0, .local_get 1, .i32_const 1#32, .binop .i32 .shr_s,
  .call 91, .return_]

@[expose] def wf_96_s1 : List WInstr := [.local_get 1, .local_get 4, .binop .i32 .and,
  .local_tee 0, .i32_const 1#32, .binop .i32 .add, .local_set 1, .local_get 3, .local_get 0,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 0,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_96_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_96_s0), .local_get 2, .i32_const 16#32, .binop .i32 .shr_u,
  .local_get 2, .binop .i32 .xor, .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 1,
  .i32_const 13#32, .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor,
  .i32_const 3266489909#32, .binop .i32 .mul, .local_tee 1, .i32_const 16#32,
  .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor, .local_set 1, .local_get 0,
  .load .i32 .w32 false ⟨108, 2⟩, .local_set 4, .loop (.empty) (wf_96_s1), .local_get 0,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .return_]

@[expose] def wf_96_s3 : List WInstr := [.local_get 1, .i32_const 17#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 0, .local_get 1, .i32_const 1#32, .binop .i32 .shl, .call 91]

@[expose] def wf_96_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_set 3, .local_get 0,
  .load .i32 .w32 false ⟨116, 2⟩, .local_set 4, .local_get 0, .i32_const 112#32,
  .binop .i32 .add, .local_get 1, .call 97, .local_get 4, .local_get 3, .binop .i32 .sub,
  .i32_const 28#32, .binop .i32 .div_s, .local_set 5, .local_get 0,
  .load .i32 .w32 false ⟨116, 2⟩, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩,
  .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s, .local_set 1,
  .block (.empty) (wf_96_s2), .block (.empty) (wf_96_s3)]

@[expose] def wf_96 : WFunc where
  name := "wasm_fn_95"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32]
  body := wf_96_s4

@[expose] def wf_97_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 7, .i32_const 2#32, .relop .i32 .gt_u, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨24, 2⟩, .local_set 8, .local_get 3, .local_set 9, .br 1]

@[expose] def wf_97_s1 : List WInstr := [.block (.empty) (wf_97_s0), .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .local_tee 3, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .i32_const 0#32, .local_set 8, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 9]

@[expose] def wf_97_s2 : List WInstr := [.local_get 3, .local_get 1, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_97_s3 : List WInstr := [.local_get 12, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_97_s4 : List WInstr := [.block (.empty) (wf_97_s2), .block (.empty) (wf_97_s3),
  .local_get 13, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_97_s5 : List WInstr := [.local_get 9, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .i32_const 1#32, .binop .i32 .add, .local_tee 11, .local_get 3,
  .local_get 1, .binop .i32 .sub, .local_tee 12, .i32_const 28#32, .binop .i32 .div_s,
  .local_tee 13, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_97_s4), .local_get 0,
  .local_get 1, .local_get 11, .local_get 1, .local_get 11, .relop .i32 .gt_u, .select,
  .call 94, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 9]

@[expose] def wf_97_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 5, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 6, .block (.empty) (wf_97_s1), .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 10, .block (.empty) (wf_97_s5), .local_get 9, .i64_const 0#64,
  .store .i64 .w64 ⟨12, 2⟩, .local_get 9, .i32_const 20#32, .binop .i32 .add, .local_tee 1,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 9, .local_get 7, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 9, .local_get 10, .store .i32 .w32 ⟨4, 2⟩, .local_get 9, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 6, .store .i32 .w32 ⟨12, 2⟩, .local_get 9,
  .local_get 5, .store .i32 .w32 ⟨16, 2⟩, .local_get 1, .local_get 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 2#32, .relop .i32 .gt_u, .br_if 1, .local_get 9, .local_get 8,
  .store .i32 .w32 ⟨24, 2⟩, .br 1]

@[expose] def wf_97_s7 : List WInstr := [.local_get 9, .i32_const 2#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 12#32, .binop .i32 .add, .local_tee 3, .local_get 1,
  .i32_const 12#32, .binop .i32 .add, .local_tee 1, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_get 1,
  .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .br 1]

@[expose] def wf_97_s8 : List WInstr := [.block (.empty) (wf_97_s6), .local_get 3, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 9,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 2, .local_get 3, .i32_const 20#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨12, 2⟩, .local_get 3, .local_get 2, .store .i32 .w32 ⟨4, 2⟩, .local_get 3,
  .local_get 9, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_97_s7), .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .local_get 1, .i32_const 8#32,
  .binop .i32 .add, .local_tee 1, .i32_const 16#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_97_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .block (.empty) (wf_97_s8), .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 28#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_97 : WFunc where
  name := "wasm_fn_96"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_97_s9

@[expose] def wf_98_s0 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .relop .i32 .eq, .br_if 3, .local_get 4, .i32_const 28#32, .binop .i32 .add,
  .local_set 4, .local_get 2, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_tee 3,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_98_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_tee 0, .relop .i32 .eq,
  .br_if 0, .local_get 3, .local_get 0, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s,
  .local_set 2, .i32_const 0#32, .local_set 3, .local_get 0, .local_set 4,
  .loop (.empty) (wf_98_s0)]

@[expose] def wf_98_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨96, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨100, 2⟩, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_98_s1), .i32_const 0#32, .return_]

@[expose] def wf_98_s3 : List WInstr := [.local_get 0, .local_get 3, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .relop .i32 .eq, .br_if 1, .local_get 2, .local_get 4, .i32_const 1#32, .binop .i32 .add,
  .local_get 6, .binop .i32 .and, .local_tee 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_98_s4 : List WInstr := [.block (.empty) (wf_98_s2), .i32_const 0#32,
  .local_set 5, .local_get 2, .local_get 0, .load .i32 .w32 false ⟨108, 2⟩, .local_tee 6,
  .local_get 1, .i32_const 16#32, .binop .i32 .shr_u, .local_get 1, .binop .i32 .xor,
  .i32_const 2246822507#32, .binop .i32 .mul, .local_tee 3, .i32_const 13#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .i32_const 3266489909#32,
  .binop .i32 .mul, .local_tee 3, .i32_const 16#32, .binop .i32 .shr_u, .local_get 3,
  .binop .i32 .xor, .binop .i32 .and, .local_tee 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 1, .local_get 0, .load .i32 .w32 false ⟨112, 2⟩, .local_set 0,
  .loop (.empty) (wf_98_s3)]

@[expose] def wf_98_s5 : List WInstr := [.block (.empty) (wf_98_s4), .local_get 0, .local_get 3,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 0#32, .relop .i32 .ne, .local_set 5]

@[expose] def wf_98_s6 : List WInstr := [.block (.empty) (wf_98_s5), .local_get 5]

@[expose] def wf_98 : WFunc where
  name := "wasm_fn_97"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_98_s6

@[expose] def funcsS13 : List WFunc := [wf_91, wf_92, wf_93, wf_94, wf_95, wf_96, wf_97, wf_98]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS13
