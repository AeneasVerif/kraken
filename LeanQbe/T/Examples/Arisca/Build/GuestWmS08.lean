/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S08 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS08

open LeanQbe.T.Wasm

@[expose] def wf_56_s0 : List WInstr := [.i32_const 0#32, .local_get 0, .local_get 7,
  .local_get 10, .binop .i32 .or, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u,
  .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub, .i32_const 8#32, .binop .i32 .and,
  .i32_const 0#32, .local_get 0, .local_get 7, .i32_const 255#32, .binop .i32 .and,
  .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .and, .i32_const 0#32, .local_get 0, .local_get 10, .i32_const 255#32,
  .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub,
  .i32_const 4#32, .binop .i32 .and, .local_get 0, .i32_const 1#32, .binop .i32 .and,
  .binop .i32 .or, .binop .i32 .or, .binop .i32 .or, .local_tee 7, .i32_const 4294967290#32,
  .binop .i32 .add, .br_table [1, 2, 2, 0] 2]

@[expose] def wf_56_s1 : List WInstr := [.block (.empty) (wf_56_s0), .i32_const 1#32,
  .local_set 3]

@[expose] def wf_56_s2 : List WInstr := [.local_get 8, .i32_const 4294967290#32,
  .binop .i32 .add, .br_table [1, 2, 2, 0] 2]

@[expose] def wf_56_s3 : List WInstr := [.block (.empty) (wf_56_s2), .local_get 3,
  .i32_const 2#32, .binop .i32 .or, .local_set 3]

@[expose] def wf_56_s4 : List WInstr := [.local_get 13, .i32_const 4294967290#32,
  .binop .i32 .add, .br_table [1, 2, 2, 0] 2]

@[expose] def wf_56_s5 : List WInstr := [.block (.empty) (wf_56_s4), .local_get 3,
  .i32_const 4#32, .binop .i32 .or, .local_set 3]

@[expose] def wf_56_s6 : List WInstr := [.local_get 14, .i32_const 4294967290#32,
  .binop .i32 .add, .br_table [1, 2, 2, 0] 2]

@[expose] def wf_56_s7 : List WInstr := [.block (.empty) (wf_56_s6), .local_get 3,
  .i32_const 8#32, .binop .i32 .or, .local_set 3]

@[expose] def wf_56_s8 : List WInstr := [.local_get 0, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_56_s9 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_56_s10 : List WInstr := [.block (.empty) (wf_56_s8),
  .block (.empty) (wf_56_s9), .local_get 12, .i32_const 1#32, .binop .i32 .shl, .local_set 0]

@[expose] def wf_56_s11 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub,
  .local_tee 1, .i32_const 10#32, .binop .i32 .div_s, .local_set 12, .local_get 1,
  .i32_const 4294967286#32, .relop .i32 .eq, .br_if 0, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_set 15, .block (.empty) (wf_56_s10), .local_get 2, .local_get 5,
  .local_get 0, .local_get 15, .local_get 0, .local_get 15, .relop .i32 .gt_u, .select,
  .i32_const 10#32, .binop .i32 .mul, .local_tee 12, .call 303, .local_tee 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 0, .local_get 12, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_get 0, .local_get 1, .binop .i32 .add,
  .local_tee 0, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_56_s12 : List WInstr := [.block (.empty) (wf_56_s1),
  .block (.empty) (wf_56_s3), .block (.empty) (wf_56_s5), .block (.empty) (wf_56_s7),
  .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor,
  .i32_const 5#32, .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 3, .i32_const 2#32,
  .binop .i32 .shr_u, .local_get 3, .binop .i32 .xor, .i32_const 3#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 3, .i32_const 15#32, .binop .i32 .xor, .local_get 3,
  .local_get 3, .i32_const 1#32, .binop .i32 .and, .local_tee 10, .select, .local_set 3,
  .block (.empty) (wf_56_s11), .local_get 0, .local_get 3, .store .i32 .w8 ⟨5, 0⟩, .local_get 0,
  .local_get 9, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 6, .store .i32 .w8 ⟨3, 0⟩,
  .local_get 0, .local_get 11, .store .i32 .w8 ⟨2, 0⟩, .local_get 0, .local_get 4,
  .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 10, .store .i32 .w8 ⟨9, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨8, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w16 ⟨6, 0⟩, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 10#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_56_s13 : List WInstr := [.local_get 7, .local_get 15, .local_get 12,
  .local_get 3, .select, .i32_const 255#32, .binop .i32 .and, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 0, .local_get 7, .local_get 1, .i32_const 255#32,
  .binop .i32 .and, .relop .i32 .ne, .br_if 1]

@[expose] def wf_56_s14 : List WInstr := [.local_get 8, .local_get 3, .relop .i32 .eq, .br_if 0,
  .local_get 8, .local_get 1, .i32_const 255#32, .binop .i32 .and, .relop .i32 .eq, .br_if 1,
  .br 2]

@[expose] def wf_56_s15 : List WInstr := [.block (.empty) (wf_56_s14), .local_get 0,
  .i32_const 2#32, .binop .i32 .or, .local_set 0]

@[expose] def wf_56_s16 : List WInstr := [.local_get 13, .local_get 3, .relop .i32 .eq,
  .br_if 0, .local_get 13, .local_get 1, .i32_const 255#32, .binop .i32 .and, .relop .i32 .eq,
  .br_if 1, .br 2]

@[expose] def wf_56_s17 : List WInstr := [.block (.empty) (wf_56_s16), .local_get 0,
  .i32_const 4#32, .binop .i32 .or, .local_set 0]

@[expose] def wf_56_s18 : List WInstr := [.local_get 14, .local_get 3, .relop .i32 .eq,
  .br_if 0, .local_get 14, .local_get 1, .i32_const 255#32, .binop .i32 .and, .relop .i32 .eq,
  .br_if 1, .br 2]

@[expose] def wf_56_s19 : List WInstr := [.block (.empty) (wf_56_s18), .local_get 0,
  .i32_const 8#32, .binop .i32 .or, .local_set 0]

@[expose] def wf_56_s20 : List WInstr := [.local_get 0, .local_get 22, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_56_s21 : List WInstr := [.local_get 23, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 24, .i32_const 1#32, .binop .i32 .shr_u, .local_get 24, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_56_s22 : List WInstr := [.block (.empty) (wf_56_s20),
  .block (.empty) (wf_56_s21), .local_get 24, .i32_const 1#32, .binop .i32 .shl, .local_set 0]

@[expose] def wf_56_s23 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 0, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 22, .binop .i32 .sub,
  .local_tee 23, .i32_const 10#32, .binop .i32 .div_s, .local_set 24, .local_get 23,
  .i32_const 4294967286#32, .relop .i32 .eq, .br_if 0, .local_get 24, .i32_const 1#32,
  .binop .i32 .add, .local_set 25, .block (.empty) (wf_56_s22), .local_get 2, .local_get 22,
  .local_get 0, .local_get 25, .local_get 0, .local_get 25, .relop .i32 .gt_u, .select,
  .i32_const 10#32, .binop .i32 .mul, .local_tee 24, .call 303, .local_tee 0,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 0, .local_get 24, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_get 0, .local_get 23, .binop .i32 .add,
  .local_tee 0, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_56_s24 : List WInstr := [.block (.empty) (wf_56_s13),
  .block (.empty) (wf_56_s15), .block (.empty) (wf_56_s17), .block (.empty) (wf_56_s19),
  .local_get 0, .i32_const 1#32, .binop .i32 .shr_u, .local_get 0, .binop .i32 .xor,
  .i32_const 5#32, .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 0, .i32_const 2#32,
  .binop .i32 .shr_u, .local_get 0, .binop .i32 .xor, .i32_const 3#32, .binop .i32 .and,
  .eqz .i32, .br_if 0, .local_get 0, .i32_const 15#32, .binop .i32 .xor, .local_get 0,
  .local_get 0, .i32_const 1#32, .binop .i32 .and, .local_tee 3, .select, .local_set 1,
  .block (.empty) (wf_56_s23), .local_get 0, .local_get 1, .store .i32 .w8 ⟨5, 0⟩, .local_get 0,
  .local_get 9, .store .i32 .w8 ⟨4, 0⟩, .local_get 0, .local_get 6, .store .i32 .w8 ⟨3, 0⟩,
  .local_get 0, .local_get 11, .store .i32 .w8 ⟨2, 0⟩, .local_get 0, .local_get 4,
  .store .i32 .w8 ⟨1, 0⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .local_get 5, .store .i32 .w8 ⟨9, 0⟩, .local_get 0, .local_get 19, .store .i32 .w8 ⟨8, 0⟩,
  .local_get 0, .local_get 16, .store .i32 .w8 ⟨7, 0⟩, .local_get 0, .local_get 3,
  .store .i32 .w8 ⟨6, 0⟩, .local_get 2, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 10#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_56_s25 : List WInstr := [.local_get 20, .local_get 21, .local_get 10,
  .i32_const 1#32, .binop .i32 .and, .local_tee 3, .select, .local_set 1, .i32_const 1#32,
  .local_set 0, .block (.empty) (wf_56_s24), .i32_const 1#32, .local_set 5, .local_get 10,
  .i32_const 1#32, .binop .i32 .and, .local_set 0, .i32_const 0#32, .local_set 10, .local_get 0,
  .br_if 0]

@[expose] def wf_56_s26 : List WInstr := [.i32_const 1#32, .local_get 19, .i32_const 1#32,
  .binop .i32 .shl, .local_get 16, .binop .i32 .or, .local_tee 0, .binop .i32 .shl,
  .local_tee 12, .i32_const 15#32, .binop .i32 .xor, .local_set 15, .i32_const 1#32,
  .local_get 0, .i32_const 3#32, .binop .i32 .xor, .binop .i32 .shl, .local_tee 20,
  .i32_const 15#32, .binop .i32 .xor, .local_set 21, .i32_const 0#32, .local_set 5,
  .i32_const 1#32, .local_set 10, .loop (.empty) (wf_56_s25), .i32_const 1#32, .local_set 19,
  .local_get 18, .i32_const 1#32, .binop .i32 .and, .local_set 0, .i32_const 0#32,
  .local_set 18, .local_get 0, .br_if 0]

@[expose] def wf_56_s27 : List WInstr := [.i32_const 1#32, .local_set 18, .i32_const 0#32,
  .local_set 19, .loop (.empty) (wf_56_s26), .i32_const 1#32, .local_set 16, .local_get 17,
  .i32_const 1#32, .binop .i32 .and, .local_set 0, .i32_const 0#32, .local_set 17, .local_get 0,
  .br_if 0]

@[expose] def wf_56_s28 : List WInstr := [.i32_const 0#32, .local_set 3, .i32_const 0#32,
  .local_get 0, .i32_const 1#32, .local_get 1, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 4,
  .binop .i32 .shl, .local_tee 5, .i32_const 1#32, .local_get 1, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 6, .binop .i32 .shl, .local_tee 7, .binop .i32 .or, .local_tee 8, .i32_const 1#32,
  .local_get 1, .load .i32 .w8 false ⟨3, 0⟩, .local_tee 9, .binop .i32 .shl, .local_tee 10,
  .binop .i32 .or, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .sub, .i32_const 8#32, .binop .i32 .and, .i32_const 0#32,
  .local_get 0, .local_get 8, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u,
  .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .and,
  .i32_const 0#32, .local_get 0, .local_get 5, .local_get 10, .binop .i32 .or,
  .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and,
  .binop .i32 .sub, .i32_const 4#32, .binop .i32 .and, .local_get 0, .local_get 5,
  .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and,
  .binop .i32 .or, .binop .i32 .or, .binop .i32 .or, .local_set 8, .i32_const 0#32,
  .local_get 0, .i32_const 1#32, .local_get 1, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 11,
  .binop .i32 .shl, .local_tee 1, .local_get 7, .binop .i32 .or, .local_tee 12, .local_get 10]

@[expose] def wf_56_s29 : List WInstr := [.binop .i32 .or, .i32_const 255#32, .binop .i32 .and,
  .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub, .i32_const 8#32,
  .binop .i32 .and, .i32_const 0#32, .local_get 0, .local_get 12, .i32_const 255#32,
  .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .and, .i32_const 0#32, .local_get 0, .local_get 1, .local_get 10,
  .binop .i32 .or, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .sub, .i32_const 4#32, .binop .i32 .and, .local_get 0,
  .local_get 1, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .or, .binop .i32 .or, .binop .i32 .or, .local_set 13,
  .i32_const 0#32, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .or, .local_tee 1,
  .local_get 7, .binop .i32 .or, .local_tee 5, .local_get 10, .binop .i32 .or,
  .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32, .binop .i32 .and,
  .binop .i32 .sub, .i32_const 8#32, .binop .i32 .and, .i32_const 0#32, .local_get 0,
  .local_get 5, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .and, .i32_const 0#32,
  .local_get 0, .local_get 1, .local_get 10, .binop .i32 .or, .i32_const 255#32]

@[expose] def wf_56_s30 : List WInstr := [.binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .sub, .i32_const 4#32, .binop .i32 .and, .local_get 0,
  .local_get 1, .i32_const 255#32, .binop .i32 .and, .binop .i32 .shr_u, .i32_const 1#32,
  .binop .i32 .and, .binop .i32 .or, .binop .i32 .or, .binop .i32 .or, .local_set 14,
  .block (.empty) (wf_56_s12), .i32_const 0#32, .local_set 16, .i32_const 1#32, .local_set 17,
  .loop (.empty) (wf_56_s27)]

@[expose] def wf_56_s31 : List WInstr :=
  wf_56_s28 ++ wf_56_s29 ++ wf_56_s30

@[expose] def wf_56 : WFunc where
  name := "wasm_fn_55"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_56_s31

@[expose] def wf_57_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 6,
  .local_get 3, .local_set 7, .br 1]

@[expose] def wf_57_s1 : List WInstr := [.block (.empty) (wf_57_s0), .local_get 1,
  .i32_const 40#32, .binop .i32 .mul, .call 289, .local_set 6, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7]

@[expose] def wf_57_s2 : List WInstr := [.local_get 6, .local_get 8, .binop .i32 .add,
  .local_tee 2, .local_get 7, .local_get 8, .binop .i32 .add, .local_tee 3,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_tee 9,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_tee 9, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_tee 10, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 24#32, .binop .i32 .add, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_tee 11, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 11, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 28#32, .binop .i32 .add, .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .local_tee 9, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_tee 10, .load .i32 .w32 false ⟨0, 2⟩]

@[expose] def wf_57_s3 : List WInstr := [.store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 36#32, .binop .i32 .add, .local_get 3, .i32_const 36#32, .binop .i32 .add,
  .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8,
  .i32_const 40#32, .binop .i32 .add, .local_set 8, .local_get 5, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_57_s4 : List WInstr :=
  wf_57_s2 ++ wf_57_s3

@[expose] def wf_57_s5 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 8, .loop (.empty) (wf_57_s4)]

@[expose] def wf_57_s6 : List WInstr := [.local_get 7, .i32_const 28#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_57_s7 : List WInstr := [.local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_57_s8 : List WInstr := [.local_get 7, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32, .br_if 0, .local_get 3, .call 292]

@[expose] def wf_57_s9 : List WInstr := [.block (.empty) (wf_57_s6), .block (.empty) (wf_57_s7),
  .block (.empty) (wf_57_s8), .local_get 7, .i32_const 40#32, .binop .i32 .add, .local_tee 7,
  .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_57_s10 : List WInstr := [.local_get 7, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_57_s9), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7]

@[expose] def wf_57_s11 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_57_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub,
  .local_tee 4, .i32_const 40#32, .binop .i32 .div_s, .local_set 5, .block (.empty) (wf_57_s1),
  .block (.empty) (wf_57_s5), .block (.empty) (wf_57_s10), .block (.empty) (wf_57_s11),
  .local_get 0, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 6, .local_get 4,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 1,
  .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_57 : WFunc where
  name := "wasm_fn_56"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_57_s12

@[expose] def wf_58_s0 : List WInstr := [.local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_tee 6, .i64_const 1#64, .binop .i64 .and, .eqz .i64, .br_if 0, .local_get 6,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 7, .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 8, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 9, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_set 10, .br 1]

@[expose] def wf_58_s1 : List WInstr := [.block (.empty) (wf_58_s0), .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 8, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 9, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩, .local_set 10, .local_get 6,
  .local_set 7]

@[expose] def wf_58_s2 : List WInstr := [.local_get 4, .local_get 3, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_58_s3 : List WInstr := [.local_get 13, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_58_s4 : List WInstr := [.block (.empty) (wf_58_s2), .block (.empty) (wf_58_s3),
  .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_58_s5 : List WInstr := [.local_get 1, .local_get 4, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 3, .binop .i32 .sub, .local_tee 13, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 13, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 15,
  .i32_const 1#32, .binop .i32 .add, .local_set 1, .block (.empty) (wf_58_s4), .local_get 2,
  .local_get 3, .local_get 4, .local_get 1, .local_get 4, .local_get 1, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 1, .call 303, .local_tee 3,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 3, .local_get 1, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 13, .binop .i32 .add,
  .local_set 1]

@[expose] def wf_58_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .i32_const 4294967294#32, .binop .i32 .and,
  .local_get 14, .local_get 11, .binop .i32 .xor, .i32_const 1#32, .binop .i32 .and,
  .binop .i32 .or, .local_set 14, .block (.empty) (wf_58_s5), .local_get 1, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .load .i32 .w32 false ⟨60, 2⟩,
  .local_get 5, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0, .br 3]

@[expose] def wf_58_s7 : List WInstr := [.local_get 13, .local_get 1, .i32_const 5#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .load .i64 .w64 false ⟨0, 3⟩, .local_get 7,
  .relop .i64 .ne, .br_if 0, .local_get 14, .load .i64 .w64 false ⟨8, 3⟩, .local_get 10,
  .relop .i64 .ne, .br_if 0, .local_get 14, .load .i64 .w64 false ⟨16, 3⟩, .local_get 9,
  .relop .i64 .ne, .br_if 0, .local_get 14, .load .i64 .w64 false ⟨24, 3⟩, .local_get 8,
  .relop .i64 .ne, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 2, .local_get 2,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 4, .local_get 6, .wrap_i64, .local_set 11,
  .local_get 3, .local_set 1, .loop (.empty) (wf_58_s6)]

@[expose] def wf_58_s8 : List WInstr := [.block (.empty) (wf_58_s7), .local_get 4, .local_get 5,
  .i32_const 1#32, .binop .i32 .add, .local_get 11, .binop .i32 .and, .local_tee 5,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_58_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_58_s1), .local_get 4, .local_get 5, .local_get 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 11, .local_get 10, .i64_const 11400714819323198485#64,
  .binop .i64 .mul, .local_get 9, .i64_const 13787848793156543929#64, .binop .i64 .mul,
  .binop .i64 .xor, .local_get 8, .i64_const 10723151780598845931#64, .binop .i64 .mul,
  .binop .i64 .xor, .local_get 7, .binop .i64 .xor, .local_tee 12, .i64_const 30#64,
  .binop .i64 .shr_u, .local_get 12, .binop .i64 .xor, .i64_const 13787848793156543929#64,
  .binop .i64 .mul, .local_tee 12, .i64_const 31#64, .binop .i64 .shr_u, .local_get 12,
  .binop .i64 .xor, .wrap_i64, .binop .i32 .and, .local_tee 5, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 13, .loop (.empty) (wf_58_s8)]

@[expose] def wf_58_s10 : List WInstr := [.local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_58_s9)]

@[expose] def wf_58 : WFunc where
  name := "wasm_fn_57"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i32, .i64, .i32, .i32, .i32]
  body := wf_58_s10

@[expose] def wf_59_s0 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_59_s1 : List WInstr := [.local_get 9, .local_get 5,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 7, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_59_s0), .local_get 5, .local_get 9, .call 289, .local_tee 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 7, .local_get 9, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_59_s2 : List WInstr := [.local_get 9, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 0#32, .local_get 9, .memory_fill]

@[expose] def wf_59_s3 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .binop .i32 .sub,
  .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub, .local_tee 9, .relop .i32 .ge_u, .br_if 0,
  .local_get 5, .local_get 7, .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_59_s1),
  .block (.empty) (wf_59_s2), .i32_const 1#32, .local_set 10, .local_get 5, .i32_const 1#32,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 5, .local_get 7, .local_get 9, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_59_s4 : List WInstr := [.local_get 7, .local_get 6, .relop .i32 .eq, .br_if 0,
  .local_get 8, .i32_const 4294967292#32, .binop .i32 .add, .i32_const 4294967292#32,
  .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 9, .eqz .i32, .br_if 0,
  .local_get 7, .i32_const 0#32, .local_get 9, .memory_fill]

@[expose] def wf_59_s5 : List WInstr := [.block (.empty) (wf_59_s3), .local_get 5, .local_get 5,
  .load .i32 .w32 false ⟨24, 2⟩, .i32_const 1#32, .binop .i32 .add, .local_tee 10,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 10, .br_if 0, .block (.empty) (wf_59_s4),
  .i32_const 1#32, .local_set 10, .local_get 5, .i32_const 1#32, .store .i32 .w32 ⟨24, 2⟩]

@[expose] def wf_59_s6 : List WInstr := [.local_get 6, .local_get 5,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 5, .local_get 6,
  .i32_const 32#32, .call 303, .local_tee 6, .store .i32 .w32 ⟨12, 2⟩, .local_get 5,
  .local_get 6, .i32_const 32#32, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_59_s7 : List WInstr := [.local_get 14, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 20, .br 1]

@[expose] def wf_59_s8 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 20, .i32_const 1#32, .binop .i32 .shr_u, .local_get 20, .binop .i32 .add,
  .local_set 20, .br 1]

@[expose] def wf_59_s9 : List WInstr := [.block (.empty) (wf_59_s7), .block (.empty) (wf_59_s8),
  .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_set 20]

@[expose] def wf_59_s10 : List WInstr := [.local_get 15, .local_get 14, .relop .i32 .ne,
  .br_if 0, .local_get 14, .local_get 13, .binop .i32 .sub, .local_tee 6,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 20, .i32_const 1#32, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_59_s9), .local_get 13, .local_get 20, .local_get 8, .local_get 20,
  .local_get 8, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 8,
  .call 303, .local_tee 13, .local_get 8, .binop .i32 .add, .local_set 14, .local_get 13,
  .local_get 6, .binop .i32 .add, .local_set 15]

@[expose] def wf_59_s11 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 7, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_59_s10), .local_get 15, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 15, .i32_const 4#32, .binop .i32 .add, .local_set 15]

@[expose] def wf_59_s12 : List WInstr := [.local_get 12, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_59_s13 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_59_s14 : List WInstr := [.block (.empty) (wf_59_s12),
  .block (.empty) (wf_59_s13), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_59_s15 : List WInstr := [.local_get 2, .local_get 12, .relop .i32 .ne,
  .br_if 0, .local_get 12, .local_get 11, .binop .i32 .sub, .local_tee 9,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 2, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_59_s14), .local_get 11, .local_get 2, .local_get 6, .local_get 2,
  .local_get 6, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 6,
  .call 303, .local_tee 11, .local_get 6, .binop .i32 .add, .local_set 12, .local_get 11,
  .local_get 9, .binop .i32 .add, .local_set 2]

@[expose] def wf_59_s16 : List WInstr := [.local_get 19, .i64_const 1095216660480#64,
  .binop .i64 .and, .i64_const 4294967296#64, .relop .i64 .ne, .br_if 0,
  .block (.empty) (wf_59_s11), .block (.empty) (wf_59_s15), .local_get 2, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 4#32, .binop .i32 .add, .local_set 2, .br 1]

@[expose] def wf_59_s17 : List WInstr := [.local_get 3, .local_get 7, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 7, .relop .i32 .ne, .br_if 1]

@[expose] def wf_59_s18 : List WInstr := [.local_get 17, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 8, .br 1]

@[expose] def wf_59_s19 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .local_get 8, .binop .i32 .add,
  .local_set 8, .br 1]

@[expose] def wf_59_s20 : List WInstr := [.block (.empty) (wf_59_s18),
  .block (.empty) (wf_59_s19), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 8]

@[expose] def wf_59_s21 : List WInstr := [.local_get 18, .local_get 17, .relop .i32 .ne,
  .br_if 0, .local_get 17, .local_get 16, .binop .i32 .sub, .local_tee 9,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 8, .i32_const 1#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_59_s20), .local_get 16, .local_get 8, .local_get 6, .local_get 8,
  .local_get 6, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 6,
  .call 303, .local_tee 16, .local_get 6, .binop .i32 .add, .local_set 17, .local_get 16,
  .local_get 9, .binop .i32 .add, .local_set 18]

@[expose] def wf_59_s22 : List WInstr := [.block (.empty) (wf_59_s17),
  .block (.empty) (wf_59_s21), .local_get 18, .local_get 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 18, .i32_const 4#32, .binop .i32 .add, .local_set 18, .br 1]

@[expose] def wf_59_s23 : List WInstr := [.local_get 9, .local_get 6, .binop .i32 .sub,
  .local_tee 8, .i32_const 4294967288#32, .relop .i32 .ne, .br_if 0, .local_get 9,
  .local_set 20, .br 1]

@[expose] def wf_59_s24 : List WInstr := [.local_get 9, .local_get 6, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_59_s25 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 22, .i32_const 1#32, .binop .i32 .shr_u, .local_get 22, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_59_s26 : List WInstr := [.block (.empty) (wf_59_s24),
  .block (.empty) (wf_59_s25), .local_get 8, .i32_const 2#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_59_s27 : List WInstr := [.local_get 9, .local_get 5,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 20, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_59_s23), .local_get 8, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 22,
  .i32_const 1#32, .binop .i32 .add, .local_set 20, .block (.empty) (wf_59_s26), .local_get 5,
  .local_get 6, .local_get 9, .local_get 20, .local_get 9, .local_get 20, .relop .i32 .gt_u,
  .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 9, .call 303, .local_tee 6,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .local_get 6, .local_get 9, .binop .i32 .add,
  .local_tee 20, .store .i32 .w32 ⟨20, 2⟩, .local_get 6, .local_get 8, .binop .i32 .add,
  .local_set 9]

@[expose] def wf_59_s28 : List WInstr := [.local_get 20, .local_get 6, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 20, .br 1]

@[expose] def wf_59_s29 : List WInstr := [.local_get 22, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 23, .i32_const 1#32, .binop .i32 .shr_u, .local_get 23, .binop .i32 .add,
  .local_set 20, .br 1]

@[expose] def wf_59_s30 : List WInstr := [.block (.empty) (wf_59_s28),
  .block (.empty) (wf_59_s29), .local_get 22, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 20]

@[expose] def wf_59_s31 : List WInstr := [.local_get 7, .local_get 20, .relop .i32 .ne,
  .br_if 0, .local_get 20, .local_get 6, .binop .i32 .sub, .local_tee 22,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 22, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 23, .i32_const 1#32, .binop .i32 .add, .local_set 7,
  .block (.empty) (wf_59_s30), .local_get 5, .local_get 6, .local_get 20, .local_get 7,
  .local_get 20, .local_get 7, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 7, .call 303, .local_tee 6, .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .local_get 6,
  .local_get 7, .binop .i32 .add, .local_tee 20, .store .i32 .w32 ⟨20, 2⟩, .local_get 6,
  .local_get 22, .binop .i32 .add, .local_set 7]

@[expose] def wf_59_s32 : List WInstr := [.local_get 21, .local_get 9, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .local_set 8,
  .block (.empty) (wf_59_s31), .local_get 7, .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 7, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 7,
  .i32_const 8#32, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨16, 2⟩, .local_get 9,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_59_s33 : List WInstr := [.block (.empty) (wf_59_s16), .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 7, .relop .i32 .le_u,
  .br_if 0, .local_get 8, .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_tee 21,
  .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_get 10, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_59_s22),
  .block (.empty) (wf_59_s27), .local_get 9, .i32_const 1#32, .store .i32 .w8 ⟨4, 0⟩,
  .local_get 9, .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 9,
  .i32_const 8#32, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨16, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 21, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 9, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 21, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 9, .eqz .i32,
  .br_if 0, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .local_set 9,
  .loop (.empty) (wf_59_s32)]

@[expose] def wf_59_s34 : List WInstr := [.local_get 7, .i32_const 4294967288#32,
  .binop .i32 .add, .local_tee 9, .load .i64 .w64 false ⟨0, 2⟩, .local_set 19, .local_get 5,
  .local_get 9, .store .i32 .w32 ⟨16, 2⟩, .local_get 19, .wrap_i64, .local_set 7,
  .block (.empty) (wf_59_s33), .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 6,
  .local_get 5, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_59_s35 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 24, .local_get 24, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 24,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 36#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 28#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .i32_const 20#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .i32_const 12#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .block (.empty) (wf_59_s5), .local_get 5, .local_get 5, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 6, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_59_s6), .local_get 6,
  .i32_const 0#32, .store .i32 .w8 ⟨4, 0⟩, .local_get 6, .local_get 2, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 5, .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_tee 7,
  .store .i32 .w32 ⟨16, 2⟩, .i32_const 0#32, .local_set 11, .i32_const 0#32, .local_set 12,
  .i32_const 0#32, .local_set 2, .i32_const 0#32, .local_set 13, .i32_const 0#32, .local_set 14,
  .i32_const 0#32, .local_set 15, .i32_const 0#32, .local_set 16, .i32_const 0#32,
  .local_set 17, .i32_const 0#32, .local_set 18, .loop (.empty) (wf_59_s34), .local_get 0,
  .local_get 17, .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 18, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0]

@[expose] def wf_59_s36 : List WInstr := [.local_get 14, .store .i32 .w32 ⟨36, 2⟩, .local_get 0,
  .local_get 15, .store .i32 .w32 ⟨32, 2⟩, .local_get 0, .local_get 16, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 0, .local_get 13, .store .i32 .w32 ⟨28, 2⟩, .local_get 0, .local_get 12,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨20, 2⟩, .local_get 0,
  .local_get 11, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_59_s37 : List WInstr :=
  wf_59_s35 ++ wf_59_s36

@[expose] def wf_59 : WFunc where
  name := "wasm_fn_58"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i64, .i32, .i32, .i32, .i32, .i32]
  body := wf_59_s37

@[expose] def wf_60_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 14, .relop .i32 .eq, .br_if 1, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .local_tee 2, .local_get 13, .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_60_s1 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨36, 2⟩, .i32_const 40#32, .binop .i32 .mul, .binop .i32 .add,
  .local_tee 12, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 2, .local_get 12,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 13, .relop .i32 .eq, .br_if 0, .local_get 11,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 14, .loop (.empty) (wf_60_s0)]

@[expose] def wf_60_s2 : List WInstr := [.block (.empty) (wf_60_s1), .local_get 2,
  .local_get 13, .relop .i32 .eq, .br_if 0, .i32_const 0#32, .local_set 1, .br 1]

@[expose] def wf_60_s3 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 13, .relop .i32 .eq, .br_if 1, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .local_tee 2, .local_get 14, .relop .i32 .ne, .br_if 0, .br 2]

@[expose] def wf_60_s4 : List WInstr := [.local_get 11, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 2, .local_get 11, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 14, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_60_s3)]

@[expose] def wf_60_s5 : List WInstr := [.block (.empty) (wf_60_s4), .local_get 2,
  .local_get 14, .relop .i32 .eq, .br_if 0, .i32_const 0#32, .local_set 1, .br 1]

@[expose] def wf_60_s6 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 18,
  .local_get 14, .local_get 2, .memory_copy]

@[expose] def wf_60_s7 : List WInstr := [.local_get 12, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 2, .local_get 12, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 14, .relop .i32 .eq,
  .br_if 0, .local_get 10, .local_get 2, .local_get 14, .binop .i32 .sub, .local_tee 2,
  .call 289, .local_tee 18, .store .i32 .w32 ⟨80, 2⟩, .local_get 10, .local_get 18,
  .local_get 2, .binop .i32 .add, .local_tee 19, .store .i32 .w32 ⟨88, 2⟩,
  .block (.empty) (wf_60_s6), .local_get 10, .local_get 19, .store .i32 .w32 ⟨84, 2⟩]

@[expose] def wf_60_s8 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 17,
  .local_get 14, .local_get 2, .memory_copy]

@[expose] def wf_60_s9 : List WInstr := [.local_get 12, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 2, .local_get 12, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 14, .relop .i32 .eq,
  .br_if 0, .local_get 10, .local_get 2, .local_get 14, .binop .i32 .sub, .local_tee 2,
  .call 289, .local_tee 17, .store .i32 .w32 ⟨92, 2⟩, .local_get 10, .local_get 17,
  .local_get 2, .binop .i32 .add, .local_tee 19, .store .i32 .w32 ⟨100, 2⟩,
  .block (.empty) (wf_60_s8), .local_get 10, .local_get 19, .store .i32 .w32 ⟨96, 2⟩]

@[expose] def wf_60_s10 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 0,
  .local_get 5, .local_get 2, .memory_copy]

@[expose] def wf_60_s11 : List WInstr := [.local_get 11, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 2, .local_get 11, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 10, .local_get 2, .local_get 5, .binop .i32 .sub, .local_tee 2,
  .call 289, .local_tee 0, .store .i32 .w32 ⟨32, 2⟩, .local_get 10, .local_get 0, .local_get 2,
  .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨40, 2⟩, .block (.empty) (wf_60_s10),
  .local_get 10, .local_get 4, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_60_s12 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 19,
  .local_get 5, .local_get 2, .memory_copy]

@[expose] def wf_60_s13 : List WInstr := [.local_get 11, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 2, .local_get 11, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 5, .relop .i32 .eq,
  .br_if 0, .local_get 10, .local_get 2, .local_get 5, .binop .i32 .sub, .local_tee 2,
  .call 289, .local_tee 19, .store .i32 .w32 ⟨44, 2⟩, .local_get 10, .local_get 19,
  .local_get 2, .binop .i32 .add, .local_tee 4, .store .i32 .w32 ⟨52, 2⟩,
  .block (.empty) (wf_60_s12), .local_get 10, .local_get 4, .store .i32 .w32 ⟨48, 2⟩]

@[expose] def wf_60_s14 : List WInstr := [.local_get 2, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_60_s15 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 22, .i32_const 1#32, .binop .i32 .shr_u, .local_get 22, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_60_s16 : List WInstr := [.block (.empty) (wf_60_s14),
  .block (.empty) (wf_60_s15), .local_get 22, .i32_const 1#32, .binop .i32 .shl, .local_set 2]

@[expose] def wf_60_s17 : List WInstr := [.local_get 6, .i32_const 4294967244#32,
  .relop .i32 .eq, .br_if 0, .local_get 22, .i32_const 1#32, .binop .i32 .add, .local_set 23,
  .block (.empty) (wf_60_s16), .local_get 9, .local_get 16, .local_get 2, .local_get 23,
  .local_get 2, .local_get 23, .relop .i32 .gt_u, .select, .i32_const 52#32, .binop .i32 .mul,
  .local_tee 22, .call 303, .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 9, .local_get 2,
  .local_get 22, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 2,
  .local_get 6, .binop .i32 .add, .local_tee 2, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_60_s18 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .local_get 9, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 10, .i32_const 112#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .local_get 16, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 10,
  .local_get 14, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨112, 3⟩, .local_get 2,
  .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 16, .binop .i32 .sub, .local_tee 6,
  .i32_const 52#32, .binop .i32 .div_s, .local_set 22, .block (.empty) (wf_60_s17),
  .local_get 2, .i32_const 3#32, .store .i32 .w8 ⟨8, 0⟩, .local_get 2, .local_get 21,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 10, .load .i64 .w64 false ⟨112, 3⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 2,
  .local_get 5, .store .i32 .w8 ⟨25, 0⟩, .local_get 2, .local_get 20, .store .i32 .w8 ⟨24, 0⟩,
  .local_get 2, .local_get 7, .store .i32 .w32 ⟨36, 2⟩, .local_get 2, .local_get 8,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 2, .local_get 12, .store .i32 .w32 ⟨44, 2⟩, .local_get 2,
  .local_get 11, .store .i32 .w32 ⟨48, 2⟩, .local_get 2, .i32_const 1030#32,
  .store .i32 .w16 ⟨32, 1⟩, .local_get 2, .local_get 4, .load .i32 .w16 false ⟨0, 0⟩,
  .store .i32 .w16 ⟨26, 0⟩, .local_get 2, .local_get 3, .load .i32 .w16 false ⟨0, 0⟩,
  .store .i32 .w16 ⟨29, 0⟩, .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_get 10,
  .i32_const 120#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2]

@[expose] def wf_60_s19 : List WInstr := [.i32_const 28#32, .binop .i32 .add, .local_get 4,
  .i32_const 2#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 2, .i32_const 31#32, .binop .i32 .add, .local_get 3, .i32_const 2#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 9,
  .local_get 9, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 52#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_60_s20 : List WInstr :=
  wf_60_s18 ++ wf_60_s19

@[expose] def wf_60_s21 : List WInstr := [.local_get 7, .local_get 10, .i32_const 64#32,
  .binop .i32 .add, .local_get 10, .i32_const 16#32, .binop .i32 .add, .call 46, .local_tee 1,
  .eqz .i32, .br_if 0, .local_get 10, .i32_const 105#32, .binop .i32 .add, .local_set 4,
  .local_get 10, .i32_const 57#32, .binop .i32 .add, .local_set 3, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 11, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 12, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_set 8, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 10, .i32_const 8#32, .binop .i32 .add,
  .local_tee 6, .local_get 14, .i32_const 8#32, .binop .i32 .add, .local_tee 16,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .local_get 14,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_60_s20),
  .local_get 2, .i32_const 3#32, .store .i32 .w8 ⟨8, 0⟩, .local_get 2, .local_get 21,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .local_get 10, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨12, 2⟩, .local_get 2,
  .local_get 5, .store .i32 .w8 ⟨25, 0⟩, .local_get 2, .local_get 20]

@[expose] def wf_60_s22 : List WInstr := [.store .i32 .w8 ⟨24, 0⟩, .local_get 2, .local_get 7,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 2, .local_get 8, .store .i32 .w32 ⟨40, 2⟩, .local_get 2,
  .local_get 12, .store .i32 .w32 ⟨44, 2⟩, .local_get 2, .local_get 11,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 2, .i32_const 1030#32, .store .i32 .w16 ⟨32, 1⟩,
  .local_get 2, .local_get 4, .load .i32 .w16 false ⟨0, 0⟩, .store .i32 .w16 ⟨26, 0⟩,
  .local_get 2, .local_get 3, .load .i32 .w16 false ⟨0, 0⟩, .store .i32 .w16 ⟨29, 0⟩,
  .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 28#32, .binop .i32 .add, .local_get 4,
  .i32_const 2#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 2, .i32_const 31#32, .binop .i32 .add, .local_get 3, .i32_const 2#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 9,
  .local_get 9, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 52#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_60_s23 : List WInstr :=
  wf_60_s21 ++ wf_60_s22

@[expose] def wf_60_s24 : List WInstr := [.local_get 19, .eqz .i32, .br_if 0, .local_get 19,
  .call 292]

@[expose] def wf_60_s25 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_60_s26 : List WInstr := [.local_get 17, .eqz .i32, .br_if 0, .local_get 17,
  .call 292]

@[expose] def wf_60_s27 : List WInstr := [.local_get 18, .eqz .i32, .br_if 0, .local_get 18,
  .call 292]

@[expose] def wf_60_s28 : List WInstr := [.block (.empty) (wf_60_s2), .local_get 12,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 13, .block (.empty) (wf_60_s5), .local_get 10,
  .local_get 13, .store .i32 .w32 ⟨64, 2⟩, .i32_const 12#32, .call 289, .local_tee 15,
  .local_get 5, .store .i32 .w32 ⟨8, 2⟩, .local_get 15, .local_get 4, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 15, .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_tee 16,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .local_get 15, .store .i32 .w32 ⟨68, 2⟩,
  .i32_const 0#32, .local_set 17, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨88, 2⟩,
  .local_get 10, .i64_const 0#64, .store .i64 .w64 ⟨80, 2⟩, .local_get 10, .local_get 15,
  .i32_const 12#32, .binop .i32 .add, .local_tee 2, .store .i32 .w32 ⟨76, 2⟩, .local_get 10,
  .local_get 2, .store .i32 .w32 ⟨72, 2⟩, .i32_const 0#32, .local_set 18,
  .block (.empty) (wf_60_s7), .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 10, .i64_const 0#64, .store .i64 .w64 ⟨92, 2⟩, .block (.empty) (wf_60_s9),
  .local_get 10, .i32_const 3#32, .store .i32 .w8 ⟨108, 0⟩, .i32_const 0#32, .local_set 19,
  .local_get 10, .i32_const 0#32, .store .i32 .w16 ⟨106, 1⟩, .local_get 10, .local_get 0,
  .load .i32 .w8 false ⟨29, 0⟩, .local_tee 20, .store .i32 .w8 ⟨104, 0⟩, .local_get 10,
  .local_get 0, .load .i32 .w8 false ⟨26, 0⟩, .local_get 3, .i32_const 1#32, .binop .i32 .and,
  .local_tee 3, .relop .i32 .ne, .store .i32 .w8 ⟨105, 0⟩, .local_get 10, .local_get 11,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 21, .store .i32 .w32 ⟨16, 2⟩, .i32_const 12#32]

@[expose] def wf_60_s29 : List WInstr := [.call 289, .local_tee 14, .local_get 5,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 14, .local_get 4, .store .i32 .w32 ⟨4, 2⟩, .local_get 14,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .local_get 14,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 10, .i64_const 0#64, .store .i64 .w64 ⟨32, 2⟩, .local_get 10, .local_get 14,
  .i32_const 12#32, .binop .i32 .add, .local_tee 2, .store .i32 .w32 ⟨28, 2⟩, .local_get 10,
  .local_get 2, .store .i32 .w32 ⟨24, 2⟩, .i32_const 0#32, .local_set 0,
  .block (.empty) (wf_60_s11), .local_get 10, .i32_const 0#32, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 10, .i64_const 0#64, .store .i64 .w64 ⟨44, 2⟩, .block (.empty) (wf_60_s13),
  .local_get 10, .i32_const 4#32, .store .i32 .w8 ⟨60, 0⟩, .local_get 10, .local_get 1,
  .load .i32 .w8 false ⟨29, 0⟩, .local_tee 5, .store .i32 .w8 ⟨56, 0⟩, .local_get 10,
  .local_get 1, .load .i32 .w16 false ⟨27, 0⟩, .store .i32 .w16 ⟨58, 1⟩, .local_get 10,
  .local_get 1, .load .i32 .w8 false ⟨26, 0⟩, .local_get 3, .relop .i32 .ne,
  .store .i32 .w8 ⟨57, 0⟩, .block (.empty) (wf_60_s23), .block (.empty) (wf_60_s24),
  .block (.empty) (wf_60_s25), .local_get 14, .call 292, .block (.empty) (wf_60_s26),
  .block (.empty) (wf_60_s27), .local_get 15, .call 292]

@[expose] def wf_60_s30 : List WInstr :=
  wf_60_s28 ++ wf_60_s29

@[expose] def wf_60_s31 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 24, .local_get 24, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 24,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 24, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 24, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .local_get 24,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 8, .local_get 24, .load .i32 .w32 false ⟨40, 2⟩,
  .local_set 9, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 128#32,
  .binop .i32 .sub, .local_tee 10, .local_set 24, .i32_const 1020#32, .local_get 24,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2,
  .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .i32_const 40#32, .binop .i32 .mul,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_60_s30), .local_get 10,
  .i32_const 128#32, .binop .i32 .add, .local_set 24, .i32_const 1020#32, .local_get 24,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1]

@[expose] def wf_60 : WFunc where
  name := "wasm_fn_59"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_60_s31

@[expose] def funcsS08 : List WFunc := [wf_56, wf_57, wf_58, wf_59, wf_60]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS08
