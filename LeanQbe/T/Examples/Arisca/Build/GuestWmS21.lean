/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S21 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS21

open LeanQbe.T.Wasm

@[expose] def wf_144_s0 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0, .local_get 8, .local_get 10,
  .i32_const 1#32, .binop .i32 .add, .local_tee 10, .local_get 8, .local_get 10,
  .relop .i32 .gt_u, .select, .local_set 8, .br 1]

@[expose] def wf_144_s1 : List WInstr := [.block (.empty) (wf_144_s0), .local_get 7,
  .i32_const 0#32, .local_get 10, .binop .i32 .sub, .local_tee 10, .local_get 7, .local_get 10,
  .relop .i32 .gt_u, .select, .local_set 7]

@[expose] def wf_144_s2 : List WInstr := [.block (.empty) (wf_144_s1), .local_get 9,
  .i32_const 4#32, .binop .i32 .add, .local_tee 9, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_144_s3 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .eq, .br_if 0,
  .local_get 5, .local_set 8, .i32_const 0#32, .local_set 7, .local_get 4, .local_set 9,
  .loop (.empty) (wf_144_s2)]

@[expose] def wf_144_s4 : List WInstr := [.local_get 8, .local_get 7, .binop .i32 .add,
  .local_tee 9, .br_if 0, .i32_const 0#32, .local_set 11, .br 1]

@[expose] def wf_144_s5 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 6,
  .i32_const 255#32, .local_get 4, .memory_fill]

@[expose] def wf_144_s6 : List WInstr := [.block (.empty) (wf_144_s4), .local_get 9,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 289, .local_set 6,
  .block (.empty) (wf_144_s5), .local_get 6, .local_get 4, .binop .i32 .add, .local_set 11,
  .local_get 2, .load .i32 .w32 false ⟨88, 2⟩, .local_tee 3, .local_get 2,
  .load .i32 .w32 false ⟨84, 2⟩, .local_tee 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 5]

@[expose] def wf_144_s7 : List WInstr := [.local_get 6, .local_get 8, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .i32_const 4294967295#32, .binop .i32 .xor,
  .binop .i32 .add, .local_get 10, .local_get 10, .i32_const 0#32, .relop .i32 .lt_s, .select,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 7, .local_get 9,
  .i32_const 1#32, .binop .i32 .add, .local_tee 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_144_s8 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .eq, .br_if 0,
  .local_get 5, .i32_const 1#32, .local_get 5, .i32_const 1#32, .relop .i32 .gt_u, .select,
  .local_set 7, .i32_const 0#32, .local_set 9, .loop (.empty) (wf_144_s7)]

@[expose] def wf_144_s9 : List WInstr := [.local_get 1, .local_get 2, .i32_const 76#32,
  .binop .i32 .add, .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_get 2,
  .i32_const 40#32, .binop .i32 .add, .call 141, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_144_s10 : List WInstr := [.local_get 1, .local_get 2, .i32_const 76#32,
  .binop .i32 .add, .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_get 2,
  .i32_const 40#32, .binop .i32 .add, .call 143, .br_if 0, .i32_const 0#32, .local_set 4,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_144_s11 : List WInstr := [.block (.empty) (wf_144_s9), .local_get 2,
  .local_get 8, .store .i32 .w32 ⟨28, 2⟩, .local_get 2, .local_get 6, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 2, .local_get 2, .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .block (.empty) (wf_144_s10), .local_get 0, .local_get 2, .load .i64 .w64 false ⟨40, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_get 2, .load .i64 .w64 false ⟨48, 3⟩,
  .store .i64 .w64 ⟨8, 2⟩, .local_get 0, .local_get 2, .load .i64 .w64 false ⟨56, 3⟩,
  .store .i64 .w64 ⟨16, 2⟩, .local_get 0, .local_get 2, .load .i64 .w64 false ⟨64, 3⟩,
  .store .i64 .w64 ⟨24, 2⟩, .local_get 0, .local_get 2, .load .i32 .w32 false ⟨72, 2⟩,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨40, 3⟩,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨48, 3⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨56, 3⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨64, 3⟩, .i32_const 1#32, .local_set 4]

@[expose] def wf_144_s12 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_144_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_144_s14 : List WInstr := [.local_get 4, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_144_s15 : List WInstr := [.block (.empty) (wf_144_s14), .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_tee 4, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_144_s16 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 4, .local_get 2, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_144_s15), .local_get 2, .load .i32 .w32 false ⟨40, 2⟩,
  .local_set 4]

@[expose] def wf_144_s17 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_144_s18 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 6,
  .call 292]

@[expose] def wf_144_s19 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_144_s20 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 96#32, .binop .i32 .sub, .local_tee 2, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 84#32, .binop .i32 .add,
  .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .call 160, .local_get 2,
  .load .i32 .w32 false ⟨88, 2⟩, .local_tee 3, .local_get 2, .load .i32 .w32 false ⟨84, 2⟩,
  .local_tee 4, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 5,
  .i32_const 0#32, .local_set 6, .i32_const 0#32, .local_set 7, .i32_const 0#32, .local_set 8,
  .block (.empty) (wf_144_s3), .local_get 2, .local_get 8, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 2, .local_get 7, .store .i32 .w32 ⟨80, 2⟩, .block (.empty) (wf_144_s6),
  .block (.empty) (wf_144_s8), .i32_const 0#32, .local_set 4, .local_get 2, .i32_const 72#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 56#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 48#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 6,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 2, .local_get 11, .local_get 6, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 8, .store .i32 .w32 ⟨36, 2⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨40, 3⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨32, 2⟩, .store .i64 .w64 ⟨16, 3⟩]

@[expose] def wf_144_s21 : List WInstr := [.block (.empty) (wf_144_s11), .local_get 0,
  .local_get 4, .store .i32 .w8 ⟨36, 0⟩, .block (.empty) (wf_144_s12),
  .block (.empty) (wf_144_s13), .block (.empty) (wf_144_s16), .block (.empty) (wf_144_s17),
  .block (.empty) (wf_144_s18), .block (.empty) (wf_144_s19), .local_get 2, .i32_const 96#32,
  .binop .i32 .add, .local_set 12, .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_144_s22 : List WInstr :=
  wf_144_s20 ++ wf_144_s21

@[expose] def wf_144 : WFunc where
  name := "wasm_fn_143"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_144_s22

@[expose] def wf_145_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 6, .i32_const 0#32, .local_set 7, .i32_const 0#32,
  .local_set 8, .br 1]

@[expose] def wf_145_s1 : List WInstr := [.local_get 12, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 1, .br_if 0, .i32_const 1#32, .local_set 4, .br 1]

@[expose] def wf_145_s2 : List WInstr := [.local_get 15, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 17, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 0#32, .relop .i32 .ne, .local_get 13, .binop .i32 .or, .local_set 13,
  .local_get 16, .local_get 17, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .local_get 4,
  .binop .i32 .and, .local_set 4, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 1,
  .local_get 14, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_145_s3 : List WInstr := [.block (.empty) (wf_145_s1), .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .local_set 14, .local_get 12, .i32_const 16#32,
  .binop .i32 .add, .local_set 1, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_set 15,
  .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 16, .i32_const 1#32, .local_set 4,
  .loop (.empty) (wf_145_s2)]

@[expose] def wf_145_s4 : List WInstr := [.local_get 17, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 1,
  .local_get 14, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_145_s5 : List WInstr := [.local_get 12, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_set 14, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 17, .local_get 9,
  .local_set 1, .loop (.empty) (wf_145_s4)]

@[expose] def wf_145_s6 : List WInstr := [.local_get 8, .local_get 6, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 13, .br 1]

@[expose] def wf_145_s7 : List WInstr := [.local_get 1, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 13, .br 1]

@[expose] def wf_145_s8 : List WInstr := [.block (.empty) (wf_145_s6),
  .block (.empty) (wf_145_s7), .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .local_set 13]

@[expose] def wf_145_s9 : List WInstr := [.local_get 7, .local_get 8, .relop .i32 .ne, .br_if 0,
  .local_get 8, .local_get 6, .binop .i32 .sub, .local_tee 1, .i32_const 4294967292#32,
  .relop .i32 .eq, .br_if 0, .local_get 1, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13,
  .i32_const 1#32, .binop .i32 .add, .local_set 4, .block (.empty) (wf_145_s8), .local_get 6,
  .local_get 13, .local_get 4, .local_get 13, .local_get 4, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 303, .local_tee 6, .local_get 4,
  .binop .i32 .add, .local_set 8, .local_get 6, .local_get 1, .binop .i32 .add, .local_set 7]

@[expose] def wf_145_s10 : List WInstr := [.block (.empty) (wf_145_s5), .local_get 4, .eqz .i32,
  .br_if 0, .block (.empty) (wf_145_s9), .local_get 7, .local_get 11, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_145_s11 : List WInstr := [.block (.empty) (wf_145_s10), .local_get 13,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨12, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 6,
  .eqz .i32, .br_if 3, .local_get 6, .call 292, .return_]

@[expose] def wf_145_s12 : List WInstr := [.local_get 5, .local_get 11, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 12, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 5#32, .relop .i32 .eq, .local_set 13, .block (.empty) (wf_145_s3),
  .block (.empty) (wf_145_s11), .local_get 9, .i32_const 24#32, .binop .i32 .add, .local_set 9,
  .local_get 11, .i32_const 1#32, .binop .i32 .add, .local_tee 11, .local_get 10,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_145_s13 : List WInstr := [.block (.empty) (wf_145_s0), .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_set 9, .local_get 4, .local_get 5, .binop .i32 .sub,
  .i32_const 24#32, .binop .i32 .div_s, .local_set 10, .i32_const 0#32, .local_set 11,
  .i32_const 0#32, .local_set 8, .i32_const 0#32, .local_set 7, .i32_const 0#32, .local_set 6,
  .loop (.empty) (wf_145_s12)]

@[expose] def wf_145_s14 : List WInstr := [.block (.empty) (wf_145_s13), .local_get 0,
  .i32_const 1#32, .store .i32 .w8 ⟨12, 0⟩, .local_get 0, .local_get 8, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 0, .local_get 7, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_145_s15 : List WInstr := [.block (.empty) (wf_145_s14)]

@[expose] def wf_145 : WFunc where
  name := "wasm_fn_144"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_145_s15

@[expose] def wf_146_s0 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 10, .local_get 6, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 6, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 11, .binop .i32 .add, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .binop .i32 .add, .local_get 5, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 12, .i32_const 6#32,
  .binop .i32 .mul, .binop .i32 .add, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .local_tee 13, .i32_const 2#32,
  .binop .i32 .shr_s, .binop .i32 .add, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 14, .binop .i32 .add, .local_tee 15, .i32_const 3221225482#32,
  .binop .i32 .add, .i32_const 3221225473#32, .relop .i32 .lt_u, .br_if 0, .local_get 0,
  .i32_const 0#32, .local_get 15, .i32_const 10#32, .binop .i32 .add, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 14, .call 303, .local_tee 13, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 0, .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 13,
  .local_get 14, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub,
  .local_set 13, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .local_get 3,
  .load .i32 .w32 false ⟨12, 2⟩]

@[expose] def wf_146_s1 : List WInstr := [.binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 14]

@[expose] def wf_146_s2 : List WInstr :=
  wf_146_s0 ++ wf_146_s1

@[expose] def wf_146_s3 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_146_s4 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 1, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_146_s3)]

@[expose] def wf_146_s5 : List WInstr := [.local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_tee 6, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_146_s6 : List WInstr := [.local_get 6, .local_get 10, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_146_s5)]

@[expose] def wf_146_s7 : List WInstr := [.local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_set 6, .local_get 1, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 1,
  .br_if 0]

@[expose] def wf_146_s8 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .i32_const 2#32, .binop .i32 .shl, .local_set 1, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 6, .loop (.empty) (wf_146_s7)]

@[expose] def wf_146_s9 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 8, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 8,
  .br_if 0]

@[expose] def wf_146_s10 : List WInstr := [.local_get 12, .load .i32 .w8 false ⟨2, 0⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_set 8, .local_get 12, .i32_const 16#32, .binop .i32 .add, .local_set 1,
  .loop (.empty) (wf_146_s9)]

@[expose] def wf_146_s11 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_set 1, .local_get 8, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 8,
  .br_if 0]

@[expose] def wf_146_s12 : List WInstr := [.local_get 12, .load .i32 .w8 false ⟨1, 0⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl,
  .local_set 8, .local_get 13, .local_get 5, .binop .i32 .add, .local_set 1,
  .loop (.empty) (wf_146_s11)]

@[expose] def wf_146_s13 : List WInstr := [.local_get 0, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 6, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .call 124, .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6, .local_get 10,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 10, .br_if 0]

@[expose] def wf_146_s14 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 0,
  .local_get 10, .call 124, .loop (.empty) (wf_146_s13)]

@[expose] def wf_146_s15 : List WInstr := [.local_get 0, .local_get 9, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .i32_const 24#32, .binop .i32 .mul, .local_tee 5,
  .binop .i32 .add, .local_tee 12, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 1, .i32_const 1#32,
  .binop .i32 .add, .i32_const 0#32, .local_get 1, .i32_const 7#32, .relop .i32 .lt_u, .select,
  .local_tee 1, .i32_const 256#32, .binop .i32 .or, .local_get 1, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 6, .i32_const 28#32, .binop .i32 .mul, .local_tee 6,
  .binop .i32 .add, .load .i32 .w8 false ⟨24, 0⟩, .local_tee 10, .select, .call 124,
  .block (.empty) (wf_146_s10), .block (.empty) (wf_146_s12), .block (.empty) (wf_146_s14),
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_tee 4, .local_get 11, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_146_s16 : List WInstr := [.local_get 12, .eqz .i32, .br_if 0, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 12, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 11, .local_get 9, .i32_const 4#32, .binop .i32 .add,
  .local_set 13, .loop (.empty) (wf_146_s15)]

@[expose] def wf_146_s17 : List WInstr := [.local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_tee 6, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_146_s18 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .local_get 10, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_146_s17)]

@[expose] def wf_146_s19 : List WInstr := [.local_get 0, .local_get 10,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 0, .local_get 10,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 10, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .call 124, .block (.empty) (wf_146_s18), .local_get 10,
  .i32_const 16#32, .binop .i32 .add, .local_tee 10, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_146_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_146_s19)]

@[expose] def wf_146_s21 : List WInstr := [.local_get 0, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .call 124, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_tee 6, .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_146_s22 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 6, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_146_s21)]

@[expose] def wf_146_s23 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 17, .local_get 17, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 17,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 0, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 6, .load .i32 .w32 false ⟨16, 2⟩, .local_get 6,
  .load .i32 .w32 false ⟨12, 2⟩, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 7, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .block (.empty) (wf_146_s2), .local_get 8,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 15, .local_get 8, .load .i32 .w32 false ⟨20, 2⟩,
  .local_set 16, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 1, .local_get 0, .i32_const 827609665#32, .call 124,
  .local_get 0, .i32_const 1#32, .call 124, .local_get 0, .local_get 1, .call 124, .local_get 0,
  .local_get 8, .call 124, .local_get 0, .local_get 16, .local_get 15, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .call 124, .local_get 0, .local_get 7, .call 124,
  .local_get 0, .local_get 12, .call 124, .local_get 0, .local_get 13, .i32_const 4#32,
  .binop .i32 .shr_s, .call 124, .local_get 0, .local_get 14, .call 124, .local_get 0,
  .i32_const 0#32, .call 124]

@[expose] def wf_146_s24 : List WInstr := [.block (.empty) (wf_146_s4),
  .block (.empty) (wf_146_s6), .block (.empty) (wf_146_s8), .block (.empty) (wf_146_s16),
  .block (.empty) (wf_146_s20), .block (.empty) (wf_146_s22), .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 6, .binop .i32 .sub, .local_tee 6, .i32_const 2#32, .binop .i32 .shr_u,
  .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6,
  .i32_const 10#32, .binop .i32 .shr_u, .store .i32 .w8 ⟨37, 0⟩, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .i32_const 18#32, .binop .i32 .shr_u,
  .store .i32 .w8 ⟨38, 0⟩, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 6,
  .i32_const 26#32, .binop .i32 .shr_u, .store .i32 .w8 ⟨39, 0⟩]

@[expose] def wf_146_s25 : List WInstr :=
  wf_146_s23 ++ wf_146_s24

@[expose] def wf_146 : WFunc where
  name := "wasm_fn_145"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_146_s25

@[expose] def wf_147_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 4, .load .i32 .w32 false ⟨28, 2⟩, .local_get 4, .load .i32 .w32 false ⟨24, 2⟩,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ne, .br_if 0,
  .local_get 3, .load .i32 .w32 false ⟨20, 2⟩, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .binop .i32 .sub, .local_tee 5, .local_get 4, .load .i32 .w32 false ⟨40, 2⟩, .local_tee 6,
  .local_get 4, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 7, .binop .i32 .sub, .local_tee 8,
  .relop .i32 .eq, .br_if 1]

@[expose] def wf_147_s1 : List WInstr := [.block (.empty) (wf_147_s0), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨12, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_147_s2 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 10, .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 11, .relop .i32 .ne,
  .br_if 0, .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 13, .br 1]

@[expose] def wf_147_s3 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 13,
  .i32_const 255#32, .local_get 10, .memory_fill]

@[expose] def wf_147_s4 : List WInstr := [.block (.empty) (wf_147_s2), .local_get 10,
  .local_get 11, .binop .i32 .sub, .local_tee 10, .call 289, .local_set 13,
  .block (.empty) (wf_147_s3), .local_get 13, .local_get 10, .binop .i32 .add, .local_set 12]

@[expose] def wf_147_s5 : List WInstr := [.local_get 16, .br_if 0, .local_get 10,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 1]

@[expose] def wf_147_s6 : List WInstr := [.block (.empty) (wf_147_s5), .local_get 13,
  .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 17, .i32_const 1#32, .binop .i32 .shl,
  .i32_const 4294967292#32, .binop .i32 .and, .binop .i32 .add, .local_get 17, .i32_const 1#32,
  .binop .i32 .and, .local_get 10, .binop .i32 .xor, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_147_s7 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 10, .block (.empty) (wf_147_s6), .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_set 6, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 11,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 11, .br_if 0]

@[expose] def wf_147_s8 : List WInstr := [.local_get 6, .local_get 7, .relop .i32 .eq,
  .local_tee 15, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .local_set 6,
  .local_get 9, .i32_const 2#32, .relop .i32 .ne, .local_set 16, .local_get 7, .local_set 8,
  .local_get 14, .local_set 11, .loop (.empty) (wf_147_s7)]

@[expose] def wf_147_s9 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨188, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s10 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨176, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s11 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨164, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s12 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨152, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨140, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s14 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨128, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s15 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s16 : List WInstr := [.local_get 12, .local_get 13, .relop .i32 .ne,
  .br_if 0, .local_get 13, .local_set 18, .br 1]

@[expose] def wf_147_s17 : List WInstr := [.block (.empty) (wf_147_s16), .i32_const 0#32,
  .local_set 18, .local_get 13, .eqz .i32, .br_if 0, .local_get 13, .call 292]

@[expose] def wf_147_s18 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨152, 0⟩,
  .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨12, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_147_s19 : List WInstr := [.local_get 15, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 6, .i32_const 0#32, .local_set 16, .br 1]

@[expose] def wf_147_s20 : List WInstr := [.local_get 6, .local_get 16, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 6,
  .local_set 17, .local_get 6, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .br 3]

@[expose] def wf_147_s21 : List WInstr := [.local_get 6, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_147_s22 : List WInstr := [.local_get 10, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 17, .binop .i32 .add, .local_set 6, .br 1]

@[expose] def wf_147_s23 : List WInstr := [.block (.empty) (wf_147_s21),
  .block (.empty) (wf_147_s22), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 6]

@[expose] def wf_147_s24 : List WInstr := [.local_get 6, .local_get 17, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_147_s20), .local_get 10, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 17, .i32_const 1#32, .binop .i32 .add, .local_set 11, .block (.empty) (wf_147_s23),
  .local_get 16, .local_get 6, .local_get 11, .local_get 6, .local_get 11, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 16,
  .local_get 6, .binop .i32 .add, .local_set 17, .local_get 16, .local_get 10, .binop .i32 .add,
  .local_set 6]

@[expose] def wf_147_s25 : List WInstr := [.local_get 13, .br_if 0, .local_get 10,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_147_s24), .local_get 6,
  .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_147_s26 : List WInstr := [.local_get 6, .local_get 16, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .ne, .br_if 0, .local_get 6,
  .local_set 17, .br 1]

@[expose] def wf_147_s27 : List WInstr := [.local_get 6, .local_get 16, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_147_s28 : List WInstr := [.local_get 10, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 12, .binop .i32 .add, .local_set 6, .br 1]

@[expose] def wf_147_s29 : List WInstr := [.block (.empty) (wf_147_s27),
  .block (.empty) (wf_147_s28), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 6]

@[expose] def wf_147_s30 : List WInstr := [.local_get 6, .local_get 17, .relop .i32 .ne,
  .br_if 0, .block (.empty) (wf_147_s26), .local_get 10, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 12, .i32_const 1#32, .binop .i32 .add, .local_set 17, .block (.empty) (wf_147_s29),
  .local_get 16, .local_get 6, .local_get 17, .local_get 6, .local_get 17, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 16,
  .local_get 6, .binop .i32 .add, .local_set 17, .local_get 16, .local_get 10, .binop .i32 .add,
  .local_set 6]

@[expose] def wf_147_s31 : List WInstr := [.block (.empty) (wf_147_s25), .local_get 2,
  .load .i32 .w32 false ⟨200, 2⟩, .local_get 7, .local_get 8, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .i32_const 1#32, .binop .i32 .shl,
  .i32_const 4294967292#32, .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 12, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 3, .local_get 12,
  .local_get 11, .i32_const 1#32, .binop .i32 .and, .binop .i32 .xor, .local_get 10,
  .relop .i32 .ne, .br_if 3, .block (.empty) (wf_147_s30), .local_get 6, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_147_s32 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_get 8, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10,
  .block (.empty) (wf_147_s31), .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8,
  .local_get 6, .i32_const 4#32, .binop .i32 .add, .local_set 6, .local_get 14,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 14, .br_if 0]

@[expose] def wf_147_s33 : List WInstr := [.block (.empty) (wf_147_s19), .i32_const 0#32,
  .local_set 8, .i32_const 0#32, .local_get 5, .call 303, .local_tee 16, .local_get 5,
  .binop .i32 .add, .local_set 17, .local_get 9, .i32_const 2#32, .relop .i32 .ne,
  .local_set 13, .local_get 16, .local_set 6, .loop (.empty) (wf_147_s32)]

@[expose] def wf_147_s34 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨104, 0⟩,
  .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨12, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 2]

@[expose] def wf_147_s35 : List WInstr := [.block (.empty) (wf_147_s33), .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨140, 2⟩, .local_tee 8, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨144, 2⟩, .local_get 8, .binop .i32 .sub,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 2, .local_get 2, .load .i32 .w32 false ⟨200, 2⟩,
  .local_tee 8, .store .i32 .w32 ⟨84, 2⟩, .local_get 2, .local_get 2,
  .load .i32 .w32 false ⟨204, 2⟩, .local_get 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨88, 2⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨76, 2⟩, .store .i64 .w64 ⟨24, 3⟩, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨84, 2⟩, .store .i64 .w64 ⟨32, 3⟩, .local_get 2, .i32_const 92#32,
  .binop .i32 .add, .local_get 4, .local_get 2, .i32_const 32#32, .binop .i32 .add,
  .local_get 2, .i32_const 24#32, .binop .i32 .add, .call 145, .block (.empty) (wf_147_s34),
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨92, 2⟩, .local_tee 8,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 2, .local_get 2, .load .i32 .w32 false ⟨96, 2⟩,
  .local_get 8, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .store .i32 .w32 ⟨52, 2⟩,
  .local_get 2, .local_get 16, .store .i32 .w32 ⟨56, 2⟩, .local_get 2, .local_get 6,
  .local_get 16, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 2, .local_get 2, .load .i64 .w64 false ⟨48, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .local_get 2, .load .i64 .w64 false ⟨56, 2⟩,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 2, .i32_const 64#32, .binop .i32 .add, .local_get 1]

@[expose] def wf_147_s36 : List WInstr := [.local_get 2, .i32_const 200#32, .binop .i32 .add,
  .local_get 2, .i32_const 116#32, .binop .i32 .add, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_get 2, .i32_const 8#32, .binop .i32 .add, .local_set 21,
  .local_set 20, .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 19,
  .local_get 20, .store .i32 .w32 ⟨0, 2⟩, .local_get 19, .local_get 21, .store .i32 .w32 ⟨8, 2⟩,
  .call 146, .i32_const 1020#32, .local_get 19, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 1#32, .store .i32 .w8 ⟨12, 0⟩, .local_get 0,
  .local_get 2, .load .i32 .w32 false ⟨64, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .local_get 2, .load .i64 .w64 false ⟨68, 2⟩, .store .i64 .w64 ⟨4, 2⟩, .local_get 8, .eqz .i32,
  .br_if 1, .local_get 8, .call 292, .br 1]

@[expose] def wf_147_s37 : List WInstr :=
  wf_147_s35 ++ wf_147_s36

@[expose] def wf_147_s38 : List WInstr := [.block (.empty) (wf_147_s37), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨12, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_147_s39 : List WInstr := [.block (.empty) (wf_147_s18),
  .block (.empty) (wf_147_s38), .local_get 16, .eqz .i32, .br_if 0, .local_get 16, .call 292]

@[expose] def wf_147_s40 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨140, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s41 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨128, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s42 : List WInstr := [.local_get 6, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .eqz .i32, .br_if 0, .local_get 8, .call 292]

@[expose] def wf_147_s43 : List WInstr := [.block (.empty) (wf_147_s42), .local_get 6,
  .i32_const 16#32, .binop .i32 .add, .local_tee 6, .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_147_s44 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨116, 2⟩,
  .local_tee 11, .local_get 2, .load .i32 .w32 false ⟨120, 2⟩, .local_tee 10, .relop .i32 .eq,
  .br_if 0, .local_get 11, .local_set 6, .loop (.empty) (wf_147_s43)]

@[expose] def wf_147_s45 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨152, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_147_s40),
  .block (.empty) (wf_147_s41), .block (.empty) (wf_147_s44), .local_get 11, .eqz .i32,
  .br_if 0, .local_get 11, .call 292]

@[expose] def wf_147_s46 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨212, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s47 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨200, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_147_s48 : List WInstr := [.block (.empty) (wf_147_s1), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 9, .block (.empty) (wf_147_s4), .local_get 8,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 14, .block (.empty) (wf_147_s8), .local_get 2,
  .i32_const 216#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i32_const 208#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨200, 3⟩, .local_get 2, .i32_const 116#32, .binop .i32 .add,
  .local_get 1, .call 127, .local_get 2, .local_get 13, .store .i32 .w32 ⟨108, 2⟩, .local_get 2,
  .local_get 12, .local_get 13, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 2, .local_get 2, .load .i64 .w64 false ⟨108, 2⟩,
  .store .i64 .w64 ⟨40, 3⟩, .local_get 1, .local_get 2, .i32_const 116#32, .binop .i32 .add,
  .local_get 2, .i32_const 40#32, .binop .i32 .add, .local_get 2, .i32_const 200#32,
  .binop .i32 .add, .call 140, .block (.empty) (wf_147_s9), .block (.empty) (wf_147_s10),
  .block (.empty) (wf_147_s11), .block (.empty) (wf_147_s12), .block (.empty) (wf_147_s13),
  .block (.empty) (wf_147_s14), .block (.empty) (wf_147_s15), .block (.empty) (wf_147_s17),
  .local_get 2, .i32_const 116#32, .binop .i32 .add, .local_get 1, .call 144,
  .block (.empty) (wf_147_s39), .block (.empty) (wf_147_s45), .block (.empty) (wf_147_s46),
  .block (.empty) (wf_147_s47), .local_get 18, .eqz .i32, .br_if 0, .local_get 18, .call 292]

@[expose] def wf_147_s49 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 224#32, .binop .i32 .sub, .local_tee 2, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_147_s48), .local_get 2,
  .i32_const 224#32, .binop .i32 .add, .local_set 19, .i32_const 1020#32, .local_get 19,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_147 : WFunc where
  name := "wasm_fn_146"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_147_s49

@[expose] def wf_148_s0 : List WInstr := [.local_get 1, .local_get 11,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 3, .binop .i64 .shr_u, .wrap_i64, .i32_const 1#32,
  .binop .i32 .and, .local_get 2, .load .i32 .w8 false ⟨0, 0⟩, .relop .i32 .ne,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .i32_const 1#32, .binop .i32 .add, .local_set 2,
  .local_get 1, .i32_const 1#32, .binop .i32 .add, .local_set 1, .local_get 11, .i32_const 8#32,
  .binop .i32 .add, .local_set 11, .local_get 12, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 12, .br_if 0]

@[expose] def wf_148_s1 : List WInstr := [.local_get 10, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .local_set 1, .local_get 5, .local_set 2, .local_get 9,
  .local_set 11, .local_get 10, .local_set 12, .loop (.empty) (wf_148_s0)]

@[expose] def wf_148_s2 : List Nat := [0, 1, 2, 3, 4, 5, 6]

@[expose] def wf_148_s3 : List WInstr := [.local_get 8, .br_table wf_148_s2 7]

@[expose] def wf_148_s4 : List WInstr := [.block (.empty) (wf_148_s3), .local_get 4,
  .local_get 4, .load .i32 .w8 false ⟨12, 0⟩, .local_get 4, .load .i32 .w8 false ⟨13, 0⟩,
  .binop .i32 .and, .i32_const 1#32, .binop .i32 .and, .store .i32 .w8 ⟨10, 0⟩, .i32_const 0#32,
  .local_set 1, .br 7]

@[expose] def wf_148_s5 : List WInstr := [.block (.empty) (wf_148_s4), .local_get 4,
  .local_get 4, .load .i32 .w8 false ⟨12, 0⟩, .local_get 4, .load .i32 .w8 false ⟨13, 0⟩,
  .binop .i32 .or, .i32_const 1#32, .binop .i32 .and, .store .i32 .w8 ⟨10, 0⟩, .i32_const 0#32,
  .local_set 1, .br 6]

@[expose] def wf_148_s6 : List WInstr := [.block (.empty) (wf_148_s5), .local_get 4,
  .local_get 4, .load .i32 .w8 false ⟨12, 0⟩, .local_get 4, .load .i32 .w8 false ⟨13, 0⟩,
  .relop .i32 .ne, .store .i32 .w8 ⟨10, 0⟩, .i32_const 0#32, .local_set 1, .br 5]

@[expose] def wf_148_s7 : List WInstr := [.block (.empty) (wf_148_s6), .local_get 4,
  .local_get 4, .load .i32 .w8 false ⟨14, 0⟩, .local_get 4, .load .i32 .w8 false ⟨12, 0⟩,
  .local_get 4, .load .i32 .w8 false ⟨13, 0⟩, .relop .i32 .ne, .relop .i32 .ne,
  .store .i32 .w8 ⟨10, 0⟩, .i32_const 0#32, .local_set 1, .br 4]

@[expose] def wf_148_s8 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨12, 0⟩,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .i32_const 1#32, .local_set 1,
  .local_get 2, .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 1, .br 2]

@[expose] def wf_148_s9 : List WInstr := [.block (.empty) (wf_148_s8), .i32_const 0#32,
  .local_set 1, .local_get 2, .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 1]

@[expose] def wf_148_s10 : List WInstr := [.block (.empty) (wf_148_s9), .local_get 4,
  .load .i32 .w8 false ⟨14, 0⟩, .local_set 1]

@[expose] def wf_148_s11 : List WInstr := [.block (.empty) (wf_148_s7), .local_get 4,
  .load .i32 .w8 false ⟨13, 0⟩, .local_set 2, .block (.empty) (wf_148_s10), .local_get 4,
  .local_get 1, .i32_const 1#32, .binop .i32 .and, .store .i32 .w8 ⟨10, 0⟩, .i32_const 0#32,
  .local_set 1, .br 3]

@[expose] def wf_148_s12 : List WInstr := [.block (.empty) (wf_148_s11), .local_get 4,
  .local_get 4, .load .i32 .w8 false ⟨12, 0⟩, .local_tee 1, .local_get 4,
  .load .i32 .w8 false ⟨13, 0⟩, .local_tee 2, .binop .i32 .and, .i32_const 1#32,
  .binop .i32 .and, .store .i32 .w8 ⟨10, 0⟩, .local_get 1, .local_get 2, .i32_const 255#32,
  .binop .i32 .and, .relop .i32 .ne, .local_set 1, .br 2]

@[expose] def wf_148_s13 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨12, 0⟩,
  .local_tee 12, .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 0, .i32_const 1#32,
  .local_set 1, .i32_const 0#32, .local_set 13, .i32_const 1#32, .local_set 2, .local_get 11,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 1, .br 2]

@[expose] def wf_148_s14 : List WInstr := [.block (.empty) (wf_148_s13), .i32_const 1#32,
  .local_set 13, .i32_const 0#32, .local_set 1, .i32_const 0#32, .local_set 2, .local_get 11,
  .i32_const 1#32, .binop .i32 .and, .eqz .i32, .br_if 1]

@[expose] def wf_148_s15 : List WInstr := [.block (.empty) (wf_148_s14), .local_get 4,
  .load .i32 .w8 false ⟨14, 0⟩, .local_set 2, .local_get 13, .local_set 1]

@[expose] def wf_148_s16 : List WInstr := [.block (.empty) (wf_148_s12), .local_get 4,
  .load .i32 .w8 false ⟨13, 0⟩, .local_set 11, .block (.empty) (wf_148_s15), .local_get 4,
  .local_get 2, .i32_const 1#32, .binop .i32 .and, .store .i32 .w8 ⟨10, 0⟩, .local_get 4,
  .load .i32 .w8 false ⟨14, 0⟩, .local_get 12, .local_get 1, .relop .i32 .ne, .relop .i32 .ne,
  .local_set 1, .br 1]

@[expose] def wf_148_s17 : List WInstr := [.block (.empty) (wf_148_s16), .i32_const 0#32,
  .local_set 1, .local_get 4, .i32_const 0#32, .store .i32 .w8 ⟨10, 0⟩]

@[expose] def wf_148_s18 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 14, .binop .i64 .or, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_148_s19 : List WInstr := [.block (.empty) (wf_148_s18), .local_get 2,
  .i32_const 8#32, .binop .i32 .add, .local_set 2, .local_get 1, .i32_const 1#32,
  .binop .i32 .add, .local_set 1, .local_get 11, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 11, .br_if 0]

@[expose] def wf_148_s20 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .i64_const 1#64,
  .local_get 3, .binop .i64 .shl, .local_set 14, .local_get 4, .i32_const 10#32,
  .binop .i32 .add, .local_set 1, .local_get 0, .local_set 2, .local_get 7, .local_set 11,
  .loop (.empty) (wf_148_s19)]

@[expose] def wf_148_s21 : List WInstr := [.block (.empty) (wf_148_s1),
  .block (.empty) (wf_148_s17), .local_get 4, .local_get 1, .store .i32 .w8 ⟨11, 0⟩,
  .block (.empty) (wf_148_s20), .local_get 3, .i64_const 1#64, .binop .i64 .add, .local_tee 3,
  .local_get 6, .relop .i64 .ne, .br_if 0]

@[expose] def wf_148_s22 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 2, .eqz .i32, .br_if 0, .local_get 1, .i32_const 1#32, .binop .i32 .add,
  .local_set 5, .local_get 2, .extend_i32_u, .local_set 6, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 7, .local_get 1, .load .i32 .w8 false ⟨0, 0⟩,
  .local_set 8, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 9, .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 10, .loop (.empty) (wf_148_s21)]

@[expose] def wf_148_s23 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .i64_const 0#64, .local_set 3, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 16#32, .binop .i32 .sub, .local_tee 4,
  .i32_const 14#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 4,
  .i32_const 0#32, .store .i32 .w16 ⟨12, 1⟩, .block (.empty) (wf_148_s22)]

@[expose] def wf_148 : WFunc where
  name := "wasm_fn_147"
  typeIdx := 4
  locals := [.i32, .i64, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_148_s23

@[expose] def wf_149_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 3, .br_if 0, .i32_const 1#32, .local_set 4, .br 1]

@[expose] def wf_149_s1 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨16, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .load .i64 .w64 false ⟨8, 3⟩,
  .local_get 12, .load .i64 .w64 false ⟨0, 3⟩, .relop .i64 .ne, .br_if 0, .local_get 1,
  .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 4,
  .store .i32 .w32 ⟨0, 2⟩, .br 2]

@[expose] def wf_149_s2 : List WInstr := [.local_get 10, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 4, .local_get 2, .local_get 7, .store .i64 .w64 ⟨40, 3⟩, .local_get 2,
  .local_get 13, .store .i64 .w64 ⟨32, 3⟩, .local_get 2, .local_get 4, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 2, .local_get 8, .store .i32 .w32 ⟨24, 2⟩, .local_get 2, .i32_const 8#32,
  .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add, .call 122,
  .block (.empty) (wf_149_s1), .local_get 10, .i32_const 4#32, .binop .i32 .add, .local_set 10,
  .local_get 11, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 11, .br_if 0]

@[expose] def wf_149_s3 : List WInstr := [.local_get 6, .local_get 9, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 4, .binop .i32 .add, .local_tee 10, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 11, .eqz .i32, .br_if 0, .local_get 11, .i32_const 2#32, .binop .i32 .shl,
  .local_set 11, .local_get 10, .load .i32 .w32 false ⟨0, 2⟩, .local_set 10, .local_get 5,
  .local_get 4, .binop .i32 .add, .local_set 12, .local_get 0, .load .i64 .w64 false ⟨24, 3⟩,
  .local_set 13, .loop (.empty) (wf_149_s2)]

@[expose] def wf_149_s4 : List WInstr := [.block (.empty) (wf_149_s3), .local_get 1,
  .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .i32_const 4294967295#32, .relop .i32 .ne,
  .local_set 4, .local_get 10, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1,
  .local_get 9, .i32_const 1#32, .binop .i32 .add, .local_tee 9, .local_get 3, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_149_s5 : List WInstr := [.block (.empty) (wf_149_s0), .local_get 0,
  .i32_const 40#32, .binop .i32 .add, .local_set 5, .local_get 0, .i32_const 4#32,
  .binop .i32 .add, .local_set 6, .local_get 0, .load .i64 .w64 false ⟨32, 3⟩, .local_set 7,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 8, .i32_const 0#32, .local_set 9,
  .loop (.empty) (wf_149_s4)]

@[expose] def wf_149_s6 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 2, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 2⟩, .block (.empty) (wf_149_s5), .local_get 2, .i32_const 48#32,
  .binop .i32 .add, .local_set 14, .i32_const 1020#32, .local_get 14, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4]

@[expose] def wf_149 : WFunc where
  name := "wasm_fn_148"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i64, .i32]
  body := wf_149_s6

@[expose] def funcsS21 : List WFunc := [wf_144, wf_145, wf_146, wf_147, wf_148, wf_149]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS21
