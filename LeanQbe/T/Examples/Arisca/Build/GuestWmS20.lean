/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S20 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS20

open LeanQbe.T.Wasm

@[expose] def wf_139_s0 : List WInstr := [.local_get 7, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_tee 4,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_139_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨24, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 5,
  .local_set 4, .loop (.empty) (wf_139_s0)]

@[expose] def wf_139_s2 : List WInstr := [.local_get 4, .local_get 5, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 6, .i32_const 4#32,
  .binop .i32 .add, .local_set 6, .local_get 7, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 7, .br_if 0]

@[expose] def wf_139_s3 : List WInstr := [.local_get 16, .eqz .i32, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 1,
  .i32_const 144#32, .binop .i32 .add, .local_set 4, .local_get 17, .local_set 6, .local_get 16,
  .local_set 7, .loop (.empty) (wf_139_s2)]

@[expose] def wf_139_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 22,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 23, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 23, .store .i32 .w32 ⟨0, 2⟩,
  .i32_const 1#32, .local_set 23, .br 1]

@[expose] def wf_139_s5 : List WInstr := [.block (.empty) (wf_139_s4), .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 22, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_get 7, .binop .i32 .add, .call 130, .local_get 4, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 7, .binop .i32 .add, .local_tee 23,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 22, .store .i32 .w32 ⟨0, 2⟩, .local_get 23,
  .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 22,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 23]

@[expose] def wf_139_s6 : List WInstr := [.block (.empty) (wf_139_s5), .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_get 23, .store .i32 .w32 ⟨0, 2⟩, .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_set 5, .local_get 21, .i32_const 4#32,
  .binop .i32 .add, .local_set 21, .local_get 6, .i32_const 4#32, .binop .i32 .add,
  .local_set 6, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_set 4, .local_get 20,
  .local_get 7, .i32_const 12#32, .binop .i32 .add, .local_tee 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_139_s7 : List WInstr := [.local_get 18, .eqz .i32, .br_if 0, .local_get 15,
  .i32_const 16#32, .binop .i32 .add, .local_set 6, .local_get 18, .i32_const 12#32,
  .binop .i32 .mul, .local_set 20, .local_get 1, .i32_const 120#32, .binop .i32 .add,
  .local_set 4, .i32_const 0#32, .local_set 7, .local_get 1, .i32_const 136#32,
  .binop .i32 .add, .local_tee 5, .local_set 21, .loop (.empty) (wf_139_s6)]

@[expose] def wf_139_s8 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 17, .local_get 23, .i32_const 2#32, .binop .i32 .shl, .local_tee 4,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 20, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 22, .br 1]

@[expose] def wf_139_s9 : List WInstr := [.local_get 4, .local_get 8, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_139_s10 : List WInstr := [.local_get 22, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 24, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 24, .binop .i32 .add, .local_set 4, .br 1]

@[expose] def wf_139_s11 : List WInstr := [.block (.empty) (wf_139_s9),
  .block (.empty) (wf_139_s10), .local_get 22, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 4]

@[expose] def wf_139_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .local_get 5,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 4, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .binop .i32 .sub, .local_tee 22,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 22, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 24, .i32_const 1#32, .binop .i32 .add, .local_set 25,
  .block (.empty) (wf_139_s11), .local_get 5, .local_get 8, .local_get 4, .local_get 25,
  .local_get 4, .local_get 25, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 25, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 4,
  .local_get 25, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 22,
  .binop .i32 .add, .local_set 4]

@[expose] def wf_139_s13 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .local_get 7, .relop .i32 .eq, .br_if 0, .local_get 21, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 12, .local_get 1, .load .i64 .w64 false ⟨120, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 12, .i32_const 8#32, .binop .i32 .add, .local_get 19,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .local_get 16,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 1, .local_get 15, .store .i32 .w32 ⟨56, 2⟩, .local_get 1,
  .local_get 18, .store .i32 .w32 ⟨84, 2⟩, .local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨52, 2⟩, .local_get 1, .local_get 1,
  .i32_const 144#32, .binop .i32 .add, .store .i32 .w32 ⟨60, 2⟩, .local_get 11, .local_get 0,
  .local_get 14, .call 132, .local_get 1, .i32_const 12#32, .binop .i32 .add, .local_get 1,
  .i32_const 52#32, .binop .i32 .add, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .call 133,
  .local_get 1, .load .i32 .w8 false ⟨48, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_139_s12), .local_get 4, .local_get 6, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 4, .local_get 20, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_get 4,
  .i32_const 8#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .i32_const 1#32, .local_set 22,
  .i32_const 1#32, .local_set 8, .br 2]

@[expose] def wf_139_s14 : List WInstr := [.block (.empty) (wf_139_s13), .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_tee 4, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_139_s15 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_139_s14)]

@[expose] def wf_139_s16 : List WInstr := [.block (.empty) (wf_139_s8), .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 20, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩,
  .call 130, .local_get 1, .i32_const 144#32, .binop .i32 .add, .local_get 4, .binop .i32 .add,
  .local_tee 21, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .i32_const 0#32, .local_set 22,
  .block (.empty) (wf_139_s15), .local_get 21, .local_get 7, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_139_s17 : List WInstr := [.block (.empty) (wf_139_s16), .local_get 23,
  .i32_const 1#32, .binop .i32 .add, .local_tee 23, .local_get 16, .relop .i32 .ge_u, .br_if 1,
  .local_get 22, .eqz .i32, .br_if 0]

@[expose] def wf_139_s18 : List WInstr := [.local_get 16, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 23, .loop (.empty) (wf_139_s17)]

@[expose] def wf_139_s19 : List WInstr := [.local_get 3, .local_get 9,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .i32_const 24#32, .binop .i32 .mul,
  .binop .i32 .add, .local_tee 15, .load .i32 .w8 false ⟨1, 0⟩, .local_set 16, .local_get 13,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨144, 3⟩, .local_get 15, .i32_const 4#32, .binop .i32 .add, .local_set 17,
  .block (.empty) (wf_139_s3), .local_get 15, .load .i32 .w8 false ⟨2, 0⟩, .local_set 18,
  .local_get 1, .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨136, 3⟩, .local_get 1,
  .i32_const 120#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .local_tee 19,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨120, 3⟩, .block (.empty) (wf_139_s7), .block (.empty) (wf_139_s18),
  .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_tee 9, .local_get 10, .relop .i32 .ne,
  .br_if 0]

@[expose] def wf_139_s20 : List WInstr := [.local_get 0, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 4, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_tee 4,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_139_s21 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 10, .relop .i32 .eq, .br_if 0, .local_get 1,
  .i32_const 88#32, .binop .i32 .add, .local_set 11, .local_get 1, .i32_const 52#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_set 12, .local_get 1,
  .i32_const 144#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .local_set 13,
  .loop (.empty) (wf_139_s19), .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 6, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .relop .i32 .eq, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 0, .loop (.empty) (wf_139_s20)]

@[expose] def wf_139_s22 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 160#32, .binop .i32 .sub, .local_tee 1, .local_set 26, .i32_const 1020#32,
  .local_get 26, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .block (.empty) (wf_139_s1),
  .local_get 5, .local_get 6, .relop .i32 .ne, .local_set 8, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_tee 4, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_139_s21), .local_get 1, .i32_const 160#32,
  .binop .i32 .add, .local_set 26, .i32_const 1020#32, .local_get 26, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .i32_const 1#32, .binop .i32 .and]

@[expose] def wf_139 : WFunc where
  name := "wasm_fn_138"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_139_s22

@[expose] def wf_140_s0 : List WInstr := [.local_get 0, .local_get 12, .local_get 11,
  .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .binop .i32 .add, .local_tee 11,
  .i32_const 1#32, .binop .i32 .add, .local_tee 0, .br_if 0, .local_get 4, .i32_const 240#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨232, 2⟩, .br 1]

@[expose] def wf_140_s1 : List WInstr := [.local_get 11, .i32_const 2#32, .binop .i32 .shl,
  .i32_const 4#32, .binop .i32 .add, .local_tee 15, .eqz .i32, .local_tee 16, .br_if 0,
  .local_get 12, .i32_const 255#32, .local_get 15, .memory_fill]

@[expose] def wf_140_s2 : List WInstr := [.local_get 16, .br_if 0, .local_get 11,
  .i32_const 0#32, .local_get 15, .memory_fill]

@[expose] def wf_140_s3 : List WInstr := [.block (.empty) (wf_140_s0), .local_get 4,
  .local_get 0, .i32_const 2#32, .binop .i32 .shl, .local_tee 0, .call 289, .local_tee 12,
  .store .i32 .w32 ⟨220, 2⟩, .local_get 4, .local_get 12, .local_get 0, .binop .i32 .add,
  .local_tee 14, .store .i32 .w32 ⟨228, 2⟩, .block (.empty) (wf_140_s1), .local_get 4,
  .local_get 14, .store .i32 .w32 ⟨224, 2⟩, .local_get 4, .local_get 0, .call 289,
  .local_tee 11, .store .i32 .w32 ⟨232, 2⟩, .local_get 4, .local_get 11, .local_get 0,
  .binop .i32 .add, .local_tee 0, .store .i32 .w32 ⟨240, 2⟩, .block (.empty) (wf_140_s2),
  .local_get 4, .local_get 0, .store .i32 .w32 ⟨236, 2⟩]

@[expose] def wf_140_s4 : List WInstr := [.local_get 0, .eqz .i32, .local_tee 11, .br_if 0,
  .local_get 8, .i32_const 255#32, .local_get 0, .memory_fill]

@[expose] def wf_140_s5 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .local_get 8,
  .call 292]

@[expose] def wf_140_s6 : List WInstr := [.local_get 0, .local_get 3,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 8, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_140_s5), .local_get 3, .local_get 0, .call 289, .local_tee 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 8, .local_get 0, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_140_s7 : List WInstr := [.local_get 11, .br_if 0, .local_get 8,
  .i32_const 255#32, .local_get 0, .memory_fill]

@[expose] def wf_140_s8 : List WInstr := [.local_get 8, .local_get 9, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 8, .local_get 9, .binop .i32 .sub, .local_tee 0, .call 289,
  .local_tee 8, .store .i32 .w32 ⟨200, 2⟩, .local_get 4, .local_get 8, .local_get 0,
  .binop .i32 .add, .local_tee 9, .store .i32 .w32 ⟨208, 2⟩, .block (.empty) (wf_140_s4),
  .local_get 3, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .local_get 9, .store .i32 .w32 ⟨204, 2⟩,
  .block (.empty) (wf_140_s6), .block (.empty) (wf_140_s7), .local_get 3, .local_get 8,
  .local_get 0, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_140_s9 : List WInstr := [.block (.empty) (wf_140_s8), .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_140_s10 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_140_s11 : List WInstr := [.local_get 13, .local_get 3,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 0, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_140_s10), .local_get 3,
  .local_get 13, .i32_const 28#32, .binop .i32 .mul, .local_tee 0, .call 289, .local_tee 8,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 3, .local_get 8, .local_get 0, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .br 1]

@[expose] def wf_140_s12 : List WInstr := [.block (.empty) (wf_140_s11), .local_get 6,
  .local_get 7, .relop .i32 .ne, .br_if 0, .i32_const 0#32, .local_set 14, .i32_const 1#32,
  .local_set 15, .i32_const 0#32, .local_set 11, .br 1]

@[expose] def wf_140_s13 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 8, .binop .i32 .add, .local_tee 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 8, .i32_const 28#32, .binop .i32 .add, .local_set 8, .local_get 9,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_140_s14 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 11,
  .i32_const 255#32, .local_get 0, .memory_fill]

@[expose] def wf_140_s15 : List WInstr := [.block (.empty) (wf_140_s12), .i32_const 0#32,
  .local_set 8, .local_get 13, .local_set 9, .loop (.empty) (wf_140_s13), .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_get 13, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 13, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 0, .call 289, .local_set 11, .block (.empty) (wf_140_s14),
  .local_get 11, .local_get 0, .binop .i32 .add, .local_set 14, .i32_const 0#32, .local_set 15]

@[expose] def wf_140_s16 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 9, .local_get 7, .relop .i32 .ge_u, .br_if 0, .local_get 11, .local_get 9,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 8, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_140_s17 : List WInstr := [.block (.empty) (wf_140_s16), .local_get 0,
  .i32_const 24#32, .binop .i32 .add, .local_set 0, .local_get 6, .local_get 8, .i32_const 1#32,
  .binop .i32 .add, .local_tee 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_140_s18 : List WInstr := [.local_get 0, .local_get 12, .relop .i32 .eq,
  .br_if 0, .local_get 14, .local_get 11, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 7, .i32_const 0#32, .local_set 8, .local_get 12, .local_set 0,
  .loop (.empty) (wf_140_s17)]

@[expose] def wf_140_s19 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨136, 2⟩,
  .local_get 0, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 13,
  .local_get 0, .i32_const 1#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_140_s20 : List WInstr := [.local_get 15, .br_if 0, .local_get 4, .local_get 13,
  .call 289, .local_tee 0, .store .i32 .w32 ⟨136, 2⟩, .local_get 4, .local_get 0, .local_get 13,
  .binop .i32 .add, .store .i32 .w32 ⟨144, 2⟩, .i32_const 0#32, .local_set 0,
  .loop (.empty) (wf_140_s19), .local_get 4, .local_get 4, .load .i32 .w32 false ⟨136, 2⟩,
  .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨140, 2⟩]

@[expose] def wf_140_s21 : List WInstr := [.local_get 4, .i32_const 12#32, .binop .i32 .add,
  .call 139, .eqz .i32, .br_if 1, .local_get 4, .i32_const 12#32, .binop .i32 .add, .call 138,
  .local_get 0, .eqz .i32, .br_if 1, .local_get 0, .i32_const 4294967295#32, .binop .i32 .add,
  .local_set 0, .local_get 4, .load .i32 .w32 false ⟨152, 2⟩, .local_get 4,
  .load .i32 .w32 false ⟨156, 2⟩, .relop .i32 .ne, .br_if 0]

@[expose] def wf_140_s22 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨152, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨156, 2⟩, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_140_s21)]

@[expose] def wf_140_s23 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨112, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s24 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨124, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s25 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨136, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s26 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨152, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s27 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨164, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s28 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨188, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s29 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨176, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s30 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .call 292]

@[expose] def wf_140_s31 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨200, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s32 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨288, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s33 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨276, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s34 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨264, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s35 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨300, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .block (.empty) (wf_140_s32),
  .block (.empty) (wf_140_s33), .block (.empty) (wf_140_s34), .local_get 4, .i32_const 0#32,
  .store .i32 .w8 ⟨300, 0⟩]

@[expose] def wf_140_s36 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨244, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s37 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨232, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s38 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨220, 2⟩,
  .local_tee 0, .eqz .i32, .br_if 0, .local_get 0, .call 292]

@[expose] def wf_140_s39 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 304#32, .binop .i32 .sub, .local_tee 4, .local_set 18, .i32_const 1020#32,
  .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨4, 2⟩, .local_set 6, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 5, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 8, .local_get 5, .load .i32 .w32 false ⟨12, 2⟩, .local_set 9, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .load .i32 .w32 false ⟨0, 2⟩, .local_set 0,
  .local_get 10, .load .i32 .w32 false ⟨4, 2⟩, .local_set 11, .local_get 10,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 12, .local_get 4, .i32_const 228#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i64_const 137438953476#64, .store .i64 .w64 ⟨212, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨220, 2⟩, .local_get 6, .local_get 7, .binop .i32 .sub, .i32_const 24#32,
  .binop .i32 .div_s, .local_set 13, .block (.empty) (wf_140_s3), .local_get 4,
  .i32_const 249#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 0⟩, .local_get 4,
  .i64_const 0#64, .store .i64 .w64 ⟨244, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w8 ⟨300, 0⟩, .local_get 4, .i32_const 208#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨200, 3⟩,
  .block (.empty) (wf_140_s9), .local_get 3, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 0, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_140_s15), .local_get 5,
  .load .i32 .w32 false ⟨64, 2⟩]

@[expose] def wf_140_s40 : List WInstr := [.local_tee 0, .local_get 5,
  .load .i32 .w32 false ⟨60, 2⟩, .local_tee 12, .binop .i32 .sub, .i32_const 24#32,
  .binop .i32 .div_s, .local_set 6, .block (.empty) (wf_140_s18), .local_get 4,
  .i32_const 192#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 176#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨176, 3⟩,
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨172, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨164, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨160, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨152, 2⟩, .local_get 4, .i32_const 136#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨136, 3⟩, .block (.empty) (wf_140_s20),
  .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨132, 2⟩, .local_get 4, .i64_const 0#64,
  .store .i64 .w64 ⟨124, 2⟩, .local_get 4, .i32_const 0#32, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨112, 2⟩, .local_get 4, .local_get 1,
  .store .i32 .w32 ⟨92, 2⟩, .local_get 4, .local_get 5, .store .i32 .w32 ⟨88, 2⟩, .local_get 4,
  .local_get 10, .store .i32 .w32 ⟨84, 2⟩, .local_get 4, .local_get 4,
  .load .i32 .w32 false ⟨200, 2⟩, .local_tee 8, .store .i32 .w32 ⟨104, 2⟩, .i32_const 2#32,
  .local_set 0, .local_get 4, .local_get 4, .load .i32 .w32 false ⟨204, 2⟩, .local_get 8,
  .binop .i32 .sub]

@[expose] def wf_140_s41 : List WInstr := [.i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 4, .local_get 2, .load .i64 .w64 false ⟨0, 2⟩,
  .local_tee 17, .store .i64 .w64 ⟨96, 2⟩, .local_get 4, .local_get 6, .store .i32 .w32 ⟨72, 2⟩,
  .local_get 4, .local_get 12, .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .local_get 3,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 4, .local_get 17, .store .i64 .w64 ⟨24, 2⟩, .local_get 4,
  .local_get 5, .store .i32 .w32 ⟨16, 2⟩, .local_get 4, .local_get 10, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 4, .local_get 11, .store .i32 .w32 ⟨76, 2⟩, .local_get 4, .local_get 14,
  .local_get 11, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .store .i32 .w32 ⟨80, 2⟩, .local_get 4, .local_get 4, .i32_const 112#32, .binop .i32 .add,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 4, .local_get 4, .i32_const 124#32, .binop .i32 .add,
  .store .i32 .w32 ⟨60, 2⟩, .local_get 4, .local_get 4, .i32_const 136#32, .binop .i32 .add,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 4, .local_get 4, .i32_const 152#32, .binop .i32 .add,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 4, .i32_const 164#32, .binop .i32 .add,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .local_get 4, .i32_const 176#32, .binop .i32 .add,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 4, .local_get 4, .i32_const 200#32, .binop .i32 .add,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 4, .local_get 4, .i32_const 212#32, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 4, .local_get 4, .i32_const 84#32, .binop .i32 .add]

@[expose] def wf_140_s42 : List WInstr := [.store .i32 .w32 ⟨20, 2⟩, .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .call 138, .block (.empty) (wf_140_s22),
  .block (.empty) (wf_140_s23), .block (.empty) (wf_140_s24), .block (.empty) (wf_140_s25),
  .block (.empty) (wf_140_s26), .block (.empty) (wf_140_s27), .block (.empty) (wf_140_s28),
  .block (.empty) (wf_140_s29), .block (.empty) (wf_140_s30), .block (.empty) (wf_140_s31),
  .block (.empty) (wf_140_s35), .block (.empty) (wf_140_s36), .block (.empty) (wf_140_s37),
  .block (.empty) (wf_140_s38), .local_get 4, .i32_const 304#32, .binop .i32 .add,
  .local_set 18, .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_140_s43 : List WInstr :=
  wf_140_s39 ++ wf_140_s40 ++ wf_140_s41 ++ wf_140_s42

@[expose] def wf_140 : WFunc where
  name := "wasm_fn_139"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64,
    .i32]
  body := wf_140_s43

@[expose] def wf_141_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 4, .br_if 0, .i32_const 1#32, .return_]

@[expose] def wf_141_s1 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .relop .i32 .lt_u, .br_if 0, .i32_const 0#32,
  .return_]

@[expose] def wf_141_s2 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0, .block (.empty) (wf_141_s1),
  .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 8, .br 1]

@[expose] def wf_141_s3 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 8, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .return_]

@[expose] def wf_141_s4 : List WInstr := [.block (.empty) (wf_141_s2),
  .block (.empty) (wf_141_s3), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4]

@[expose] def wf_141_s5 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .i32_const 0#32, .relop .i32 .lt_s, .local_tee 9, .br_if 0, .local_get 0,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .relop .i32 .ge_u, .br_if 5,
  .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor, .local_set 15, .br 1]

@[expose] def wf_141_s6 : List WInstr := [.block (.empty) (wf_141_s5), .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_tee 15, .relop .i32 .le_u, .br_if 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14]

@[expose] def wf_141_s7 : List WInstr := [.local_get 12, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 14, .br 1]

@[expose] def wf_141_s8 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 14, .br 1]

@[expose] def wf_141_s9 : List WInstr := [.block (.empty) (wf_141_s7),
  .block (.empty) (wf_141_s8), .local_get 9, .i32_const 1#32, .binop .i32 .shr_u, .local_set 14]

@[expose] def wf_141_s10 : List WInstr := [.local_get 8, .local_get 12, .relop .i32 .ne,
  .br_if 0, .local_get 12, .local_get 13, .binop .i32 .sub, .local_tee 9,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 9, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 14, .i32_const 1#32, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_141_s9), .local_get 13, .local_get 14, .local_get 8, .local_get 14,
  .local_get 8, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 8,
  .call 303, .local_tee 13, .local_get 8, .binop .i32 .add, .local_set 12, .local_get 13,
  .local_get 9, .binop .i32 .add, .local_set 8]

@[expose] def wf_141_s11 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 0, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_141_s10), .local_get 8, .local_get 0, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8]

@[expose] def wf_141_s12 : List WInstr := [.block (.empty) (wf_141_s6), .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 14, .local_get 15, .binop .i32 .add, .local_get 0,
  .local_get 9, .select, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 3, .block (.empty) (wf_141_s11), .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_tee 4, .local_get 11, .relop .i32 .ne, .br_if 0]

@[expose] def wf_141_s13 : List WInstr := [.local_get 0, .local_get 9, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_141_s14 : List WInstr := [.local_get 4, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .i32_const 1#32, .binop .i32 .shr_u, .local_get 15, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_141_s15 : List WInstr := [.block (.empty) (wf_141_s13),
  .block (.empty) (wf_141_s14), .local_get 4, .i32_const 3#32, .binop .i32 .shr_u, .local_set 0]

@[expose] def wf_141_s16 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 4, .i32_const 4294967280#32, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 4#32, .binop .i32 .shr_s, .local_tee 15, .i32_const 1#32, .binop .i32 .add,
  .local_set 14, .block (.empty) (wf_141_s15), .local_get 3, .local_get 0, .local_get 14,
  .local_get 0, .local_get 14, .relop .i32 .gt_u, .select, .call 142, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 0]

@[expose] def wf_141_s17 : List WInstr := [.local_get 13, .local_get 8, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_141_s16), .local_get 0, .local_get 12, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 0, .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 13,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_141_s18 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 5, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 11, .relop .i32 .eq,
  .br_if 0, .i32_const 0#32, .local_set 12, .i32_const 0#32, .local_set 8, .i32_const 0#32,
  .local_set 13, .loop (.empty) (wf_141_s12), .block (.empty) (wf_141_s17), .local_get 13,
  .eqz .i32, .br_if 0, .local_get 13, .call 292]

@[expose] def wf_141_s19 : List WInstr := [.block (.empty) (wf_141_s4), .i32_const 0#32,
  .local_set 9, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4, .local_get 8,
  .binop .i32 .add, .local_get 0, .local_get 0, .i32_const 0#32, .relop .i32 .lt_s, .select,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 2,
  .block (.empty) (wf_141_s18), .local_get 5, .i32_const 16#32, .binop .i32 .add, .local_tee 5,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_141_s20 : List WInstr := [.loop (.empty) (wf_141_s19), .i32_const 1#32,
  .return_]

@[expose] def wf_141_s21 : List WInstr := [.block (.empty) (wf_141_s20), .i32_const 0#32,
  .local_set 9, .local_get 13, .eqz .i32, .br_if 0, .local_get 13, .call 292]

@[expose] def wf_141_s22 : List WInstr := [.block (.empty) (wf_141_s0), .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 5, .local_get 4, .i32_const 4#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 6, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_set 7,
  .block (.empty) (wf_141_s21), .local_get 9]

@[expose] def wf_141 : WFunc where
  name := "wasm_fn_140"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_141_s22

@[expose] def wf_142_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 4,
  .local_get 2, .local_set 5, .br 1]

@[expose] def wf_142_s1 : List WInstr := [.block (.empty) (wf_142_s0), .local_get 1,
  .i32_const 4#32, .binop .i32 .shl, .call 289, .local_set 4, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_142_s2 : List WInstr := [.local_get 4, .local_get 2, .binop .i32 .add,
  .local_tee 8, .local_get 5, .local_get 2, .binop .i32 .add, .local_tee 3,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_tee 8,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_set 2,
  .local_get 7, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 7, .br_if 0]

@[expose] def wf_142_s3 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .eq, .br_if 0,
  .local_get 6, .i32_const 4#32, .binop .i32 .shr_s, .local_set 7, .i32_const 0#32,
  .local_set 2, .loop (.empty) (wf_142_s2)]

@[expose] def wf_142_s4 : List WInstr := [.local_get 5, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .eqz .i32, .br_if 0, .local_get 2, .call 292]

@[expose] def wf_142_s5 : List WInstr := [.block (.empty) (wf_142_s4), .local_get 5,
  .i32_const 16#32, .binop .i32 .add, .local_tee 5, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_142_s6 : List WInstr := [.local_get 5, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_142_s5), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5]

@[expose] def wf_142_s7 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .call 292]

@[expose] def wf_142_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3,
  .block (.empty) (wf_142_s1), .local_get 3, .local_get 2, .binop .i32 .sub, .local_set 6,
  .block (.empty) (wf_142_s3), .block (.empty) (wf_142_s6), .block (.empty) (wf_142_s7),
  .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 6,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .local_get 1,
  .i32_const 4#32, .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_142 : WFunc where
  name := "wasm_fn_141"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_142_s8

@[expose] def wf_143_s0 : List WInstr := [.local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .relop .i32 .lt_u, .br_if 0, .i32_const 0#32,
  .return_]

@[expose] def wf_143_s1 : List WInstr := [.local_get 7, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .i32_const 0#32, .relop .i32 .lt_s, .br_if 0,
  .block (.empty) (wf_143_s0), .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor,
  .local_set 10, .br 1]

@[expose] def wf_143_s2 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 0, .i32_const 4294967295#32, .binop .i32 .xor, .local_tee 10, .relop .i32 .gt_u,
  .br_if 0, .i32_const 0#32, .return_]

@[expose] def wf_143_s3 : List WInstr := [.block (.empty) (wf_143_s1),
  .block (.empty) (wf_143_s2), .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2]

@[expose] def wf_143_s4 : List WInstr := [.local_get 0, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_143_s5 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 0, .br 1]

@[expose] def wf_143_s6 : List WInstr := [.block (.empty) (wf_143_s4),
  .block (.empty) (wf_143_s5), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 0]

@[expose] def wf_143_s7 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12, .i32_const 1#32, .binop .i32 .add,
  .local_set 13, .block (.empty) (wf_143_s6), .local_get 3, .local_get 11, .local_get 0,
  .local_get 13, .local_get 0, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 13, .call 303, .local_tee 0, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 3, .local_get 0, .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 0, .local_get 10, .binop .i32 .add, .local_set 0]

@[expose] def wf_143_s8 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨0, 0⟩, .br_if 0,
  .local_get 4, .load .i32 .w32 false ⟨12, 2⟩, .local_get 0, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 2, .local_get 0, .i32_const 1#32, .binop .i32 .shl, .local_set 2,
  .block (.empty) (wf_143_s7), .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_143_s9 : List WInstr := [.local_get 0, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 0, .br 1]

@[expose] def wf_143_s10 : List WInstr := [.local_get 10, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 12, .binop .i32 .add, .local_set 0, .br 1]

@[expose] def wf_143_s11 : List WInstr := [.block (.empty) (wf_143_s9),
  .block (.empty) (wf_143_s10), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 0]

@[expose] def wf_143_s12 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 0, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 12, .i32_const 1#32, .binop .i32 .add,
  .local_set 13, .block (.empty) (wf_143_s11), .local_get 3, .local_get 11, .local_get 0,
  .local_get 13, .local_get 0, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 13, .call 303, .local_tee 0, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 3, .local_get 0, .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨20, 2⟩,
  .local_get 0, .local_get 10, .binop .i32 .add, .local_set 0]

@[expose] def wf_143_s13 : List WInstr := [.block (.empty) (wf_143_s8), .local_get 0,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 1#32, .binop .i32 .or, .local_set 2,
  .block (.empty) (wf_143_s12), .local_get 0, .local_get 2, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_143_s14 : List WInstr := [.block (.empty) (wf_143_s13), .local_get 3,
  .local_get 0, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_143_s15 : List WInstr := [.block (.empty) (wf_143_s3), .i32_const 0#32,
  .local_set 11, .local_get 9, .local_get 2, .local_get 10, .binop .i32 .add, .local_get 0,
  .local_get 0, .i32_const 0#32, .relop .i32 .lt_s, .select, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 0, .i32_const 4294967295#32,
  .relop .i32 .eq, .br_if 2, .block (.empty) (wf_143_s14), .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_set 7, .local_get 8, .i32_const 4294967288#32, .binop .i32 .add,
  .local_tee 8, .br_if 0]

@[expose] def wf_143_s16 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 7, .i32_const 3#32, .binop .i32 .shl,
  .local_set 8, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .local_set 7, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .loop (.empty) (wf_143_s15)]

@[expose] def wf_143_s17 : List WInstr := [.local_get 0, .eqz .i32, .br_if 0, .local_get 0,
  .call 292]

@[expose] def wf_143_s18 : List WInstr := [.local_get 6, .local_get 5, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 7, .local_get 3,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 0, .binop .i32 .sub, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_143_s17), .local_get 3, .local_get 7, .call 289, .local_tee 0,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 0, .local_get 7, .binop .i32 .add,
  .store .i32 .w32 ⟨32, 2⟩, .br 1]

@[expose] def wf_143_s19 : List WInstr := [.block (.empty) (wf_143_s18), .local_get 6,
  .local_get 5, .relop .i32 .eq, .br_if 1]

@[expose] def wf_143_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 0, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 7,
  .local_get 0, .i32_const 1#32, .binop .i32 .add, .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_143_s21 : List WInstr := [.block (.empty) (wf_143_s19), .i32_const 0#32,
  .local_set 0, .loop (.empty) (wf_143_s20), .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨24, 2⟩, .local_get 7, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_143_s22 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 4#32, .binop .i32 .add, .local_tee 0,
  .local_get 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_143_s23 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 0, .local_get 8, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 7, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_143_s22)]

@[expose] def wf_143_s24 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 8, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .block (.empty) (wf_143_s23), .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .local_tee 8, .local_get 2, .relop .i32 .ne, .br_if 0]

@[expose] def wf_143_s25 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_143_s24)]

@[expose] def wf_143_s26 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 7, .i32_const 1#32, .binop .i32 .and, .br_if 0, .local_get 3,
  .load .i32 .w32 false ⟨24, 2⟩, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_143_s27 : List WInstr := [.block (.empty) (wf_143_s26), .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_tee 0, .local_get 8, .relop .i32 .ne, .br_if 0]

@[expose] def wf_143_s28 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 0, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 8, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_143_s27)]

@[expose] def wf_143_s29 : List WInstr := [.block (.empty) (wf_143_s16), .local_get 3,
  .local_get 3, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 0, .store .i32 .w32 ⟨28, 2⟩,
  .block (.empty) (wf_143_s21), .block (.empty) (wf_143_s25), .block (.empty) (wf_143_s28),
  .i32_const 1#32, .local_set 11]

@[expose] def wf_143_s30 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 4, .load .i32 .w32 false ⟨12, 2⟩, .local_set 5, .local_get 4,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 6, .block (.empty) (wf_143_s29), .local_get 11]

@[expose] def wf_143 : WFunc where
  name := "wasm_fn_142"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_143_s30

@[expose] def funcsS20 : List WFunc := [wf_139, wf_140, wf_141, wf_142, wf_143]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS20
