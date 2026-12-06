/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S19 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS19

open LeanQbe.T.Wasm

@[expose] def wf_131_s0 : List WInstr := [.local_get 3, .local_get 1, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 4, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 5,
  .br_if 0, .i32_const 1#32, .local_set 6, .br 1]

@[expose] def wf_131_s1 : List WInstr := [.local_get 8, .local_get 7, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8,
  .local_get 3, .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 10,
  .i32_const 4294967295#32, .relop .i32 .ne, .local_get 6, .binop .i32 .and, .local_set 6,
  .local_get 9, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 9, .br_if 0]

@[expose] def wf_131_s2 : List WInstr := [.block (.empty) (wf_131_s0), .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7, .local_get 2, .i32_const 144#32, .binop .i32 .add,
  .local_set 8, .local_get 5, .local_set 9, .i32_const 1#32, .local_set 6,
  .loop (.empty) (wf_131_s1)]

@[expose] def wf_131_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨24, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 9, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 15, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 15, .store .i32 .w32 ⟨0, 2⟩,
  .i32_const 1#32, .local_set 15, .br 1]

@[expose] def wf_131_s4 : List WInstr := [.block (.empty) (wf_131_s3), .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 14, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_get 10, .binop .i32 .add, .call 130, .local_get 3, .local_get 0,
  .load .i32 .w32 false ⟨32, 2⟩, .local_get 10, .binop .i32 .add, .local_tee 15,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 15,
  .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 14,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 15]

@[expose] def wf_131_s5 : List WInstr := [.block (.empty) (wf_131_s4), .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 13, .i32_const 4#32,
  .binop .i32 .add, .local_set 13, .local_get 9, .i32_const 4#32, .binop .i32 .add,
  .local_set 9, .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_set 3, .local_get 12,
  .local_get 10, .i32_const 12#32, .binop .i32 .add, .local_tee 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_131_s6 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 11,
  .i32_const 12#32, .binop .i32 .mul, .local_set 12, .local_get 2, .i32_const 120#32,
  .binop .i32 .add, .local_set 3, .i32_const 0#32, .local_set 10, .local_get 2,
  .i32_const 136#32, .binop .i32 .add, .local_tee 7, .local_set 13, .local_get 8, .local_set 9,
  .loop (.empty) (wf_131_s5)]

@[expose] def wf_131_s7 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨36, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 2, .local_get 2,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨112, 3⟩, .local_get 2,
  .load .i32 .w8 false ⟨32, 0⟩, .local_tee 9, .eqz .i32, .br_if 2, .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨12, 2⟩, .local_get 1, .i32_const 28#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 3, .local_get 2, .load .i64 .w64 false ⟨8, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 9, .store .i32 .w8 ⟨24, 0⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .br 2]

@[expose] def wf_131_s8 : List WInstr := [.local_get 9, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_131_s9 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_131_s10 : List WInstr := [.block (.empty) (wf_131_s8),
  .block (.empty) (wf_131_s9), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_131_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .local_get 3,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 9, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .binop .i32 .sub, .local_tee 10,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add, .local_set 13,
  .block (.empty) (wf_131_s10), .local_get 3, .local_get 7, .local_get 9, .local_get 13,
  .local_get 9, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 13, .call 303, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 9,
  .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 10,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_131_s12 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 68#32, .binop .i32 .add, .local_get 2, .i32_const 128#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .local_get 5,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 2, .local_get 4, .store .i32 .w32 ⟨48, 2⟩, .local_get 2,
  .local_get 2, .load .i64 .w64 false ⟨120, 3⟩, .store .i64 .w64 ⟨60, 2⟩, .local_get 2,
  .local_get 11, .store .i32 .w32 ⟨76, 2⟩, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨44, 2⟩, .local_get 2, .local_get 2,
  .i32_const 144#32, .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .i32_const 80#32,
  .binop .i32 .add, .local_get 0, .local_get 1, .call 132, .local_get 2, .local_get 2,
  .i32_const 44#32, .binop .i32 .add, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩, .call 133,
  .block (.empty) (wf_131_s7), .block (.empty) (wf_131_s11), .local_get 9, .local_get 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 9, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_131_s13 : List WInstr := [.local_get 9, .local_get 7, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_131_s14 : List WInstr := [.local_get 10, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6,
  .binop .i32 .add, .local_set 9, .br 1]

@[expose] def wf_131_s15 : List WInstr := [.block (.empty) (wf_131_s13),
  .block (.empty) (wf_131_s14), .local_get 10, .i32_const 1#32, .binop .i32 .shr_u,
  .local_set 9]

@[expose] def wf_131_s16 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .local_get 3,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 9, .local_get 3,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .binop .i32 .sub, .local_tee 10,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add, .local_set 13,
  .block (.empty) (wf_131_s15), .local_get 3, .local_get 7, .local_get 9, .local_get 13,
  .local_get 9, .local_get 13, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 13, .call 303, .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 9,
  .local_get 13, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 9, .local_get 10,
  .binop .i32 .add, .local_set 9]

@[expose] def wf_131_s17 : List WInstr := [.block (.empty) (wf_131_s12),
  .block (.empty) (wf_131_s16), .local_get 9, .local_get 1, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .local_get 9, .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1,
  .binop .i32 .add, .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_131_s18 : List WInstr := [.local_get 9, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 4#32, .binop .i32 .add, .local_set 3, .local_get 8, .i32_const 4#32,
  .binop .i32 .add, .local_set 8, .local_get 11, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 11, .br_if 0]

@[expose] def wf_131_s19 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 2,
  .i32_const 112#32, .binop .i32 .add, .local_set 3, .loop (.empty) (wf_131_s18)]

@[expose] def wf_131_s20 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 160#32, .binop .i32 .sub, .local_tee 2, .local_set 16, .i32_const 1020#32,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3, .local_get 2, .i32_const 144#32, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨144, 3⟩, .block (.empty) (wf_131_s2), .local_get 4,
  .load .i32 .w8 false ⟨2, 0⟩, .local_set 11, .local_get 2, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨136, 3⟩, .local_get 2, .i32_const 120#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨120, 3⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_set 8,
  .block (.empty) (wf_131_s6), .local_get 2, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨112, 3⟩, .block (.empty) (wf_131_s17), .block (.empty) (wf_131_s19),
  .local_get 2, .i32_const 160#32, .binop .i32 .add, .local_set 16, .i32_const 1020#32,
  .local_get 16, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_131 : WFunc where
  name := "wasm_fn_130"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32]
  body := wf_131_s20

@[expose] def wf_132_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨64, 2⟩,
  .local_get 2, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 4294967295#32, .relop .i32 .ne,
  .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨28, 0⟩, .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_132_s1 : List WInstr := [.local_get 1, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 3, .local_get 2, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 1, .i32_const 1#32, .binop .i32 .shr_u, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 1#32, .binop .i32 .add, .local_set 2]

@[expose] def wf_132_s2 : List WInstr := [.local_get 6, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 4294967295#32, .relop .i32 .eq,
  .br_if 1, .block (.empty) (wf_132_s1), .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_set 4, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5,
  .br_if 0]

@[expose] def wf_132_s3 : List WInstr := [.local_get 3, .local_get 4, .local_get 2,
  .local_get 3, .i32_const 31#32, .binop .i32 .add, .call 134, .local_get 4,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_132_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 1, .local_get 3, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 0#32, .local_get 2, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2,
  .local_get 3, .i32_const 31#32, .binop .i32 .add, .call 134, .local_get 4,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 4, .local_get 2, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_132_s5 : List WInstr := [.local_get 5, .local_get 4, .relop .i32 .eq, .br_if 0,
  .local_get 7, .local_get 6, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_132_s6 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 1, .local_tee 5, .i32_const 4#32, .binop .i32 .add, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 6, .relop .i32 .eq, .br_if 0, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .block (.empty) (wf_132_s5), .local_get 7,
  .local_set 4]

@[expose] def wf_132_s7 : List WInstr := [.block (.empty) (wf_132_s6), .local_get 2,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 2, .br_if 0, .br 2]

@[expose] def wf_132_s8 : List WInstr := [.local_get 2, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 4, .loop (.empty) (wf_132_s3), .local_get 3, .local_get 5,
  .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add, .local_set 4,
  .loop (.empty) (wf_132_s4), .local_get 5, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 2, .local_get 3, .local_tee 1, .local_set 4, .loop (.empty) (wf_132_s7)]

@[expose] def wf_132_s9 : List WInstr := [.block (.empty) (wf_132_s8), .local_get 3,
  .local_set 4, .local_get 2, .br_if 0, .local_get 3, .local_get 5, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_132_s10 : List WInstr := [.block (.empty) (wf_132_s9), .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 2]

@[expose] def wf_132_s11 : List WInstr := [.local_get 5, .local_get 4, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .local_tee 4, .load .i32 .w8 false ⟨20, 0⟩, .local_tee 5,
  .eqz .i32, .br_if 0, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4,
  .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_set 6,
  .loop (.empty) (wf_132_s2), .local_get 2, .i32_const 2#32, .binop .i32 .shl, .local_set 5,
  .block (.empty) (wf_132_s10), .local_get 2, .local_get 3, .relop .i32 .eq, .br_if 0,
  .local_get 2, .local_get 3, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 2, .i32_const 7#32, .relop .i32 .lt_u, .br_if 1]

@[expose] def wf_132_s12 : List WInstr := [.block (.empty) (wf_132_s11), .i32_const 0#32,
  .local_set 2, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_132_s13 : List WInstr := [.block (.empty) (wf_132_s12), .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .local_tee 4, .local_get 2, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .i32_const 1#32, .local_set 2]

@[expose] def wf_132_s14 : List WInstr := [.block (.empty) (wf_132_s0), .local_get 1,
  .load .i32 .w32 false ⟨56, 2⟩, .local_set 5, .i32_const 0#32, .local_set 2, .local_get 3,
  .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_132_s13), .local_get 0,
  .local_get 2, .store .i32 .w8 ⟨28, 0⟩]

@[expose] def wf_132_s15 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_132_s14), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_132 : WFunc where
  name := "wasm_fn_131"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_132_s15

@[expose] def wf_133_s0 : List WInstr := [.local_get 5, .local_get 4, .local_get 6,
  .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .binop .i32 .add, .local_tee 5,
  .i32_const 1#32, .binop .i32 .add, .local_tee 4, .br_if 0, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨64, 2⟩, .local_get 2, .i32_const 72#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_133_s1 : List WInstr := [.local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .i32_const 4#32, .binop .i32 .add, .local_tee 8, .eqz .i32, .local_tee 9, .br_if 0,
  .local_get 6, .i32_const 255#32, .local_get 8, .memory_fill]

@[expose] def wf_133_s2 : List WInstr := [.local_get 9, .br_if 0, .local_get 5, .i32_const 0#32,
  .local_get 8, .memory_fill]

@[expose] def wf_133_s3 : List WInstr := [.block (.empty) (wf_133_s0), .local_get 2,
  .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 289, .local_tee 6,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 2, .local_get 6, .local_get 4, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨60, 2⟩, .block (.empty) (wf_133_s1), .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨64, 2⟩, .local_get 2, .local_get 7,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 2, .i32_const 72#32, .binop .i32 .add, .local_tee 6,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 4, .call 289, .local_tee 5,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 6, .local_get 5, .local_get 4, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_133_s2), .local_get 2,
  .local_get 4, .store .i32 .w32 ⟨68, 2⟩]

@[expose] def wf_133_s4 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨88, 0⟩, .br_if 0,
  .local_get 2, .i64_const 687194767366#64, .store .i64 .w64 ⟨44, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .local_get 4, .load .i32 .w32 false ⟨4, 2⟩, .local_set 6, .local_get 4,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 4, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨52, 2⟩, .local_get 2, .i32_const 60#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_133_s3), .local_get 2, .i32_const 1#32,
  .store .i32 .w8 ⟨88, 0⟩, .local_get 2, .i32_const 0#32, .store .i32 .w32 ⟨84, 2⟩,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨76, 2⟩]

@[expose] def wf_133_s5 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨36, 0⟩, .br_if 0,
  .local_get 0, .local_get 1, .local_get 2, .call 136, .local_get 0,
  .load .i32 .w8 false ⟨36, 0⟩, .br_if 0, .local_get 2, .i32_const 44#32, .binop .i32 .add,
  .local_set 3, .block (.empty) (wf_133_s4), .local_get 0, .local_get 1, .local_get 3,
  .call 136]

@[expose] def wf_133_s6 : List WInstr := [.local_get 0, .local_get 1, .call 135,
  .block (.empty) (wf_133_s5)]

@[expose] def wf_133 : WFunc where
  name := "wasm_fn_132"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_133_s6

@[expose] def wf_134_s0 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .local_get 4, .local_get 5,
  .local_get 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 0, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .lt_u, .select, .local_set 5]

@[expose] def wf_134_s1 : List WInstr := [.local_get 5, .local_get 1, .local_get 6,
  .local_get 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .lt_u, .select, .local_set 5,
  .block (.empty) (wf_134_s0), .local_get 5, .local_get 1, .relop .i32 .eq, .br_if 1,
  .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 0,
  .local_get 5, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 6,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .local_set 1, .local_get 5, .i32_const 1#32,
  .binop .i32 .shl, .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_134_s2 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 0, .local_get 1, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .loop (.empty) (wf_134_s1)]

@[expose] def wf_134_s3 : List WInstr := [.block (.empty) (wf_134_s2)]

@[expose] def wf_134 : WFunc where
  name := "wasm_fn_133"
  typeIdx := 2
  locals := [.i32, .i32, .i32]
  body := wf_134_s3

@[expose] def wf_135_s0 : List WInstr := [.local_get 8, .local_get 7,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .binop .i32 .and, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 8, .local_get 7, .i32_const 4#32,
  .binop .i32 .add, .local_set 7, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_135_s1 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 2, .i32_const 204#32,
  .binop .i32 .add, .local_set 8, .loop (.empty) (wf_135_s0)]

@[expose] def wf_135_s2 : List WInstr := [.local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 6, .relop .i32 .eq, .br_if 1, .local_get 7, .i32_const 16#32, .binop .i32 .add,
  .local_set 7, .local_get 8, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8,
  .eqz .i32, .br_if 2, .br 0]

@[expose] def wf_135_s3 : List WInstr := [.loop (.empty) (wf_135_s2)]

@[expose] def wf_135_s4 : List WInstr := [.local_get 11, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 152#32, .binop .i32 .add, .local_set 7, .local_get 11, .local_set 8,
  .block (.empty) (wf_135_s3), .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 4]

@[expose] def wf_135_s5 : List WInstr := [.local_get 4, .local_get 11, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12,
  .i32_const 1#32, .binop .i32 .shr_u, .local_set 6, .block (.empty) (wf_135_s4), .local_get 2,
  .i32_const 152#32, .binop .i32 .add, .local_get 11, .i32_const 4#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 7, .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .local_get 11, .i32_const 3#32, .binop .i32 .shl, .load .i64 .w64 false ⟨1672, 3⟩,
  .local_get 10, .binop .i64 .and, .local_get 10, .i64_const 0#64, .local_get 12,
  .i32_const 1#32, .binop .i32 .and, .select, .binop .i64 .xor, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 11, .i32_const 1#32, .binop .i32 .add, .local_tee 11, .local_get 3,
  .relop .i32 .ne, .br_if 0]

@[expose] def wf_135_s6 : List WInstr := [.local_get 2, .i32_const 128#32, .binop .i32 .add,
  .local_get 7, .binop .i32 .add, .local_get 7, .i32_const 1672#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 10, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 7, .i32_const 8#32, .binop .i32 .add, .local_set 7, .local_get 8,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .br_if 0, .br 2]

@[expose] def wf_135_s7 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 11, .loop (.empty) (wf_135_s5), .local_get 2, .i32_const 144#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 128#32, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨128, 3⟩, .i32_const 0#32, .local_set 7, .local_get 3,
  .local_set 8, .loop (.empty) (wf_135_s6)]

@[expose] def wf_135_s8 : List WInstr := [.block (.empty) (wf_135_s7), .local_get 2,
  .i32_const 128#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 128#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i64_const 0#64,
  .store .i64 .w64 ⟨128, 3⟩]

@[expose] def wf_135_s9 : List WInstr := [.local_get 2, .i32_const 48#32, .binop .i32 .add,
  .local_get 2, .i32_const 12#32, .binop .i32 .add, .call 149, .eqz .i32, .br_if 0,
  .local_get 0, .local_get 2, .load .i64 .w64 false ⟨12, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 6,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .local_get 2, .i32_const 12#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 1#32, .local_set 7, .br 1]

@[expose] def wf_135_s10 : List WInstr := [.block (.empty) (wf_135_s9), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_135_s11 : List WInstr := [.block (.empty) (wf_135_s8), .local_get 2,
  .local_get 2, .load .i32 .w16 false ⟨204, 1⟩, .store .i32 .w16 ⟨109, 0⟩, .local_get 2,
  .local_get 9, .store .i32 .w32 ⟨124, 2⟩, .local_get 2, .local_get 3,
  .store .i32 .w32 ⟨120, 2⟩, .local_get 2, .local_get 5, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨108, 0⟩, .local_get 2, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 7, .store .i32 .w32 ⟨112, 2⟩, .local_get 2, .local_get 2, .i32_const 206#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨111, 0⟩, .local_get 2,
  .local_get 2, .i32_const 128#32, .binop .i32 .add, .store .i32 .w32 ⟨116, 2⟩, .local_get 2,
  .i32_const 88#32, .binop .i32 .add, .local_get 2, .i32_const 108#32, .binop .i32 .add,
  .call 148, .local_get 2, .i32_const 60#32, .binop .i32 .add, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2,
  .local_get 10, .store .i64 .w64 ⟨80, 3⟩, .local_get 2, .local_get 3, .store .i32 .w32 ⟨76, 2⟩,
  .local_get 2, .local_get 7, .store .i32 .w32 ⟨68, 2⟩, .local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨48, 2⟩, .local_get 2, .local_get 1,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨52, 2⟩, .local_get 2, .local_get 2,
  .i32_const 152#32, .binop .i32 .add, .store .i32 .w32 ⟨72, 2⟩, .i32_const 0#32, .local_set 7,
  .local_get 2, .i32_const 12#32, .binop .i32 .add, .i32_const 32#32, .binop .i32 .add,
  .local_tee 8, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .i32_const 12#32]

@[expose] def wf_135_s12 : List WInstr := [.binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .local_tee 6, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i32_const 12#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 11, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩,
  .block (.empty) (wf_135_s10), .local_get 0, .local_get 7, .store .i32 .w8 ⟨36, 0⟩]

@[expose] def wf_135_s13 : List WInstr :=
  wf_135_s11 ++ wf_135_s12

@[expose] def wf_135_s14 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 208#32, .binop .i32 .sub, .local_tee 2, .local_set 13, .i32_const 1020#32,
  .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .local_set 3, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 4, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .load .i32 .w8 false ⟨1, 0⟩, .local_set 6,
  .local_get 2, .i32_const 206#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 2, .i32_const 0#32, .store .i32 .w16 ⟨204, 1⟩, .block (.empty) (wf_135_s1),
  .local_get 2, .i32_const 192#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 184#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 176#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 152#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 152#32, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .i64_const 0#64, .store .i64 .w64 ⟨152, 3⟩, .i64_const 18446744073709551615#64,
  .i64_const 18446744073709551615#64, .i32_const 1#32, .local_get 3, .binop .i32 .shl,
  .local_tee 9, .extend_i32_u, .binop .i64 .shl, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_get 3, .i32_const 5#32, .relop .i32 .gt_u, .select, .local_set 10,
  .block (.empty) (wf_135_s13), .local_get 2, .i32_const 208#32, .binop .i32 .add]

@[expose] def wf_135_s15 : List WInstr := [.local_set 13, .i32_const 1020#32, .local_get 13,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_135_s16 : List WInstr :=
  wf_135_s14 ++ wf_135_s15

@[expose] def wf_135 : WFunc where
  name := "wasm_fn_134"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32]
  body := wf_135_s16

@[expose] def wf_136_s0 : List WInstr := [.local_get 6, .local_get 4,
  .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .binop .i32 .and, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_set 6, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .local_set 4, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 5, .br_if 0]

@[expose] def wf_136_s1 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_set 4, .local_get 3, .i32_const 12#32,
  .binop .i32 .add, .local_set 6, .loop (.empty) (wf_136_s0)]

@[expose] def wf_136_s2 : List WInstr := [.local_get 1, .load .i32 .w8 false ⟨64, 0⟩, .eqz .i32,
  .br_if 0, .local_get 0, .local_get 1, .local_get 3, .i32_const 12#32, .binop .i32 .add,
  .local_get 1, .i32_const 36#32, .binop .i32 .add, .call 150, .local_get 0,
  .load .i32 .w8 false ⟨36, 0⟩, .br_if 1]

@[expose] def wf_136_s3 : List WInstr := [.local_get 0, .local_get 1, .local_get 3,
  .i32_const 12#32, .binop .i32 .add, .local_get 4, .call 150, .local_get 0,
  .load .i32 .w8 false ⟨36, 0⟩, .br_if 2, .local_get 4, .i32_const 28#32, .binop .i32 .add,
  .local_tee 4, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_136_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .local_get 5, .local_set 4, .loop (.empty) (wf_136_s3)]

@[expose] def wf_136_s5 : List WInstr := [.block (.empty) (wf_136_s4), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_136_s6 : List WInstr := [.block (.empty) (wf_136_s2), .local_get 3,
  .local_get 1, .local_get 2, .call 151, .block (.empty) (wf_136_s5), .local_get 5, .eqz .i32,
  .br_if 0, .local_get 5, .call 292]

@[expose] def wf_136_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 3, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .load .i32 .w8 false ⟨1, 0⟩, .local_set 5, .local_get 3, .i32_const 14#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w16 ⟨12, 1⟩, .block (.empty) (wf_136_s1), .block (.empty) (wf_136_s6),
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_136 : WFunc where
  name := "wasm_fn_135"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := wf_136_s7

@[expose] def wf_137_s0 : List WInstr := [.local_get 9, .local_get 10, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 9, .br 1]

@[expose] def wf_137_s1 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 9, .br 1]

@[expose] def wf_137_s2 : List WInstr := [.block (.empty) (wf_137_s0),
  .block (.empty) (wf_137_s1), .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_set 9]

@[expose] def wf_137_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 8, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .local_get 8,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 9, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .binop .i32 .sub, .local_tee 11,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 12, .i32_const 1#32, .binop .i32 .add, .local_set 7,
  .block (.empty) (wf_137_s2), .local_get 8, .local_get 10, .local_get 9, .local_get 7,
  .local_get 9, .local_get 7, .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 9, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 7,
  .local_get 9, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 7, .local_get 11,
  .binop .i32 .add, .local_set 9, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 7]

@[expose] def wf_137_s4 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 6, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .br_if 0, .block (.empty) (wf_137_s3), .local_get 9,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 9, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 7, .local_get 6, .binop .i32 .add,
  .i32_const 1#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_137_s5 : List WInstr := [.local_get 6, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_137_s6 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_137_s7 : List WInstr := [.block (.empty) (wf_137_s5),
  .block (.empty) (wf_137_s6), .local_get 8, .i32_const 2#32, .binop .i32 .shr_u, .local_set 6]

@[expose] def wf_137_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 7, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .local_get 7,
  .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 6, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .binop .i32 .sub, .local_tee 8,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 8, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add, .local_set 11,
  .block (.empty) (wf_137_s7), .local_get 7, .local_get 9, .local_get 6, .local_get 11,
  .local_get 6, .local_get 11, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl,
  .local_tee 11, .call 303, .local_tee 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 6,
  .local_get 11, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 6, .local_get 8,
  .binop .i32 .add, .local_set 6]

@[expose] def wf_137_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_get 1, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0, .local_get 0,
  .load .i32 .w32 false ⟨28, 2⟩, .load .i32 .w32 false ⟨0, 2⟩, .local_get 1, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 5, .relop .i32 .eq, .br_if 0, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_get 1, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_137_s4), .block (.empty) (wf_137_s8), .local_get 6, .local_get 5,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 6, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .local_get 6, .i32_const 8#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_137_s10 : List WInstr := [.block (.empty) (wf_137_s9), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 4, .local_get 3, .i32_const 1#32,
  .binop .i32 .add, .local_tee 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_137_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 2, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 1, .local_get 2,
  .load .i32 .w32 false ⟨12, 2⟩, .local_tee 3, .relop .i32 .eq, .br_if 0, .local_get 1,
  .local_get 3, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_set 4,
  .i32_const 0#32, .local_set 1, .i32_const 0#32, .local_set 3, .loop (.empty) (wf_137_s10)]

@[expose] def wf_137_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨48, 2⟩,
  .local_tee 1, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨4, 2⟩,
  .block (.empty) (wf_137_s11)]

@[expose] def wf_137 : WFunc where
  name := "wasm_fn_136"
  typeIdx := 8
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_137_s12

@[expose] def wf_138_s0 : List WInstr := [.local_get 8, .local_get 7, .binop .i32 .sub,
  .i32_const 4294967292#32, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .and,
  .i32_const 4#32, .binop .i32 .add, .local_tee 8, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 255#32, .local_get 8, .memory_fill]

@[expose] def wf_138_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .local_get 6,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_138_s0), .local_get 7, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_138_s2 : List WInstr := [.local_get 7, .local_get 5,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 1, .store .i32 .w32 ⟨0, 2⟩, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .local_set 5, .local_get 1, .i32_const 2#32, .binop .i32 .add, .local_set 1, .local_get 8,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_138_s3 : List WInstr := [.local_get 1, .local_get 5, .relop .i32 .eq, .br_if 0,
  .local_get 1, .local_get 5, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 8, .i32_const 2#32, .local_set 1, .loop (.empty) (wf_138_s2)]

@[expose] def wf_138_s4 : List WInstr := [.local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 5, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 28#32, .binop .i32 .add, .local_tee 5,
  .local_get 1, .relop .i32 .ne, .br_if 0]

@[expose] def wf_138_s5 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .local_get 6, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_138_s4)]

@[expose] def wf_138_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨44, 2⟩,
  .local_tee 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .local_get 5,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .relop .i32 .eq, .br_if 0, .local_get 5,
  .local_get 1, .binop .i32 .sub, .local_tee 5, .eqz .i32, .br_if 0, .local_get 1,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_138_s7 : List WInstr := [.local_get 0, .local_get 5, .call 131, .local_get 4,
  .local_get 5, .i32_const 1#32, .binop .i32 .add, .local_tee 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_138_s8 : List WInstr := [.local_get 2, .local_get 3, .relop .i32 .eq, .br_if 0,
  .i32_const 0#32, .local_set 5, .loop (.empty) (wf_138_s7)]

@[expose] def wf_138_s9 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 2, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub, .i32_const 24#32,
  .binop .i32 .div_s, .local_set 4, .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_set 5,
  .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_set 1, .block (.empty) (wf_138_s1),
  .block (.empty) (wf_138_s3), .block (.empty) (wf_138_s5), .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_tee 5, .local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨4, 2⟩, .block (.empty) (wf_138_s6), .block (.empty) (wf_138_s8),
  .local_get 0, .call 137]

@[expose] def wf_138 : WFunc where
  name := "wasm_fn_137"
  typeIdx := 8
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_138_s9

@[expose] def funcsS19 : List WFunc := [wf_131, wf_132, wf_133, wf_134, wf_135, wf_136, wf_137,
  wf_138]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS19
