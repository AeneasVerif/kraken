/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S41 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS41

open LeanQbe.T.Wasm

@[expose] def wf_278_s0 : List WInstr := [.block (.empty) [.local_get 1, .br_table [0, 0, 1] 3],
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 2, .local_get 4, .i32_const 4294967167#32, .binop .i32 .add, .i32_const 4294967168#32,
  .relop .i32 .lt_u, .br_if 2, .local_get 3, .i32_const 1#32, .binop .i32 .and, .eqz .i32,
  .br_if 1, .br 2]

@[expose] def wf_278_s1 : List WInstr := [.block (.empty) (wf_278_s0), .local_get 4,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 1, .local_get 3, .i32_const 4#32, .binop .i32 .and,
  .br_if 1, .local_get 4, .i32_const 256#32, .relop .i32 .gt_u, .br_if 1, .local_get 4,
  .i32_const 1#32, .binop .i32 .shr_u, .local_set 4]

@[expose] def wf_278_s2 : List WInstr := [.local_get 4, .br_if 0, .i64_const 0#64, .local_set 6,
  .i64_const 0#64, .local_set 7, .br 1]

@[expose] def wf_278_s3 : List WInstr := [.local_get 4, .i32_const 127#32, .relop .i32 .gt_u,
  .br_if 0, .block (.empty) (wf_278_s2), .local_get 2, .i64_const 18446744073709551615#64,
  .i64_const 18446744073709551615#64, .local_get 4, .call 297, .local_get 2,
  .load .i64 .w64 false ⟨8, 3⟩, .i64_const 18446744073709551615#64, .binop .i64 .xor,
  .local_set 7, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .i64_const 18446744073709551615#64,
  .binop .i64 .xor, .local_set 6]

@[expose] def wf_278_s4 : List WInstr := [.local_get 1, .i32_const 2#32, .relop .i32 .ne,
  .br_if 0, .local_get 2, .i32_const 16#32, .binop .i32 .add, .call 280, .local_set 5, .br 1]

@[expose] def wf_278_s5 : List WInstr := [.block (.empty) (wf_278_s4), .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .call 281, .local_set 5]

@[expose] def wf_278_s6 : List WInstr := [.block (.empty) (wf_278_s1),
  .i64_const 18446744073709551615#64, .local_set 6, .i64_const 18446744073709551615#64,
  .local_set 7, .block (.empty) (wf_278_s3), .local_get 2, .i32_const 68#32, .binop .i32 .add,
  .local_get 0, .call 279, .local_get 2, .local_get 7, .store .i64 .w64 ⟨40, 3⟩, .local_get 2,
  .local_get 6, .store .i64 .w64 ⟨32, 3⟩, .local_get 2, .local_get 0, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 0,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .local_get 4, .store .i32 .w32 ⟨28, 2⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨72, 2⟩, .local_get 0, .binop .i32 .sub, .i32_const 5#32,
  .binop .i32 .shr_s, .store .i32 .w32 ⟨24, 2⟩, .local_get 2, .local_get 1,
  .store .i32 .w32 ⟨48, 2⟩, .block (.empty) (wf_278_s5), .local_get 0, .eqz .i32, .br_if 0,
  .local_get 0, .call 292]

@[expose] def wf_278_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 2, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .binop .i32 .sub, .local_tee 3, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 4, .i32_const 0#32, .local_set 5, .block (.empty) (wf_278_s6),
  .local_get 2, .i32_const 80#32, .binop .i32 .add, .local_set 8, .i32_const 1020#32,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 5]

@[expose] def wf_278 : WFunc where
  name := "wasm_fn_277"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i32]
  body := wf_278_s7

@[expose] def wf_279_s0 : List WInstr := [.local_get 5, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_set 5,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4, .br_if 0]

@[expose] def wf_279_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .binop .i32 .add, .i32_const 1#32, .binop .i32 .add, .local_tee 4, .eqz .i32, .br_if 0,
  .local_get 0, .local_get 4, .i32_const 5#32, .binop .i32 .shl, .local_tee 5, .call 289,
  .local_tee 2, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 2, .local_get 5,
  .binop .i32 .add, .local_tee 3, .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_set 5,
  .loop (.empty) (wf_279_s0), .local_get 0, .local_get 3, .store .i32 .w32 ⟨4, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 3]

@[expose] def wf_279_s2 : List WInstr := [.local_get 5, .i32_const 56#32, .binop .i32 .add,
  .local_get 6, .i64_const 15755400384260043839#64, .binop .i64 .add, .local_tee 7,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 48#32, .binop .i32 .add,
  .local_get 6, .i64_const 4354685564936845354#64, .binop .i64 .add, .local_tee 7,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 40#32, .binop .i32 .add,
  .local_get 6, .i64_const 11400714819323198485#64, .binop .i64 .add, .local_tee 7,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32]

@[expose] def wf_279_s3 : List WInstr := [.binop .i32 .add, .local_tee 5, .local_get 6,
  .i64_const 30#64, .binop .i64 .shr_u, .local_get 6, .binop .i64 .xor,
  .i64_const 13787848793156543929#64, .binop .i64 .mul, .local_tee 7, .i64_const 27#64,
  .binop .i64 .shr_u, .local_get 7, .binop .i64 .xor, .i64_const 10723151780598845931#64,
  .binop .i64 .mul, .local_tee 7, .i64_const 31#64, .binop .i64 .shr_u, .local_get 7,
  .binop .i64 .xor, .i64_const 18446744073709551612#64, .binop .i64 .and, .i64_const 2#64,
  .binop .i64 .or, .store .i64 .w64 ⟨0, 3⟩, .local_get 6, .i64_const 8709371129873690708#64,
  .binop .i64 .add, .local_set 6, .local_get 4, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 4, .br_if 0]

@[expose] def wf_279_s4 : List WInstr :=
  wf_279_s2 ++ wf_279_s3

@[expose] def wf_279_s5 : List WInstr := [.local_get 3, .eqz .i32, .br_if 0, .local_get 3,
  .i32_const 1#32, .binop .i32 .add, .local_tee 5, .i32_const 2#32, .local_get 5,
  .i32_const 2#32, .relop .i32 .gt_u, .select, .i32_const 4294967295#32, .binop .i32 .add,
  .local_set 4, .i64_const 4354685564936845354#64, .local_set 6, .local_get 2, .local_set 5,
  .loop (.empty) (wf_279_s4)]

@[expose] def wf_279_s6 : List WInstr := [.local_get 2, .local_get 4, .i32_const 4#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .i32_const 4#32,
  .binop .i32 .shl, .i32_const 4294967264#32, .binop .i32 .and, .binop .i32 .add, .local_tee 1,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 10, .local_get 2, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .i32_const 4#32, .binop .i32 .shl,
  .i32_const 4294967264#32, .binop .i32 .and, .binop .i32 .add, .local_tee 0,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 12, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩,
  .local_set 13, .local_get 0, .load .i64 .w64 false ⟨8, 3⟩, .local_set 14, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .local_set 15, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 16, .local_get 5, .i32_const 56#32, .binop .i32 .add, .local_get 1,
  .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64, .i64_const 0#64,
  .local_get 9, .i32_const 1#32, .binop .i32 .and, .select, .local_tee 6, .binop .i64 .xor,
  .local_get 0, .load .i64 .w64 false ⟨24, 3⟩, .i64_const 18446744073709551615#64,
  .i64_const 0#64, .local_get 11, .i32_const 1#32, .binop .i32 .and, .select, .local_tee 7,
  .binop .i64 .xor, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 48#32,
  .binop .i32 .add, .local_get 15, .local_get 6, .binop .i64 .xor, .local_get 16, .local_get 7,
  .binop .i64 .xor, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 40#32,
  .binop .i32 .add, .local_get 13, .local_get 6, .binop .i64 .xor]

@[expose] def wf_279_s7 : List WInstr := [.local_get 14, .local_get 7, .binop .i64 .xor,
  .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .i32_const 32#32, .binop .i32 .add,
  .local_tee 5, .local_get 10, .local_get 6, .binop .i64 .xor, .local_get 12, .local_get 7,
  .binop .i64 .xor, .binop .i64 .and, .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .local_set 4, .local_get 3, .i32_const 1#32, .binop .i32 .add, .local_tee 3,
  .local_get 8, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_279_s8 : List WInstr :=
  wf_279_s6 ++ wf_279_s7

@[expose] def wf_279_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 0, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 2, .local_get 3, .i32_const 5#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 5, .local_get 0, .local_get 4, .binop .i32 .sub, .i32_const 3#32,
  .binop .i32 .shr_s, .local_set 8, .i32_const 0#32, .local_set 3, .loop (.empty) (wf_279_s8)]

@[expose] def wf_279_s10 : List WInstr := [.local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 2, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_279_s1),
  .block (.empty) (wf_279_s5), .block (.empty) (wf_279_s9)]

@[expose] def wf_279 : WFunc where
  name := "wasm_fn_278"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i64, .i32, .i64, .i64, .i64, .i64,
    .i64]
  body := wf_279_s10

@[expose] def wf_280_s0 : List WInstr := [.i32_const 1#32, .local_set 4, .local_get 2,
  .local_get 0, .local_get 3, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5,
  .i32_const 4#32, .binop .i32 .shl, .i32_const 4294967264#32, .binop .i32 .and,
  .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨0, 3⟩, .local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .i32_const 4#32, .binop .i32 .shl,
  .i32_const 4294967264#32, .binop .i32 .and, .binop .i32 .add, .local_tee 8,
  .load .i64 .w64 false ⟨0, 3⟩, .binop .i64 .xor, .i32_const 0#32, .local_get 5, .local_get 7,
  .binop .i32 .xor, .i32_const 1#32, .binop .i32 .and, .binop .i32 .sub, .extend_i32_s,
  .local_tee 9, .relop .i64 .ne, .br_if 2, .local_get 6, .load .i64 .w64 false ⟨8, 3⟩,
  .local_get 8, .load .i64 .w64 false ⟨8, 3⟩, .binop .i64 .xor, .local_get 9, .relop .i64 .ne,
  .br_if 2, .local_get 6, .load .i64 .w64 false ⟨16, 3⟩, .local_get 8,
  .load .i64 .w64 false ⟨16, 3⟩, .binop .i64 .xor, .local_get 9, .relop .i64 .ne, .br_if 2,
  .local_get 6, .load .i64 .w64 false ⟨24, 3⟩, .local_get 8, .load .i64 .w64 false ⟨24, 3⟩,
  .binop .i64 .xor, .local_get 9, .relop .i64 .ne, .br_if 2, .local_get 0, .i32_const 4#32,
  .binop .i32 .add, .local_set 0, .local_get 1, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 1, .br_if 0]

@[expose] def wf_280_s1 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 2,
  .local_get 1, .i32_const 2#32, .binop .i32 .shl, .local_set 3, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .load .i32 .w32 false ⟨16, 2⟩, .local_set 0,
  .loop (.empty) (wf_280_s0)]

@[expose] def wf_280_s2 : List WInstr := [.block (.empty) (wf_280_s1), .i32_const 0#32,
  .local_set 4]

@[expose] def wf_280_s3 : List WInstr := [.block (.empty) (wf_280_s2), .local_get 4]

@[expose] def wf_280 : WFunc where
  name := "wasm_fn_279"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64]
  body := wf_280_s3

@[expose] def wf_281_s0 : List WInstr := [.local_get 1, .i32_const 32#32, .binop .i32 .add,
  .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_get 19, .binop .i64 .shr_u,
  .i64_const 1#64, .binop .i64 .and, .i64_const 0#64, .local_get 0, .call 297, .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_get 3, .local_get 8, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .local_get 19, .binop .i64 .shr_u, .i64_const 1#64,
  .binop .i64 .and, .i64_const 0#64, .local_get 0, .call 297, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_set 3, .local_get 1, .load .i64 .w64 false ⟨40, 3⟩, .local_get 21,
  .binop .i64 .or, .local_set 21, .local_get 1, .load .i64 .w64 false ⟨32, 3⟩, .local_get 20,
  .binop .i64 .or, .local_set 20, .local_get 1, .load .i64 .w64 false ⟨24, 3⟩, .local_get 23,
  .binop .i64 .or, .local_set 23, .local_get 1, .load .i64 .w64 false ⟨16, 3⟩, .local_get 22,
  .binop .i64 .or, .local_set 22, .local_get 4, .local_get 0, .i32_const 1#32, .binop .i32 .add,
  .local_tee 0, .relop .i32 .ne, .br_if 0]

@[expose] def wf_281_s1 : List WInstr := [.local_get 17, .br_if 0, .i64_const 0#64,
  .local_set 22, .i32_const 0#32, .local_set 0, .local_get 7, .local_set 3, .i64_const 0#64,
  .local_set 23, .i64_const 0#64, .local_set 20, .i64_const 0#64, .local_set 21,
  .loop (.empty) (wf_281_s0)]

@[expose] def wf_281_s2 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .i64_const 0#64,
  .local_get 13, .local_get 20, .local_get 16, .binop .i64 .and, .local_get 21, .local_get 15,
  .binop .i64 .and, .binop .i64 .or, .eqz .i64, .local_tee 0, .select, .local_get 21,
  .binop .i64 .or, .local_set 21, .i64_const 0#64, .local_get 14, .local_get 0, .select,
  .local_get 20, .binop .i64 .or, .local_set 20, .i64_const 0#64, .local_get 13, .local_get 22,
  .local_get 16, .binop .i64 .and, .local_get 23, .local_get 15, .binop .i64 .and,
  .binop .i64 .or, .eqz .i64, .local_tee 0, .select, .local_get 23, .binop .i64 .or,
  .local_set 23, .i64_const 0#64, .local_get 14, .local_get 0, .select, .local_get 22,
  .binop .i64 .or, .local_set 22]

@[expose] def wf_281_s3 : List WInstr := [.local_get 11, .br_if 0, .i64_const 0#64,
  .local_set 24, .i64_const 0#64, .local_set 25, .br 1]

@[expose] def wf_281_s4 : List WInstr := [.local_get 1, .local_get 18, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 26, .i32_const 4#32, .binop .i32 .shl,
  .i32_const 4294967264#32, .binop .i32 .and, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 19, .binop .i64 .shr_u, .local_get 26, .extend_i32_u, .binop .i64 .xor,
  .i64_const 1#64, .binop .i64 .and, .i64_const 0#64, .local_get 3, .call 297, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩,
  .local_get 25, .binop .i64 .or, .local_set 25, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_get 24, .binop .i64 .or, .local_set 24, .local_get 11, .local_get 3, .i32_const 1#32,
  .binop .i32 .add, .local_tee 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_281_s5 : List WInstr := [.block (.empty) (wf_281_s3), .local_get 2,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 0, .i64_const 0#64, .local_set 24, .i32_const 0#32,
  .local_set 3, .i64_const 0#64, .local_set 25, .loop (.empty) (wf_281_s4)]

@[expose] def wf_281_s6 : List WInstr := [.i64_const 0#64, .local_set 20, .i64_const 0#64,
  .local_set 21, .i64_const 0#64, .local_set 22, .i64_const 0#64, .local_set 23,
  .block (.empty) (wf_281_s1), .block (.empty) (wf_281_s2), .block (.empty) (wf_281_s5),
  .local_get 24, .local_get 20, .i64_const 4294967295#64, .binop .i64 .and, .local_tee 27,
  .local_get 22, .i64_const 4294967295#64, .binop .i64 .and, .local_tee 28, .binop .i64 .mul,
  .local_tee 29, .i64_const 32#64, .binop .i64 .shr_u, .local_get 27, .local_get 22,
  .i64_const 32#64, .binop .i64 .shr_u, .local_tee 30, .binop .i64 .mul, .local_tee 27,
  .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .add, .local_get 20, .i64_const 32#64,
  .binop .i64 .shr_u, .local_tee 31, .local_get 28, .binop .i64 .mul, .local_tee 28,
  .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .add, .local_tee 32, .i64_const 32#64,
  .binop .i64 .shl, .local_get 29, .i64_const 4294967295#64, .binop .i64 .and, .binop .i64 .or,
  .binop .i64 .xor, .local_get 10, .binop .i64 .and, .local_get 25, .local_get 21,
  .local_get 22, .binop .i64 .mul, .local_get 20, .local_get 23, .binop .i64 .mul,
  .binop .i64 .add, .local_get 31, .local_get 30, .binop .i64 .mul, .binop .i64 .add,
  .local_get 27, .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 28,
  .i64_const 32#64, .binop .i64 .shr_u, .binop .i64 .add, .local_get 32, .i64_const 32#64,
  .binop .i64 .shr_u, .binop .i64 .add, .binop .i64 .xor, .local_get 9]

@[expose] def wf_281_s7 : List WInstr := [.binop .i64 .and, .binop .i64 .or, .local_tee 24,
  .i64_const 0#64, .relop .i64 .ne, .br_if 1, .local_get 19, .i64_const 1#64, .binop .i64 .add,
  .local_tee 19, .i64_const 64#64, .relop .i64 .ne, .br_if 0]

@[expose] def wf_281_s8 : List WInstr :=
  wf_281_s6 ++ wf_281_s7

@[expose] def wf_281_s9 : List WInstr := [.loop (.empty) (wf_281_s8), .local_get 7,
  .i32_const 8#32, .binop .i32 .add, .local_set 7, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_tee 12, .i32_const 4#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_281_s10 : List WInstr := [.local_get 6, .local_get 12, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_set 18, .i64_const 0#64, .local_set 19,
  .block (.empty) (wf_281_s9)]

@[expose] def wf_281_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 1, .local_set 33, .i32_const 1020#32,
  .local_get 33, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 64#32, .binop .i32 .add,
  .i64_const 18446744073709551615#64, .i64_const 18446744073709551615#64, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .i32_const 1#32, .binop .i32 .shr_u, .local_tee 4, .call 297, .local_get 1, .i32_const 48#32,
  .binop .i32 .add, .i64_const 1#64, .i64_const 0#64, .local_get 4, .i32_const 4294967295#32,
  .binop .i32 .add, .call 297, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .i32_const 1#32,
  .relop .i32 .eq, .local_get 3, .i32_const 4294967294#32, .binop .i32 .add, .i32_const 254#32,
  .relop .i32 .lt_u, .binop .i32 .and, .local_set 5, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 6, .i32_const 32#32, .binop .i32 .add, .local_set 7, .local_get 4, .i32_const 5#32,
  .binop .i32 .shl, .local_set 8, .local_get 0, .load .i64 .w64 false ⟨24, 3⟩, .local_set 9,
  .local_get 0, .load .i64 .w64 false ⟨16, 3⟩, .local_set 10, .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 11, .i32_const 0#32, .local_set 12, .local_get 1,
  .load .i64 .w64 false ⟨72, 3⟩, .local_set 13, .local_get 1, .load .i64 .w64 false ⟨64, 3⟩,
  .local_set 14, .local_get 1, .load .i64 .w64 false ⟨56, 3⟩, .local_set 15, .local_get 1,
  .load .i64 .w64 false ⟨48, 3⟩, .local_set 16, .local_get 3, .i32_const 2#32,
  .relop .i32 .lt_u, .local_set 17]

@[expose] def wf_281_s12 : List WInstr := [.loop (.empty) (wf_281_s10), .local_get 1,
  .i32_const 80#32, .binop .i32 .add, .local_set 33, .i32_const 1020#32, .local_get 33,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 24, .i64_const 0#64, .relop .i64 .ne]

@[expose] def wf_281_s13 : List WInstr :=
  wf_281_s11 ++ wf_281_s12

@[expose] def wf_281 : WFunc where
  name := "wasm_fn_280"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32, .i32, .i64, .i64,
    .i64, .i64, .i32, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64,
    .i64, .i64, .i64, .i32]
  body := wf_281_s13

@[expose] def wf_282_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .br_table [0, 0, 1] 2]

@[expose] def wf_282_s1 : List WInstr := [.block (.empty) (wf_282_s0), .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .i32_const 2#32, .relop .i32 .lt_u, .br_if 1,
  .local_get 5, .i32_const 4294967167#32, .binop .i32 .add, .i32_const 4294967168#32,
  .relop .i32 .lt_u, .br_if 1, .local_get 4, .i32_const 1#32, .binop .i32 .and, .br_if 1, .br 3]

@[expose] def wf_282_s2 : List WInstr := [.block (.empty) (wf_282_s1), .local_get 5,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 4, .i32_const 4#32, .binop .i32 .and,
  .br_if 0, .local_get 5, .i32_const 257#32, .relop .i32 .lt_u, .br_if 1]

@[expose] def wf_282_s3 : List WInstr := [.block (.empty) (wf_282_s2), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0, .i32_const 3#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 28#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .br 2]

@[expose] def wf_282_s4 : List WInstr := [.block (.empty) (wf_282_s3), .local_get 1,
  .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .local_tee 5, .call 283, .eqz .i32,
  .br_if 0, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0,
  .i32_const 4#32, .binop .i32 .add, .local_get 1, .call 123, .local_get 0, .i32_const 24#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨16, 3⟩, .br 1]

@[expose] def wf_282_s5 : List WInstr := [.local_get 1, .local_get 6, .call 278, .eqz .i32,
  .br_if 0, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0,
  .i32_const 3#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 28#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_282_s6 : List WInstr := [.local_get 2, .load .i32 .w8 false ⟨28, 0⟩, .br_if 0,
  .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1000000#32, .relop .i32 .ne, .br_if 0,
  .local_get 3, .i32_const 4500000#32, .store .i32 .w32 ⟨56, 2⟩, .local_get 3, .local_get 2,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 6, .i32_const 4000000#32, .local_get 6,
  .i32_const 4000000#32, .relop .i32 .gt_u, .select, .store .i32 .w32 ⟨60, 2⟩]

@[expose] def wf_282_s7 : List WInstr := [.block (.empty) (wf_282_s4),
  .block (.empty) (wf_282_s5), .local_get 3, .i32_const 84148992#32, .store .i32 .w32 ⟨220, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨219, 0⟩, .local_get 3, .i32_const 1#32,
  .store .i32 .w8 ⟨218, 0⟩, .local_get 3, .i32_const 2#32, .store .i32 .w8 ⟨217, 0⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨214, 0⟩, .local_get 3, .i32_const 262#32,
  .store .i32 .w16 ⟨212, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨208, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨202, 0⟩, .local_get 3, .i32_const 5#32,
  .store .i32 .w16 ⟨200, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨196, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨190, 0⟩, .local_get 3, .i32_const 5#32,
  .store .i32 .w16 ⟨188, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨184, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨178, 0⟩, .local_get 3, .i32_const 5#32,
  .store .i32 .w16 ⟨176, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨172, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨166, 0⟩, .local_get 3, .i32_const 4#32,
  .store .i32 .w16 ⟨164, 1⟩, .local_get 3, .i32_const 4#32, .store .i32 .w32 ⟨160, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨154, 0⟩, .local_get 3, .i32_const 3#32,
  .store .i32 .w16 ⟨152, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨148, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨142, 0⟩, .local_get 3, .i32_const 1#32,
  .store .i32 .w16 ⟨140, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨136, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨130, 0⟩]

@[expose] def wf_282_s8 : List WInstr := [.local_get 3, .i32_const 1#32,
  .store .i32 .w16 ⟨128, 1⟩, .local_get 3, .i32_const 1#32, .store .i32 .w32 ⟨124, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨118, 0⟩, .local_get 3, .i32_const 2#32,
  .store .i32 .w16 ⟨116, 1⟩, .local_get 3, .i32_const 4#32, .store .i32 .w32 ⟨112, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨106, 0⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w16 ⟨104, 1⟩, .local_get 3, .i32_const 4#32, .store .i32 .w32 ⟨100, 2⟩,
  .local_get 3, .local_get 3, .i32_const 218#32, .binop .i32 .add, .store .i32 .w32 ⟨204, 2⟩,
  .local_get 3, .local_get 3, .i32_const 217#32, .binop .i32 .add, .store .i32 .w32 ⟨192, 2⟩,
  .local_get 3, .local_get 3, .i32_const 218#32, .binop .i32 .add, .store .i32 .w32 ⟨180, 2⟩,
  .local_get 3, .local_get 3, .i32_const 219#32, .binop .i32 .add, .store .i32 .w32 ⟨168, 2⟩,
  .local_get 3, .local_get 3, .i32_const 220#32, .binop .i32 .add, .store .i32 .w32 ⟨156, 2⟩,
  .local_get 3, .local_get 3, .i32_const 219#32, .binop .i32 .add, .store .i32 .w32 ⟨144, 2⟩,
  .local_get 3, .local_get 3, .i32_const 217#32, .binop .i32 .add, .store .i32 .w32 ⟨132, 2⟩,
  .local_get 3, .local_get 3, .i32_const 219#32, .binop .i32 .add, .store .i32 .w32 ⟨120, 2⟩,
  .local_get 3, .local_get 3, .i32_const 220#32, .binop .i32 .add, .store .i32 .w32 ⟨108, 2⟩,
  .local_get 3, .local_get 3, .i32_const 220#32, .binop .i32 .add, .store .i32 .w32 ⟨96, 2⟩,
  .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨94, 0⟩, .local_get 3, .i32_const 262#32,
  .store .i32 .w16 ⟨92, 1⟩]

@[expose] def wf_282_s9 : List WInstr := [.local_get 3, .i32_const 4#32,
  .store .i32 .w32 ⟨88, 2⟩, .local_get 3, .i32_const 0#32, .store .i32 .w8 ⟨82, 0⟩,
  .local_get 3, .i32_const 262#32, .store .i32 .w16 ⟨80, 1⟩, .local_get 3, .i32_const 1#32,
  .store .i32 .w32 ⟨76, 2⟩, .local_get 3, .local_get 3, .i32_const 220#32, .binop .i32 .add,
  .store .i32 .w32 ⟨84, 2⟩, .local_get 3, .local_get 3, .i32_const 217#32, .binop .i32 .add,
  .store .i32 .w32 ⟨72, 2⟩, .local_get 3, .i32_const 40#32, .binop .i32 .add, .i32_const 24#32,
  .binop .i32 .add, .local_get 2, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 40#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_tee 6, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 40#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add,
  .local_get 2, .i32_const 8#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨40, 3⟩, .block (.empty) (wf_282_s6), .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨36, 2⟩, .local_get 0, .i32_const 28#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0]

@[expose] def wf_282_s10 : List WInstr := [.i32_const 2#32, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 3, .i32_const 10#32, .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .i32_const 0#32,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 3, .local_get 3, .i32_const 96#32, .binop .i32 .add,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨24, 2⟩,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 1, .local_get 2, .local_get 3, .i32_const 40#32,
  .binop .i32 .add, .local_get 5, .local_get 3, .i32_const 8#32, .binop .i32 .add,
  .i32_const 1#32, .local_get 3, .i32_const 36#32, .binop .i32 .add, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_get 0, .local_set 12, .local_set 11, .local_set 10,
  .local_set 9, .local_set 8, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 48#32, .binop .i32 .sub, .local_tee 7,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 7,
  .local_get 9, .store .i32 .w32 ⟨8, 2⟩, .local_get 7, .local_get 10, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 7, .local_get 11, .store .i32 .w32 ⟨24, 2⟩, .local_get 7, .local_get 12,
  .store .i32 .w32 ⟨32, 2⟩, .call 284, .i32_const 1020#32, .local_get 7, .i32_const 48#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .br_if 0, .local_get 3, .i32_const 2#32,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 3, .local_get 3, .i32_const 72#32, .binop .i32 .add,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .local_get 3, .load .i64 .w64 false ⟨16, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_282_s11 : List WInstr := [.local_get 1, .local_get 2, .local_get 3,
  .i32_const 40#32, .binop .i32 .add, .local_get 5, .local_get 3, .i32_const 0#32, .local_get 3,
  .i32_const 36#32, .binop .i32 .add, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .local_get 0, .local_set 12, .local_set 11, .local_set 10, .local_set 9, .local_set 8,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 48#32,
  .binop .i32 .sub, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 8,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 9, .store .i32 .w32 ⟨8, 2⟩, .local_get 7,
  .local_get 10, .store .i32 .w32 ⟨16, 2⟩, .local_get 7, .local_get 11,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 7, .local_get 12, .store .i32 .w32 ⟨32, 2⟩, .call 284,
  .i32_const 1020#32, .local_get 7, .i32_const 48#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .drop]

@[expose] def wf_282_s12 : List WInstr :=
  wf_282_s7 ++ wf_282_s8 ++ wf_282_s9 ++ wf_282_s10 ++ wf_282_s11

@[expose] def wf_282_s13 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 224#32, .binop .i32 .sub, .local_tee 3, .local_set 7, .i32_const 1020#32,
  .local_get 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .binop .i32 .sub, .local_tee 4, .i32_const 2#32,
  .binop .i32 .shr_s, .local_set 5, .block (.empty) (wf_282_s12), .local_get 3,
  .i32_const 224#32, .binop .i32 .add, .local_set 7, .i32_const 1020#32, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_282 : WFunc where
  name := "wasm_fn_281"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_282_s13

@[expose] def wf_283_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 0, .local_get 1, .local_get 2, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .relop .i32 .eq, .local_set 5, .local_get 0, .local_get 4, .relop .i32 .ne,
  .br_if 1, .local_get 3, .i32_const 0#32, .relop .i32 .ne, .local_set 0, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 3, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 3, .local_get 0, .br_if 0]

@[expose] def wf_283_s1 : List WInstr := [.loop (.empty) (wf_283_s0)]

@[expose] def wf_283_s2 : List WInstr := [
  .block (.empty) [.local_get 1, .br_if 0, .i32_const 1#32, .return_], .local_get 1,
  .i32_const 2#32, .binop .i32 .shl, .local_set 2, .local_get 1, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 3, .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_set 1,
  .block (.empty) (wf_283_s1), .local_get 5]

@[expose] def wf_283 : WFunc where
  name := "wasm_fn_282"
  typeIdx := 6
  locals := [.i32, .i32, .i32, .i32]
  body := wf_283_s2

@[expose] def wf_284_s0 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 4, .load .i32 .w8 false ⟨10, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_284_s1 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_284_s2 : List WInstr := [.local_get 8, .local_get 9, .i32_const 32#32,
  .binop .i32 .add, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_284_s1), .local_get 8,
  .local_get 9, .load .i32 .w32 false ⟨36, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 8,
  .local_get 9, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 11,
  .local_get 12, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 11,
  .i32_const 8#32, .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_284_s3 : List WInstr := [.block (.empty) (wf_284_s2), .local_get 11,
  .local_get 12, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 11,
  .i32_const 8#32, .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 9,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_284_s4 : List WInstr := [.block (.empty) (wf_284_s0),
  .block (.empty) [.local_get 5, .br_if 0, .i32_const 3#32, .call 304], .local_get 9,
  .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .local_tee 13, .store .i64 .w64 ⟨24, 3⟩,
  .local_get 4, .load .i32 .w8 false ⟨8, 0⟩, .local_set 5, .local_get 4,
  .load .i32 .w8 false ⟨9, 0⟩, .local_set 14, .local_get 9, .local_get 13,
  .store .i64 .w64 ⟨16, 3⟩, .local_get 9, .i32_const 32#32, .binop .i32 .add, .local_get 0,
  .local_get 2, .local_get 1, .local_get 14, .select, .local_get 3, .local_get 9,
  .i32_const 16#32, .binop .i32 .add, .local_get 5, .local_set 17, .local_set 16,
  .i32_const 1020#32, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32,
  .binop .i32 .sub, .local_tee 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .local_get 16,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .local_get 17, .store .i32 .w32 ⟨8, 2⟩, .call 285,
  .i32_const 1020#32, .local_get 15, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 9, .load .i32 .w8 false ⟨32, 0⟩,
  .store .i32 .w8 ⟨0, 0⟩, .block (.empty) (wf_284_s3), .local_get 6, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 8, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 14, .local_get 5, .local_get 14, .relop .i32 .gt_u, .select,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .load .i32 .w32 false ⟨20, 2⟩, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨16, 2⟩,
  .local_get 8, .local_get 7]

@[expose] def wf_284_s5 : List WInstr := [.load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨20, 2⟩, .i32_const 1#32, .local_set 5, .local_get 8,
  .load .i32 .w8 false ⟨0, 0⟩, .br_table [2, 0, 0, 2] 0]

@[expose] def wf_284_s6 : List WInstr :=
  wf_284_s4 ++ wf_284_s5

@[expose] def wf_284_s7 : List WInstr := [.local_get 4, .load .i32 .w8 false ⟨0, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_284_s8 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_284_s9 : List WInstr := [.local_get 8, .local_get 9, .i32_const 32#32,
  .binop .i32 .add, .relop .i32 .eq, .br_if 0, .block (.empty) (wf_284_s8), .local_get 8,
  .local_get 9, .load .i32 .w32 false ⟨36, 2⟩, .store .i32 .w32 ⟨4, 2⟩, .local_get 8,
  .local_get 9, .load .i64 .w64 false ⟨40, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 11,
  .local_get 12, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 11,
  .i32_const 8#32, .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .br 1]

@[expose] def wf_284_s10 : List WInstr := [.block (.empty) (wf_284_s9), .local_get 11,
  .local_get 12, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 11,
  .i32_const 8#32, .binop .i32 .add, .local_get 12, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 9,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .call 292]

@[expose] def wf_284_s11 : List WInstr := [.block (.empty) (wf_284_s7), .i32_const 3#32,
  .call 304, .local_get 9, .local_get 4, .i32_const 4294967286#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .local_tee 13, .store .i64 .w64 ⟨24, 3⟩, .local_get 4,
  .i32_const 4294967294#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_set 5,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
  .local_set 14, .local_get 9, .local_get 13, .store .i64 .w64 ⟨8, 3⟩, .local_get 9,
  .i32_const 32#32, .binop .i32 .add, .local_get 0, .local_get 2, .local_get 1, .local_get 14,
  .select, .local_get 3, .local_get 9, .i32_const 8#32, .binop .i32 .add, .local_get 5,
  .local_set 17, .local_set 16, .i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 16#32, .binop .i32 .sub, .local_tee 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 15, .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 15,
  .local_get 17, .store .i32 .w32 ⟨8, 2⟩, .call 285, .i32_const 1020#32, .local_get 15,
  .i32_const 16#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 9,
  .load .i32 .w8 false ⟨32, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .block (.empty) (wf_284_s10),
  .local_get 6, .local_get 6, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 8,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 14, .local_get 5, .local_get 14, .relop .i32 .gt_u,
  .select, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 8, .load .i32 .w32 false ⟨20, 2⟩, .binop .i32 .add]

@[expose] def wf_284_s12 : List WInstr := [.store .i32 .w32 ⟨0, 2⟩, .local_get 8, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨16, 2⟩, .local_get 8, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨20, 2⟩, .i32_const 1#32, .local_set 5,
  .local_get 8, .load .i32 .w8 false ⟨0, 0⟩, .br_table [3, 0, 0, 3] 0]

@[expose] def wf_284_s13 : List WInstr :=
  wf_284_s11 ++ wf_284_s12

@[expose] def wf_284_s14 : List WInstr := [.block (.empty) (wf_284_s13), .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .local_set 4, .local_get 10, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 10, .br_if 0]

@[expose] def wf_284_s15 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 8, .i32_const 16#32, .binop .i32 .add,
  .local_set 11, .local_get 9, .i32_const 32#32, .binop .i32 .add, .i32_const 16#32,
  .binop .i32 .add, .local_set 12, .block (.empty) (wf_284_s6), .local_get 10, .i32_const 1#32,
  .relop .i32 .eq, .br_if 0, .local_get 4, .i32_const 22#32, .binop .i32 .add, .local_set 4,
  .local_get 10, .i32_const 4294967295#32, .binop .i32 .add, .local_set 10,
  .loop (.empty) (wf_284_s14)]

@[expose] def wf_284_s16 : List WInstr := [.block (.empty) (wf_284_s15), .i32_const 0#32,
  .local_set 5]

@[expose] def wf_284_s17 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 15, .local_get 15, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 15,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .local_get 15, .load .i32 .w32 false ⟨16, 2⟩,
  .local_set 6, .local_get 15, .load .i32 .w32 false ⟨24, 2⟩, .local_set 7, .local_get 15,
  .load .i32 .w32 false ⟨32, 2⟩, .local_set 8, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 9, .local_set 15, .i32_const 1020#32,
  .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_284_s16), .local_get 9,
  .i32_const 64#32, .binop .i32 .add, .local_set 15, .i32_const 1020#32, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 5]

@[expose] def wf_284 : WFunc where
  name := "wasm_fn_283"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32]
  body := wf_284_s17

@[expose] def wf_285_s0 : List WInstr := [.local_get 12, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 2#32, .relop .i32 .ne, .br_if 0, .local_get 11, .local_get 12, .local_get 13,
  .call 287, .br 1]

@[expose] def wf_285_s1 : List WInstr := [.block (.empty) (wf_285_s0), .local_get 11,
  .local_get 12, .local_get 13, .call 288]

@[expose] def wf_285_s2 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨100, 2⟩,
  .local_tee 7, .local_get 6, .load .i32 .w32 false ⟨104, 2⟩, .local_tee 8, .relop .i32 .ne,
  .br_if 0, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 0,
  .i32_const 2#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 12#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 20#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 28#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_285_s3 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨180, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_285_s4 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨168, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_285_s5 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨156, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_285_s6 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨144, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_285_s7 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨132, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_285_s8 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨120, 2⟩,
  .local_tee 10, .eqz .i32, .br_if 0, .local_get 10, .call 292]

@[expose] def wf_285_s9 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨88, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_285_s10 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨76, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_285_s11 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_285_s12 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_285_s13 : List WInstr := [.local_get 6, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_285_s14 : List WInstr := [.block (.empty) (wf_285_s2), .local_get 4,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 9, .local_get 6, .i32_const 28#32, .binop .i32 .add,
  .local_get 1, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .call 5, .local_get 6,
  .i32_const 28#32, .binop .i32 .add, .local_get 1, .local_get 4, .call 7, .local_get 6,
  .local_get 9, .store .i64 .w64 ⟨112, 3⟩, .local_get 6, .local_get 9, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 6, .i32_const 120#32, .binop .i32 .add, .local_get 6, .i32_const 28#32,
  .binop .i32 .add, .local_get 6, .i32_const 8#32, .binop .i32 .add, .call 16, .local_get 6,
  .i32_const 28#32, .binop .i32 .add, .local_get 6, .i32_const 120#32, .binop .i32 .add,
  .call 19, .drop, .block (.empty) (wf_285_s3), .block (.empty) (wf_285_s4),
  .block (.empty) (wf_285_s5), .block (.empty) (wf_285_s6), .block (.empty) (wf_285_s7),
  .block (.empty) (wf_285_s8), .local_get 6, .i32_const 28#32, .binop .i32 .add, .local_get 1,
  .local_get 4, .call 7, .local_get 6, .local_get 7, .store .i32 .w32 ⟨20, 2⟩, .local_get 6,
  .local_get 8, .local_get 7, .binop .i32 .sub, .i32_const 20#32, .binop .i32 .div_s,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 6, .local_get 6, .load .i64 .w64 false ⟨20, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 1, .local_get 6, .i32_const 28#32,
  .binop .i32 .add, .local_get 2, .local_get 3, .local_get 5, .local_get 6, .local_set 17,
  .local_set 16, .local_set 15]

@[expose] def wf_285_s15 : List WInstr := [.i32_const 1020#32, .i32_const 1020#32,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 32#32, .binop .i32 .sub, .local_tee 14,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 14, .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .local_get 14,
  .local_get 16, .store .i32 .w32 ⟨8, 2⟩, .local_get 14, .local_get 17,
  .store .i32 .w32 ⟨16, 2⟩, .call 161, .i32_const 1020#32, .local_get 14, .i32_const 32#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_285_s9),
  .block (.empty) (wf_285_s10), .block (.empty) (wf_285_s11), .block (.empty) (wf_285_s12),
  .block (.empty) (wf_285_s13), .local_get 6, .load .i32 .w32 false ⟨28, 2⟩, .local_tee 1,
  .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_285_s16 : List WInstr :=
  wf_285_s14 ++ wf_285_s15

@[expose] def wf_285_s17 : List WInstr := [.local_get 7, .eqz .i32, .br_if 0, .local_get 7,
  .call 292]

@[expose] def wf_285_s18 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 14, .local_get 14, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4, .local_get 14,
  .load .i32 .w32 false ⟨8, 2⟩, .local_set 5, .i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 192#32, .binop .i32 .sub, .local_tee 6, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 6, .i32_const 100#32, .binop .i32 .add,
  .local_get 2, .local_get 5, .local_set 13, .local_set 12, .local_set 11,
  .block (.empty) (wf_285_s1), .block (.empty) (wf_285_s16), .block (.empty) (wf_285_s17),
  .local_get 6, .i32_const 192#32, .binop .i32 .add, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_285 : WFunc where
  name := "wasm_fn_284"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_285_s18

@[expose] def funcsS41 : List WFunc := [wf_278, wf_279, wf_280, wf_281, wf_282, wf_283, wf_284,
  wf_285]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS41
