/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S11 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS11

open LeanQbe.T.Wasm

@[expose] def wf_75_s0 : List WInstr := [.local_get 6, .local_get 7,
  .load .i32 .w32 false ⟨24, 2⟩, .local_tee 9, .local_get 7, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 10, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 6,
  .i32_const 7#32, .relop .i32 .lt_u, .local_tee 11, .select, .local_tee 12, .local_get 0,
  .local_get 5, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_tee 13,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 14, .local_get 13, .load .i32 .w32 false ⟨24, 2⟩,
  .local_get 13, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 15, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_get 14, .i32_const 7#32, .relop .i32 .lt_u,
  .local_tee 16, .select, .local_tee 14, .relop .i32 .eq, .br_if 0, .local_get 1, .local_set 17,
  .local_get 12, .local_get 14, .relop .i32 .lt_u, .br_if 1, .br 2]

@[expose] def wf_75_s1 : List WInstr := [.local_get 11, .local_get 12, .relop .i32 .ge_s,
  .br_if 0, .local_get 1, .local_set 17, .br 3]

@[expose] def wf_75_s2 : List WInstr := [.local_get 12, .local_set 13, .local_get 14,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 12, .local_get 17, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 11, .relop .i32 .lt_s, .br_if 1, .block (.empty) (wf_75_s1), .local_get 13,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 12, .local_get 17, .i32_const 4#32,
  .binop .i32 .add, .local_set 17, .local_get 14, .i32_const 4#32, .binop .i32 .add,
  .local_set 14, .local_get 13, .br_if 0]

@[expose] def wf_75_s3 : List WInstr := [.block (.empty) (wf_75_s0), .local_get 1,
  .local_set 17, .local_get 12, .eqz .i32, .br_if 1, .local_get 8, .local_get 10, .local_get 11,
  .select, .local_set 14, .local_get 13, .i32_const 20#32, .binop .i32 .add, .local_get 15,
  .local_get 16, .select, .local_set 17, .local_get 12, .i32_const 2#32, .binop .i32 .shl,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 12, .loop (.empty) (wf_75_s2),
  .local_get 1, .local_set 17, .local_get 12, .i32_const 4294967292#32, .relop .i32 .eq,
  .local_get 13, .i32_const 0#32, .relop .i32 .ne, .binop .i32 .and, .i32_const 1#32,
  .relop .i32 .ne, .br_if 1]

@[expose] def wf_75_s4 : List WInstr := [.block (.empty) (wf_75_s3), .local_get 5,
  .local_set 17]

@[expose] def wf_75_s5 : List WInstr := [.local_get 0, .local_get 17, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 14, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 13, .local_get 14, .load .i32 .w32 false ⟨24, 2⟩, .local_get 14,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 5, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_get 13, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 15, .select,
  .local_tee 12, .local_get 0, .local_get 4, .i32_const 6#32, .binop .i32 .shl,
  .binop .i32 .add, .local_tee 13, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 11, .local_get 13,
  .load .i32 .w32 false ⟨24, 2⟩, .local_get 13, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 16,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_get 11, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 18, .select, .local_tee 11, .relop .i32 .eq, .br_if 0,
  .local_get 12, .local_get 11, .relop .i32 .lt_u, .br_if 1, .br 2]

@[expose] def wf_75_s6 : List WInstr := [.local_get 11, .local_set 12, .local_get 14,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .local_get 13, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .relop .i32 .lt_s, .br_if 1, .local_get 5, .local_get 11, .relop .i32 .lt_s,
  .br_if 2, .local_get 12, .i32_const 4294967292#32, .binop .i32 .add, .local_set 11,
  .local_get 13, .i32_const 4#32, .binop .i32 .add, .local_set 13, .local_get 14,
  .i32_const 4#32, .binop .i32 .add, .local_set 14, .local_get 12, .br_if 0]

@[expose] def wf_75_s7 : List WInstr := [.block (.empty) (wf_75_s5), .local_get 12, .eqz .i32,
  .br_if 1, .local_get 14, .i32_const 20#32, .binop .i32 .add, .local_get 5, .local_get 15,
  .select, .local_set 14, .local_get 13, .i32_const 20#32, .binop .i32 .add, .local_get 16,
  .local_get 18, .select, .local_set 13, .local_get 12, .i32_const 2#32, .binop .i32 .shl,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 11, .loop (.empty) (wf_75_s6),
  .local_get 11, .i32_const 4294967292#32, .relop .i32 .eq, .local_get 12, .i32_const 0#32,
  .relop .i32 .ne, .binop .i32 .and, .i32_const 1#32, .relop .i32 .ne, .br_if 1]

@[expose] def wf_75_s8 : List WInstr := [.local_get 4, .i32_const 2#32, .binop .i32 .add,
  .local_tee 4, .local_get 2, .relop .i32 .ge_u, .br_if 0, .block (.empty) (wf_75_s7),
  .local_get 4, .local_set 17]

@[expose] def wf_75_s9 : List WInstr := [.local_get 6, .i32_const 6#32, .relop .i32 .gt_u,
  .local_tee 12, .br_if 0, .local_get 3, .local_get 7, .load .i64 .w64 false ⟨32, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 7, .i32_const 40#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .br 1]

@[expose] def wf_75_s10 : List WInstr := [.block (.empty) (wf_75_s9), .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .local_tee 11, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 11, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 11, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 11, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_75_s11 : List WInstr := [.local_get 11, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .local_get 14, .i32_const 20#32, .binop .i32 .add, .local_tee 11,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .local_get 11, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_75_s12 : List WInstr := [.block (.empty) (wf_75_s11), .local_get 7,
  .local_get 14, .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 7,
  .local_get 14, .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 14,
  .i32_const 16#32, .binop .i32 .add, .local_tee 11, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 11, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 11, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 11, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_75_s13 : List WInstr := [.local_get 12, .br_if 0, .local_get 14, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨32, 2⟩, .local_get 14, .i32_const 40#32,
  .binop .i32 .add, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_75_s14 : List WInstr := [.local_get 0, .local_get 1, .i32_const 6#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .i32_const 20#32, .binop .i32 .add,
  .local_set 8, .block (.empty) (wf_75_s4), .block (.empty) (wf_75_s8), .local_get 17,
  .local_get 1, .relop .i32 .eq, .br_if 1, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0,
  .local_get 17, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .local_set 14,
  .local_get 7, .load .i32 .w32 false ⟨28, 2⟩, .local_set 13, .block (.empty) (wf_75_s10),
  .local_get 7, .load .i64 .w64 false ⟨8, 3⟩, .local_set 19, .local_get 7,
  .load .i64 .w64 false ⟨0, 3⟩, .local_set 20, .local_get 7, .local_get 14,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .local_get 14,
  .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 7, .local_get 14,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 11, .store .i32 .w32 ⟨16, 2⟩,
  .block (.empty) (wf_75_s12), .local_get 7, .load .i64 .w64 false ⟨48, 3⟩, .local_set 21,
  .local_get 14, .local_get 20, .store .i64 .w64 ⟨0, 3⟩, .local_get 14, .local_get 13,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 14, .local_get 9, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 14, .local_get 10, .store .i32 .w32 ⟨20, 2⟩, .local_get 14, .local_get 6,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 14, .local_get 19, .store .i64 .w64 ⟨8, 3⟩, .local_get 7,
  .local_get 14, .load .i64 .w64 false ⟨48, 3⟩, .store .i64 .w64 ⟨48, 3⟩,
  .block (.empty) (wf_75_s13), .local_get 14, .local_get 21, .store .i64 .w64 ⟨48, 3⟩]

@[expose] def wf_75_s15 : List WInstr := [.local_get 17, .local_set 1, .local_get 17,
  .i32_const 1#32, .binop .i32 .shl, .local_tee 4, .i32_const 1#32, .binop .i32 .or,
  .local_tee 5, .local_get 2, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_75_s16 : List WInstr :=
  wf_75_s14 ++ wf_75_s15

@[expose] def wf_75_s17 : List WInstr := [.local_get 1, .i32_const 1#32, .binop .i32 .shl,
  .local_tee 4, .i32_const 1#32, .binop .i32 .or, .local_tee 5, .local_get 2, .relop .i32 .ge_u,
  .br_if 0, .local_get 0, .local_get 1, .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 6, .loop (.empty) (wf_75_s16)]

@[expose] def wf_75_s18 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_set 3, .block (.empty) (wf_75_s17)]

@[expose] def wf_75 : WFunc where
  name := "wasm_fn_74"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32, .i64, .i64, .i64]
  body := wf_75_s18

@[expose] def wf_76_s0 : List WInstr := [.local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_get 5, .i32_const 20#32, .binop .i32 .add, .local_tee 4,
  .local_get 4, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 4, .local_get 5, .i32_const 16#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .i32_const 7#32,
  .relop .i32 .lt_u, .local_tee 3, .select, .local_tee 7, .local_get 7, .local_get 1,
  .local_get 5, .i32_const 24#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_get 4,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_u, .local_get 3, .select, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .call 70, .drop, .local_get 5, .i32_const 64#32,
  .binop .i32 .add, .local_tee 5, .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_76_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 6, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_76_s0), .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4]

@[expose] def wf_76_s2 : List WInstr := [.local_get 4, .local_get 1, .local_get 5, .local_get 2,
  .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 1, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 1, .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_76_s3 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 3, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 3, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i32_const 0#32, .local_get 5, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5,
  .local_get 2, .i32_const 15#32, .binop .i32 .add, .call 68, .local_get 1,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 1, .local_get 5, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_76_s4 : List WInstr := [.local_get 3, .local_get 4, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 5, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 1, .loop (.empty) (wf_76_s2), .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .local_get 4, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 1, .loop (.empty) (wf_76_s3), .local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 3, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 4]

@[expose] def wf_76_s5 : List WInstr := [.local_get 5, .i32_const 4294967292#32,
  .binop .i32 .add, .local_get 1, .relop .i32 .eq, .br_if 0, .local_get 6, .local_get 7,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_76_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .relop .i32 .eq, .br_if 0,
  .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 6, .block (.empty) (wf_76_s5),
  .local_get 6, .local_set 1]

@[expose] def wf_76_s7 : List WInstr := [.block (.empty) (wf_76_s6), .local_get 5,
  .i32_const 4#32, .binop .i32 .add, .local_tee 5, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_76_s8 : List WInstr := [.local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_tee 5, .local_get 3, .relop .i32 .eq, .br_if 0, .local_get 4, .local_set 1,
  .loop (.empty) (wf_76_s7)]

@[expose] def wf_76_s9 : List WInstr := [.local_get 1, .local_get 4, .local_get 7,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 1,
  .local_get 10, .local_get 5, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 1#32,
  .binop .i32 .add, .local_set 5, .local_get 6, .i32_const 1#32, .binop .i32 .add, .local_tee 6,
  .local_get 9, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_76_s10 : List WInstr := [.local_get 1, .local_get 4, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 5, .local_get 3, .local_get 1,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 8, .binop .i32 .add,
  .local_tee 7, .local_get 3, .local_get 4, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 9, .relop .i32 .ge_u, .br_if 0, .local_get 5, .local_get 8,
  .binop .i32 .add, .local_set 6, .local_get 8, .i32_const 1#32, .binop .i32 .add,
  .local_set 10, .local_get 4, .local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_set 1, .loop (.empty) (wf_76_s9)]

@[expose] def wf_76_s11 : List WInstr := [.local_get 4, .local_get 3, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_set 1, .block (.empty) (wf_76_s8), .local_get 3, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_tee 1, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_76_s10), .local_get 0, .local_get 3, .local_get 8, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .sub, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_76_s12 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 3, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32, .local_set 4, .block (.empty) (wf_76_s1),
  .block (.empty) (wf_76_s4), .block (.empty) (wf_76_s11), .local_get 2, .i32_const 16#32,
  .binop .i32 .add, .local_set 11, .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_76 : WFunc where
  name := "wasm_fn_75"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_76_s12

@[expose] def wf_77_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨64, 2⟩,
  .local_tee 11, .i32_const 2#32, .binop .i32 .shl, .local_get 2, .load .i32 .w32 false ⟨72, 2⟩,
  .local_tee 12, .local_get 2, .load .i32 .w32 false ⟨68, 2⟩, .local_tee 13, .binop .i32 .sub,
  .local_get 11, .i32_const 7#32, .relop .i32 .lt_u, .local_tee 14, .select, .local_tee 15,
  .br_if 0, .i64_const 0#64, .local_set 16, .br 1]

@[expose] def wf_77_s1 : List WInstr := [.i64_const 1#64, .local_get 14,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2654435761#32, .binop .i32 .mul, .i32_const 26#32,
  .binop .i32 .shr_u, .extend_i32_u, .binop .i64 .shl, .local_get 16, .binop .i64 .or,
  .local_set 16, .local_get 14, .i32_const 4#32, .binop .i32 .add, .local_set 14, .local_get 15,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 15, .br_if 0]

@[expose] def wf_77_s2 : List WInstr := [.block (.empty) (wf_77_s0), .local_get 7,
  .local_get 13, .local_get 14, .select, .local_set 14, .i64_const 0#64, .local_set 16,
  .loop (.empty) (wf_77_s1)]

@[expose] def wf_77_s3 : List WInstr := [.local_get 11, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 6, .local_get 7, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 16#32, .binop .i32 .add, .local_get 7, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 6,
  .i32_const 8#32, .binop .i32 .add, .local_get 7, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_77_s4 : List WInstr := [.block (.empty) (wf_77_s3), .local_get 2,
  .load .i32 .w32 false ⟨76, 2⟩, .local_set 14, .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 2, .i32_const 64#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 10, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 12, .store .i32 .w32 ⟨24, 2⟩, .local_get 2,
  .local_get 13, .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .local_get 14,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨64, 3⟩]

@[expose] def wf_77_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 14, .eqz .i32, .br_if 0, .local_get 14, .call 292]

@[expose] def wf_77_s6 : List WInstr := [.local_get 0, .load .i32 .w8 false ⟨40, 0⟩,
  .i32_const 1#32, .relop .i32 .ne, .br_if 0, .i64_const 0#64, .local_set 17, .local_get 0,
  .load .i64 .w64 false ⟨32, 3⟩, .i64_const 0#64, .local_get 16, .binop .i64 .sub,
  .binop .i64 .and, .local_set 18, .br 1]

@[expose] def wf_77_s7 : List WInstr := [.block (.empty) (wf_77_s6), .local_get 0,
  .load .i64 .w64 false ⟨16, 3⟩, .i64_const 0#64, .local_get 16, .binop .i64 .sub,
  .binop .i64 .and, .local_set 18, .local_get 0, .load .i64 .w64 false ⟨24, 3⟩, .i64_const 0#64,
  .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_get 16, .i64_const 0#64, .relop .i64 .ne,
  .extend_i32_u, .binop .i64 .add, .binop .i64 .sub, .binop .i64 .and, .local_set 17]

@[expose] def wf_77_s8 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨48, 3⟩,
  .local_get 5, .binop .i64 .and, .eqz .i64, .br_if 0, .local_get 2, .i32_const 64#32,
  .binop .i32 .add, .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 1, .call 69,
  .local_get 2, .load .i32 .w8 false ⟨92, 0⟩, .i32_const 1#32, .relop .i32 .ne, .br_if 0,
  .block (.empty) (wf_77_s2), .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_set 17,
  .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 18, .local_get 9, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 17, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .local_get 18, .store .i64 .w64 ⟨8, 3⟩, .local_get 2, .local_get 11, .store .i32 .w32 ⟨16, 2⟩,
  .block (.empty) (wf_77_s4), .local_get 2, .local_get 16, .store .i64 .w64 ⟨48, 3⟩,
  .local_get 2, .i32_const 100#32, .binop .i32 .add, .local_get 2, .call 78,
  .block (.empty) (wf_77_s5), .local_get 3, .load .i64 .w64 false ⟨0, 3⟩, .local_set 16,
  .block (.empty) (wf_77_s7), .local_get 3, .local_get 18, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .local_get 17, .store .i64 .w64 ⟨8, 3⟩]

@[expose] def wf_77_s9 : List WInstr := [.block (.empty) (wf_77_s8), .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_77_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .local_get 15, .local_get 14, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .binop .i32 .add, .local_tee 11, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0, .local_get 0, .local_get 11, .call 79,
  .local_get 2, .load .i32 .w32 false ⟨104, 2⟩, .local_set 15, .local_get 2,
  .load .i32 .w32 false ⟨100, 2⟩, .local_set 14]

@[expose] def wf_77_s11 : List WInstr := [.local_get 0, .local_get 14, .call 78, .local_get 14,
  .i32_const 64#32, .binop .i32 .add, .local_tee 14, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_77_s12 : List WInstr := [.local_get 14, .local_get 15, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_77_s11)]

@[expose] def wf_77_s13 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨100, 2⟩,
  .local_tee 14, .local_get 2, .load .i32 .w32 false ⟨104, 2⟩, .local_tee 15, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_77_s10), .block (.empty) (wf_77_s12), .local_get 0,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .call 74, .local_get 2,
  .load .i32 .w32 false ⟨104, 2⟩, .local_set 15, .local_get 2, .load .i32 .w32 false ⟨100, 2⟩,
  .local_set 14]

@[expose] def wf_77_s14 : List WInstr := [.local_get 14, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 14,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3, .eqz .i32,
  .br_if 0, .local_get 3, .call 292]

@[expose] def wf_77_s15 : List WInstr := [.block (.empty) (wf_77_s14), .local_get 14,
  .i32_const 64#32, .binop .i32 .add, .local_tee 14, .local_get 15, .relop .i32 .ne, .br_if 0]

@[expose] def wf_77_s16 : List WInstr := [.local_get 14, .local_get 15, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_77_s15), .local_get 2, .load .i32 .w32 false ⟨100, 2⟩,
  .local_set 14]

@[expose] def wf_77_s17 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .i64_const 1#64, .local_get 1, .i32_const 2654435761#32, .binop .i32 .mul,
  .i32_const 26#32, .binop .i32 .shr_u, .extend_i32_u, .binop .i64 .shl, .local_set 5,
  .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_set 6, .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .local_set 7,
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .local_tee 8, .i32_const 8#32,
  .binop .i32 .add, .local_set 9, .local_get 2, .i32_const 88#32, .binop .i32 .add,
  .local_set 10, .loop (.empty) (wf_77_s9), .block (.empty) (wf_77_s13),
  .block (.empty) (wf_77_s16), .local_get 14, .eqz .i32, .br_if 0, .local_get 14, .call 292]

@[expose] def wf_77_s18 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 112#32, .binop .i32 .sub, .local_tee 2, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨108, 2⟩, .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨100, 2⟩,
  .block (.empty) (wf_77_s17), .local_get 2, .i32_const 112#32, .binop .i32 .add, .local_set 19,
  .i32_const 1020#32, .local_get 19, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_77 : WFunc where
  name := "wasm_fn_76"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i64, .i64, .i64, .i32]
  body := wf_77_s18

@[expose] def wf_78_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 7, .i32_const 6#32, .relop .i32 .gt_u, .br_if 0, .local_get 2, .local_get 1,
  .load .i64 .w64 false ⟨32, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .local_get 1,
  .i32_const 40#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨8, 2⟩,
  .local_get 3, .local_set 8, .br 1]

@[expose] def wf_78_s1 : List WInstr := [.block (.empty) (wf_78_s0), .local_get 1,
  .i32_const 16#32, .binop .i32 .add, .local_tee 3, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .local_set 3, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 8]

@[expose] def wf_78_s2 : List WInstr := [.local_get 3, .local_get 1, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_78_s3 : List WInstr := [.local_get 13, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_78_s4 : List WInstr := [.block (.empty) (wf_78_s2), .block (.empty) (wf_78_s3),
  .local_get 13, .i32_const 5#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_78_s5 : List WInstr := [.local_get 8, .local_get 0,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .binop .i32 .sub, .i32_const 6#32,
  .binop .i32 .shr_s, .i32_const 1#32, .binop .i32 .add, .local_tee 12, .local_get 3,
  .local_get 1, .binop .i32 .sub, .local_tee 13, .i32_const 6#32, .binop .i32 .shr_s,
  .local_tee 14, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_78_s4), .local_get 0,
  .local_get 1, .local_get 12, .local_get 1, .local_get 12, .relop .i32 .gt_u, .select,
  .call 79, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 8]

@[expose] def wf_78_s6 : List WInstr := [.local_get 7, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 8, .local_get 2, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨32, 2⟩,
  .local_get 1, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_78_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 2, .i32_const 0#32,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨28, 2⟩, .local_set 4,
  .local_get 1, .load .i32 .w32 false ⟨24, 2⟩, .local_set 5, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_set 6, .block (.empty) (wf_78_s1), .local_get 1,
  .load .i64 .w64 false ⟨8, 3⟩, .local_set 9, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 10, .local_get 1, .load .i64 .w64 false ⟨48, 3⟩, .local_set 11,
  .block (.empty) (wf_78_s5), .local_get 8, .local_get 10, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨32, 2⟩, .local_get 8, .local_get 7,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 8, .local_get 9, .store .i64 .w64 ⟨8, 3⟩, .local_get 8,
  .i32_const 40#32, .binop .i32 .add, .local_tee 1, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_78_s6), .local_get 8, .local_get 4, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 8, .local_get 5, .store .i32 .w32 ⟨24, 2⟩, .local_get 8, .local_get 6,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 8, .local_get 11, .store .i64 .w64 ⟨48, 3⟩, .local_get 0,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 64#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .br 1]

@[expose] def wf_78_s8 : List WInstr := [.local_get 8, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 3, .i32_const 20#32, .binop .i32 .add, .local_tee 8, .local_get 1,
  .i32_const 20#32, .binop .i32 .add, .local_tee 7, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 16#32, .binop .i32 .add, .local_get 7,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 8, .i32_const 8#32, .binop .i32 .add, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_78_s9 : List WInstr := [.block (.empty) (wf_78_s8), .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨20, 2⟩, .store .i64 .w64 ⟨20, 2⟩, .local_get 3, .local_get 1,
  .load .i32 .w32 false ⟨28, 2⟩, .store .i32 .w32 ⟨28, 2⟩, .local_get 1, .i32_const 16#32,
  .binop .i32 .add, .local_tee 8, .i32_const 24#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_78_s10 : List WInstr := [.block (.empty) (wf_78_s7), .local_get 1,
  .load .i32 .w32 false ⟨16, 2⟩, .local_set 8, .local_get 1, .load .i64 .w64 false ⟨8, 3⟩,
  .local_set 9, .local_get 1, .load .i64 .w64 false ⟨0, 3⟩, .local_set 10, .local_get 3,
  .i32_const 28#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .i32_const 36#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 3,
  .local_get 10, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 9, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 3, .local_get 8, .store .i32 .w32 ⟨16, 2⟩, .local_get 3, .i64_const 0#64,
  .store .i64 .w64 ⟨20, 2⟩, .block (.empty) (wf_78_s9), .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨48, 3⟩, .store .i64 .w64 ⟨48, 3⟩, .local_get 0, .local_get 0,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 64#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_78_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 2, .local_set 15, .i32_const 1020#32,
  .local_get 15, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_78_s10), .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_set 15, .i32_const 1020#32, .local_get 15,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_78 : WFunc where
  name := "wasm_fn_77"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i32, .i32, .i32, .i32]
  body := wf_78_s11

@[expose] def wf_79_s0 : List WInstr := [.local_get 1, .br_if 0, .i32_const 0#32, .local_set 4,
  .br 1]

@[expose] def wf_79_s1 : List WInstr := [.block (.empty) (wf_79_s0), .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .call 289, .local_set 4]

@[expose] def wf_79_s2 : List WInstr := [.local_get 9, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 10, .local_get 11, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 10, .i32_const 16#32, .binop .i32 .add, .local_get 11, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 10,
  .i32_const 8#32, .binop .i32 .add, .local_get 11, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_79_s3 : List WInstr := [.block (.empty) (wf_79_s2), .local_get 10,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 16#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i32_const 8#32,
  .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 8, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_79_s4 : List WInstr := [.local_get 4, .local_get 7, .binop .i32 .add,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add,
  .local_tee 3, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 2,
  .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .i32_const 16#32, .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9,
  .local_get 2, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 16#32, .binop .i32 .add, .local_get 9, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 2, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_set 10, .local_get 3,
  .i32_const 20#32, .binop .i32 .add, .local_set 11, .block (.empty) (wf_79_s3), .local_get 2,
  .i32_const 48#32, .binop .i32 .add, .local_get 3, .i32_const 48#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 7, .i32_const 64#32,
  .binop .i32 .add, .local_set 7, .local_get 6, .i32_const 4294967295#32, .binop .i32 .add,
  .local_tee 6, .br_if 0]

@[expose] def wf_79_s5 : List WInstr := [.local_get 3, .local_get 2, .relop .i32 .eq, .br_if 0,
  .local_get 5, .i32_const 6#32, .binop .i32 .shr_s, .local_set 6, .i32_const 0#32,
  .local_set 7, .loop (.empty) (wf_79_s4)]

@[expose] def wf_79_s6 : List WInstr := [.local_get 2, .i32_const 16#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 2,
  .i32_const 20#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .call 292]

@[expose] def wf_79_s7 : List WInstr := [.block (.empty) (wf_79_s6), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 3, .relop .i32 .ne, .br_if 0]

@[expose] def wf_79_s8 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 3, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_79_s7), .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2]

@[expose] def wf_79_s9 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_79_s10 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 2, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 3,
  .block (.empty) (wf_79_s1), .local_get 3, .local_get 2, .binop .i32 .sub, .local_set 5,
  .block (.empty) (wf_79_s5), .block (.empty) (wf_79_s8), .block (.empty) (wf_79_s9),
  .local_get 0, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 5,
  .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 4, .local_get 1,
  .i32_const 6#32, .binop .i32 .shl, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩]

@[expose] def wf_79 : WFunc where
  name := "wasm_fn_78"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_79_s10

@[expose] def wf_80_s0 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 3, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 4, .relop .i32 .ne,
  .br_if 0, .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_set 3, .local_get 2,
  .i32_const 1#32, .binop .i32 .and, .br_if 1, .br 2]

@[expose] def wf_80_s1 : List WInstr := [.local_get 8, .eqz .i32, .br_if 0, .i64_const 0#64,
  .local_set 10, .local_get 7, .i64_const 0#64, .local_get 9, .binop .i64 .sub,
  .binop .i64 .and, .local_set 11, .br 1]

@[expose] def wf_80_s2 : List WInstr := [.block (.empty) (wf_80_s1), .local_get 6,
  .i64_const 0#64, .local_get 9, .binop .i64 .sub, .binop .i64 .and, .local_set 11,
  .local_get 5, .i64_const 0#64, .local_get 3, .load .i64 .w64 false ⟨8, 3⟩, .local_get 9,
  .i64_const 0#64, .relop .i64 .ne, .extend_i32_u, .binop .i64 .add, .binop .i64 .sub,
  .binop .i64 .and, .local_set 10]

@[expose] def wf_80_s3 : List WInstr := [.local_get 3, .load .i64 .w64 false ⟨0, 3⟩,
  .local_set 9, .block (.empty) (wf_80_s2), .local_get 3, .local_get 11,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 10, .store .i64 .w64 ⟨8, 3⟩, .local_get 3,
  .i32_const 64#32, .binop .i32 .add, .local_tee 3, .local_get 4, .relop .i32 .ne, .br_if 0]

@[expose] def wf_80_s4 : List WInstr := [.block (.empty) (wf_80_s0), .local_get 0,
  .load .i64 .w64 false ⟨24, 3⟩, .local_set 5, .local_get 0, .load .i64 .w64 false ⟨16, 3⟩,
  .local_set 6, .local_get 0, .load .i64 .w64 false ⟨32, 3⟩, .local_set 7, .local_get 2,
  .i32_const 1#32, .binop .i32 .and, .local_set 8, .loop (.empty) (wf_80_s3), .local_get 0,
  .i32_const 16#32, .binop .i32 .add, .local_set 3, .local_get 2, .i32_const 1#32,
  .binop .i32 .and, .eqz .i32, .br_if 1]

@[expose] def wf_80_s5 : List WInstr := [.block (.empty) (wf_80_s4), .local_get 0,
  .load .i64 .w64 false ⟨32, 3⟩, .i64_const 1#64, .binop .i64 .and, .local_set 9, .br 1]

@[expose] def wf_80_s6 : List WInstr := [.block (.empty) (wf_80_s5), .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .i64_const 1#64, .binop .i64 .and, .local_set 9]

@[expose] def wf_80_s7 : List WInstr := [.local_get 9, .i64_const 0#64, .binop .i64 .or,
  .eqz .i64, .br_if 0, .local_get 1, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i32_const 32#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 1, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 9, .store .i64 .w64 ⟨0, 3⟩, .local_get 1,
  .i64_const 0#64, .store .i64 .w64 ⟨16, 3⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨48, 3⟩, .local_get 1, .i64_const 0#64, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 0, .local_get 1, .call 78, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .call 292]

@[expose] def wf_80_s8 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 1, .local_set 12, .i32_const 1020#32,
  .local_get 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .load .i32 .w8 false ⟨40, 0⟩,
  .local_set 2, .block (.empty) (wf_80_s6), .block (.empty) (wf_80_s7), .local_get 0,
  .local_get 3, .call 74, .local_get 1, .i32_const 64#32, .binop .i32 .add, .local_set 12,
  .i32_const 1020#32, .local_get 12, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_80 : WFunc where
  name := "wasm_fn_79"
  typeIdx := 8
  locals := [.i32, .i32, .i32, .i32, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i32]
  body := wf_80_s8

@[expose] def wf_81_s0 : List WInstr := [.i32_const 104#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 32#32, .binop .i32 .add, .i32_const 0#32, .i32_const 104#32, .memory_fill]

@[expose] def wf_81_s1 : List WInstr := [.block (.empty) (wf_81_s0), .local_get 0,
  .i32_const 24#32, .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 2,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨32, 3⟩]

@[expose] def wf_81 : WFunc where
  name := "wasm_fn_80"
  typeIdx := 5
  locals := []
  body := wf_81_s1

@[expose] def wf_82_s0 : List WInstr := [.i32_const 104#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 32#32, .binop .i32 .add, .i32_const 0#32, .i32_const 104#32, .memory_fill]

@[expose] def wf_82_s1 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 2, .relop .i32 .eq,
  .br_if 0, .local_get 0, .i32_const 0#32, .local_get 5, .local_get 2, .binop .i32 .sub,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .call 303, .local_tee 2,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 0, .local_get 2, .store .i32 .w32 ⟨40, 2⟩, .local_get 0,
  .local_get 2, .local_get 6, .binop .i32 .add, .store .i32 .w32 ⟨48, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨4, 2⟩, .local_tee 5, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 2, .relop .i32 .eq, .br_if 0, .local_get 0, .i32_const 52#32, .binop .i32 .add,
  .local_get 5, .local_get 2, .binop .i32 .sub, .i32_const 6#32, .binop .i32 .shr_s, .call 83,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 5, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 2]

@[expose] def wf_82_s2 : List WInstr := [.local_get 10, .i32_const 6#32, .relop .i32 .gt_u,
  .br_if 0, .local_get 7, .local_get 6, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_get 6, .i32_const 16#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7,
  .i32_const 8#32, .binop .i32 .add, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .br 1]

@[expose] def wf_82_s3 : List WInstr := [.block (.empty) (wf_82_s2), .local_get 2,
  .i32_const 24#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .local_set 4, .local_get 6,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 6, .local_get 1, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 6, .store .i32 .w32 ⟨8, 2⟩, .local_get 3,
  .local_get 4, .store .i64 .w64 ⟨12, 2⟩]

@[expose] def wf_82_s4 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 7#32, .relop .i32 .lt_u, .br_if 0, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 1, .call 292]

@[expose] def wf_82_s5 : List WInstr := [.local_get 8, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 9, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 2,
  .i32_const 16#32, .binop .i32 .add, .local_tee 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 2, .i32_const 20#32, .binop .i32 .add, .local_set 6,
  .block (.empty) (wf_82_s3), .local_get 0, .local_get 3, .i32_const 4#32, .binop .i32 .add,
  .local_get 4, .local_get 2, .call 84, .block (.empty) (wf_82_s4), .local_get 2,
  .i32_const 64#32, .binop .i32 .add, .local_tee 2, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_82_s6 : List WInstr := [.local_get 2, .local_get 5, .relop .i32 .eq, .br_if 0,
  .local_get 3, .i32_const 8#32, .binop .i32 .add, .local_set 7, .local_get 3, .i32_const 4#32,
  .binop .i32 .add, .i32_const 16#32, .binop .i32 .add, .local_tee 8, .i32_const 8#32,
  .binop .i32 .add, .local_set 9, .loop (.empty) (wf_82_s5)]

@[expose] def wf_82_s7 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 11, .i32_const 1020#32,
  .local_get 11, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 4, .block (.empty) (wf_82_s0), .local_get 0, .local_get 4,
  .store .i64 .w64 ⟨32, 3⟩, .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_get 1,
  .i32_const 40#32, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .local_get 1, .i32_const 32#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0,
  .i32_const 8#32, .binop .i32 .add, .local_get 1, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 0, .local_get 1,
  .load .i64 .w64 false ⟨16, 3⟩, .store .i64 .w64 ⟨0, 3⟩, .block (.empty) (wf_82_s1),
  .block (.empty) (wf_82_s6), .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_set 11,
  .i32_const 1020#32, .local_get 11, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_82 : WFunc where
  name := "wasm_fn_81"
  typeIdx := 5
  locals := [.i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_82_s7

@[expose] def funcsS11 : List WFunc := [wf_75, wf_76, wf_77, wf_78, wf_79, wf_80, wf_81, wf_82]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS11
