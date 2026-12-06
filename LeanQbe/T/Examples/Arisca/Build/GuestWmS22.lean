/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S22 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS22

open LeanQbe.T.Wasm

@[expose] def wf_150_s0 : List WInstr := [.local_get 3, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 5, .i32_const 4294967289#32, .binop .i32 .add, .i32_const 255#32, .binop .i32 .and,
  .i32_const 249#32, .relop .i32 .gt_u, .br_if 0, .local_get 0, .i32_const 0#32,
  .store .i32 .w8 ⟨36, 0⟩, .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .br 1]

@[expose] def wf_150_s1 : List WInstr := [.i32_const 96#32, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 144#32, .binop .i32 .add, .i32_const 0#32, .i32_const 96#32, .memory_fill]

@[expose] def wf_150_s2 : List WInstr := [.local_get 5, .i32_const 1#32, .relop .i32 .eq,
  .br_if 0, .local_get 4, .local_get 11, .i64_const 14757395258967641292#64, .binop .i64 .and,
  .store .i64 .w64 ⟨168, 3⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .store .i32 .w32 ⟨160, 2⟩, .local_get 5, .i32_const 2#32, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 11, .i64_const 17361641481138401520#64, .binop .i64 .and,
  .store .i64 .w64 ⟨184, 3⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .store .i32 .w32 ⟨176, 2⟩, .local_get 5, .i32_const 3#32, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 11, .i64_const 18374966859414961920#64, .binop .i64 .and,
  .store .i64 .w64 ⟨200, 3⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .store .i32 .w32 ⟨192, 2⟩, .local_get 5, .i32_const 4#32, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 11, .i64_const 18446462603027742720#64, .binop .i64 .and,
  .store .i64 .w64 ⟨216, 3⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .store .i32 .w32 ⟨208, 2⟩, .local_get 5, .i32_const 5#32, .relop .i32 .eq, .br_if 0,
  .local_get 4, .local_get 11, .i64_const 18446744069414584320#64, .binop .i64 .and,
  .store .i64 .w64 ⟨232, 3⟩, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨20, 2⟩,
  .store .i32 .w32 ⟨224, 2⟩]

@[expose] def wf_150_s3 : List WInstr := [.local_get 6, .br_if 0, .local_get 4,
  .i32_const 144#32, .binop .i32 .add, .local_set 7, .br 1]

@[expose] def wf_150_s4 : List WInstr := [.local_get 4, .local_get 9, .store .i32 .w32 ⟨40, 2⟩,
  .local_get 4, .local_get 11, .store .i64 .w64 ⟨56, 3⟩, .local_get 4, .local_get 5,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 4, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 4, .local_get 4, .i32_const 144#32, .binop .i32 .add,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 4, .local_get 4, .i32_const 40#32, .binop .i32 .add,
  .call 122, .local_get 4, .load .i32 .w8 false ⟨8, 0⟩, .i32_const 1#32, .relop .i32 .ne,
  .br_if 2, .local_get 12, .local_get 4, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 12, .i32_const 8#32, .binop .i32 .add, .local_set 12, .local_get 7,
  .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 13, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 13, .br_if 0]

@[expose] def wf_150_s5 : List WInstr := [.block (.empty) (wf_150_s3), .local_get 4,
  .i32_const 120#32, .binop .i32 .add, .local_set 12, .local_get 6, .local_set 13,
  .loop (.empty) (wf_150_s4), .local_get 4, .i32_const 144#32, .binop .i32 .add, .local_set 7]

@[expose] def wf_150_s6 : List WInstr := [.local_get 4, .local_get 7, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .local_get 3, .local_get 7, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7, .local_get 5,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_150_s7 : List WInstr := [.local_get 4, .i32_const 40#32, .binop .i32 .add,
  .local_get 4, .call 149, .eqz .i32, .br_if 0, .local_get 4, .local_get 5,
  .store .i32 .w8 ⟨32, 0⟩, .i32_const 0#32, .local_set 7, .loop (.empty) (wf_150_s6),
  .local_get 0, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 32#32, .binop .i32 .add, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 0,
  .i32_const 24#32, .binop .i32 .add, .local_get 4, .i32_const 24#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 16#32,
  .binop .i32 .add, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .i32_const 8#32,
  .binop .i32 .add, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .i32_const 1#32, .local_set 7, .br 1]

@[expose] def wf_150_s8 : List WInstr := [.block (.empty) (wf_150_s7), .local_get 0,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_150_s9 : List WInstr := [.block (.empty) (wf_150_s5), .local_get 4,
  .local_get 10, .store .i32 .w32 ⟨116, 2⟩, .local_get 4, .local_get 6,
  .store .i32 .w32 ⟨112, 2⟩, .local_get 4, .local_get 8, .load .i32 .w8 false ⟨0, 0⟩,
  .store .i32 .w8 ⟨100, 0⟩, .local_get 4, .local_get 2, .load .i32 .w16 false ⟨0, 0⟩,
  .store .i32 .w16 ⟨101, 0⟩, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 12, .store .i32 .w32 ⟨104, 2⟩, .local_get 4, .local_get 2, .i32_const 2#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨103, 0⟩, .local_get 4,
  .local_get 4, .i32_const 120#32, .binop .i32 .add, .store .i32 .w32 ⟨108, 2⟩, .local_get 4,
  .i32_const 80#32, .binop .i32 .add, .local_get 4, .i32_const 100#32, .binop .i32 .add,
  .call 148, .local_get 4, .i32_const 52#32, .binop .i32 .add, .local_get 1, .i32_const 24#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .local_get 9, .store .i32 .w32 ⟨40, 2⟩, .local_get 4, .local_get 11, .store .i64 .w64 ⟨72, 3⟩,
  .local_get 4, .local_get 5, .store .i32 .w32 ⟨68, 2⟩, .local_get 4, .local_get 7,
  .store .i32 .w32 ⟨64, 2⟩, .local_get 4, .local_get 12, .store .i32 .w32 ⟨60, 2⟩, .local_get 4,
  .local_get 1, .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨44, 2⟩, .i32_const 0#32,
  .local_set 7, .local_get 4, .i32_const 32#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 4, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 16#32, .binop .i32 .add]

@[expose] def wf_150_s10 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨8, 2⟩, .block (.empty) (wf_150_s8),
  .local_get 0, .local_get 7, .store .i32 .w8 ⟨36, 0⟩, .br 1]

@[expose] def wf_150_s11 : List WInstr :=
  wf_150_s9 ++ wf_150_s10

@[expose] def wf_150_s12 : List WInstr := [.block (.empty) (wf_150_s0), .local_get 1,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 6, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_set 7, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_set 8, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .block (.empty) (wf_150_s1), .local_get 4,
  .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨144, 2⟩, .local_get 4,
  .i64_const 18446744073709551615#64, .i64_const 18446744073709551615#64, .i32_const 1#32,
  .local_get 5, .binop .i32 .shl, .local_tee 10, .extend_i32_u, .binop .i64 .shl,
  .i64_const 18446744073709551615#64, .binop .i64 .xor, .local_get 5, .i32_const 5#32,
  .relop .i32 .gt_u, .select, .local_tee 11, .i64_const 12297829382473034410#64,
  .binop .i64 .and, .store .i64 .w64 ⟨152, 3⟩, .block (.empty) (wf_150_s2), .local_get 4,
  .i32_const 136#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 4,
  .i32_const 120#32, .binop .i32 .add, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨120, 3⟩,
  .block (.empty) (wf_150_s11), .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨36, 0⟩,
  .local_get 0, .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩]

@[expose] def wf_150_s13 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 240#32, .binop .i32 .sub, .local_tee 4, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_150_s12), .local_get 4,
  .i32_const 240#32, .binop .i32 .add, .local_set 14, .i32_const 1020#32, .local_get 14,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_150 : WFunc where
  name := "wasm_fn_149"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32]
  body := wf_150_s13

@[expose] def wf_151_s0 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨12, 2⟩,
  .i32_const 3#32, .relop .i32 .ne, .br_if 0, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨8, 2⟩, .local_tee 4, .store .i64 .w64 ⟨16, 3⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 3, .local_get 4,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 5, .local_get 3, .local_get 2, .local_get 0, .call 153]

@[expose] def wf_151_s1 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 6, .i32_const 1020#32,
  .local_get 6, .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 1,
  .load .i64 .w64 false ⟨8, 2⟩, .local_tee 4, .store .i64 .w64 ⟨24, 3⟩, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .local_get 3, .local_get 4,
  .store .i64 .w64 ⟨8, 3⟩, .local_get 0, .local_get 5, .local_get 3, .i32_const 8#32,
  .binop .i32 .add, .call 152, .block (.empty) (wf_151_s0), .local_get 1, .local_get 2,
  .local_get 0, .call 154, .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_set 6,
  .i32_const 1020#32, .local_get 6, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_151 : WFunc where
  name := "wasm_fn_150"
  typeIdx := 5
  locals := [.i32, .i64, .i32, .i32]
  body := wf_151_s1

@[expose] def wf_152_s0 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 6, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_get 4, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i32_const 1#32, .binop .i32 .add, .local_set 4]

@[expose] def wf_152_s1 : List WInstr := [.block (.empty) (wf_152_s0), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 2, .local_get 5, .i32_const 4294967292#32,
  .binop .i32 .add, .local_tee 5, .br_if 0]

@[expose] def wf_152_s2 : List WInstr := [.local_get 3, .i32_const 32#32, .binop .i32 .add,
  .local_get 2, .local_get 4, .local_get 3, .i32_const 47#32, .binop .i32 .add, .call 134,
  .local_get 2, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 2,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_152_s3 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨32, 2⟩,
  .local_set 5, .local_get 3, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 2, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .i32_const 0#32, .local_get 4, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 4, .local_get 3, .i32_const 47#32, .binop .i32 .add, .call 134,
  .local_get 2, .i32_const 4294967292#32, .binop .i32 .add, .local_set 2, .local_get 4,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_152_s4 : List WInstr := [.local_get 6, .local_get 2, .relop .i32 .eq, .br_if 0,
  .local_get 8, .local_get 7, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_152_s5 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 5, .local_tee 6, .i32_const 4#32, .binop .i32 .add, .local_tee 5,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .relop .i32 .eq, .br_if 0, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 8, .block (.empty) (wf_152_s4), .local_get 8,
  .local_set 2]

@[expose] def wf_152_s6 : List WInstr := [.block (.empty) (wf_152_s5), .local_get 4,
  .i32_const 4294967292#32, .binop .i32 .add, .local_tee 4, .br_if 0, .br 2]

@[expose] def wf_152_s7 : List WInstr := [.local_get 4, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 2, .loop (.empty) (wf_152_s2), .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_get 6, .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .add,
  .local_set 2, .loop (.empty) (wf_152_s3), .local_get 6, .i32_const 4294967292#32,
  .binop .i32 .add, .local_set 4, .local_get 3, .i32_const 32#32, .binop .i32 .add,
  .local_tee 5, .local_set 2, .loop (.empty) (wf_152_s6)]

@[expose] def wf_152_s8 : List WInstr := [.block (.empty) (wf_152_s7), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_set 2, .local_get 4, .br_if 0, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_get 6, .binop .i32 .add, .local_set 4, .br 1]

@[expose] def wf_152_s9 : List WInstr := [.block (.empty) (wf_152_s8), .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .local_set 4]

@[expose] def wf_152_s10 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 3,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_get 2, .memory_copy]

@[expose] def wf_152_s11 : List WInstr := [.local_get 4, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .relop .i32 .eq, .br_if 0, .local_get 4, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .binop .i32 .sub, .local_tee 2, .i32_const 2#32, .binop .i32 .shr_s,
  .local_tee 5, .i32_const 7#32, .relop .i32 .ge_u, .br_if 0, .local_get 3, .i32_const 16#32,
  .binop .i32 .add, .local_tee 6, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .local_tee 7, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 24#32, .binop .i32 .add, .local_tee 8, .local_get 5,
  .store .i32 .w8 ⟨0, 0⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .block (.empty) (wf_152_s10), .local_get 0, .i32_const 0#32, .i32_const 112#32, .call 303,
  .local_tee 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .i32_const 112#32,
  .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 3,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .local_get 7, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_get 6, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 24#32, .binop .i32 .add, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .br 2]

@[expose] def wf_152_s12 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .local_set 5, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 2,
  .loop (.empty) (wf_152_s1), .local_get 4, .i32_const 2#32, .binop .i32 .shl, .local_set 6,
  .block (.empty) (wf_152_s9), .block (.empty) (wf_152_s11), .local_get 4, .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .relop .i32 .ne, .br_if 2]

@[expose] def wf_152_s13 : List WInstr := [.block (.empty) (wf_152_s12), .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub,
  .i32_const 3#32, .binop .i32 .shr_s, .i32_const 0#32, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .sub, .relop .i32 .eq, .br_if 1, .local_get 0,
  .i32_const 0#32, .i32_const 112#32, .call 303, .local_tee 4, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 4, .i32_const 1#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 1#32, .store .i32 .w8 ⟨24, 0⟩, .local_get 0,
  .local_get 4, .i32_const 112#32, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .i32_const 12#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 4,
  .i32_const 20#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_152_s14 : List WInstr := [.block (.empty) (wf_152_s13), .local_get 0,
  .local_get 4, .i32_const 28#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_152_s15 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 3, .local_set 9, .i32_const 1020#32,
  .local_get 9, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4, .local_get 0,
  .i32_const 0#32, .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .i32_const 40#32, .binop .i32 .add, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩,
  .block (.empty) (wf_152_s14), .local_get 3, .i32_const 48#32, .binop .i32 .add, .local_set 9,
  .i32_const 1020#32, .local_get 9, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_152 : WFunc where
  name := "wasm_fn_151"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_152_s15

@[expose] def wf_153_s0 : List WInstr := [.local_get 11, .br_if 0, .i32_const 2#32,
  .local_set 14, .local_get 7, .local_set 1, .br 1]

@[expose] def wf_153_s1 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 15, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 4, .local_get 15,
  .i32_const 1#32, .binop .i32 .shr_u, .store .i32 .w32 ⟨40, 2⟩, .i32_const 3#32, .local_set 14,
  .local_get 6, .local_set 1]

@[expose] def wf_153_s2 : List WInstr := [.block (.empty) (wf_153_s0), .i32_const 2#32,
  .local_set 14, .local_get 7, .local_set 1, .block (.empty) (wf_153_s1), .local_get 11,
  .i32_const 1#32, .relop .i32 .eq, .br_if 1]

@[expose] def wf_153_s3 : List WInstr := [.local_get 9, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 15, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0, .local_get 1, .local_get 15,
  .i32_const 1#32, .binop .i32 .shr_u, .store .i32 .w32 ⟨0, 2⟩, .local_get 14, .i32_const 1#32,
  .binop .i32 .add, .local_set 14]

@[expose] def wf_153_s4 : List WInstr := [.block (.empty) (wf_153_s2),
  .block (.empty) (wf_153_s3), .local_get 11, .i32_const 2#32, .relop .i32 .eq, .br_if 1]

@[expose] def wf_153_s5 : List WInstr := [.block (.empty) (wf_153_s4), .local_get 9,
  .load .i32 .w32 false ⟨8, 2⟩, .local_tee 1, .i32_const 2#32, .relop .i32 .lt_u, .br_if 0,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_get 14, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 1, .i32_const 1#32, .binop .i32 .shr_u,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 14, .i32_const 1#32, .binop .i32 .add, .local_set 14]

@[expose] def wf_153_s6 : List WInstr := [.local_get 4, .i32_const 32#32, .binop .i32 .add,
  .local_get 1, .local_get 14, .local_get 4, .i32_const 63#32, .binop .i32 .add, .call 134,
  .local_get 1, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 1,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_153_s7 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨32, 2⟩,
  .local_set 16, .local_get 4, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 16, .store .i32 .w32 ⟨0, 2⟩, .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .i32_const 0#32, .local_get 15, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 15, .local_get 4, .i32_const 63#32, .binop .i32 .add, .call 134,
  .local_get 1, .i32_const 4294967292#32, .binop .i32 .add, .local_set 1, .local_get 15,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_153_s8 : List WInstr := [.local_get 4, .i32_const 32#32, .binop .i32 .add,
  .i32_const 0#32, .i32_const 4#32, .local_get 15, .select, .binop .i32 .or,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 4, .load .i32 .w32 false ⟨40, 2⟩, .local_tee 16,
  .relop .i32 .ne, .br_if 0, .local_get 1, .local_set 15, .br 1]

@[expose] def wf_153_s9 : List WInstr := [.block (.empty) (wf_153_s8), .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .local_set 15, .local_get 1, .local_get 8, .relop .i32 .eq,
  .br_if 0, .local_get 15, .local_get 16, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_153_s10 : List WInstr := [.local_get 14, .i32_const 3#32, .relop .i32 .ne,
  .br_if 0, .local_get 15, .local_set 1, .br 1]

@[expose] def wf_153_s11 : List WInstr := [.local_get 15, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨44, 2⟩, .local_tee 1, .relop .i32 .ne, .br_if 0,
  .local_get 15, .local_set 16, .br 1]

@[expose] def wf_153_s12 : List WInstr := [.block (.empty) (wf_153_s11), .local_get 15,
  .i32_const 4#32, .binop .i32 .add, .local_set 16, .local_get 15, .local_get 7,
  .relop .i32 .eq, .br_if 0, .local_get 16, .local_get 1, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_153_s13 : List WInstr := [.local_get 14, .i32_const 4#32, .relop .i32 .ne,
  .br_if 0, .local_get 16, .local_set 1, .br 1]

@[expose] def wf_153_s14 : List WInstr := [.local_get 16, .load .i32 .w32 false ⟨0, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 15, .relop .i32 .ne, .br_if 0,
  .local_get 16, .local_set 1, .br 1]

@[expose] def wf_153_s15 : List WInstr := [.local_get 14, .i32_const 2#32, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_153_s9), .block (.empty) (wf_153_s10),
  .block (.empty) (wf_153_s12), .block (.empty) (wf_153_s13), .block (.empty) (wf_153_s14),
  .local_get 16, .i32_const 4#32, .binop .i32 .add, .local_set 1, .local_get 16, .local_get 6,
  .relop .i32 .eq, .br_if 0, .local_get 1, .local_get 15, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_153_s16 : List WInstr := [.local_get 1, .eqz .i32, .br_if 0, .local_get 4,
  .local_get 4, .i32_const 32#32, .binop .i32 .add, .local_get 1, .memory_copy]

@[expose] def wf_153_s17 : List WInstr := [.local_get 1, .local_get 14, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_153_s18 : List WInstr := [.local_get 15, .i32_const 65536#32,
  .relop .i32 .lt_u, .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u,
  .local_get 17, .binop .i32 .add, .local_set 1, .br 1]

@[expose] def wf_153_s19 : List WInstr := [.block (.empty) (wf_153_s17),
  .block (.empty) (wf_153_s18), .local_get 17, .i32_const 1#32, .binop .i32 .shl, .local_set 1]

@[expose] def wf_153_s20 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 1, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 3, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 14, .binop .i32 .sub,
  .local_tee 15, .i32_const 28#32, .binop .i32 .div_s, .local_set 17, .local_get 15,
  .i32_const 4294967268#32, .relop .i32 .eq, .br_if 0, .local_get 17, .i32_const 1#32,
  .binop .i32 .add, .local_set 18, .block (.empty) (wf_153_s19), .local_get 3, .local_get 14,
  .local_get 1, .local_get 18, .local_get 1, .local_get 18, .relop .i32 .gt_u, .select,
  .i32_const 28#32, .binop .i32 .mul, .local_tee 17, .call 303, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 3, .local_get 1, .local_get 17, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .local_get 1, .local_get 15, .binop .i32 .add,
  .local_tee 1, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_153_s21 : List WInstr := [.local_get 12, .load .i32 .w8 false ⟨24, 0⟩,
  .i32_const 2#32, .relop .i32 .ne, .br_if 0, .local_get 7, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨32, 3⟩,
  .local_get 4, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 4, .local_get 12, .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨36, 2⟩,
  .block (.empty) (wf_153_s5), .local_get 14, .i32_const 1#32, .binop .i32 .shr_u,
  .i32_const 4294967295#32, .binop .i32 .add, .local_set 1, .loop (.empty) (wf_153_s6),
  .local_get 5, .local_get 14, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_set 1, .local_get 14, .local_set 15, .loop (.empty) (wf_153_s7), .local_get 4,
  .i32_const 32#32, .binop .i32 .add, .local_get 8, .local_get 4, .load .i32 .w32 false ⟨32, 2⟩,
  .local_get 4, .load .i32 .w32 false ⟨36, 2⟩, .relop .i32 .eq, .local_tee 15, .select,
  .local_set 1, .block (.empty) (wf_153_s15), .local_get 1, .i32_const 4#32, .binop .i32 .add,
  .local_tee 1, .local_get 4, .i32_const 32#32, .binop .i32 .add, .relop .i32 .eq, .br_if 0,
  .local_get 1, .local_get 4, .i32_const 32#32, .binop .i32 .add, .binop .i32 .sub,
  .local_tee 1, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 15, .i32_const 7#32,
  .relop .i32 .ge_u, .br_if 0, .local_get 10, .i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_tee 16, .i64_const 0#64,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 4]

@[expose] def wf_153_s22 : List WInstr := [.i64_const 0#64, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 4, .local_get 15, .store .i32 .w8 ⟨24, 0⟩, .block (.empty) (wf_153_s16),
  .block (.empty) (wf_153_s20), .local_get 1, .local_get 4, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 24#32, .binop .i32 .add, .local_get 4,
  .i32_const 24#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 1, .i32_const 16#32, .binop .i32 .add, .local_get 10, .load .i64 .w64 false ⟨0, 3⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .i32_const 8#32, .binop .i32 .add, .local_get 16,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 3, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 28#32, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_153_s23 : List WInstr :=
  wf_153_s21 ++ wf_153_s22

@[expose] def wf_153_s24 : List WInstr := [.block (.empty) (wf_153_s23), .local_get 12,
  .i32_const 28#32, .binop .i32 .add, .local_tee 12, .local_get 13, .relop .i32 .ne, .br_if 0]

@[expose] def wf_153_s25 : List WInstr := [.local_get 9, .local_get 11, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32,
  .binop .i32 .shr_u, .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩,
  .relop .i32 .le_u, .br_if 0, .local_get 4, .i32_const 52#32, .binop .i32 .add, .local_get 2,
  .local_get 0, .local_get 1, .call 155, .local_get 4, .load .i32 .w32 false ⟨56, 2⟩,
  .local_tee 1, .eqz .i32, .br_if 0, .local_get 4, .load .i32 .w32 false ⟨52, 2⟩, .local_tee 12,
  .local_get 1, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .local_set 13,
  .loop (.empty) (wf_153_s24)]

@[expose] def wf_153_s26 : List WInstr := [.block (.empty) (wf_153_s25), .local_get 11,
  .i32_const 1#32, .binop .i32 .add, .local_tee 11, .i32_const 3#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_153_s27 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 64#32, .binop .i32 .sub, .local_tee 4, .local_set 19, .i32_const 1020#32,
  .local_get 19, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 32#32, .binop .i32 .add,
  .i32_const 4294967292#32, .binop .i32 .add, .local_set 5, .local_get 4, .i32_const 44#32,
  .binop .i32 .add, .local_set 6, .local_get 4, .i32_const 32#32, .binop .i32 .add,
  .i32_const 8#32, .binop .i32 .add, .local_set 7, .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .local_get 4, .i32_const 16#32, .binop .i32 .add,
  .local_set 10, .i32_const 0#32, .local_set 11, .loop (.empty) (wf_153_s26), .local_get 4,
  .i32_const 64#32, .binop .i32 .add, .local_set 19, .i32_const 1020#32, .local_get 19,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_153 : WFunc where
  name := "wasm_fn_152"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_153_s27

@[expose] def wf_154_s0 : List WInstr := [.local_get 7, .local_get 15, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 7, .br 1]

@[expose] def wf_154_s1 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .shr_u, .local_get 16, .binop .i32 .add,
  .local_set 7, .br 1]

@[expose] def wf_154_s2 : List WInstr := [.block (.empty) (wf_154_s0),
  .block (.empty) (wf_154_s1), .local_get 16, .i32_const 1#32, .binop .i32 .shl, .local_set 7]

@[expose] def wf_154_s3 : List WInstr := [.local_get 11, .i32_const 4294967268#32,
  .relop .i32 .eq, .br_if 0, .local_get 16, .i32_const 1#32, .binop .i32 .add, .local_set 17,
  .block (.empty) (wf_154_s2), .local_get 2, .local_get 15, .local_get 7, .local_get 17,
  .local_get 7, .local_get 17, .relop .i32 .gt_u, .select, .i32_const 28#32, .binop .i32 .mul,
  .local_tee 16, .call 303, .local_tee 7, .store .i32 .w32 ⟨0, 2⟩, .local_get 2, .local_get 7,
  .local_get 16, .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .local_get 2, .local_get 7,
  .local_get 11, .binop .i32 .add, .local_tee 7, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_154_s4 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .local_get 2, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 3, .i32_const 48#32, .binop .i32 .add, .i32_const 24#32, .binop .i32 .add,
  .local_tee 12, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 3, .i32_const 48#32, .binop .i32 .add, .i32_const 16#32, .binop .i32 .add,
  .local_tee 13, .local_get 4, .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 48#32, .binop .i32 .add, .i32_const 8#32,
  .binop .i32 .add, .local_tee 14, .local_get 4, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .local_get 4,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨48, 3⟩, .local_get 7, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 15, .binop .i32 .sub, .local_tee 11,
  .i32_const 28#32, .binop .i32 .div_s, .local_set 16, .block (.empty) (wf_154_s3),
  .local_get 7, .local_get 3, .load .i64 .w64 false ⟨48, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_get 12, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_get 13,
  .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_get 14, .load .i64 .w64 false ⟨0, 3⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 2, .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 28#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_154_s5 : List WInstr := [.br 1]

@[expose] def wf_154_s6 : List WInstr :=
  wf_154_s4 ++ wf_154_s5

@[expose] def wf_154_s7 : List WInstr := [.local_get 4, .i32_const 24#32, .binop .i32 .add,
  .local_tee 11, .load .i32 .w8 false ⟨0, 0⟩, .eqz .i32, .br_if 0, .block (.empty) (wf_154_s6),
  .local_get 7, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 7, .i32_const 8#32, .binop .i32 .add, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 2,
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 28#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_154_s8 : List WInstr := [.block (.empty) (wf_154_s7), .local_get 4,
  .i32_const 28#32, .binop .i32 .add, .local_set 4, .local_get 8, .i32_const 4294967268#32,
  .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_154_s9 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 4, .i32_const 28#32, .binop .i32 .mul,
  .local_set 8, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩, .local_set 4,
  .loop (.empty) (wf_154_s8)]

@[expose] def wf_154_s10 : List WInstr := [.local_get 3, .i32_const 8#32, .binop .i32 .add,
  .local_get 1, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_get 9,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .call 155,
  .block (.empty) (wf_154_s9), .local_get 9, .i32_const 4#32, .binop .i32 .add, .local_tee 9,
  .local_get 10, .relop .i32 .ne, .br_if 0]

@[expose] def wf_154_s11 : List WInstr := [.local_get 5, .local_get 6, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 7, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8,
  .eqz .i32, .br_if 0, .local_get 7, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .local_get 8,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_set 10,
  .loop (.empty) (wf_154_s10), .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .local_set 4]

@[expose] def wf_154_s12 : List WInstr := [.block (.empty) (wf_154_s11), .local_get 6,
  .i32_const 1#32, .binop .i32 .add, .local_tee 6, .local_get 4, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_154_s13 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 4, .eqz .i32, .br_if 0, .local_get 0, .i32_const 16#32, .binop .i32 .add,
  .local_set 5, .i32_const 0#32, .local_set 6, .loop (.empty) (wf_154_s12)]

@[expose] def wf_154_s14 : List WInstr := [.local_get 7, .local_get 4, .local_get 8, .call 156,
  .local_get 4, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 4,
  .i32_const 4294967295#32, .relop .i32 .ne, .br_if 0]

@[expose] def wf_154_s15 : List WInstr := [.local_get 7, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 18, .local_get 7, .local_get 4, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 24#32, .binop .i32 .add, .local_tee 11,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 12, .local_get 11, .local_get 4, .i32_const 24#32,
  .binop .i32 .add, .local_tee 13, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 7, .i32_const 16#32, .binop .i32 .add, .local_tee 11, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 19, .local_get 11, .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_tee 14,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 8#32,
  .binop .i32 .add, .local_tee 11, .load .i64 .w64 false ⟨0, 2⟩, .local_set 20, .local_get 11,
  .local_get 4, .i32_const 8#32, .binop .i32 .add, .local_tee 15, .load .i64 .w64 false ⟨0, 2⟩,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .local_get 18, .store .i64 .w64 ⟨0, 2⟩, .local_get 13,
  .local_get 12, .store .i32 .w8 ⟨0, 0⟩, .local_get 14, .local_get 19, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 15, .local_get 20, .store .i64 .w64 ⟨0, 2⟩, .local_get 7, .i32_const 0#32,
  .local_get 8, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .call 156,
  .local_get 4, .i32_const 4294967268#32, .binop .i32 .add, .local_set 4, .local_get 8,
  .i32_const 1#32, .relop .i32 .gt_u, .br_if 0]

@[expose] def wf_154_s16 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 13, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 7, .binop .i32 .sub,
  .i32_const 28#32, .binop .i32 .div_s, .local_tee 8, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 8, .i32_const 1#32, .binop .i32 .shr_u, .i32_const 4294967295#32,
  .binop .i32 .add, .local_set 4, .loop (.empty) (wf_154_s14), .local_get 8, .i32_const 28#32,
  .binop .i32 .mul, .local_get 7, .binop .i32 .add, .i32_const 4294967268#32, .binop .i32 .add,
  .local_set 4, .loop (.empty) (wf_154_s15), .local_get 2, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 13, .local_get 2, .load .i32 .w32 false ⟨0, 2⟩, .local_set 7]

@[expose] def wf_154_s17 : List WInstr := [.local_get 7, .local_get 4, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 8, .local_get 4, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .relop .i32 .ne, .br_if 1, .local_get 11, .local_get 4,
  .i32_const 4#32, .binop .i32 .add, .local_tee 4, .relop .i32 .eq, .br_if 2, .br 0]

@[expose] def wf_154_s18 : List WInstr := [.local_get 7, .load .i32 .w8 false ⟨24, 0⟩,
  .local_tee 4, .local_get 12, .load .i32 .w8 false ⟨52, 0⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .eqz .i32, .br_if 1, .local_get 4, .i32_const 2#32, .binop .i32 .shl,
  .local_set 11, .i32_const 0#32, .local_set 4, .loop (.empty) (wf_154_s17)]

@[expose] def wf_154_s19 : List WInstr := [.local_get 7, .local_get 12, .relop .i32 .eq,
  .br_if 0, .local_get 4, .local_get 8, .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 24#32, .binop .i32 .add, .local_get 8, .i32_const 24#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 4,
  .i32_const 16#32, .binop .i32 .add, .local_get 8, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .local_get 8, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩]

@[expose] def wf_154_s20 : List WInstr := [.block (.empty) (wf_154_s18), .local_get 7,
  .i32_const 28#32, .binop .i32 .add, .local_set 4, .block (.empty) (wf_154_s19), .local_get 4,
  .local_set 7]

@[expose] def wf_154_s21 : List WInstr := [.local_get 8, .local_set 12, .local_get 4,
  .local_set 8, .block (.empty) (wf_154_s20), .local_get 8, .i32_const 28#32, .binop .i32 .add,
  .local_tee 4, .local_get 13, .relop .i32 .ne, .br_if 0]

@[expose] def wf_154_s22 : List WInstr := [.local_get 7, .i32_const 28#32, .binop .i32 .add,
  .local_tee 4, .local_get 13, .relop .i32 .eq, .br_if 0, .local_get 7, .local_set 8,
  .loop (.empty) (wf_154_s21), .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_set 13]

@[expose] def wf_154_s23 : List WInstr := [.local_get 2, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 13, .local_get 11, .binop .i32 .add, .local_tee 4, .local_get 13, .local_get 7,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .local_tee 7,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 24#32,
  .binop .i32 .add, .local_get 7, .i32_const 24#32, .binop .i32 .add,
  .load .i32 .w8 false ⟨0, 0⟩, .store .i32 .w8 ⟨0, 0⟩, .local_get 4, .i32_const 16#32,
  .binop .i32 .add, .local_get 7, .i32_const 16#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 4, .i32_const 8#32,
  .binop .i32 .add, .local_get 7, .i32_const 8#32, .binop .i32 .add,
  .load .i64 .w64 false ⟨0, 2⟩, .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .i32_const 28#32,
  .binop .i32 .add, .local_set 11, .local_get 15, .local_get 8, .binop .i32 .add, .local_set 7,
  .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_set 8, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_tee 12, .local_get 14, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_154_s24 : List WInstr := [.local_get 4, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 11, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .local_tee 8, .local_get 16, .binop .i32 .add, .local_tee 7,
  .local_get 13, .local_get 11, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s,
  .local_tee 14, .relop .i32 .ge_u, .br_if 0, .local_get 8, .i32_const 28#32, .binop .i32 .mul,
  .local_set 11, .local_get 8, .local_get 16, .binop .i32 .add, .local_set 12, .local_get 16,
  .i32_const 1#32, .binop .i32 .add, .local_set 15, .loop (.empty) (wf_154_s23), .local_get 2,
  .load .i32 .w32 false ⟨4, 2⟩, .local_set 13]

@[expose] def wf_154_s25 : List WInstr := [.local_get 7, .local_get 13, .relop .i32 .eq,
  .br_if 0, .block (.empty) (wf_154_s22), .local_get 13, .local_get 7, .i32_const 28#32,
  .binop .i32 .add, .local_tee 4, .binop .i32 .sub, .i32_const 28#32, .binop .i32 .div_s,
  .local_set 16, .local_get 13, .local_get 4, .relop .i32 .eq, .br_if 0,
  .block (.empty) (wf_154_s24), .local_get 2, .local_get 13, .i32_const 0#32, .local_get 16,
  .binop .i32 .sub, .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_154_s26 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 80#32, .binop .i32 .sub, .local_tee 3, .local_set 21, .i32_const 1020#32,
  .local_get 21, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_154_s13),
  .block (.empty) (wf_154_s16), .block (.empty) (wf_154_s25), .local_get 3, .i32_const 80#32,
  .binop .i32 .add, .local_set 21, .i32_const 1020#32, .local_get 21, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_154 : WFunc where
  name := "wasm_fn_153"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i64, .i64, .i64, .i32]
  body := wf_154_s26

@[expose] def wf_155_s0 : List WInstr := [.local_get 6, .local_get 11, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_155_s1 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 12, .i32_const 1#32, .binop .i32 .shr_u, .local_get 12, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_155_s2 : List WInstr := [.block (.empty) (wf_155_s0),
  .block (.empty) (wf_155_s1), .local_get 12, .i32_const 1#32, .binop .i32 .shl, .local_set 6]

@[expose] def wf_155_s3 : List WInstr := [.local_get 6, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 10,
  .i32_const 4294967268#32, .relop .i32 .eq, .br_if 0, .local_get 12, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_155_s2), .local_get 1, .local_get 11,
  .local_get 6, .local_get 8, .local_get 6, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 28#32, .binop .i32 .mul, .local_tee 8, .call 303, .local_tee 6,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 6, .local_get 8, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 1, .local_get 6, .local_get 10, .binop .i32 .add,
  .local_tee 6, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_155_s4 : List WInstr := [.local_get 10, .br_if 0, .local_get 8, .local_get 1,
  .load .i32 .w32 false ⟨36, 2⟩, .local_tee 6, .local_get 1, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 11, .binop .i32 .sub, .local_tee 10, .i32_const 28#32, .binop .i32 .div_s,
  .local_tee 12, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩,
  .i32_const 1#32, .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_155_s3), .local_get 6,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 24#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .i32_const 16#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 8#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨36, 2⟩, .i32_const 28#32, .binop .i32 .add, .store .i32 .w32 ⟨36, 2⟩,
  .br 1]

@[expose] def wf_155_s5 : List WInstr := [.local_get 6, .local_get 13, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 6, .br 1]

@[expose] def wf_155_s6 : List WInstr := [.local_get 8, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_get 14, .binop .i32 .add,
  .local_set 6, .br 1]

@[expose] def wf_155_s7 : List WInstr := [.block (.empty) (wf_155_s5),
  .block (.empty) (wf_155_s6), .local_get 14, .i32_const 1#32, .binop .i32 .shl, .local_set 6]

@[expose] def wf_155_s8 : List WInstr := [.local_get 6, .local_get 1,
  .load .i32 .w32 false ⟨40, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 8,
  .i32_const 4294967268#32, .relop .i32 .eq, .br_if 0, .local_get 14, .i32_const 1#32,
  .binop .i32 .add, .local_set 11, .block (.empty) (wf_155_s7), .local_get 1, .local_get 13,
  .local_get 6, .local_get 11, .local_get 6, .local_get 11, .relop .i32 .gt_u, .select,
  .i32_const 28#32, .binop .i32 .mul, .local_tee 11, .call 303, .local_tee 6,
  .store .i32 .w32 ⟨32, 2⟩, .local_get 1, .local_get 6, .local_get 11, .binop .i32 .add,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 1, .local_get 6, .local_get 8, .binop .i32 .add,
  .local_tee 6, .store .i32 .w32 ⟨36, 2⟩]

@[expose] def wf_155_s9 : List WInstr := [.local_get 10, .local_get 2,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 8, .relop .i32 .gt_u, .br_if 0, .local_get 12,
  .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 6, .local_get 1,
  .load .i32 .w32 false ⟨32, 2⟩, .local_tee 13, .binop .i32 .sub, .local_tee 8,
  .i32_const 28#32, .binop .i32 .div_s, .local_tee 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 11, .binop .i32 .add, .i32_const 1#32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_155_s8), .local_get 6, .i64_const 0#64,
  .store .i64 .w64 ⟨4, 2⟩, .local_get 6, .local_get 10, .store .i32 .w32 ⟨0, 2⟩, .local_get 6,
  .i32_const 1#32, .store .i32 .w8 ⟨24, 0⟩, .local_get 6, .i32_const 12#32, .binop .i32 .add,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 6, .i32_const 20#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 1,
  .load .i32 .w32 false ⟨36, 2⟩, .i32_const 28#32, .binop .i32 .add, .store .i32 .w32 ⟨36, 2⟩,
  .br 1]

@[expose] def wf_155_s10 : List WInstr := [.local_get 7, .local_get 5, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 10, .br 1]

@[expose] def wf_155_s11 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 10, .br 1]

@[expose] def wf_155_s12 : List WInstr := [.block (.empty) (wf_155_s10),
  .block (.empty) (wf_155_s11), .local_get 6, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 10]

@[expose] def wf_155_s13 : List WInstr := [.local_get 9, .local_get 7, .relop .i32 .ne,
  .br_if 0, .local_get 7, .local_get 5, .binop .i32 .sub, .local_tee 6,
  .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0, .local_get 6, .i32_const 3#32,
  .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32, .binop .i32 .add, .local_set 9,
  .block (.empty) (wf_155_s12), .local_get 5, .local_get 10, .local_get 9, .local_get 10,
  .local_get 9, .relop .i32 .gt_u, .select, .i32_const 3#32, .binop .i32 .shl, .local_tee 9,
  .call 303, .local_tee 5, .local_get 9, .binop .i32 .add, .local_set 7, .local_get 5,
  .local_get 6, .binop .i32 .add, .local_set 9]

@[expose] def wf_155_s14 : List WInstr := [.local_get 7, .local_get 5, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 10, .br 1]

@[expose] def wf_155_s15 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 10, .br 1]

@[expose] def wf_155_s16 : List WInstr := [.block (.empty) (wf_155_s14),
  .block (.empty) (wf_155_s15), .local_get 9, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 10]

@[expose] def wf_155_s17 : List WInstr := [.local_get 9, .i32_const 8#32, .binop .i32 .add,
  .local_tee 6, .local_get 7, .relop .i32 .ne, .br_if 0, .local_get 7, .local_get 5,
  .binop .i32 .sub, .local_tee 9, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0,
  .local_get 9, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32,
  .binop .i32 .add, .local_set 6, .block (.empty) (wf_155_s16), .local_get 5, .local_get 10,
  .local_get 6, .local_get 10, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 5, .local_get 6, .binop .i32 .add,
  .local_set 7, .local_get 5, .local_get 9, .binop .i32 .add, .local_set 6]

@[expose] def wf_155_s18 : List WInstr := [.local_get 7, .local_get 5, .relop .i32 .ne,
  .br_if 0, .i32_const 4#32, .local_set 10, .br 1]

@[expose] def wf_155_s19 : List WInstr := [.local_get 9, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_get 10, .binop .i32 .add,
  .local_set 10, .br 1]

@[expose] def wf_155_s20 : List WInstr := [.block (.empty) (wf_155_s18),
  .block (.empty) (wf_155_s19), .local_get 9, .i32_const 2#32, .binop .i32 .shr_u,
  .local_set 10]

@[expose] def wf_155_s21 : List WInstr := [.local_get 6, .i32_const 8#32, .binop .i32 .add,
  .local_tee 6, .local_get 7, .relop .i32 .ne, .br_if 0, .local_get 7, .local_get 5,
  .binop .i32 .sub, .local_tee 9, .i32_const 4294967288#32, .relop .i32 .eq, .br_if 0,
  .local_get 9, .i32_const 3#32, .binop .i32 .shr_s, .local_tee 10, .i32_const 1#32,
  .binop .i32 .add, .local_set 6, .block (.empty) (wf_155_s20), .local_get 5, .local_get 10,
  .local_get 6, .local_get 10, .local_get 6, .relop .i32 .gt_u, .select, .i32_const 3#32,
  .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 5, .local_get 6, .binop .i32 .add,
  .local_set 7, .local_get 5, .local_get 9, .binop .i32 .add, .local_set 6]

@[expose] def wf_155_s22 : List WInstr := [.local_get 6, .i32_const 4294967292#32,
  .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1#32, .binop .i32 .and, .br_if 0,
  .local_get 10, .extend_i32_u, .i64_const 4294967296#64, .binop .i64 .or, .local_set 15,
  .block (.empty) (wf_155_s13), .local_get 9, .local_get 15, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 8, .extend_i32_u, .local_set 15, .block (.empty) (wf_155_s17), .local_get 6,
  .local_get 15, .store .i64 .w64 ⟨0, 2⟩, .local_get 11, .extend_i32_u, .local_set 15,
  .block (.empty) (wf_155_s21), .local_get 6, .local_get 15, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 6, .i32_const 8#32, .binop .i32 .add, .local_set 6, .br 2]

@[expose] def wf_155_s23 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨8, 2⟩,
  .local_tee 8, .local_get 6, .i32_const 4294967288#32, .binop .i32 .add, .local_tee 9,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10, .i32_const 2#32, .binop .i32 .shl, .local_tee 11,
  .binop .i32 .add, .local_tee 12, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 4294967295#32,
  .relop .i32 .ne, .br_if 0, .block (.empty) (wf_155_s4), .block (.empty) (wf_155_s9),
  .local_get 2, .load .i32 .w32 false ⟨4, 2⟩, .local_get 10, .i32_const 3#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 8, .i32_const 4294967295#32, .binop .i32 .xor, .i32_const 3#32,
  .binop .i32 .shl, .binop .i32 .add, .local_tee 8, .load .i32 .w32 false ⟨4, 2⟩,
  .i32_const 1#32, .binop .i32 .shr_u, .local_set 11, .local_get 8,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shr_u, .local_set 8,
  .block (.empty) (wf_155_s22), .local_get 4, .local_get 11, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 4, .local_get 8, .store .i32 .w32 ⟨8, 2⟩, .local_get 4, .local_get 10,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 4, .local_get 4, .i32_const 20#32, .binop .i32 .add,
  .store .i32 .w32 ⟨16, 2⟩, .local_get 1, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_set 17, .local_set 16, .local_get 16, .local_get 17, .call 158, .local_get 16,
  .local_get 17, .call 159]

@[expose] def wf_155_s24 : List WInstr := [.block (.empty) (wf_155_s23), .local_get 9,
  .local_set 6]

@[expose] def wf_155_s25 : List WInstr := [.block (.empty) (wf_155_s24), .local_get 5,
  .local_get 6, .relop .i32 .ne, .br_if 0]

@[expose] def wf_155_s26 : List WInstr := [.local_get 4, .load .i32 .w32 false ⟨20, 2⟩,
  .local_tee 6, .eqz .i32, .br_if 0, .local_get 6, .call 292]

@[expose] def wf_155_s27 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 5,
  .call 292]

@[expose] def wf_155_s28 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 4, .local_set 18, .i32_const 1020#32,
  .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 0#32,
  .store .i32 .w32 ⟨28, 2⟩, .local_get 4, .i64_const 0#64, .store .i64 .w64 ⟨20, 2⟩,
  .i32_const 0#32, .i32_const 32#32, .call 303, .local_tee 5, .local_get 3, .extend_i32_u,
  .store .i64 .w64 ⟨0, 2⟩, .local_get 5, .i32_const 8#32, .binop .i32 .add, .local_set 6,
  .local_get 5, .i32_const 32#32, .binop .i32 .add, .local_set 7, .loop (.empty) (wf_155_s25),
  .local_get 0, .local_get 1, .load .i32 .w32 false ⟨36, 2⟩, .local_get 1,
  .load .i32 .w32 false ⟨32, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 28#32,
  .binop .i32 .div_s, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_get 3, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 9, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 10,
  .binop .i32 .sub, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_get 9, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .local_get 1, .i32_const 4294967295#32,
  .relop .i32 .eq, .select, .store .i32 .w32 ⟨4, 2⟩, .local_get 0, .local_get 6, .local_get 10,
  .i32_const 28#32, .binop .i32 .mul, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_155_s26), .block (.empty) (wf_155_s27), .local_get 4, .i32_const 32#32,
  .binop .i32 .add, .local_set 18, .i32_const 1020#32, .local_get 18, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_155 : WFunc where
  name := "wasm_fn_154"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32,
    .i32]
  body := wf_155_s28

@[expose] def funcsS22 : List WFunc := [wf_150, wf_151, wf_152, wf_153, wf_154, wf_155]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS22
